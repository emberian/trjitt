// Included in the staged LiteSVM crate, next to send_transaction.
// Split its read-only execution and ordered commit at an entry barrier.
impl LiteSVM {
    pub fn capture_features(ids: &[u64]) -> Self {
        let mut set = FeatureSet::default();
        for id in set.inactive().clone() {
            if ids.contains(&u64::from_le_bytes(id.as_ref()[..8].try_into().unwrap())) {
                set.activate(&id, 0);
            }
        }
        Self::default()
            .with_feature_set(set)
            .with_builtins()
            .with_precompiles()
            .with_sigverify(false)
            .with_blockhash_check(false)
            .with_transaction_history(0)
    }
    pub fn capture_slot(&mut self, slot: u64, parent: u64, hash: [u8; 32], time: Option<i64>) {
        self.accounts.rebuild_sysvar_cache();
        let mut clock = self.get_sysvar::<Clock>();
        clock.slot = slot;
        if let Some(t) = time {
            clock.unix_timestamp = t;
        }
        self.set_sysvar(&clock);
        let mut slots = self.get_sysvar::<SlotHashes>();
        slots.add(parent, hash.into());
        self.set_sysvar(&slots);
    }
    pub fn capture_execute(
        &self,
        tx: &SanitizedTransaction,
        recent: bool,
    ) -> (ExecutionResult, Option<Address>) {
        if !recent {
            if let Err(e) = self.check_transaction_age(tx) {
                return (e.into(), None);
            }
        }
        let logs = Rc::new(RefCell::new(LogCollector::default()));
        self.check_and_process_transaction(tx, logs)
            .unwrap_or_else(|e| (e, None))
    }
    pub fn capture_commit(
        &mut self,
        tx: &SanitizedTransaction,
        r: ExecutionResult,
        payer: Option<Address>,
    ) {
        if r.tx_result.is_ok() {
            self.accounts.sync_accounts(r.post_accounts).unwrap();
        } else if let Some(p) = payer {
            self.accounts.withdraw(&p, r.fee).unwrap();
            self.advance_nonce_of_failed_transaction(tx);
        }
    }
}
