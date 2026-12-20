"""Independent perf stat cross-check of only the selected measured windows."""
import os
import subprocess
import sys

events = 'instructions:u,cycles:u,branches:u,branch-misses:u,LLC-load-misses:u,ls_dmnd_fills_from_sys.dram_io_all:u'
ctl, send = os.pipe()
recv, ack = os.pipe()
os.environ.update(BLOCK_STAT=sys.argv[1], PERF_CTL=str(send), PERF_ACK=str(recv))
subprocess.run(['perf', 'stat', '--no-big-num', '-D', '-1', '--control', f'fd:{ctl},{ack}',
                '-e', events, '--', *sys.argv[2:]], pass_fds=(ctl, send, recv, ack), check=True)
