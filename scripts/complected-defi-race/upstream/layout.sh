# SPDX-License-Identifier: Apache-2.0
# The proposal lives next to its sources here. Upstream they share a directory.
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
SRC=$HERE
if [[ ! -f "$SRC/programs.sha256" ]]; then SRC=$(dirname "$HERE"); fi
HOUR=${HOUR:-$HERE/../one-hour}
WORK=${WORK:-$HERE/work}
BIN=${BIN:-$HERE/bin}
PROGRAMS=${PROGRAMS:-$SRC/programs}
