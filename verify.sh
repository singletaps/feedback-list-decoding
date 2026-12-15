#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
lake env lean -DwarningAsError=true OriginalAPI.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean FeedbackListDecoding
