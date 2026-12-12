import hashlib
import json
from pathlib import Path
import subprocess
import sys

for n, row in enumerate(map(json.loads, open(sys.argv[1]))):
    if row["report"]["produce_ns"] <= 3_000_000_000:
        continue
    path = row["path"]
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == row["sha256"]
    for ms in (250, 1000, 3000):
        for mode in (("solve", "report") if n % 2 == 0 else ("report", "solve")):
            command = [sys.argv[2], str(ms), mode, path]
            result = subprocess.check_output(command, timeout=20, text=True)
            print(result.strip() + "\t" + row["sha256"], flush=True)
