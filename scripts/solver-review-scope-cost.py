"""Time accepted scopes in one fresh process per wheel block. See lane B."""

import hashlib
import json
import time
from pathlib import Path

import axeyum


def measure(src):
    wall, cpu = [], []
    for index in range(35):
        start = time.perf_counter_ns()
        proc = time.process_time_ns()
        replies = axeyum.smt.session(src, timeout_ms=3000)
        elapsed_cpu = time.process_time_ns() - proc
        elapsed = time.perf_counter_ns() - start
        if len(replies) != 1 or replies[0].kind != "check-sat" or replies[0].status != "sat":
            raise ValueError(src)
        if index >= 5:
            wall.append(elapsed)
            cpu.append(elapsed_cpu)
    return {
        "wall_ns": wall,
        "cpu_ns": cpu,
        "source_sha256": hashlib.sha256(src.encode()).hexdigest(),
    }


def source(count, depth):
    body = "".join(f"(define-const p{i} Bool true)" for i in range(count))
    if depth:
        body = f"(push {depth}){body}(pop {depth})"
    return f"(set-logic QF_UF){body}(assert true)(check-sat)"


samples = [
    {"bindings": size, "depth": depth, **measure(source(size, depth))}
    for size in [64, 256, 1024]
    for depth in [0, 1, 4294967295]
]
print(
    json.dumps(
        {
            "extension_sha256": hashlib.sha256(
                Path(axeyum._native.__file__).read_bytes()
            ).hexdigest(),
            "samples": samples,
        }
    )
)
