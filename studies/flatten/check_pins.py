"""Verify the shared checker pin and reject a changed copy in memory."""
import ast
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root / "Balanced/verify.py").read_bytes()

def verify(data, pin):
    if sha256(data).hexdigest() != pin:
        raise ValueError("shared checker changed")

for folder in ("ContinuousSteps", "Invisible", "Nonunique"):
    tree = ast.parse((root / folder / "verify.py").read_bytes())
    pin, = [ast.literal_eval(stmt.value) for stmt in tree.body
            if isinstance(stmt, ast.Assign) and any(
                isinstance(t, ast.Name) and t.id in ("PIN_HASH", "PINS_HASH")
                for t in stmt.targets)]
    try:
        verify(source + b" ", pin)
    except ValueError:
        print("REJECTED changed checker", folder)
    else:
        raise RuntimeError("mutation escaped")
    verify(source, pin)
print("SHARED_CHECKER_OK", sha256(source).hexdigest())
