"""Quick refinement probe: check delta=0.80, beta=22..28 on X=16 starting at m1=16 (t1=125.66)
and also check X=32 scaling on [240, 420]."""

from __future__ import annotations

import math
import numpy as np
from sweep_gabor_X16 import full_sweep

if __name__ == "__main__":
    print("=== X=16 refinement (m1=16 -> t1=125.66, m2=42 -> t27=329.87) ===")
    for delta, beta, N, t_lo, t_hi in [
        (0.8, 22.0, 170, 125.7, 329.8),
        (0.8, 24.0, 185, 125.7, 329.8),
        (0.8, 26.0, 200, 125.7, 329.8),
        (0.8, 28.0, 215, 125.7, 329.8),
        (0.75, 24.0, 195, 126.0, 330.0),
    ]:
        full_sweep(16, delta, beta, N, t_lo, t_hi)
