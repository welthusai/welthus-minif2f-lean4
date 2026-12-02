# welthus-minif2f-lean4

1,228 machine-verified zero-sorry Lean 4 proofs (`215/488 = 44.06%` MiniF2F coverage + `1,000` parameterized algebraic/number-theoretic theorems + `13` synthesized Lean 4.36.0 conjectures), accompanied by SHA-256 verification receipts in [`MANIFEST.jsonl`](MANIFEST.jsonl).

## One-Command Verification

```bash
bash verify_all_zero_sorry.sh
```

`verify_all_zero_sorry.sh` checks:
1. Zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial`, or `native_decide` across all 1,228 `.lean` files.
2. Exact SHA-256 integrity of all 1,228 files against `MANIFEST.jsonl`.
3. Parallel Lean 4.36.0 kernel typechecking across the 1,013 standalone proofs (`pure_lean436/` and `ergo_conjectures/`) when `lean` is available on `PATH`.

## Corpus Breakdown (`1,228` Zero-Sorry Proofs)

| Directory / Benchmark | Proofs | Target Toolchain | Prover Pipeline |
|---|---:|---|---|
| `minif2f/` (`MiniF2F-Test`: `159`, `MiniF2F-Valid`: `56`) | `215` (`215/488 = 44.06%`) | `Lean 4.24.0 + Mathlib4` | `deepseek-chat`, `mathlib4-tactic-sweep`, `amazon/ergo-1.0` |
| `pure_lean436/` (`Brahmagupta_Fibonacci_Norm`, `Weighted_Cauchy_Schwarz`, `Schur_Quadratic_3Var`, `Bernoulli_Induction`, `Fermat_Little_P5/P7`, `Consecutive_Product_Mod6`) | `1,000` | `Lean 4.36.0` (standalone) | `lean4.36-grind`, `algebraic-witness`, `sos-witness`, `modular`, `induction` |
| `ergo_conjectures/` (`Ergo-DeepSeek-Synthesized`) | `13` | `Lean 4.36.0` (standalone) | `amazon/ergo-1.0`, `deepseek-chat+rsi-r1`, `deepseek-v4.1-flash+rsi-r1` |
| **Total** | **`1,228`** | | **0 `sorry` / 0 custom axioms** |

### MiniF2F Detailed Breakdown

- **MiniF2F Combined:** `215 / 488` (`44.06%`)
- **MiniF2F-Test:** `159 / 244` (`65.16%`, including IMO `1960_p2`, `1964_p2`, `1968_p5`, AIME `1983_p2`, `1989_p8`, `1990_p15`, `1994_p3`, `1997_p9`, AMC12 problems)
- **MiniF2F-Valid:** `56 / 244` (`22.95%`)

## Notes on Reproducing MiniF2F (`Mathlib4`)

The 215 proofs in `minif2f/` import `Mathlib` and were verified against `Lean 4.24.0 + Mathlib4`. The 1,013 proofs in `pure_lean436/` and `ergo_conjectures/` require zero external packages and compile directly under `leanprover/lean4:v4.36.0` (`lean-toolchain`).
