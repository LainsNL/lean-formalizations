# Lean 4 Formalizations

Integrated public repository hosting self-contained Lean 4 formalizations prepared for the [Palomar Registry](https://palomar-registry.org/).

## Projects

| Project | Path | Main Theorems | Axioms | Lean Toolchain | Manuscripts |
|---|---|---|---|---|---|
| Ghafari–Wanless Conjecture 3 ($n \ge 14$) | [`projects/gw2026-conjecture3`](projects/gw2026-conjecture3) | `GW26.conjecture3`, `GW26.even_ge_16`, `GW26.even_ge_14` | `propext`, `Quot.sound` | `v4.36.0` | [EN](projects/gw2026-conjecture3/paper/even_order_latin_squares.pdf) / [ZH](projects/gw2026-conjecture3/paper/even_order_latin_squares_zh.pdf) |
| Fejes Tóth Doubly Covered Region (Countable) | [`projects/fejes-toth-doubly-covered`](projects/fejes-toth-doubly-covered) | `FejesToth.countable_main`, `finite_forbidden_bound`, `intrinsic_dist_limit` | `propext`, `Classical.choice`, `Quot.sound` | `v4.36.0` | [EN](projects/fejes-toth-doubly-covered/paper/doubly_covered_paths.pdf) / [ZH](projects/fejes-toth-doubly-covered/paper/doubly_covered_paths_zh.pdf) |

## Repository Conventions

1. **Per-project isolation:** Every subproject lives under `projects/<slug>/` with its own `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, and optional `paper/` manuscripts.
2. **Whole-repository source compliance:** Every `.lean` file in this repository (excluding `lakefile.lean`) uses Lean's `module` system and remains under 10,000 lines, verified by `python3 scripts/check-lean-sources.py`.
3. **Unified license:** All projects in this repository are licensed under [Apache-2.0](LICENSE).

## Local Verification & Submission

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb projects/gw2026-conjecture3/formalization.yaml
ruby scripts/validate-formalization.rb projects/fejes-toth-doubly-covered/formalization.yaml
(cd projects/gw2026-conjecture3 && lake build)
(cd projects/fejes-toth-doubly-covered && lake exe cache get && lake build)
bash scripts/verify-comparator.sh projects/gw2026-conjecture3
bash scripts/verify-comparator.sh projects/fejes-toth-doubly-covered
```

Submissions are filed with the exact 40-character commit SHA and subdirectory paths through [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
