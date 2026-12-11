module

public import GW26.Main

/-!
# Proved Solution

Re-exports the constructive proofs from `GW26.Main` for every advertised theorem in
`Challenge.lean`. Verified by `lake comparator` against `Challenge.lean` with only
the constructive standard axioms `[propext, Quot.sound]`.
-/
