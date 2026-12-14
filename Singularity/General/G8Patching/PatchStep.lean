/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.General.G3Known.KnownInputs

/-!
# The step form of the patching statement

This file is issue G8-1 (#1283) of milestone "G8. Patching". It states the step form `PatchStep(p, n)` of the patching statement and proves that the step forms in the dimensions `4 ≤ m ≤ n` give the patching statement `Patch(p, m)` in each dimension `m ≤ n` (note 31, Lemma 3.1). So an induction on the dimension needs only the step form. This removes the problem of handbook Remark 14.7.10: `Patch(p, n)` does not formally give `Patch(p, n - 1)`.

* Target: G8 (top level).
* Handbook: Volume 9, Remark 14.7.10; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 8 (Patching).
* Status: proved, with the cited resolution in dimension 3 of Cossart and Piltant as an explicit hypothesis.
* Source: note 31 (G8 patching), Section 3.1 and Section 5.1, item 1; tracking issue #1239.

## Main definitions

* `PatchStepInDim p n`: local uniformization in each transcendence degree `m ≤ n` and resolution in dimension `n - 1` give resolution in dimension `n`.

## Main results

* `resolutionInDim_mono`: `ResolutionInDim p n` gives `ResolutionInDim p m` for each `m ≤ n`.
* `patchStepInDim_of_patchInDim`: `Patch(p, n)` gives `PatchStep(p, n)`. It has one more hypothesis.
* `patchStepInDim_of_le_three`: with the resolution in dimension 3, `PatchStep(p, n)` holds for each `n ≤ 3`.
* `resolutionInDim_of_patchStep`: the resolution in dimension 3, local uniformization in each transcendence degree `m ≤ n` and the step forms in the dimensions `4 ≤ m ≤ n` give `ResolutionInDim p m` for each `m ≤ n`.
* `patchInDim_of_patchStep`: the resolution in dimension 3 and the step forms in the dimensions `4 ≤ m ≤ n` give `Patch(p, m)` for each `m ≤ n` (note 31, Lemma 3.1, the finite form).
* `patchStep_iff_patchInDim`: with the resolution in dimension 3, the step forms in the dimensions `4 ≤ m ≤ n` hold if and only if `Patch(p, m)` holds for each `m ≤ n`.
* `forall_patchInDim_iff_patchStep`: with the resolution in dimension 3, `Patch(p, n)` holds for each `n` if and only if `PatchStep(p, n)` holds for each `n ≥ 4` (note 31, Lemma 3.1).
* `KnownInputs.patchInDim_of_patchStep`, `KnownInputs.g8_iff_patchStep`: the same with the field `resThree` of `Singularity.General.KnownInputs` (G3.2). So `Singularity.General.G8` is equivalent to the step form in each dimension `n ≥ 4`.

## Comparison with note 31

The Lean statement `Singularity.T0Statements.PatchInDim p n` is `(∀ m ≤ n, LocalUniformizationInDim p m) → ResolutionInDim p n`. This is `Patch(p, n)` of note 31, Section 1.1 (handbook Definition 14.1.2), with no change. `PatchStepInDim p n` is `PatchStep(p, n)` of note 31, Lemma 3.1, with the two hypotheses in curried form. Note 31 defines it only for `n ≥ 4`. Here it is defined for each `n`, and for `n ≤ 3` it holds with the resolution in dimension 3 (`patchStepInDim_of_le_three`). The proof follows note 31 step by step:

1. `Patch(p, n)` gives `PatchStep(p, n)`: drop the hypothesis `ResolutionInDim p (n - 1)`.
2. For `m ≤ 3`, `ResolutionInDim p m` comes from `ResolutionInDim p 3` [CP19, Theorem 1.1], because `ResolutionInDim p n` is a statement about all varieties `X` with `dim X ≤ n`, so it is monotone in `n` (`resolutionInDim_mono`).
3. For `4 ≤ m ≤ n`, `PatchStep(p, m)` gives `ResolutionInDim p m` from local uniformization in each transcendence degree `m' ≤ m` and from `ResolutionInDim p (m - 1)`, which holds by induction.

The resolution in dimension 3 needs a prime `p` (the field `resThree` of `KnownInputs` is stated for primes). Note 31 also states Lemma 3.1 only for a prime `p`. The equivalence is not pointwise in `n`: `PatchStep(p, n)` alone does not give `Patch(p, n)`, because `ResolutionInDim p (n - 1)` needs the step forms in the lower dimensions.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019) 268-535, arXiv:1412.0868, Theorem 1.1.
-/

universe u

namespace Singularity.General.G8Patching

open T0Statements

variable {p n : ℕ}

/-- **The step form of the patching statement in dimension `n`** over fields of characteristic `p` (note 31, Lemma 3.1): if local uniformization holds in each transcendence degree `m ≤ n` over fields of characteristic `p`, and each variety of dimension at most `n - 1` over a field of characteristic `p` has a resolution, then each variety of dimension at most `n` over a field of characteristic `p` has a resolution.

It has one more hypothesis than `Singularity.T0Statements.PatchInDim p n` (`patchStepInDim_of_patchInDim`). The step forms in the dimensions `4 ≤ m ≤ n` give `PatchInDim p m` for each `m ≤ n` (`patchInDim_of_patchStep`). It is open for each `n ≥ 4`. This is a definition of a proposition, not an axiom. -/
def PatchStepInDim (p n : ℕ) : Prop :=
  (∀ m ≤ n, LocalUniformizationInDim.{u} p m) → ResolutionInDim.{u} p (n - 1) →
    ResolutionInDim.{u} p n

/-- **Resolution in dimension `n` gives resolution in each dimension `m ≤ n`.** A variety of dimension at most `m` has dimension at most `n`. -/
theorem resolutionInDim_mono {m : ℕ} (hmn : m ≤ n) (h : ResolutionInDim.{u} p n) :
    ResolutionInDim.{u} p m :=
  fun k _ _ X f _ hX => h k X f (hX.trans (by exact_mod_cast hmn))

/-- **The patching statement gives the step form** (note 31, Lemma 3.1, first direction). `PatchStepInDim p n` has one more hypothesis than `PatchInDim p n`. -/
theorem patchStepInDim_of_patchInDim (h : PatchInDim.{u} p n) : PatchStepInDim.{u} p n :=
  fun hlu _ => h hlu

/-- **The step form in the dimensions `n ≤ 3`.** With the resolution in dimension 3, `PatchStepInDim p n` holds for each `n ≤ 3`, because its conclusion holds. -/
theorem patchStepInDim_of_le_three (hres : ResolutionInDim.{u} p 3) (hn : n ≤ 3) :
    PatchStepInDim.{u} p n :=
  fun _ _ => resolutionInDim_mono hn hres

/-- **Resolution up to dimension `n` from the step forms** (note 31, Lemma 3.1, the induction in the proof). Assume the resolution in dimension 3, local uniformization in each transcendence degree `m ≤ n`, and `PatchStepInDim p m` for each `m` with `4 ≤ m ≤ n`. Then `ResolutionInDim p m` holds for each `m ≤ n`. The proof is an induction on `m`. -/
theorem resolutionInDim_of_patchStep (hres : ResolutionInDim.{u} p 3)
    (hstep : ∀ m, 4 ≤ m → m ≤ n → PatchStepInDim.{u} p m)
    (hlu : ∀ m ≤ n, LocalUniformizationInDim.{u} p m) :
    ∀ m ≤ n, ResolutionInDim.{u} p m := by
  intro m
  induction m with
  | zero => exact fun _ => resolutionInDim_mono (Nat.zero_le 3) hres
  | succ m ih =>
    intro hm
    by_cases h3 : m + 1 ≤ 3
    · exact resolutionInDim_mono h3 hres
    · exact hstep (m + 1) (by omega) hm (fun j hj => hlu j (hj.trans hm)) (ih (by omega))

/-- **The step forms give the patching statement** (note 31, Lemma 3.1, the finite form). Assume the resolution in dimension 3 and `PatchStepInDim p m` for each `m` with `4 ≤ m ≤ n`. Then `PatchInDim p m` holds for each `m ≤ n`. -/
theorem patchInDim_of_patchStep (hres : ResolutionInDim.{u} p 3)
    (hstep : ∀ m, 4 ≤ m → m ≤ n → PatchStepInDim.{u} p m) :
    ∀ m ≤ n, PatchInDim.{u} p m := fun m hm hlu =>
  resolutionInDim_of_patchStep hres (fun j hj hjm => hstep j hj (hjm.trans hm)) hlu m le_rfl

/-- **The step forms up to `n` are the patching statements up to `n`.** With the resolution in dimension 3, `PatchStepInDim p m` holds for each `m` with `4 ≤ m ≤ n` if and only if `PatchInDim p m` holds for each `m ≤ n`. -/
theorem patchStep_iff_patchInDim (hres : ResolutionInDim.{u} p 3) :
    (∀ m, 4 ≤ m → m ≤ n → PatchStepInDim.{u} p m) ↔ ∀ m ≤ n, PatchInDim.{u} p m :=
  ⟨patchInDim_of_patchStep hres,
    fun h m _ hm => patchStepInDim_of_patchInDim (h m hm)⟩

/-- **The patching statement in each dimension is the step form in each dimension `n ≥ 4`** (note 31, Lemma 3.1). With the resolution in dimension 3, `PatchInDim p n` holds for each `n` if and only if `PatchStepInDim p n` holds for each `n ≥ 4`. -/
theorem forall_patchInDim_iff_patchStep (hres : ResolutionInDim.{u} p 3) :
    (∀ n, PatchInDim.{u} p n) ↔ ∀ n, 4 ≤ n → PatchStepInDim.{u} p n :=
  ⟨fun h n _ => patchStepInDim_of_patchInDim (h n),
    fun h n => patchInDim_of_patchStep hres (fun m hm _ => h m hm) n le_rfl⟩

end Singularity.General.G8Patching

namespace Singularity.General.KnownInputs

open T0Statements G8Patching

variable {p n : ℕ}

/-- **The step forms give the patching statement, with the known inputs** (note 31, Lemma 3.1). Let `p` be a prime. The field `resThree` of `KnownInputs` (G3.2, [CP19, Theorem 1.1]) and `PatchStepInDim p m` for each `m` with `4 ≤ m ≤ n` give `PatchInDim p m` for each `m ≤ n`. -/
theorem patchInDim_of_patchStep (K : KnownInputs.{u}) (hp : p.Prime)
    (hstep : ∀ m, 4 ≤ m → m ≤ n → PatchStepInDim.{u} p m) :
    ∀ m ≤ n, PatchInDim.{u} p m :=
  G8Patching.patchInDim_of_patchStep (K.resThree p hp) hstep

/-- **G8 is the step form in each dimension `n ≥ 4`, with the known inputs** (note 31, Lemma 3.1). With the field `resThree` of `KnownInputs` (G3.2), `Singularity.General.G8` holds if and only if `PatchStepInDim p n` holds for each prime `p` and each `n ≥ 4`. -/
theorem g8_iff_patchStep (K : KnownInputs.{u}) :
    G8.{u} ↔ ∀ p n : ℕ, p.Prime → 4 ≤ n → PatchStepInDim.{u} p n :=
  ⟨fun h p n hp _ => patchStepInDim_of_patchInDim (h p n hp),
    fun h p n hp => K.patchInDim_of_patchStep hp (fun m hm _ => h p m hp hm) n le_rfl⟩

end Singularity.General.KnownInputs
