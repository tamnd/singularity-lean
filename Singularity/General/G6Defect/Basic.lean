/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G6Defect.Statements
import Mathlib.Algebra.CharP.Lemmas

/-!
# Basic facts on the defect data of target G6

This file proves easy facts on the definitions of `Singularity.General.G6Defect.Statements`.

* `isIndependent_of_perfect`: over a field that is closed under `p`-th roots, each pseudo Cauchy sequence of degree `p` is independent. This is the core of G6.1(a) (note 33, Theorem B(4)). It is not the full statement `PerfIndepTop`, because that statement asks for the henselization of `E_∞`.
* `distanceCut_mono`: a larger field gives a larger distance cut.
* `levelCut_zero`: the level cut at level `0` is the distance cut.
* `G6_of_G4`: G4 gives G6, because the field `F` of a step of degree `p` is a function field over the algebraically closed field `k` of transcendence degree `m`.
* `levelCut_mono`: in characteristic `p` the level cuts increase with the level. On paper this is `σ_j ≤ σ_{j+1}` of note 33, Corollary 6.1.

* Target: G6, G6.1.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 6 (Defect).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 33, Sections 4 and 6.3; tracking issue #1237.
-/

universe u

namespace Singularity.General.G6Defect

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- **The core of G6.1(a).** If each `x` with `x ^ p ∈ K` is in `K`, then each pseudo Cauchy sequence of degree `p` over `K` is independent: a dependent limit `η` would have `η ^ p ∈ K` and `η ∉ K`. -/
theorem isIndependent_of_perfect {K : IntermediateField k Ω} {p : ℕ} {c : ℕ → Ω}
    (hK : ∀ x : Ω, x ^ p ∈ K → x ∈ K) (h : IsOfDegree W K c p) : IsIndependent W K p c :=
  ⟨h, fun ⟨η, hη, hηK, _⟩ => hηK (hK η hη)⟩

/-- **A larger field gives a larger distance cut.** -/
theorem distanceCut_mono {K L : IntermediateField k Ω} (hKL : K ≤ L) (t : Ω) :
    distanceCut W K t ⊆ distanceCut W L t :=
  fun _ ⟨c, hc, h⟩ => ⟨c, hKL hc, h⟩

/-- **The level cut at level `0` is the distance cut.** -/
theorem levelCut_zero (E : IntermediateField k Ω) (t : Ω) (p : ℕ) :
    levelCut W E t p 0 = distanceCut W E t := by
  ext g
  simp [levelCut, distanceCut]

/-- **The level cuts increase by one level** (note 33, Corollary 6.1). If `v(t ^ (p ^ j) - c) ≤ g ^ (p ^ j)` with `c ∈ E`, then `v(t ^ (p ^ (j + 1)) - c ^ p) ≤ g ^ (p ^ (j + 1))`, because `(x - c) ^ p = x ^ p - c ^ p` in characteristic `p`. -/
theorem levelCut_subset_succ {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : IntermediateField k Ω)
    (t : Ω) (j : ℕ) : levelCut W E t p j ⊆ levelCut W E t p (j + 1) := by
  rintro g ⟨c, hc, hle⟩
  refine ⟨c ^ p, pow_mem hc p, ?_⟩
  have h1 : t ^ (p ^ (j + 1)) - c ^ p = (t ^ (p ^ j) - c) ^ p := by
    rw [pow_succ, pow_mul, sub_pow_char]
  rw [h1, map_pow, pow_succ, pow_mul]
  exact pow_le_pow_left' hle p

/-- **The level cuts increase with the level** (note 33, Corollary 6.1: the sequence `σ_j` is nondecreasing). -/
theorem levelCut_mono {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : IntermediateField k Ω) (t : Ω) :
    Monotone (levelCut W E t p) :=
  monotone_nat_of_le_succ (levelCut_subset_succ W E t)

/-- **G4 gives G6.** The restriction of `W` to the field `F` of a step of degree `p` of a pair of `K3_m` is a valuation of the function field `F/k` of transcendence degree `m`, and `k` is algebraically closed. So G4 gives it local uniformization. -/
theorem G6_of_G4 (h4 : G4.{u}) : G6.{u} := by
  intro p m hp k Ω _ _ _ _ _ _ W F E t hstep
  obtain ⟨⟨_, _, hF, r, s, hrs, -, -, hcell, -⟩, -⟩ := hstep
  intro _ _
  exact h4 p m hp k F hF (hcell.1.trans (by rw [hrs])) _

end Singularity.General.G6Defect
