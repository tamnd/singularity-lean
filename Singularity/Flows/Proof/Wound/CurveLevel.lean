/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.CurveSpecialize
import Singularity.Flows.Proof.Wound.StabilizerDescent

/-!
# The level of the stabilizing curves

This file is step C1-8 of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of
Statement F (issue #1434). A curve is a matrix `c` over `E[t]` with `c(0) = 1` that stabilizes the
image of `J` under a ring map `T : κ → E`. Over a separably closed field `κ` with a nontrivial curve,
let `r` be the largest level of a nontrivial curve over `κ`, and `d` the least degree of the `r`-th
subdiagonal of a nontrivial curve of level `r` over `κ`. Because every curve over a separable map
specialises to `κ` (`Singularity.Wound.Stabilizes.exists_specialize`), the two bounds hold over
every separable map:

* G1: a curve of level `r + 1` over a separable map is `1`;
* G2: a curve of level `r` over a separable map whose `r`-th subdiagonal has degree less than `d`
  is `1`.

## Main definitions

* `Singularity.Wound.CurveLevel p J`: the level `r`, the degree `d`, a nontrivial curve over `κ`
  attaining them, and G1 and G2 over every map that is separable for the exponent `p`.

## Main results

* `Singularity.Wound.exists_curveLevel`: the level data exist over a separably closed field with a
  nontrivial lower unitriangular curve.
-/

open Polynomial

namespace Singularity

namespace Wound

universe u

variable {m : ℕ}

section Matrix

variable {R : Type*} [CommRing R]

/-- A matrix of level at least `m` is `1`. -/
theorem HasLevel.eq_one {s : ℕ} {g : Matrix (Fin m) (Fin m) R} (hg : HasLevel s g) (hs : m ≤ s) :
    g = 1 := by
  ext a l
  have := hg a l (by have := a.isLt; omega)
  rwa [Matrix.sub_apply, sub_eq_zero] at this

/-- A matrix of level `r ≥ 1` but not of level `r + 1` has a nonzero entry on the `r`-th
subdiagonal. -/
theorem HasLevel.exists_ne_zero {r : ℕ} (hr : 1 ≤ r) {g : Matrix (Fin m) (Fin m) R}
    (hg : HasLevel r g) (hg' : ¬HasLevel (r + 1) g) :
    ∃ a l : Fin m, (a : ℕ) = l + r ∧ g a l ≠ 0 := by
  simp only [HasLevel, IsBand] at hg'
  push_neg at hg'
  obtain ⟨a, l, hal, hne⟩ := hg'
  have h1 : (a : ℕ) = l + r := by
    by_contra h
    exact hne (hg a l (by omega))
  refine ⟨a, l, h1, fun h0 => hne ?_⟩
  rw [Matrix.sub_apply, h0, Matrix.one_apply_ne (fun h => by subst h; omega), sub_zero]

/-- A matrix of level `s ≥ 1` other than `1` has a nonzero coefficient off the diagonal. -/
theorem HasLevel.exists_coeff_ne_zero {s : ℕ} (hs : 1 ≤ s) {g : Matrix (Fin m) (Fin m) R[X]}
    (hg : HasLevel s g) (hne : g ≠ 1) : ∃ a l : Fin m, ∃ k : ℕ, a ≠ l ∧ (g a l).coeff k ≠ 0 := by
  by_contra h
  push_neg at h
  apply hne
  refine Matrix.ext fun a l => ?_
  by_cases hal : a = l
  · subst hal
    have := hg a a (by omega)
    rwa [Matrix.sub_apply, sub_eq_zero] at this
  · rw [Matrix.one_apply_ne hal]
    ext k
    rw [h a l k hal, Polynomial.coeff_zero]

theorem ne_one_of_coeff_ne_zero {g : Matrix (Fin m) (Fin m) R[X]} {a l : Fin m} (hal : a ≠ l)
    {k : ℕ} (hk : (g a l).coeff k ≠ 0) : g ≠ 1 := by
  rintro rfl
  rw [Matrix.one_apply_ne hal, Polynomial.coeff_zero] at hk
  exact hk rfl

end Matrix

variable {κ : Type u} [Field κ]

/-- **Level data** of the curves stabilizing `J` (step C1-8 of the canonical subgroup): the level
`r ≥ 1`, the degree `d`, a nontrivial curve over `κ` of level `r` whose `r`-th subdiagonal has degree
at most `d`, and the bounds G1 and G2 over every map `T` that is separable for the exponent `p`. -/
structure CurveLevel (p : ℕ) (J : Set (MvPolynomial (Fin m) κ)) where
  /-- The largest level of a nontrivial curve. -/
  r : ℕ
  /-- The least degree of the `r`-th subdiagonal of a nontrivial curve of level `r`. -/
  d : ℕ
  one_le : 1 ≤ r
  /-- A nontrivial curve over `κ` attaining the level and the degree. -/
  exists_curve : ∃ γ : Matrix (Fin m) (Fin m) κ[X], Stabilizes C J γ ∧ coeffMatrix γ 0 = 1 ∧
    HasLevel r γ ∧ (∀ a l : Fin m, (a : ℕ) = l + r → (γ a l).natDegree ≤ d) ∧ γ ≠ 1
  /-- G1: a curve of level `r + 1` over a separable map is `1`. -/
  eq_one_of_hasLevel : ∀ (E : Type u) [Field E] (T : κ →+* E), IsSeparableHom p T →
    ∀ c : Matrix (Fin m) (Fin m) E[X], Stabilizes (C.comp T) J c → coeffMatrix c 0 = 1 →
      HasLevel (r + 1) c → c = 1
  /-- G2: a curve of level `r` over a separable map whose `r`-th subdiagonal has degree less than
  `d` is `1`. -/
  eq_one_of_natDegree_lt : ∀ (E : Type u) [Field E] (T : κ →+* E), IsSeparableHom p T →
    ∀ c : Matrix (Fin m) (Fin m) E[X], Stabilizes (C.comp T) J c → coeffMatrix c 0 = 1 →
      HasLevel r c → (∀ a l : Fin m, (a : ℕ) = l + r → (c a l).natDegree < d) → c = 1

/-- **The level data exist** (step C1-8 of the canonical subgroup). Over a separably closed field
`κ` of exponential characteristic `p`, if `J` has bounded total degree and some lower unitriangular
curve other than `1` stabilizes `J`, then the largest level `r` and the least degree `d` of the
nontrivial curves over `κ` satisfy G1 and G2 over every separable map. -/
theorem exists_curveLevel [IsSepClosed κ] (p : ℕ) [ExpChar κ p] (hp : p.Prime)
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J)
    {γ₀ : Matrix (Fin m) (Fin m) κ[X]} (hu : IsLowerUnitriangular γ₀) (hs : Stabilizes C J γ₀)
    (h0 : coeffMatrix γ₀ 0 = 1) (hne : γ₀ ≠ 1) : Nonempty (CurveLevel p J) := by
  classical
  let P : ℕ → Prop := fun s => ∃ γ : Matrix (Fin m) (Fin m) κ[X], Stabilizes C J γ ∧
    coeffMatrix γ 0 = 1 ∧ HasLevel s γ ∧ γ ≠ 1
  have hP1 : P 1 := ⟨γ₀, hs, h0, hasLevel_one_iff.2 hu, hne⟩
  have hm : 1 ≤ m := by
    by_contra h
    exact hne (Matrix.ext fun a _ => absurd a.isLt (by omega))
  obtain ⟨r, hr⟩ : ∃ r, Nat.findGreatest P m = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [← hr]; exact Nat.le_findGreatest hm hP1
  have hPr : P r := by rw [← hr]; exact Nat.findGreatest_spec hm hP1
  have hG1κ : ∀ γ : Matrix (Fin m) (Fin m) κ[X], Stabilizes C J γ → coeffMatrix γ 0 = 1 →
      HasLevel (r + 1) γ → γ = 1 := by
    intro γ hγs hγ0 hγl
    by_contra hγ
    rcases le_or_gt (r + 1) m with h | h
    · exact Nat.findGreatest_is_greatest (by rw [hr]; omega) h ⟨γ, hγs, hγ0, hγl, hγ⟩
    · exact hγ (hγl.eq_one h.le)
  have hG1 : ∀ (E : Type u) [Field E] (T : κ →+* E), IsSeparableHom p T →
      ∀ c : Matrix (Fin m) (Fin m) E[X], Stabilizes (C.comp T) J c → coeffMatrix c 0 = 1 →
        HasLevel (r + 1) c → c = 1 := by
    intro E _ T hT c hcs hc0 hcl
    by_contra hc
    obtain ⟨a, l, k, hal, hk⟩ := hcl.exists_coeff_ne_zero (by omega) hc
    obtain ⟨c₀, hs₀, hk₀, h⟩ := hcs.exists_specialize p hp hJ hT hk
    exact ne_one_of_coeff_ne_zero hal hk₀ (hG1κ c₀ hs₀
      (coeffMatrix_zero_eq_one_of_specialize h hc0) (HasLevel.of_specialize h hcl))
  let Q : ℕ → Prop := fun e => ∃ γ : Matrix (Fin m) (Fin m) κ[X], Stabilizes C J γ ∧
    coeffMatrix γ 0 = 1 ∧ HasLevel r γ ∧
      (∀ a l : Fin m, (a : ℕ) = l + r → (γ a l).natDegree ≤ e) ∧ γ ≠ 1
  have hQ : ∃ e, Q e := by
    obtain ⟨γ, h1, h2, h3, h4⟩ := hPr
    exact ⟨Finset.univ.sup fun x : Fin m × Fin m => (γ x.1 x.2).natDegree, γ, h1, h2, h3,
      fun a l _ => Finset.le_sup (f := fun x : Fin m × Fin m => (γ x.1 x.2).natDegree)
        (Finset.mem_univ (a, l)), h4⟩
  have hG2 : ∀ (E : Type u) [Field E] (T : κ →+* E), IsSeparableHom p T →
      ∀ c : Matrix (Fin m) (Fin m) E[X], Stabilizes (C.comp T) J c → coeffMatrix c 0 = 1 →
        HasLevel r c → (∀ a l : Fin m, (a : ℕ) = l + r → (c a l).natDegree < Nat.find hQ) →
          c = 1 := by
    intro E _ T hT c hcs hc0 hcl hcd
    by_contra hc
    obtain ⟨a, l, hal, hne⟩ :=
      hcl.exists_ne_zero hr1 fun h => hc (hG1 E T hT c hcs hc0 h)
    obtain ⟨k, hk⟩ : ∃ k, (c a l).coeff k ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (Polynomial.ext fun n => by rw [h n, Polynomial.coeff_zero])
    obtain ⟨c₀, hs₀, hk₀, h⟩ := hcs.exists_specialize p hp hJ hT hk
    have hd : 1 ≤ Nat.find hQ := by
      have := hcd a l hal
      omega
    exact Nat.find_min hQ (Nat.sub_lt hd one_pos) ⟨c₀, hs₀,
      coeffMatrix_zero_eq_one_of_specialize h hc0, HasLevel.of_specialize h hcl,
      fun a' l' hal' => natDegree_le_of_specialize h (Nat.le_sub_one_of_lt (hcd a' l' hal')),
      ne_one_of_coeff_ne_zero (fun h' => by subst h'; omega) hk₀⟩
  exact ⟨{ r := r, d := Nat.find hQ, one_le := hr1, exists_curve := Nat.find_spec hQ,
    eq_one_of_hasLevel := hG1, eq_one_of_natDegree_lt := hG2 }⟩

end Wound

end Singularity
