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
* `Singularity.Wound.CurveLevel.IsBounded L T c`: `c` stabilizes the image of `J` under `T`, is `1`
  at `t = 0`, has level `r`, and its `r`-th subdiagonal has degree at most `d`.

## Main results

* `Singularity.Wound.exists_curveLevel`: the level data exist over a separably closed field with a
  nontrivial lower unitriangular curve.
* `Singularity.Wound.CurveLevel.one_le_d`: `d ≥ 1`.
* `Singularity.Wound.CurveLevel.IsBounded.mul`, `.inv`, `.map`, `.conj`, `.rescale`: bounded
  curves are closed under products, inverses, field maps, conjugation by a lower triangular matrix
  carrying one image of `J` to another, and the rescaling `t ↦ ρ t`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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
  push Not at hg'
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
  push Not at h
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

/-- For lower triangular `A` and `B` and a band `N` of width `r`, the entry of `A N B` on the
`r`-th subdiagonal is `A a a * N a l * B l l`. -/
theorem IsBand.lowerTriangular_mul_mul_apply {r : ℕ} {A N B : Matrix (Fin m) (Fin m) R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (hN : IsBand r N) {a l : Fin m}
    (hal : (a : ℕ) = l + r) : (A * N * B) a l = A a a * N a l * B l l := by
  have hAN : ∀ c, l ≤ c → (A * N) a c = A a a * N a c := by
    intro c hc
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · intro b _ hba
      rcases lt_or_gt_of_ne hba with h | h
      · have := Fin.lt_def.mp h
        have := Fin.le_iff_val_le_val.mp hc
        rw [hN b c (by omega), mul_zero]
      · rw [hA (OrderDual.toDual_lt_toDual.mpr h), zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [hAN l le_rfl]
  · intro c _ hcl
    rcases lt_or_gt_of_ne hcl with h | h
    · rw [hB (OrderDual.toDual_lt_toDual.mpr h), mul_zero]
    · have := Fin.lt_def.mp h
      rw [hAN c h.le, hN a c (by omega), mul_zero, zero_mul]
  · simp

/-- Conjugation by lower triangular matrices scales the `r`-th subdiagonal of a matrix of level
`r ≥ 1` by the diagonal entries: if `B * A = 1` then `(B g A) a l = B a a * g a l * A l l`. -/
theorem HasLevel.conj_apply {r : ℕ} (hr : 1 ≤ r) {g A B : Matrix (Fin m) (Fin m) R}
    (hg : HasLevel r g) (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (hBA : B * A = 1)
    {a l : Fin m} (hal : (a : ℕ) = l + r) : (B * g * A) a l = B a a * g a l * A l l := by
  have hne : a ≠ l := fun h => by subst h; omega
  have e : B * g * A - 1 = B * (g - 1) * A := by rw [mul_sub, sub_mul, mul_one, hBA]
  have h : (B * g * A - 1) a l = (B * (g - 1) * A) a l := by rw [e]
  rw [IsBand.lowerTriangular_mul_mul_apply hB hA hg hal] at h
  simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h
  exact h

end Matrix

section Carries

variable {κ R S : Type*} [CommRing κ] [CommRing R] [CommRing S]

/-- A change of coefficients preserves carrying. -/
theorem Carries.map {T₁ T₂ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {A : Matrix (Fin m) (Fin m) R} (hc : Carries T₁ T₂ J A) (ψ : R →+* S) :
    Carries (ψ.comp T₁) (ψ.comp T₂) J (A.map ψ) := by
  rw [carries_iff] at hc ⊢
  intro F hF
  have := map_mem_spanMap T₁ ψ (hc F hF)
  rwa [map_linearSubst, MvPolynomial.map_map] at this

end Carries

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
    · have hlt : Nat.findGreatest P m < r + 1 := by rw [hr]; omega
      exact Nat.findGreatest_is_greatest hlt h ⟨γ, hγs, hγ0, hγl, hγ⟩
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
      push Not at h
      exact hne (Polynomial.ext fun n => by rw [h n, Polynomial.coeff_zero])
    obtain ⟨c₀, hs₀, hk₀, h⟩ := hcs.exists_specialize p hp hJ hT hk
    have hd : 1 ≤ Nat.find hQ := by
      have := hcd a l hal
      omega
    exact Nat.find_min hQ (Nat.sub_lt hd one_pos) ⟨c₀, hs₀,
      coeffMatrix_zero_eq_one_of_specialize h hc0, HasLevel.of_specialize h hcl,
      fun a' l' hal' => natDegree_le_of_specialize h (Nat.le_sub_one_of_lt (hcd a' l' hal')),
      ne_one_of_coeff_ne_zero (fun h' => by subst h'; omega) hk₀⟩
  exact ⟨⟨r, Nat.find hQ, hr1, Nat.find_spec hQ, hG1, hG2⟩⟩

namespace CurveLevel

variable {p : ℕ} {J : Set (MvPolynomial (Fin m) κ)}

/-- A position on the `r`-th subdiagonal is off the diagonal. -/
theorem ne_of_eq_add_r (L : CurveLevel p J) {a l : Fin m} (hal : (a : ℕ) = l + L.r) : a ≠ l :=
  fun h => by subst h; have := L.one_le; omega

/-- The degree `d` is at least `1`: the `r`-th subdiagonal of the nontrivial curve over `κ` is not
`0`, and it vanishes at `t = 0`. -/
theorem one_le_d [ExpChar κ p] (L : CurveLevel p J) : 1 ≤ L.d := by
  obtain ⟨γ, hs, h0, hl, hd, hne⟩ := L.exists_curve
  have hs' : Stabilizes (C.comp (RingHom.id κ)) J γ := by rwa [RingHom.comp_id]
  have hsep : IsSeparableHom p (RingHom.id κ) := isSeparableHom_of_surjective p fun x => ⟨x, rfl⟩
  obtain ⟨a, l, hal, hal0⟩ :=
    hl.exists_ne_zero L.one_le fun h => hne (L.eq_one_of_hasLevel κ _ hsep γ hs' h0 h)
  have hc : (γ a l).coeff 0 = 0 := by
    rw [← coeffMatrix_apply, h0, Matrix.one_apply_ne (L.ne_of_eq_add_r hal)]
  by_contra h1
  have h0' : (γ a l).natDegree = 0 := by
    have := hd a l hal
    omega
  exact hal0 (by rw [eq_C_of_natDegree_eq_zero h0', hc, map_zero])

/-- A curve `c` over `T : κ → E` is **bounded** by the level data if it stabilizes the image of
`J`, is `1` at `t = 0`, has level `r`, and its `r`-th subdiagonal has degree at most `d`. -/
def IsBounded (L : CurveLevel p J) {E : Type u} [Field E] (T : κ →+* E)
    (c : Matrix (Fin m) (Fin m) E[X]) : Prop :=
  Stabilizes (C.comp T) J c ∧ coeffMatrix c 0 = 1 ∧ HasLevel L.r c ∧
    ∀ a l : Fin m, (a : ℕ) = l + L.r → (c a l).natDegree ≤ L.d

variable {L : CurveLevel p J} {E : Type u} [Field E] {T : κ →+* E}
  {c c' : Matrix (Fin m) (Fin m) E[X]}

/-- The curve `1` is bounded. -/
theorem isBounded_one : L.IsBounded T 1 := by
  unfold IsBounded
  refine ⟨stabilizes_one _ J, coeffMatrix_one_zero, hasLevel_one _, fun a l hal => ?_⟩
  rw [Matrix.one_apply_ne (L.ne_of_eq_add_r hal), natDegree_zero]
  exact Nat.zero_le _

/-- Bounded curves are closed under products. -/
theorem IsBounded.mul (hc : L.IsBounded T c) (hc' : L.IsBounded T c') :
    L.IsBounded T (c * c') := by
  unfold IsBounded at hc hc' ⊢
  obtain ⟨hs, h0, hl, hd⟩ := hc
  obtain ⟨hs', h0', hl', hd'⟩ := hc'
  refine ⟨hs.mul hs', by rw [coeffMatrix_mul_zero, h0, h0', mul_one], hl.mul hl',
    fun a l hal => ?_⟩
  have e := hl.mul_sub_one_apply hl' (a := a) (l := l) (by have := L.one_le; omega)
  simp only [Matrix.sub_apply, Matrix.one_apply_ne (L.ne_of_eq_add_r hal), sub_zero] at e
  rw [e]
  exact (natDegree_add_le _ _).trans (max_le (hd a l hal) (hd' a l hal))

/-- Bounded curves are closed under inverses. -/
theorem IsBounded.inv (hJ : BoundedTotalDegree J) (hc : L.IsBounded T c) :
    L.IsBounded T c⁻¹ := by
  unfold IsBounded at hc ⊢
  obtain ⟨hs, h0, hl, hd⟩ := hc
  have hu := hl.isLowerUnitriangular L.one_le
  refine ⟨hs.inv_of_isDomain hJ hu, (coeffMatrix_one_of_mul_eq_one h0 hu.mul_inv).1,
    hl.inv L.one_le, fun a l hal => ?_⟩
  have e := hl.inv_sub_one_apply L.one_le (a := a) (l := l) (by have := L.one_le; omega)
  simp only [Matrix.sub_apply, Matrix.one_apply_ne (L.ne_of_eq_add_r hal), sub_zero] at e
  rw [e, natDegree_neg]
  exact hd a l hal

/-- A field map `i : E → E'` carries bounded curves over `T` to bounded curves over `i ∘ T`. -/
theorem IsBounded.map (hc : L.IsBounded T c) {E' : Type u} [Field E'] (i : E →+* E') :
    L.IsBounded (i.comp T) (c.map (Polynomial.map i)) := by
  unfold IsBounded at hc ⊢
  obtain ⟨hs, h0, hl, hd⟩ := hc
  have e : (mapRingHom i).comp (C.comp T) = C.comp (i.comp T) :=
    RingHom.ext fun x => by simp
  refine ⟨?_, by rw [coeffMatrix_map, h0, Matrix.map_one _ (map_zero i) (map_one i)],
    hl.map (mapRingHom i), fun a l hal => ?_⟩
  · have := hs.map (mapRingHom i)
    rwa [e] at this
  · rw [Matrix.map_apply]
    exact natDegree_map_le.trans (hd a l hal)

/-- Conjugation by a lower triangular matrix `A` with nonzero diagonal that carries the image of
`J` under `T₂` to its image under `T₁` takes bounded curves over `T₂` to bounded curves over
`T₁`. -/
theorem IsBounded.conj (hJ : BoundedTotalDegree J) {T₁ T₂ : κ →+* E}
    {A : Matrix (Fin m) (Fin m) E} (hA : A.IsLowerTriangular) (hAd : ∀ a, A a a ≠ 0)
    (hcA : Carries T₁ T₂ J A) (hc : L.IsBounded T₂ c) :
    L.IsBounded T₁ (A⁻¹.map C * c * A.map C) := by
  unfold IsBounded at hc ⊢
  obtain ⟨hs, h0, hl, hd⟩ := hc
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    exact IsUnit.prod_univ_iff.2 fun a => isUnit_iff_ne_zero.2 (hAd a)
  have : Invertible A := A.invertibleOfIsUnitDet hdet
  have hi : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hA
  have hAC : (A.map C).IsLowerTriangular := fun a b h => by rw [Matrix.map_apply, hA h, map_zero]
  have hiC : (A⁻¹.map C).IsLowerTriangular := fun a b h => by
    rw [Matrix.map_apply, hi h, map_zero]
  have hBA : A⁻¹.map C * A.map C = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hdet, Matrix.map_one _ (map_zero C) (map_one C)]
  refine ⟨hs.conj (hcA.map C) ((Carries.inv hJ hdet hcA).map C), ?_, hl.conj hAC hiC hBA,
    fun a l hal => ?_⟩
  · rw [coeffMatrix_C_mul_mul_C, h0, mul_one, Matrix.nonsing_inv_mul A hdet]
  · rw [HasLevel.conj_apply L.one_le hl hAC hiC hBA hal]
    simp only [Matrix.map_apply]
    exact (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans (hd a l hal))

/-- Rescaling `t ↦ ρ t` keeps a curve bounded. -/
theorem IsBounded.rescale (hc : L.IsBounded T c) (ρ : E) :
    L.IsBounded T (c.map (eval₂RingHom C (C ρ * X))) := by
  unfold IsBounded at hc ⊢
  obtain ⟨hs, h0, hl, hd⟩ := hc
  have e : (eval₂RingHom C (C ρ * X)).comp (C.comp T) = C.comp T := RingHom.ext fun x => by simp
  refine ⟨?_, by rw [coeffMatrix_rescale, h0, pow_zero, one_smul], hl.map _, fun a l hal => ?_⟩
  · have := hs.map (eval₂RingHom C (C ρ * X))
    rwa [e] at this
  · rw [Matrix.map_apply, coe_eval₂RingHom]
    exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
      rw [coeff_eval₂_C_mul_X, coeff_eq_zero_of_natDegree_lt ((hd a l hal).trans_lt hN), mul_zero]

end CurveLevel

end Wound

end Singularity
