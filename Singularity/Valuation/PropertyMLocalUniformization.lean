/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PropertyM
import Singularity.Valuation.RegularCenterTowers

/-!
# The property M gives local uniformization

This file is Level 1 of the Lean work on Target T4 of the milestone S12 (issue #676, boxes B1, B2 and B3). It proves Volume 9, Lemma 3.45.6 of the handbook: if a valued function field has the property M, then the valuation has local uniformization. The result is general. It does not use the hypotheses of Target T4.

The results of this file were first proved for Target T2 (issue #580) in `Singularity/Valuation/T2ChainM.lean` and `Singularity/Valuation/T2Transfer.lean`. This file collects them under general names, and the T2 files now import it.

## Main results

* `Singularity.valuation_eq_one_of_mul_eq_one`: two elements of `V` with product `1` have value `1`.
* `Singularity.IsState.mem`: the ring of a state lies in `V`.
* `Singularity.IsState.isUnit_of_valuation_eq_one`: rule (U) of Section 3.45. An element of value 1 of the ring of a state is a unit of the ring.
* `Singularity.IsState.inv_mem`: the inverse of an element of value 1 of the ring of a state is in the ring.
* `Singularity.IsState.mem_of_dividesIn`: rule (C) of Section 3.45. An element `x ∈ V` that is comparable with `1` by divisibility in the ring of a state is in the ring.
* `Singularity.IsState.subset_of_isTotallyOrderedByDivisibility`: box B1. If the nonzero elements of a finite set `Z ⊆ V` and `1` are totally ordered by divisibility in the ring of a state, then `Z` is in the ring.
* `Singularity.hasRegularCenter_of_isState`: box B2. The ring of a state is the local ring of an affine model at the center of `V`, so a finite subset of the ring of a state has a regular center.
* `Singularity.hasLocalUniformization_of_hasPropertyM`: box B3, Lemma 3.45.6. The property M gives local uniformization.

## The proof

Let `Z ⊆ V` be finite. The property M gives a state `(A₀, D₀)`. Apply the property M to this state and to the set `S = {z ∈ Z, z ≠ 0} ∪ {1}`. This gives a later state `(A, D)` in which `S` is totally ordered by divisibility.

1. **Box B1.** Let `z ∈ S`. Then `z / 1 = z ∈ A` or `1 / z ∈ A`. In the second case `1 / z ∈ A ⊆ V` and `z ∈ V`, so `v(z) = 1`. An element of `A` that is not a unit has value less than 1, because `V` dominates `A`. So `1 / z` is a unit of `A`, and `z ∈ A`. Thus `Z ⊆ A`.
2. **Box B2.** The ring `A` is essentially of finite type over `k`. So there is a finite set `σ ⊆ A` such that each element of `A` is `b / t` with `b, t ∈ B = k[σ]` and `t` a unit of `A`. Then `B ⊆ A ⊆ V`, `B` is an affine model of `K/k`, and the local ring of `B` at the center `m_V ∩ B` is `A`. An element `t ∈ B` with `v(t) = 1` is a unit of `A` by rule (U). The model `B[Z]` contains `Z`, and its local ring at the center of `V` is also `A` (`Singularity.hasRegularCenter_union_of_mem_centerSubring`). The ring `A` is regular.
3. **Box B3.** Steps 1 and 2 give `HasRegularCenter k V Z`.

## The hypotheses

The main theorem has no hypothesis other than `HasPropertyM k V`. It does not need `IsFunctionField k K`: a state has a ring essentially of finite type over `k` with fraction field `K`, and this is all that the proof uses. It does not need a structure `Algebra k V`, because the definition of `Singularity.HasLocalUniformization` does not ask for it. The ring of a state lies in `V`, so the property M already implies that `V` contains the image of `k`.

## References

* The handbook, Volume 9, Lemma 3.45.6, Definition 3.45.2 with the rules (U) and (C), and Definition 3.47.1.
-/

namespace Singularity

section Rules

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  {A : Subalgebra k F} {D : Finset A}

/-- **Value one.** Let `x` and `y` be elements of `V` with `x y = 1`. Then `v(x) = 1`. -/
theorem valuation_eq_one_of_mul_eq_one {x y : F} (hx : x ∈ V) (hy : y ∈ V) (h : x * y = 1) :
    V.valuation x = 1 := by
  have hx1 := (V.valuation_le_one_iff x).mpr hx
  have hy1 := (V.valuation_le_one_iff y).mpr hy
  have hm : V.valuation x * V.valuation y = 1 := by rw [← map_mul, h, map_one]
  refine le_antisymm hx1 (not_lt.mp fun hlt => ?_)
  have h2 : V.valuation x * V.valuation y ≤ V.valuation x * 1 := mul_le_mul' le_rfl hy1
  rw [hm, mul_one] at h2
  exact absurd (h2.trans_lt hlt) (lt_irrefl 1)

/-- **The ring of a state lies in `V`.** Each element of the ring `A` of a state `(A, D)` is in `V`. -/
theorem IsState.mem (h : IsState V A D) {x : F} (hx : x ∈ A) : x ∈ V := by
  obtain ⟨_, -, -, hAV, -, -⟩ := h
  exact hAV ⟨x, hx⟩

/-- **Rule (U).** An element of value 1 of the ring of a state is a unit of the ring. -/
theorem IsState.isUnit_of_valuation_eq_one (h : IsState V A D) {a : A}
    (ha : V.valuation (a : F) = 1) : IsUnit a := by
  obtain ⟨_, -, -, -, hdom, -⟩ := h
  by_contra hu
  exact absurd ha (hdom a hu).ne

/-- **The inverse of an element of value 1.** Let `x` be an element of value 1 of the ring `A` of a state. Then `x⁻¹ ∈ A`. -/
theorem IsState.inv_mem (h : IsState V A D) {x : F} (hx : x ∈ A) (hx1 : V.valuation x = 1) :
    x⁻¹ ∈ A := by
  obtain ⟨w, hw⟩ := (h.isUnit_of_valuation_eq_one (a := ⟨x, hx⟩) hx1).exists_right_inv
  have hxw : x * (w : F) = 1 := congrArg Subtype.val hw
  rw [inv_eq_of_mul_eq_one_right hxw]
  exact w.2

/-- **Rule (C).** Let `x ∈ V` be nonzero, and let `x` and `1` be comparable by divisibility in the ring `A` of a state. Then `x ∈ A`. -/
theorem IsState.mem_of_dividesIn (h : IsState V A D) {x : F} (hxV : x ∈ V) (hx0 : x ≠ 0)
    (hdiv : DividesIn A x 1 ∨ DividesIn A 1 x) : x ∈ A := by
  rcases hdiv with hd | hd
  · have hinv : x⁻¹ ∈ A := by
      have hd' : 1 / x ∈ A := hd
      rwa [one_div] at hd'
    have hx1 : V.valuation x = 1 :=
      valuation_eq_one_of_mul_eq_one hxV (h.mem hinv) (mul_inv_cancel₀ hx0)
    have hinv1 : V.valuation x⁻¹ = 1 := by rw [map_inv₀, hx1, inv_one]
    have := h.inv_mem hinv hinv1
    rwa [inv_inv] at this
  · have hd' : x / 1 ∈ A := hd
    rwa [div_one] at hd'

/-- **Box B1: the ring of a state contains a set ordered with 1.** Let `(A, D)` be a state, and let `Z ⊆ V` be a finite set. Assume that the nonzero elements of `Z`, together with `1`, are totally ordered by divisibility in `A`. Then `Z ⊆ A`. Each nonzero element of `Z` is in `A` by rule (C), and `0 ∈ A`. -/
theorem IsState.subset_of_isTotallyOrderedByDivisibility [DecidableEq F] (h : IsState V A D)
    {Z : Finset F} (hZ : ∀ x ∈ Z, x ∈ V)
    (hord : IsTotallyOrderedByDivisibility A (insert 1 (Z.filter (· ≠ 0)))) :
    ∀ x ∈ Z, x ∈ A := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem A
  · exact h.mem_of_dividesIn (hZ x hx) hx0
      (hord x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hx0⟩)) 1
        (Finset.mem_insert_self _ _))

end Rules

section Uniformization

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **Box B2: the ring of a state is a regular center.** Let `(A, D)` be a state of `F` for `V`, and let `s` be a finite subset of `A`. Then `V` has a regular center on an affine model of `F` that contains `s`. The ring `A` is the localization at the center of `V` of a finitely generated subalgebra `B ⊆ A`. The model is `B` with the elements of `s` adjoined. -/
theorem hasRegularCenter_of_isState {A : Subalgebra k F} {D : Finset A} (h : IsState V A D)
    (s : Finset F) (hs : ∀ x ∈ s, x ∈ A) : HasRegularCenter k V (s : Set F) := by
  have hAV : ∀ x ∈ A, x ∈ V := fun x hx => h.mem hx
  have h' := h
  obtain ⟨hreg, hfin, hfrac, -, -, -⟩ := h'
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A).mp hfin
  set B : Subalgebra k F := (Algebra.adjoin k (σ : Set A)).map A.val with hB
  have hBA : B ≤ A := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hBV : ∀ x ∈ B, x ∈ V := fun x hx => hAV x (hBA hx)
  have hBfg : B.FG := (Subalgebra.fg_adjoin_finset σ).map A.val
  -- Each element of `A` is a quotient `b / t` with `b, t ∈ B` and `v(t) = 1`.
  have hquot : ∀ y ∈ A, ∃ b ∈ B, ∃ t ∈ B, V.valuation t = 1 ∧ y * t = b := by
    intro y hy
    obtain ⟨t, ht, htu, hyt⟩ := hσ ⟨y, hy⟩
    obtain ⟨u, hu⟩ := htu.exists_right_inv
    have htu' : (t : F) * (u : F) = 1 := congrArg Subtype.val hu
    exact ⟨A.val (⟨y, hy⟩ * t), ⟨_, hyt, rfl⟩, A.val t, ⟨t, ht, rfl⟩,
      valuation_eq_one_of_mul_eq_one (hAV _ t.2) (hAV _ u.2) htu', rfl⟩
  have hne : ∀ t : F, V.valuation t = 1 → t ≠ 0 := fun t ht h0 => by
    rw [h0, map_zero] at ht
    exact zero_ne_one ht
  -- The local ring of `B` at the center of `V` is `A`.
  have hT : centerSubring V B.toSubring = A.toSubring := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, c, hc, hc1, hzc⟩ := mem_centerSubring.mp hz
      have hcinv : c⁻¹ ∈ A := h.inv_mem (hBA hc) hc1
      have hz' : z = b * c⁻¹ := by rw [← hzc, mul_assoc, mul_inv_cancel₀ (hne c hc1), mul_one]
      rw [hz']
      exact A.toSubring.mul_mem (hBA hb) hcinv
    · intro hz
      obtain ⟨b, hb, t, ht, ht1, hyt⟩ := hquot z hz
      exact mem_centerSubring.mpr ⟨b, hb, t, ht, ht1, hyt⟩
  have hfracB : IsFractionRing B F := by
    refine IsFractionRing.of_field B F fun z => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    obtain ⟨a', ha', t, ht, ht1, hat⟩ := hquot a a.2
    obtain ⟨b', hb', t', ht', ht1', hbt⟩ := hquot b b.2
    refine ⟨⟨a' * t', B.mul_mem ha' ht'⟩, ⟨b' * t, B.mul_mem hb' ht⟩, ?_⟩
    show (a : F) / (b : F) = a' * t' / (b' * t)
    rw [← hat, ← hbt, show (a : F) * t * t' = a * (t * t') by ring,
      show (b : F) * t' * t = b * (t * t') by ring,
      mul_div_mul_right _ _ (mul_ne_zero (hne t ht1) (hne t' ht1'))]
  let e : A ≃+* A.toSubring :=
    { toFun := fun a => ⟨a, a.2⟩
      invFun := fun a => ⟨a, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hregB : IsRegularLocalRing (centerSubring V B.toSubring) :=
    IsRegularLocalRing.of_ringEquiv (e.trans (RingEquiv.subringCongr hT.symm))
  have hres := hasRegularCenter_union_of_mem_centerSubring (S := ∅) hBV ⟨hBfg, hfracB⟩
    (Set.empty_subset _) hregB s fun x hx => by
      rw [hT]
      exact hs x hx
  rwa [Set.empty_union] at hres

/-- **Box B3: the property M gives local uniformization** (Volume 9, Lemma 3.45.6 of the handbook). If `F` has the property M for `V`, then `V` has local uniformization over `k`.

There is no other hypothesis. The proof does not use `IsFunctionField k F`, because the ring of a state is essentially of finite type over `k` with fraction field `F`. It does not use a structure `Algebra k V`, because the ring of a state lies in `V`.

Let `s` be a finite subset of `V`. The property M gives a later state `(A, D)` in which the nonzero elements of `s` and `1` are totally ordered by divisibility. Then `s ⊆ A` by rule (C) (`Singularity.IsState.subset_of_isTotallyOrderedByDivisibility`), and `Singularity.hasRegularCenter_of_isState` gives the regular center. -/
theorem hasLocalUniformization_of_hasPropertyM (hM : HasPropertyM k V) :
    HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨⟨A₀, D₀, h₀⟩, hM⟩ := hM
  set S : Finset F := insert 1 (s.filter (· ≠ 0)) with hS
  have hS0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_ne_zero
    · exact (Finset.mem_filter.mp hx).2
  obtain ⟨A, D, ⟨hA, -, -⟩, -, hord⟩ := hM A₀ D₀ h₀ S hS0
  exact hasRegularCenter_of_isState hA s (hA.subset_of_isTotallyOrderedByDivisibility hs hord)

end Uniformization

end Singularity
