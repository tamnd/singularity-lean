/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRegionMonomial

/-!
# The normalized expansion of a coordinate of the cube frame

This file is part of item PC.9 of the route for Statement P on issue #1432 (step R3a). Let `C` be a cube frame of `A` for `S` and `t_v` a coordinate. Every flow of the chain of `C` fixes `t_v` except the translation `t_v ↦ t_v + T`, and `t_v` has the character of the cube variable `v`. So the expansion of `t_v` is `t_v (1 + X_v) + Y_v`, with `X_v` the torus variable of `v` and `Y_v` the chain variable of the translation, and its normalized scaled expansion is `1 + X_v + (a^(N_v) / t_v) Y_v`, where `N_v = ⌈v.bound⌉₊` is the level of the translation.

## Main results

* `Singularity.LinkFrame.iterCoeff_of_forall_eq_C`, `Singularity.LinkFrame.iterCoeff_of_eq_C_add_X`: the iterated coefficients of an element fixed by every flow, or moved by one flow as `f ↦ f + T`.
* `Singularity.LinkFrame.CubeFrame.torusExpansion_coordField`: the torus expansion of `t_v` is `t_v (1 + X_v)`.
* `Singularity.LinkFrame.CubeFrame.normalizedExpansion_coord`: the normalized expansion of `t_v` is `1 + X_v + (a^(N_v) / t_v) Y_v`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

/-- `α = β` exactly when the first entries and the tails agree. -/
private theorem eq_iff_zero_tail {r : ℕ} (α β : Fin (r + 1) → ℕ) :
    α = β ↔ α 0 = β 0 ∧ Fin.tail α = Fin.tail β := by
  rw [funext_iff, Fin.forall_fin_succ, funext_iff]
  exact Iff.rfl

/-- **Fixed elements.** If every flow sends `f` to the constant `f`, the iterated coefficient of `f` at `α` is `f` for `α = 0` and `0` otherwise. -/
theorem iterCoeff_of_forall_eq_C {K : Type*} [CommRing K] :
    ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) {f : K}, (∀ i, θ i f = PowerSeries.C f) →
      ∀ α : Fin r → ℕ, iterCoeff θ α f = if α = 0 then f else 0
  | 0, _, f, _, α => by
    show f = _
    rw [ite_eq_left (Subsingleton.elim α 0)]
  | r + 1, θ, f, h, α => by
    show PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) f)) = _
    have h0 : Fin.tail (0 : Fin (r + 1) → ℕ) = 0 := rfl
    rw [iterCoeff_of_forall_eq_C (Fin.tail θ) (fun i => h i.succ) (Fin.tail α)]
    simp only [eq_iff_zero_tail α 0, h0, Pi.zero_apply]
    by_cases ht : Fin.tail α = 0
    · rw [ite_eq_left ht, h 0, PowerSeries.coeff_C]
      simp [ht]
    · rw [ite_eq_right ht, map_zero, map_zero]
      simp [ht]

/-- **One moving flow.** If the flow `θ_j` sends `f` to `f + T` and every other flow fixes `f`, the iterated coefficient of `f` at `α` is `f` for `α = 0`, `1` for `α = e_j` and `0` otherwise. -/
theorem iterCoeff_of_eq_C_add_X {K : Type*} [CommRing K] :
    ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) {f : K} (j : Fin r),
      (∀ i, θ i f = PowerSeries.C f + if i = j then PowerSeries.X else 0) →
      ∀ α : Fin r → ℕ, iterCoeff θ α f = if α = 0 then f else if α = Pi.single j 1 then 1 else 0
  | 0, _, _, j, _, _ => j.elim0
  | r + 1, θ, f, j, h, α => by
    have h0 : Fin.tail (0 : Fin (r + 1) → ℕ) = 0 := rfl
    have h1 : θ 0 1 = PowerSeries.C 1 := by rw [map_one, map_one]
    show PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) f)) = _
    simp only [eq_iff_zero_tail α 0, eq_iff_zero_tail α (Pi.single j 1), h0, Pi.zero_apply]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · have hs : Fin.tail (Pi.single 0 1 : Fin (r + 1) → ℕ) = 0 := by
        funext i
        simp [Fin.tail, Fin.succ_ne_zero]
      rw [iterCoeff_of_forall_eq_C (Fin.tail θ)
        (fun i => by
          show θ i.succ f = _
          rw [h i.succ, ite_eq_right (Fin.succ_ne_zero i), add_zero]) (Fin.tail α)]
      simp only [hs, Pi.single_eq_same]
      by_cases ht : Fin.tail α = 0
      · rw [ite_eq_left ht, h 0, ite_eq_left rfl, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
        simp only [ht, and_true]
        split_ifs <;> first | (exfalso; omega) | simp
      · rw [ite_eq_right ht, map_zero, map_zero]
        simp [ht]
    · have hs : Fin.tail (Pi.single j.succ 1 : Fin (r + 1) → ℕ) = Pi.single j 1 := by
        funext i
        simp [Fin.tail, Pi.single_apply, Fin.succ_inj]
      have hj0 : (Pi.single j.succ 1 : Fin (r + 1) → ℕ) 0 = 0 := by
        rw [Pi.single_apply, ite_eq_right (Fin.succ_ne_zero j).symm]
      have hθ0 : θ 0 f = PowerSeries.C f := by
        rw [h 0, ite_eq_right (Fin.succ_ne_zero j).symm, add_zero]
      rw [iterCoeff_of_eq_C_add_X (Fin.tail θ) j
        (fun i => by
          show θ i.succ f = _
          rw [h i.succ, if_congr Fin.succ_inj rfl rfl]) (Fin.tail α)]
      simp only [hs, hj0]
      have hne : (0 : Fin r → ℕ) ≠ Pi.single j 1 := fun h' =>
        one_ne_zero ((Pi.single_eq_same j 1).symm.trans (congrFun h'.symm j))
      by_cases ht : Fin.tail α = 0
      · rw [ite_eq_left ht, hθ0, PowerSeries.coeff_C]
        simp [ht, hne]
      · rw [ite_eq_right ht]
        by_cases hs' : Fin.tail α = Pi.single j 1
        · rw [ite_eq_left hs', h1, PowerSeries.coeff_C]
          simp [hs']
        · rw [ite_eq_right hs', map_zero, map_zero]
          simp [ht, hs']

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

namespace CubeFrame

variable (C : A.CubeFrame S)

/-- The index of the translation `t_v ↦ t_v + T` in the chain of the cube frame. -/
def transIdx (v : S) : Fin C.frame.chainLength :=
  Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))

/-- The coordinate `t_v` as an element of the function field of the cube frame. -/
noncomputable abbrev coordField (v : S) : C.frame.X.functionField :=
  C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)

/-- Every flow of the chain of the cube frame fixes `t_v`, except the translation of `v`, which sends it to `t_v + T`. -/
theorem flow_coordField (v : S) (i : Fin C.frame.chainLength) :
    C.frame.flow i (C.coordField v) =
      PowerSeries.C (C.coordField v) + if i = C.transIdx v then PowerSeries.X else 0 := by
  obtain ⟨i, rfl⟩ : ∃ i', Fin.cast C.chainLength_eq.symm i' = i :=
    ⟨Fin.cast C.chainLength_eq i, Fin.ext rfl⟩
  induction i using Fin.addCases with
  | left i =>
    rw [C.flow_coord i v, ite_eq_right, add_zero]
    intro h
    have h' := congrArg Fin.val h
    simp only [transIdx, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at h'
    omega
  | right m =>
    obtain ⟨u, rfl⟩ := C.order.surjective m
    rw [C.translation_coord u v]
    refine congrArg _ (if_congr ⟨fun h => by subst h; rfl, fun h => ?_⟩ rfl rfl)
    have h' : ((C.order u : ℕ)) = C.order v := by
      have := congrArg Fin.val h
      simp only [transIdx, Fin.val_cast, Fin.val_natAdd] at this
      omega
    exact (C.order.injective (Fin.ext h')).symm

/-- The coordinate `t_v` is not zero: the translation of `v` moves it. -/
theorem coordField_ne_zero (v : S) : C.coordField v ≠ 0 := by
  intro h
  have h' := C.flow_coordField v (C.transIdx v)
  rw [h, map_zero, map_zero, ite_eq_left rfl, zero_add] at h'
  exact PowerSeries.X_ne_zero h'.symm

/-- The level of the translation of `v` is `⌈v.bound⌉₊`. -/
theorem level_transIdx (v : S) : C.frame.level (C.transIdx v) = ⌈(v : Patching.Var).bound⌉₊ := by
  show ⌈-Real.log (C.frame.radius (C.transIdx v))⌉₊ = _
  rw [transIdx, C.translation_radius, Real.log_exp, neg_neg]

variable {eS : S ↪ Fin C.frame.rank} (hS : ∀ a, C.weightEquiv.symm (0, a) = Function.extend eS a 0)
  {τ : C.frame.X.functionField →+* MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField}
  (hτ : C.frame.IsTorusExpansion τ)

include hS hτ in
/-- **The torus expansion of `t_v`** is `t_v (1 + X_v)`, with `X_v` the torus variable of `v`. -/
theorem torusExpansion_coordField (v : S) :
    τ (C.coordField v) = MvPowerSeries.C (C.coordField v) * (1 + MvPowerSeries.X (eS v)) := by
  have hℓ : ∀ i, Function.extend eS (Pi.single v 1 : S → ℤ) 0 i = if i = eS v then 1 else 0 := by
    intro i
    by_cases hi : ∃ u, eS u = i
    · obtain ⟨u, rfl⟩ := hi
      rw [eS.injective.extend_apply, Pi.single_apply]
      exact if_congr eS.injective.eq_iff.symm rfl rfl
    · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, ite_eq_right fun h => hi ⟨v, h.symm⟩]
  have hmem : C.coordField v ∈ C.frame.weight (Function.extend eS (Pi.single v 1 : S → ℤ) 0) := by
    rw [← hS]
    refine (C.mem_weight_iff 0 _ _).2 ⟨1, by simpa using A.base_mem_weight 1, ?_⟩
    rw [map_one, one_mul, Fintype.prod_eq_single v fun u hu => by
      rw [Pi.single_apply, ite_eq_right hu, zpow_zero], Pi.single_eq_same, zpow_one]
  have hneg : ∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField) ^
      (-Function.extend eS (Pi.single v 1 : S → ℤ) 0 i).toNat = 1 :=
    Finset.prod_eq_one fun i _ => by
      rw [Int.toNat_eq_zero.2 (by rw [hℓ]; split_ifs <;> norm_num), pow_zero]
  have hpos : ∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField) ^
      (Function.extend eS (Pi.single v 1 : S → ℤ) 0 i).toNat = 1 + MvPowerSeries.X (eS v) := by
    rw [Fintype.prod_eq_single (eS v) fun i hi => by rw [hℓ, ite_eq_right hi, Int.toNat_zero, pow_zero],
      hℓ, ite_eq_left rfl, Int.toNat_one, pow_one]
  have h := hτ _ _ hmem
  rw [hneg, mul_one, hpos] at h
  exact h

include hS hτ in
/-- **The normalized expansion of `t_v` on the cube frame** is `1 + X_v + (a^(N_v) / t_v) Y_v`, with `X_v` the torus variable of `v` and `Y_v` the chain variable of its translation. -/
theorem normalizedExpansion_coord (v : S) {y : C.frame.X} (a : C.frame.X.presheaf.stalk y) :
    C.frame.normalizedExpansion τ a (C.frame.X.presheaf.germ ⊤ y trivial (C.coord v)) 1 =
      1 + MvPowerSeries.X (Sum.inl (eS v)) +
        MvPowerSeries.C (algebraMap _ C.frame.X.functionField a ^ ⌈(v : Patching.Var).bound⌉₊ *
          (C.coordField v)⁻¹) * MvPowerSeries.X (Sum.inr (C.transIdx v)) := by
  classical
  have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨y, trivial⟩⟩
  have ht : algebraMap _ C.frame.X.functionField (C.frame.X.presheaf.germ ⊤ y trivial (C.coord v)) =
      C.coordField v :=
    Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  unfold normalizedExpansion
  rw [mul_one, ht]
  set e := Finsupp.sumFinsuppEquivProdFinsupp (α := Fin C.frame.rank)
    (β := Fin C.frame.chainLength) (γ := ℕ) with he
  have hcoeff : ∀ d, MvPowerSeries.coeff d (C.frame.scaledExpansion τ (algebraMap _ _ a)
      (C.coordField v) (C.frame.chainAt y)) =
      algebraMap _ _ a ^ (∑ i, C.frame.level i * (e d).2 i) *
        MvPowerSeries.coeff (e d).1 (τ (iterCoeff (C.frame.chainAt y) (e d).2 (C.coordField v))) :=
    fun _ => rfl
  have hflow : ∀ i, C.frame.chainAt y i (C.coordField v) =
      PowerSeries.C (C.coordField v) + if i = C.transIdx v then PowerSeries.X else 0 := fun i => by
    by_cases hi : InDom C.frame.flowDomain i y
    · rw [chainAt_apply_of_inDom hi, C.flow_coordField v i]
    · rw [chainAt_apply_of_not_inDom hi,
        ite_eq_right fun (h : i = C.transIdx v) => hi (h ▸ C.inDom_translation v y), add_zero]
  have hit : ∀ d₂ : Fin C.frame.chainLength →₀ ℕ,
      iterCoeff (C.frame.chainAt y) d₂ (C.coordField v) =
      if d₂ = 0 then C.coordField v else if d₂ = Finsupp.single (C.transIdx v) 1 then 1 else 0 := by
    intro d₂
    rw [iterCoeff_of_eq_C_add_X _ _ hflow, ← Finsupp.single_eq_pi_single]
    exact if_congr Finsupp.coe_eq_zero rfl (if_congr DFunLike.coe_fn_eq rfl rfl)
  have h00 : (0 : Fin C.frame.rank ⊕ Fin C.frame.chainLength →₀ ℕ) = e.symm (0, 0) := by
    ext (x | x) <;> simp [he]
  have hX1 : Finsupp.single (Sum.inl (eS v)) 1 = e.symm (Finsupp.single (eS v) 1, 0) := by
    ext (x | x) <;> simp [he, Finsupp.single_apply]
  have hX2 : Finsupp.single (Sum.inr (C.transIdx v)) 1 =
      e.symm (0, Finsupp.single (C.transIdx v) 1) := by
    ext (x | x) <;> simp [he, Finsupp.single_apply]
  ext d
  obtain ⟨⟨d₁, d₂⟩, rfl⟩ := e.symm.surjective d
  rw [MvPowerSeries.coeff_C_mul, hcoeff, Equiv.apply_symm_apply]
  dsimp only
  rw [hit, map_add, map_add,
    MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_X, h00, hX1, hX2]
  simp only [e.symm.injective.eq_iff, Prod.mk.injEq]
  have hne := C.coordField_ne_zero v
  have hj0 : (0 : Fin C.frame.chainLength →₀ ℕ) ≠ Finsupp.single (C.transIdx v) 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  by_cases h0 : d₂ = 0
  · subst h0
    rw [ite_eq_left rfl, C.torusExpansion_coordField hS hτ v, MvPowerSeries.coeff_C_mul, map_add,
      MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
    simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, pow_zero,
      one_mul, inv_mul_cancel_left₀ hne]
    simp [hj0]
  · by_cases h1 : d₂ = Finsupp.single (C.transIdx v) 1
    · subst h1
      have hsum : ∑ i, C.frame.level i * (Finsupp.single (C.transIdx v) 1 : _ →₀ ℕ) i =
          ⌈(v : Patching.Var).bound⌉₊ := by
        rw [Fintype.sum_eq_single (C.transIdx v) fun i hi => by
          rw [Finsupp.single_apply, ite_eq_right (Ne.symm hi), mul_zero], Finsupp.single_eq_same, mul_one,
          C.level_transIdx]
      rw [ite_eq_right h0, ite_eq_left rfl, map_one, MvPowerSeries.coeff_one, hsum]
      simp only [iff_false_intro h0, and_false, ↓reduceIte, and_true, zero_add]
      by_cases hd : d₁ = 0
      · rw [ite_eq_left hd, mul_one, mul_one, mul_comm]
      · rw [ite_eq_right hd, mul_zero, mul_zero, mul_zero]
    · rw [ite_eq_right h0, ite_eq_right h1]
      simp [h0, h1]

end CubeFrame

end LinkFrame

end Singularity
