/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseHomogeneous
import Singularity.Flows.Proof.Level.Isometric.AutomorphismBase
import Singularity.Flows.Proof.Level.Isometric.RegularKj

/-!
# Translating the Taylor map of the closed field of a level

This file is step HM of the homogeneity of the base map, item F23 of the plan for Statement F
(issue #1434). Step H1 (`Level/BaseTranslate.lean`) translates a Taylor map by a point of the open
unit polydisc, and step H2 (`Level/BaseHomogeneous.lean`) extends the value of the translate to an
isometric automorphism of a big extension. Here the same is done one level up, for the Taylor map
`tayj` of the closed field `KKj` of level data, in all `n` variables, at the point `(a, 0)` that
moves the base variables by `a` and keeps the fibre variables. Translation by `(a, 0)` commutes
with `extendVars`, so series in the base variables are translated by `a`.

## Main results

* `Singularity.Model.extendPoint`: the point `(a, 0)` of `n` coordinates.
* `Singularity.Model.comp_pointShift_extendVars`: translating a series in the base variables by
  `(a, 0)` is translating it by `a`.
* `Singularity.Model.LevelData.translateTayj` and `translateAtj`: the translate of `tayj` by
  `(a, 0)` and its value `θ̂_a`, which is isometric (`valuation_translateAtj`) and fixes the perfect
  field `P₀` (`translateAtj_of_mem_P₀`).
* `Singularity.Model.LevelData.exists_algEquiv_translateAtj`: `θ̂_a` extends to an isometric
  `k`-automorphism `g` of the big extension.
* `Singularity.Model.LevelData.translateTayj_eq_map`: the translate of `tayj` is `tayj` followed by
  `i` and `g` on coefficients.

## Proof

Sums over exponents vanishing off the base exponents are sums over the base exponents
(`Singularity.Polydisc.valuedSum_comp_eq`). The powers of `X + (a, 0)` at base exponents are
`extendVars` of the powers of `X + a`, and the coefficients of `extendVars f` vanish off the base
exponents, so the composition with `X + (a, 0)` is computed on base exponents only. The rest
follows H1 and H2 with `tayj`, its basis `εj` and the inclusions `P₀ ≤ K' ≤ Kj ≤ KKj ≤ KK`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Cardinal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Sum

variable {P ι κ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A family vanishing outside the image of an injective map `e` has the same sums as `g ∘ e`. -/
theorem hasValuedSum_comp_iff {e : κ → ι} (he : Function.Injective e) {g : ι → P}
    (hg : ∀ i, i ∉ Set.range e → g i = 0) {y : P} :
    HasValuedSum w (g ∘ e) y ↔ HasValuedSum w g y := by
  classical
  refine ⟨HasValuedSum.of_comp he hg, fun h ε hε => ?_⟩
  obtain ⟨S, hS⟩ := h ε hε
  refine ⟨S.preimage e he.injOn, fun T hT => ?_⟩
  have h1 := hS (T.map ⟨e, he⟩ ∪ S) Finset.subset_union_right
  rwa [← Finset.sum_subset (Finset.subset_union_left (s₂ := S)) fun i hi hni => ?_,
    Finset.sum_map] at h1
  by_cases hr : i ∈ Set.range e
  · obtain ⟨c, rfl⟩ := hr
    have hc : e c ∈ S := (Finset.mem_union.1 hi).resolve_left hni
    exact absurd (Finset.mem_map_of_mem ⟨e, he⟩ (hT (Finset.mem_preimage.2 hc))) hni
  · exact hg i hr

/-- A family vanishing outside the image of an injective map `e` has the sum of `g ∘ e`. -/
theorem valuedSum_comp_eq {e : κ → ι} (he : Function.Injective e) {g : ι → P}
    (hg : ∀ i, i ∉ Set.range e → g i = 0) : valuedSum w (g ∘ e) = valuedSum w g := by
  by_cases hs : ∃ y, HasValuedSum w g y
  · obtain ⟨y, hy⟩ := hs
    rw [hy.valuedSum_eq, ((hasValuedSum_comp_iff he hg).2 hy).valuedSum_eq]
  · have hs' : ¬∃ y, HasValuedSum w (g ∘ e) y := fun ⟨y, hy⟩ =>
      hs ⟨y, (hasValuedSum_comp_iff he hg).1 hy⟩
    simp [valuedSum, hs, hs']

end Sum

end Polydisc

namespace Model

open Polydisc Hull

section Extend

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {n j : ℕ} (hj : j ≤ n)

/-- The point `(a, 0)` of `n` coordinates: `a` in the base coordinates and `0` in the fibre
coordinates. -/
def extendPoint (n : ℕ) (a : Fin j → P) : Fin n → P :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0

theorem extendPoint_castLE (a : Fin j → P) (m : Fin j) :
    extendPoint n a (Fin.castLE hj m) = a m := by
  simp [extendPoint]

theorem inOpenUnitPolydisc_extendPoint {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    InOpenUnitPolydisc w (extendPoint n a) := fun m => by
  unfold extendPoint
  split_ifs
  · exact ha _
  · simp

/-- The powers of `X + (a, 0)` at base exponents are `extendVars` of the powers of `X + a`. -/
theorem prod_pointShift_extendPoint (a : Fin j → P) (d : Fin j →₀ ℕ) :
    (Finsupp.mapDomain (Fin.castLE hj) d).prod (fun i e => pointShift (extendPoint n a) i ^ e) =
      extendVars hj (d.prod fun i e => pointShift a i ^ e) := by
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    extendVars_eq_rename, map_finsuppProd]
  refine Finsupp.prod_congr fun i _ => ?_
  simp [pointShift, extendPoint_castLE]

/-- An exponent off the base exponents has a nonzero fibre entry. -/
theorem exists_fibre_ne_zero {b : Fin n →₀ ℕ}
    (hb : b ∉ Set.range (Finsupp.mapDomain (Fin.castLE hj))) :
    ∃ m : Fin n, j ≤ (m : ℕ) ∧ b m ≠ 0 := by
  by_contra h
  push Not at h
  refine hb ⟨Finsupp.comapDomain (Fin.castLE hj) b (Fin.castLE_injective hj).injOn, ?_⟩
  refine Finsupp.mapDomain_comapDomain _ (Fin.castLE_injective hj) _ fun m hm => ?_
  have hlt : (m : ℕ) < j := lt_of_not_ge fun hle => Finsupp.mem_support_iff.1 hm (h m hle)
  exact ⟨⟨m, hlt⟩, Fin.ext rfl⟩

/-- **Translating a series in the base variables.** The composition of `extendVars hj f` with
`X + (a, 0)` is `extendVars hj` of the composition of `f` with `X + a`. -/
theorem comp_pointShift_extendVars (a : Fin j → P) (f : MvPowerSeries (Fin j) P) :
    comp w (pointShift (extendPoint n a)) (extendVars hj f) =
      extendVars hj (comp w (pointShift a) f) := by
  classical
  have he : Function.Injective (Finsupp.mapDomain (Fin.castLE hj) : (Fin j →₀ ℕ) → _) :=
    Finsupp.mapDomain_injective (Fin.castLE_injective hj)
  ext u
  change valuedSum w (fun b : Fin n →₀ ℕ => coeff b (extendVars hj f) *
    coeff u (b.prod fun i e => pointShift (extendPoint n a) i ^ e)) = _
  rw [← valuedSum_comp_eq he fun b hb => by
    rw [coeff_extendVars_eq_zero hj f (exists_fibre_ne_zero hj hb), zero_mul]]
  simp only [Function.comp_def, coeff_extendVars, prod_pointShift_extendPoint]
  by_cases hu : u ∈ Set.range (Finsupp.mapDomain (Fin.castLE hj))
  · obtain ⟨u, rfl⟩ := hu
    simp only [coeff_extendVars]
    rfl
  · simp only [coeff_extendVars_eq_zero hj _ (exists_fibre_ne_zero hj hu), mul_zero]
    exact ((hasValuedSum_of_support_subset (w := w) ∅ fun _ _ => rfl).valuedSum_eq).trans
      Finset.sum_empty

end Extend

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) (E : BigIsometricExtension k w) {a : Fin j → E.Q}

/-- The perfect field `P₀` lies in the closed field `KKj`. -/
theorem P₀_le_KKj : Y.T.P₀ ≤ Y.KKj :=
  (Y.T.P₀_le.trans Y.K'_le_Kj).trans Y.Kj_le_KKj

/-- The Taylor series `tayj(x)` of the closed field, pushed to `E.Q` and translated by `(a, 0)`. -/
def translateTayj (ha : InOpenUnitPolydisc E.val a) : Y.KKj →+* MvPowerSeries (Fin n) E.Q :=
  shiftTaylor E.isLarge.isSphericallyComplete Y.tayj Y.valuation_coeff_tayj_le
    (E.i : P →+* E.Q) E.val_i (inOpenUnitPolydisc_extendPoint E.val ha)

theorem translateTayj_apply (ha : InOpenUnitPolydisc E.val a) (x : Y.KKj) :
    Y.translateTayj E ha x =
      comp E.val (pointShift (extendPoint n a)) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tayj x)) :=
  rfl

/-- `θ̂_a`: the value of `tayj(x)` at `(a, 0)`. -/
def translateAtj (ha : InOpenUnitPolydisc E.val a) : Y.KKj →+* E.Q :=
  shiftValue E.isLarge.isSphericallyComplete Y.tayj Y.valuation_coeff_tayj_le
    (E.i : P →+* E.Q) E.val_i (inOpenUnitPolydisc_extendPoint E.val ha)

theorem translateAtj_apply (ha : InOpenUnitPolydisc E.val a) (x : Y.KKj) :
    Y.translateAtj E ha x =
      valueAt E.val (extendPoint n a) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tayj x)) :=
  shiftValue_apply _ _ _ _ _ _ x

/-- **(I1)** `θ̂_a` is isometric. -/
theorem valuation_translateAtj (ha : InOpenUnitPolydisc E.val a) (x : Y.KKj) :
    E.val (Y.translateAtj E ha x) = w x :=
  valuation_shiftValue _ _ _ _ _ _ x

/-- **(I2)** `θ̂_a` fixes the perfect field `P₀`. -/
theorem translateAtj_of_mem_P₀ [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a)
    {x : Y.KKj} (hx : (x : P) ∈ Y.T.P₀) : Y.translateAtj E ha x = E.i x := by
  have hroot : ∀ e : ℕ, ∀ z ∈ Y.T.P₀, ∃ y ∈ Y.T.P₀, y ^ p ^ e = z := by
    intro e
    induction e with
    | zero => exact fun z hz => ⟨z, hz, by rw [pow_zero, pow_one]⟩
    | succ e ih =>
      intro z hz
      obtain ⟨y, hy, rfl⟩ := ih z hz
      obtain ⟨y', hy', rfl⟩ := Y.T.exists_pow_eq y hy
      exact ⟨y', hy', by rw [← pow_mul, ← pow_succ']⟩
  refine shiftValue_of_eq_C _ _ _ _ _ _
    (map_eq_C_of_forall_exists_pow_eq Y.tayj Y.constantCoeff_tayj fun e => ?_)
  obtain ⟨y, hy, hyx⟩ := hroot e _ hx
  exact ⟨⟨y, Y.P₀_le_KKj hy⟩, Subtype.ext (by push_cast; exact hyx)⟩

/-- **The automorphism of a translation of `tayj`.** The value `θ̂_a` of `tayj` at `(a, 0)` extends
to an isometric `k`-automorphism `g` of `E`: `g(i(x)) = θ̂_a(x)` for `x ∈ KKj`.

Not vacuous: at `a = 0`, `θ̂_a` is the embedding `i` and the identity of `E` is such a `g`. -/
theorem exists_algEquiv_translateAtj [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a) :
    ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, E.val (g x) = E.val x) ∧
      ∀ x : Y.KKj, g (E.i x) = Y.translateAtj E ha x := by
  have hk : ∀ c : k, algebraMap k P c ∈ Y.KKj := fun c => Y.P₀_le_KKj (Y.T.algebraMap_mem c)
  exact E.exists_algEquiv_of_subfield p hk (Y.cardinalMk_lt_of_le_KK E Y.KKj_le_KK)
    (Y.translateAtj E ha) (Y.valuation_translateAtj E ha) fun c =>
      (Y.translateAtj_of_mem_P₀ E ha (Y.T.algebraMap_mem c)).trans (E.i.commutes c)

/-- **Translated Taylor maps for `tayj`.** For every ring map `g` of `E.Q` with `g ∘ i = θ̂_a` on
`KKj`, the translate of `tayj` by `(a, 0)` is `tayj` followed by `i` and `g` on coefficients. -/
theorem translateTayj_eq_map [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a)
    {g : E.Q →+* E.Q} (hg : ∀ x : Y.KKj, g (E.i x) = Y.translateAtj E ha x) :
    Y.translateTayj E ha =
      ((MvPowerSeries.map g).comp (MvPowerSeries.map (E.i : P →+* E.Q))).comp Y.tayj := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have : CharP Y.KKj p := RingHom.charP Y.KKj.subtype Subtype.val_injective p
  exact shiftTaylor_eq_map _ _ _ _ _ _ Y.constantCoeff_tayj
    Y.isOrthonormalPBasis_εj.1.1.isRingPBasis.mem Y.tayj_εj hg

/-- **(HM) for `tayj`.** For an automorphism `g` as in `exists_algEquiv_translateAtj`, the
composition of `i(tayj(x))` with `X + (a, 0)` is `g(i(tayj(x)))`. -/
theorem comp_pointShift_tayj [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a)
    {g : E.Q →+* E.Q} (hg : ∀ x : Y.KKj, g (E.i x) = Y.translateAtj E ha x) (x : Y.KKj) :
    comp E.val (pointShift (extendPoint n a)) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tayj x)) =
      MvPowerSeries.map g (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tayj x)) :=
  RingHom.congr_fun (Y.translateTayj_eq_map E ha hg) x

end LevelData

end Model

end Singularity
