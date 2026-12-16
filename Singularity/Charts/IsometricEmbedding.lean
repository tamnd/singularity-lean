/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Singularity.Charts.KaplanskyEmbedding
import Singularity.Charts.Representatives
import Singularity.Monomialization.Basic.Setting

/-!
# Isometric embeddings of valued function fields

Theorem 5.2.5(a) of Volume 10 of the handbook, which is Proposition 20.2.2(c), and for function fields Proposition 14.1.1(b). Let `κ ⊇ k` be algebraically closed of infinite transcendence degree, and `Ω = κ((t^ℝ))`. Every field `K ⊇ k` with `trdeg_k K ≤ ℵ₀` and a real absolute value `v` trivial on `k` has a `k`-embedding `σ : K → Ω` with `|σ(a)| = v(a)`.

## Main results

* `Charts.nonempty_algHom_of_trdeg_le`: a field whose transcendence degree over `k` is at most that of `κ` has a `k`-embedding into `κ`.
* `Charts.nonempty_algHom_of_finTrdeg`: a field of finite transcendence degree over `k` has a `k`-embedding into `κ`.
* `Charts.mapCoeff`: a field embedding `F → κ` applied to the coefficients, `F((t^ℝ)) → κ((t^ℝ))`.
* `Charts.absVal_mapCoeff`: this map keeps the absolute value.
* `Charts.exists_algHom_absVal_eq`: Proposition 20.2.2(c).
* `Charts.exists_algHom_absVal_eq_of_trdeg_le_trdeg`: the same with `trdeg_k K ≤ trdeg_k κ` in place of `trdeg_k K ≤ ℵ₀ ≤ trdeg_k κ`.
* `Monomialization.IsBigFieldConstants.hasIsometricEmbeddings`: Proposition 14.1.1(b).

## The proof

This is the book's proof, Steps 1 to 4. Let `L` be an algebraic closure of `K`. Step 1 extends `v` to a real valuation `w` of `L` (`Charts.exists_comap_eq_of_isAlgebraic`). Step 2 gives an algebraically closed field of representatives `F ⊆ L` (`Charts.exists_fieldOfRepresentatives`). Steps 3 and 4 embed `L` isometrically into `F((t^ℝ))` over `F` (`Charts.exists_absVal_eq_of_representatives`). The transcendence degree of `F` over `k` is at most that of `L`, which is that of `K`, so at most `ℵ₀`, and `F` embeds into `κ` over `k`; applying this embedding to the coefficients gives `F((t^ℝ)) → κ((t^ℝ))`, which keeps the order.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u v w

namespace Singularity

namespace Charts

/-- A field `F` whose transcendence degree over `k` is at most that of an algebraically closed field `κ ⊇ k` has a `k`-embedding into `κ`: a transcendence basis of `F` maps injectively into one of `κ`, and the algebraic rest extends since `κ` is algebraically closed. -/
theorem nonempty_algHom_of_trdeg_le (k : Type*) {F : Type v} {κ : Type w} [Field k] [Field F]
    [Field κ] [Algebra k F] [Algebra k κ] [IsAlgClosed κ]
    (h : lift.{w} (Algebra.trdeg k F) ≤ lift.{v} (Algebra.trdeg k κ)) :
    Nonempty (F →ₐ[k] κ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k κ
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := lift_mk_le'.1 h
  let E := IntermediateField.adjoin k (Set.range ((↑) : s → F))
  let φ₀ : E →ₐ[k] κ := (IntermediateField.val _).comp
    (((ht.1.comp e e.injective).aevalEquivField.toAlgHom).comp
      hs.1.aevalEquivField.symm.toAlgHom)
  let : Algebra E κ := φ₀.toRingHom.toAlgebra
  have : IsScalarTower k E κ := IsScalarTower.of_algebraMap_eq fun c => (φ₀.commutes c).symm
  have := hs.isAlgebraic_field
  exact ⟨(IsAlgClosed.lift : F →ₐ[E] κ).restrictScalars k⟩

/-- A field `F` of finite transcendence degree over `k` has a `k`-embedding into every algebraically closed field `κ ⊇ k` of infinite transcendence degree. -/
theorem nonempty_algHom_of_finTrdeg (k : Type*) {F : Type v} {κ : Type w} [Field k] [Field F]
    [Field κ] [Algebra k F] [Algebra k κ] [FinTrdeg k F] [IsAlgClosed κ]
    (hκ : ℵ₀ ≤ Algebra.trdeg k κ) : Nonempty (F →ₐ[k] κ) :=
  nonempty_algHom_of_trdeg_le k ((lift_lt_aleph0.2 (trdeg_lt_aleph0 k F)).le.trans
    (aleph0_le_lift.2 hκ))

section MapCoeff

variable {F κ : Type u} [Field F] [Field κ]

/-- The map `F((t^ℝ)) → κ((t^ℝ))` that applies a field embedding `ι : F → κ` to the coefficients. -/
noncomputable def mapCoeff (ι : F →+* κ) : HahnSeries ℝ F →+* HahnSeries ℝ κ where
  toFun f := f.map ι
  map_one' := HahnSeries.map_one (ι : F →*₀ κ)
  map_mul' _ _ := HahnSeries.map_mul (ι : F →ₙ+* κ)
  map_zero' := HahnSeries.map_zero (ι : ZeroHom F κ)
  map_add' _ _ := HahnSeries.map_add (ι : F →+ κ)

/-- Applying `ι` to the coefficients of a constant `c` gives the constant `ι(c)`. -/
theorem mapCoeff_C (ι : F →+* κ) (c : F) : mapCoeff ι (HahnSeries.C c) = HahnSeries.C (ι c) :=
  HahnSeries.map_C c ι

/-- The coefficients of `ι(f)` are the images of those of `f`. -/
theorem coeff_mapCoeff (ι : F →+* κ) (f : HahnSeries ℝ F) (j : ℝ) :
    (mapCoeff ι f).coeff j = ι (f.coeff j) :=
  rfl

/-- Applying an embedding to the coefficients keeps the order. -/
theorem orderTop_mapCoeff (ι : F →+* κ) (f : HahnSeries ℝ F) :
    (mapCoeff ι f).orderTop = f.orderTop := by
  refine le_antisymm (HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_)
    (HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_)
  · have h := HahnSeries.coeff_eq_zero_of_lt_orderTop hj
    rw [coeff_mapCoeff] at h
    exact (map_eq_zero ι).1 h
  · rw [coeff_mapCoeff, HahnSeries.coeff_eq_zero_of_lt_orderTop hj, map_zero]

/-- Applying an embedding to the coefficients keeps the absolute value: `|ι(f)| = |f|`. -/
theorem absVal_mapCoeff (ι : F →+* κ) (f : HahnSeries ℝ F) :
    absVal (mapCoeff ι f) = absVal f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hf' : mapCoeff ι f ≠ 0 := (map_ne_zero _).2 hf
  have h := orderTop_mapCoeff ι f
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hf', WithTop.coe_inj] at h
  rw [absVal_of_ne_zero hf', absVal_of_ne_zero hf, h]

end MapCoeff

/-- **Proposition 20.2.2(c), with a transcendence degree bound.** Let `k` have characteristic `p` and let `κ ⊇ k` be algebraically closed. Every field `K ⊇ k` with `trdeg_k K ≤ trdeg_k κ` and a real absolute value `v` trivial on `k` has an isometric `k`-embedding into `Ω = κ((t^ℝ))`. The proof is that of `Charts.exists_algHom_absVal_eq`. -/
theorem exists_algHom_absVal_eq_of_trdeg_le_trdeg {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    {K : Type u} [Field K] [Algebra k K] (hKκ : Algebra.trdeg k K ≤ Algebra.trdeg k κ)
    (v : Valuation K ℝ≥0) (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, ∀ a : K, absVal (σ a) = v a := by
  obtain ⟨w, hw⟩ := exists_comap_eq_of_isAlgebraic (AlgebraicClosure K) v
  have hwk : ∀ c : k, c ≠ 0 → w (algebraMap k (AlgebraicClosure K) c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K), ← Valuation.comap_apply, hw]
    exact hv c hc
  obtain ⟨F, hF1, hF, hF2⟩ := exists_fieldOfRepresentatives k w hwk
  have := hF
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨ψ, hψ⟩ := exists_absVal_eq_of_representatives (w := w) (F := F) p
    (fun c hc => hF1 c c.2 fun h => hc (Subtype.ext h)) fun y hy => by
      obtain ⟨c, hc, h⟩ := hF2 y hy
      exact ⟨⟨c, hc⟩, h⟩
  -- `trdeg_k F ≤ trdeg_k L = trdeg_k K ≤ trdeg_k κ`.
  have hL : Algebra.trdeg k (AlgebraicClosure K) = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k K (A := AlgebraicClosure K), trdeg_eq_zero (R := K), add_zero]
  have hFL : Algebra.trdeg k F ≤ Algebra.trdeg k (AlgebraicClosure K) := by
    simpa using lift_trdeg_le_of_injective (IntermediateField.val F) Subtype.val_injective
  have hFκ : Algebra.trdeg k F ≤ Algebra.trdeg k κ := (hFL.trans hL.le).trans hKκ
  set ι := (nonempty_algHom_of_trdeg_le k (F := F) (κ := κ) (by simpa using hFκ)).some
  let σ : K →+* HahnSeries ℝ κ := (mapCoeff (ι : F →+* κ)).comp
    ((ψ : AlgebraicClosure K →+* HahnSeries ℝ F).comp (algebraMap K (AlgebraicClosure K)))
  refine ⟨{ σ with commutes' := fun c => ?_ }, fun a => ?_⟩
  · change mapCoeff (ι : F →+* κ)
      (ψ (algebraMap K (AlgebraicClosure K) (algebraMap k K c))) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k F, ψ.commutes]
    simp only [HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      mapCoeff_C, RingHom.coe_coe, AlgHom.commutes]
  · change absVal (mapCoeff (ι : F →+* κ)
      (ψ (algebraMap K (AlgebraicClosure K) a))) = v a
    rw [absVal_mapCoeff, hψ, ← Valuation.comap_apply, hw]

/-- **Proposition 20.2.2(c)** (Volume 10), which is Theorem 5.2.5(a). Let `k` have characteristic `p` and let `κ ⊇ k` be algebraically closed of infinite transcendence degree. By Kaplansky's Theorem 5.2.4 (`Monomialization.kaplanskyUniqueness`) and Krull's bound on immediate extensions (`Monomialization.exists_forall_isImmediate_mk_le`), every field `K ⊇ k` with `trdeg_k K ≤ ℵ₀` and a real absolute value `v` trivial on `k` has an isometric `k`-embedding into `Ω = κ((t^ℝ))`. Every `κ` over which Statement C, `Charts.StableChartWith`, is quantified has `ℵ₀ < trdeg_k κ`, so the hypothesis `hκ` holds there. -/
theorem exists_algHom_absVal_eq {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed κ] (hκ : ℵ₀ ≤ Algebra.trdeg k κ)
    {K : Type u} [Field K] [Algebra k K] (hKt : Algebra.trdeg k K ≤ ℵ₀)
    (v : Valuation K ℝ≥0) (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, ∀ a : K, absVal (σ a) = v a :=
  exists_algHom_absVal_eq_of_trdeg_le_trdeg p (hKt.trans hκ) v hv

end Charts

namespace Monomialization

/-- **Theorem 5.2.5(a)** for function fields, which is **Proposition 14.1.1(b)**. Let `k` have characteristic `p` and let `κ ⊇ k` be algebraically closed of infinite transcendence degree. By Kaplansky's Theorem 5.2.4 (`kaplanskyUniqueness`) and Krull's bound on immediate extensions (`exists_forall_isImmediate_mk_le`), every field finitely generated over `k` with a real absolute value trivial on `k` has an isometric `k`-embedding into `Ω = κ((t^ℝ))`. -/
theorem IsBigFieldConstants.hasIsometricEmbeddings {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] (p : ℕ) [Fact p.Prime]
    [CharP k p] (h : IsBigFieldConstants k κ) : HasIsometricEmbeddings k κ := by
  intro K _ _ hKf v hv
  have : FinTrdeg k K := ⟨⟨⊤, hKf, ⟨fun x =>
    isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField k K))⟩⟩⟩
  have := h.1
  exact Charts.exists_algHom_absVal_eq p h.2 (trdeg_lt_aleph0 k K).le v hv

end Monomialization

end Singularity
