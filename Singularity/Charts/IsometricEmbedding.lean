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

Theorem 5.2.5(a) of Volume 10 of the handbook, for fields of finite transcendence degree over `k`, which is Proposition 14.1.1(b). Let `κ ⊇ k` be algebraically closed of infinite transcendence degree, and `Ω = κ((t^ℝ))`. Every field `K` finitely generated over `k` with a real absolute value `v` trivial on `k` has a `k`-embedding `σ : K → Ω` with `|σ(a)| = v(a)`.

## Main results

* `Charts.nonempty_algHom_of_finTrdeg`: a field of finite transcendence degree over `k` has a `k`-embedding into `κ`.
* `Charts.mapCoeff`: a field embedding `F → κ` applied to the coefficients, `F((t^ℝ)) → κ((t^ℝ))`.
* `Charts.absVal_mapCoeff`: this map keeps the absolute value.
* `Monomialization.IsBigFieldConstants.hasIsometricEmbeddings`: Proposition 14.1.1(b), given Kaplansky's Theorem 5.2.4 and Krull's bound.

## The proof

This is the book's proof, Steps 1 to 4. Let `L` be an algebraic closure of `K`. Step 1 extends `v` to a real valuation `w` of `L` (`Charts.exists_comap_eq_of_isAlgebraic`). Step 2 gives an algebraically closed field of representatives `F ⊆ L` (`Charts.exists_fieldOfRepresentatives`). Steps 3 and 4 embed `L` isometrically into `F((t^ℝ))` over `F` (`Charts.exists_absVal_eq_of_representatives`). The field `F` has finite transcendence degree over `k`, so it embeds into `κ` over `k`; applying this embedding to the coefficients gives `F((t^ℝ)) → κ((t^ℝ))`, which keeps the order.
-/

open NNReal Cardinal

universe u

namespace Singularity

namespace Charts

/-- A field `F` of finite transcendence degree over `k` has a `k`-embedding into every algebraically closed field `κ ⊇ k` of infinite transcendence degree. -/
theorem nonempty_algHom_of_finTrdeg (k : Type*) {F κ : Type*} [Field k] [Field F] [Field κ]
    [Algebra k F] [Algebra k κ] [FinTrdeg k F] [IsAlgClosed κ]
    (hκ : ℵ₀ ≤ Algebra.trdeg k κ) : Nonempty (F →ₐ[k] κ) := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k κ
  have : Infinite t := by
    rw [Cardinal.infinite_iff, ht.cardinalMk_eq_trdeg]
    exact hκ
  let e : s ↪ t := (Fintype.equivFin s).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding t))
  let E := IntermediateField.adjoin k (Set.range ((↑) : s → F))
  let φ₀ : E →ₐ[k] κ := (IntermediateField.val _).comp
    (((ht.1.comp e e.injective).aevalEquivField.toAlgHom).comp
      hs.1.aevalEquivField.symm.toAlgHom)
  let : Algebra E κ := φ₀.toRingHom.toAlgebra
  have : IsScalarTower k E κ := IsScalarTower.of_algebraMap_eq fun c => (φ₀.commutes c).symm
  have := hs.isAlgebraic_field
  exact ⟨(IsAlgClosed.lift : F →ₐ[E] κ).restrictScalars k⟩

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

end Charts

namespace Monomialization

/-- **Theorem 5.2.5(a)** for function fields, which is **Proposition 14.1.1(b)**. Let `k` have characteristic `p` and let `κ ⊇ k` be algebraically closed of infinite transcendence degree. Given Kaplansky's Theorem 5.2.4 and Krull's bound on immediate extensions, the named inputs `KaplanskyUniqueness` and `KrullBound`, every field finitely generated over `k` with a real absolute value trivial on `k` has an isometric `k`-embedding into `Ω = κ((t^ℝ))`. -/
theorem IsBigFieldConstants.hasIsometricEmbeddings {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] (hK : KaplanskyUniqueness.{u}) (hKr : KrullBound.{u}) (p : ℕ) [Fact p.Prime]
    [CharP k p] (h : IsBigFieldConstants k κ) : HasIsometricEmbeddings k κ := by
  intro K _ _ hKf v hv
  have := h.1
  obtain ⟨w, hw⟩ := Charts.exists_comap_eq_of_isAlgebraic (AlgebraicClosure K) v
  have hwk : ∀ c : k, c ≠ 0 → w (algebraMap k (AlgebraicClosure K) c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K), ← Valuation.comap_apply, hw]
    exact hv c hc
  obtain ⟨F, hF1, hF, hF2⟩ := Charts.exists_fieldOfRepresentatives k w hwk
  have := hF
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨ψ, hψ⟩ := Charts.exists_absVal_eq_of_representatives (w := w) (F := F) hK hKr p
    (fun c hc => hF1 c c.2 fun h => hc (Subtype.ext h)) fun y hy => by
      obtain ⟨c, hc, h⟩ := hF2 y hy
      exact ⟨⟨c, hc⟩, h⟩
  have : FinTrdeg k K := ⟨⟨⊤, hKf, ⟨fun x =>
    isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField k K))⟩⟩⟩
  have : FinTrdeg k (AlgebraicClosure K) := FinTrdeg.trans k K (AlgebraicClosure K)
  have : FinTrdeg k F := finTrdeg_iff_trdeg.2 (lt_of_le_of_lt
    (by simpa using lift_trdeg_le_of_injective (IntermediateField.val F) Subtype.val_injective)
    (trdeg_lt_aleph0 k (AlgebraicClosure K)))
  set ι := (Charts.nonempty_algHom_of_finTrdeg k (F := F) h.2).some
  let σ : K →+* HahnSeries ℝ κ := (Charts.mapCoeff (ι : F →+* κ)).comp
    ((ψ : AlgebraicClosure K →+* HahnSeries ℝ F).comp (algebraMap K (AlgebraicClosure K)))
  refine ⟨{ σ with commutes' := fun c => ?_ }, fun a => ?_⟩
  · change Charts.mapCoeff (ι : F →+* κ)
      (ψ (algebraMap K (AlgebraicClosure K) (algebraMap k K c))) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k F, ψ.commutes]
    simp only [HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Charts.mapCoeff_C, RingHom.coe_coe, AlgHom.commutes]
  · change Charts.absVal (Charts.mapCoeff (ι : F →+* κ)
      (ψ (algebraMap K (AlgebraicClosure K) a))) = v a
    rw [Charts.absVal_mapCoeff, hψ, ← Valuation.comap_apply, hw]

end Monomialization

end Singularity
