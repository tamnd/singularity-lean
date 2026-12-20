/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitnessMapSub

/-!
# Expansions along witness maps defined on a subring

This file is part of item PC.8 of the route for Statement P on issue #1432. It shows that the scaled and normalized scaled expansions move along a witness map whose map `ι` is defined only on a subring `S` of the function field (`Singularity.LinkFrame.SubWitnessMap`), as long as `S` is closed under the flows of the chain whose domain contains the point and under the torus expansion, and contains the inverse of the boundary monomial. The expansions are along the chain read at the point (`Singularity.LinkFrame.chainAt`), as in `Singularity.LinkFrame.normalizedExpansion`.

## Main results

* `Singularity.LinkFrame.SubWitnessMap.scaledExpansion_map`: the scaled expansion of `ι(f)` for the scale `ι(a)` along the chain of `A'` read at `z'` is the scaled expansion of `f` along the chain of `A` read at `z`, with coefficients in `S`, mapped by `ι`, with the variables renamed along `eT` and `eC`.
* `Singularity.LinkFrame.SubWitnessMap.normalizedExpansion_map`: if the inverse of the boundary monomial `n` lies in `S`, the normalized scaled expansion of the images of germs is the image under `ι` of the normalized scaled expansion, with the variables renamed along `eT` and `eC`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

namespace SubWitnessMap

variable {A A' : LinkFrame.{u} k} {z : A.X} {z' : A'.X} (M : A.SubWitnessMap A' z z')

variable {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
  {τ' : A'.X.functionField →+* MvPowerSeries (Fin A'.rank) A'.X.functionField}

/-- The coefficients of the scaled expansion of `f` for the scale `a` along the chain read at `z` lie in `S` when `a` and `f` do. -/
theorem scaledExpansion_mem (hτ : A.IsTorusExpansion τ) (a f : M.S) (d) :
    MvPowerSeries.coeff d (A.scaledExpansion τ a f (A.chainAt z)) ∈ M.S := by
  show (a : A.X.functionField) ^ _ * MvPowerSeries.coeff _
    (τ (iterCoeff (A.chainAt z) (Finsupp.sumFinsuppEquivProdFinsupp d).2 f)) ∈ M.S
  rw [← M.coe_iterCoeff_flowS]
  exact M.S.mul_mem (M.S.pow_mem a.2 _) (M.torus_mem τ hτ _ _)

/-- The torus and chain variables of `A` as variables of `A'`. -/
def eTC : Fin A.rank ⊕ Fin A.chainLength ↪ Fin A'.rank ⊕ Fin A'.chainLength :=
  Function.Embedding.sumMap M.eT M.eC.toEmbedding

/-- Splitting an exponent renamed along `e ⊕ f` into its two parts. -/
private theorem split_embDomain {σ σ' τ τ' : Type*} (e : σ ↪ σ') (f : τ ↪ τ')
    (d : σ ⊕ τ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.embDomain (e.sumMap f) d) =
      (Finsupp.embDomain e (Finsupp.sumFinsuppEquivProdFinsupp d).1,
        Finsupp.embDomain f (Finsupp.sumFinsuppEquivProdFinsupp d).2) := by
  refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_)
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have h1 : Finsupp.embDomain (e.sumMap f) d (Sum.inl (e i)) = d (Sum.inl i) :=
        Finsupp.embDomain_apply_self (e.sumMap f) d (Sum.inl i)
      rw [h1, Finsupp.embDomain_apply_self, Finsupp.fst_sumFinsuppEquivProdFinsupp]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj, Finsupp.embDomain_of_notMem_range]
      rintro ⟨x, hx⟩
      cases x with
      | inl i => exact hj ⟨i, Sum.inl_injective hx⟩
      | inr i => exact Sum.inr_ne_inl hx
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      have h1 : Finsupp.embDomain (e.sumMap f) d (Sum.inr (f i)) = d (Sum.inr i) :=
        Finsupp.embDomain_apply_self (e.sumMap f) d (Sum.inr i)
      rw [h1, Finsupp.embDomain_apply_self, Finsupp.snd_sumFinsuppEquivProdFinsupp]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj, Finsupp.embDomain_of_notMem_range]
      rintro ⟨x, hx⟩
      cases x with
      | inl i => exact Sum.inl_ne_inr hx
      | inr i => exact hj ⟨i, Sum.inr_injective hx⟩

/-- A weighted sum of a renamed exponent is the weighted sum over the image. -/
private theorem sum_embDomain {r r' : ℕ} (e : Fin r ↪ Fin r') (g : Fin r' → ℕ)
    (α : Fin r →₀ ℕ) : ∑ j, g j * Finsupp.embDomain e α j = ∑ i, g (e i) * α i := by
  have hsub : ∑ j ∈ Finset.univ.map e, g j * Finsupp.embDomain e α j =
      ∑ j, g j * Finsupp.embDomain e α j :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      rw [Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨i, hi⟩ =>
        hj (hi ▸ Finset.mem_map_of_mem e (Finset.mem_univ i)), mul_zero]
  rw [← hsub, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.embDomain_apply_self]

/-- The coefficient of a scaled expansion along a chain `θ`, by definition. -/
private theorem coeff_scaledExpansion (B : LinkFrame.{u} k)
    (σ : B.X.functionField →+* MvPowerSeries (Fin B.rank) B.X.functionField)
    (a f : B.X.functionField)
    (θ : Fin B.chainLength → (B.X.functionField →+* PowerSeries B.X.functionField))
    (d : Fin B.rank ⊕ Fin B.chainLength →₀ ℕ) :
    MvPowerSeries.coeff d (B.scaledExpansion σ a f θ) =
      a ^ (∑ i, B.level i * (Finsupp.sumFinsuppEquivProdFinsupp d).2 i) *
        MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
          (σ (iterCoeff θ (Finsupp.sumFinsuppEquivProdFinsupp d).2 f)) :=
  rfl

/-- The coefficient of the scaled expansion as an element of `S`. -/
private theorem mk_coeff_scaledExpansion (hτ : A.IsTorusExpansion τ) (a f : M.S) (d) :
    (⟨MvPowerSeries.coeff d (A.scaledExpansion τ a f (A.chainAt z)), M.scaledExpansion_mem hτ a f d⟩ :
      M.S) =
      a ^ (∑ i, A.level i * (Finsupp.sumFinsuppEquivProdFinsupp d).2 i) *
        ⟨MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
          (τ ((iterCoeff M.flowS (Finsupp.sumFinsuppEquivProdFinsupp d).2 f : M.S) :
            A.X.functionField)), M.torus_mem τ hτ _ _⟩ :=
  Subtype.ext <| by
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    change MvPowerSeries.coeff d (A.scaledExpansion τ a f (A.chainAt z)) = _
    rw [coeff_scaledExpansion, ← M.coe_iterCoeff_flowS]

/-- **The scaled expansion of `ι(f)`** for the scale `ι(a)` along the chain of `A'` read at `z'` is the scaled expansion of `f` along the chain of `A` read at `z`, with coefficients in `S`, mapped by `ι`, with the variables renamed along `eT` and `eC`. -/
theorem scaledExpansion_map (hτ : A.IsTorusExpansion τ) (hτ' : A'.IsTorusExpansion τ')
    (a f : M.S) :
    A'.scaledExpansion τ' (M.ι a) (M.ι f) (A'.chainAt z') =
      MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι
        (toSubringSeries M.S (A.scaledExpansion τ a f (A.chainAt z)) (M.scaledExpansion_mem hτ a f))) := by
  have hcomp : ∀ α : Fin A.chainLength →₀ ℕ,
      ⇑(Finsupp.embDomain M.eC.toEmbedding α) ∘ ⇑M.eC = ⇑α :=
    fun α => funext fun i => Finsupp.embDomain_apply_self M.eC.toEmbedding α i
  ext d'
  by_cases hd : ∃ d, Finsupp.embDomain M.eTC d = d'
  · obtain ⟨d, rfl⟩ := hd
    rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_map, coeff_toSubringSeries,
      M.mk_coeff_scaledExpansion hτ, coeff_scaledExpansion]
    simp only [eTC, split_embDomain, sum_embDomain, RelEmbedding.coe_toEmbedding, M.level_eq]
    have hC : ∀ j, j ∉ Set.range M.eC → Finsupp.embDomain M.eC.toEmbedding
        (Finsupp.sumFinsuppEquivProdFinsupp d).2 j = 0 :=
      fun j hj => Finsupp.embDomain_of_notMem_range _ _ _ hj
    rw [M.iterCoeff_map, ite_eq_left hC, hcomp, M.torus_map τ τ' hτ hτ',
      MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_map, coeff_toSubringSeries, map_mul,
      map_pow]
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨d, hd'⟩ =>
      hd ⟨d, (Finsupp.embDomain_eq_mapDomain _ _).trans hd'⟩, coeff_scaledExpansion]
    by_cases hC : ∀ j, j ∉ Set.range M.eC → (Finsupp.sumFinsuppEquivProdFinsupp d').2 j = 0
    · rw [M.iterCoeff_map, ite_eq_left hC, M.torus_map τ τ' hτ hτ',
        MvPowerSeries.coeff_rename_eq_zero, mul_zero]
      rintro ⟨β, hβ⟩
      let α := Finsupp.comapDomain M.eC (Finsupp.sumFinsuppEquivProdFinsupp d').2
        M.eC.injective.injOn
      have hα : Finsupp.embDomain M.eC.toEmbedding α = (Finsupp.sumFinsuppEquivProdFinsupp d').2 :=
        Finsupp.ext fun j => by
          by_cases hj : j ∈ Set.range M.eC
          · obtain ⟨i, rfl⟩ := hj
            exact Finsupp.embDomain_apply_self M.eC.toEmbedding α i
          · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj, hC j hj]
      refine hd ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (β, α),
        Finsupp.sumFinsuppEquivProdFinsupp.injective ?_⟩
      rw [eTC, split_embDomain, Equiv.apply_symm_apply, hα, Finsupp.embDomain_eq_mapDomain]
      exact Prod.ext hβ rfl
    · rw [M.iterCoeff_map, ite_eq_right hC, map_zero, map_zero, mul_zero]

/-- `ι` commutes with inverses of elements of `S` whose inverse in the function field lies in `S`. -/
theorem ι_inv {x : A.X.functionField} (hx : x ∈ M.S) (hx' : x⁻¹ ∈ M.S) :
    (M.ι ⟨x, hx⟩)⁻¹ = M.ι ⟨x⁻¹, hx'⟩ := by
  by_cases h0 : x = 0
  · subst h0
    have h : (⟨(0 : A.X.functionField)⁻¹, hx'⟩ : M.S) = 0 := Subtype.ext inv_zero
    rw [h, map_zero, show (⟨0, hx⟩ : M.S) = 0 from rfl, map_zero, inv_zero]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, ← map_one M.ι]
    exact congrArg M.ι (Subtype.ext (mul_inv_cancel₀ h0))

/-- The coefficients of the normalized scaled expansion of germs lie in `S` when the inverse of the boundary monomial `n` does. -/
theorem normalizedExpansion_mem (hτ : A.IsTorusExpansion τ) (a n u : A.X.presheaf.stalk z)
    (hn : (algebraMap _ A.X.functionField n)⁻¹ ∈ M.S) (d) :
    MvPowerSeries.coeff d (A.normalizedExpansion τ a n u) ∈ M.S := by
  rw [normalizedExpansion, MvPowerSeries.coeff_C_mul]
  exact M.S.mul_mem hn (M.scaledExpansion_mem hτ ⟨_, M.germ_mem a⟩ ⟨_, M.germ_mem (n * u)⟩ d)

/-- **The normalized scaled expansion of images of germs** is the image under `ι` of the normalized scaled expansion, with coefficients in `S`, with the variables renamed along `eT` and `eC`, when the inverse of the boundary monomial `n` lies in `S`. -/
theorem normalizedExpansion_map (hτ : A.IsTorusExpansion τ) (hτ' : A'.IsTorusExpansion τ')
    (a n u : A.X.presheaf.stalk z) (hn : (algebraMap _ A.X.functionField n)⁻¹ ∈ M.S) :
    A'.normalizedExpansion τ' (M.φ a) (M.φ n) (M.φ u) =
      MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι
        (toSubringSeries M.S (A.normalizedExpansion τ a n u) (M.normalizedExpansion_mem hτ a n u hn))) := by
  have hlift : toSubringSeries M.S (A.normalizedExpansion τ a n u) (M.normalizedExpansion_mem hτ a n u hn) =
      MvPowerSeries.C ⟨_, hn⟩ * toSubringSeries M.S
        (A.scaledExpansion τ (algebraMap _ _ a) (algebraMap _ _ (n * u)) (A.chainAt z))
        (M.scaledExpansion_mem hτ ⟨_, M.germ_mem a⟩ ⟨_, M.germ_mem (n * u)⟩) :=
    MvPowerSeries.ext fun d => Subtype.ext <| by
      rw [coeff_toSubringSeries, MvPowerSeries.coeff_C_mul, MulMemClass.coe_mul, coeff_toSubringSeries]
      exact MvPowerSeries.coeff_C_mul _ _ _
  rw [hlift]
  unfold normalizedExpansion
  rw [← map_mul M.φ, ← M.ι_algebraMap, ← M.ι_algebraMap, ← M.ι_algebraMap,
    M.scaledExpansion_map hτ hτ', map_mul (MvPowerSeries.map M.ι),
    map_mul (MvPowerSeries.rename M.eTC), MvPowerSeries.map_C, MvPowerSeries.rename_C, M.ι_inv _ hn]

end SubWitnessMap

end LinkFrame

end Singularity
