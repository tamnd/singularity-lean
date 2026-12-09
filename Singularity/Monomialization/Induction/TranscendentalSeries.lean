/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.FiniteLength
import Singularity.Charts.IsometricEmbedding

/-!
# Independence of series survives a change of coefficients

Remark 14.1.7 of Volume 10 of the handbook, the second half. Let `ι : F → κ` be an embedding of fields. A series of `F((t^ℝ))` that is algebraic over `κ` after `ι` is applied to its coefficients was already algebraic over `F`: the book chooses an `F`-basis of the span of the coefficients of a relation and compares coefficients. Here the same argument is run for linear independence, and algebraic independence follows through the monomials.

* Finitely many functions `Γ → K` that are linearly independent stay so on a finite set of points (`exists_finset_linearIndependent_restrict`), since the kernels of the restrictions form a family of subspaces of a finite dimensional space.
* So series of `F((t^ℝ))` that are linearly independent over `F` stay linearly independent over `κ` after `ι` is applied to the coefficients (`linearIndependent_coeffRingHom`), by the case of finitely many points, which is `linearIndependent_algebraMap_comp_iff` of Mathlib.
* Series of `F((t^ℝ))` that are algebraically independent over `F` stay algebraically independent over every field `k` with `k → κ` (`algebraicIndependent_coeffRingHom`).

In the book `F = 𝔽_p` and `κ = k`; Remark 14.1.7 uses it for one series and Example 16.6.5 for two.

## Main definitions

* `coeffRingHom ι`: the map `F((t^ℝ)) → κ((t^ℝ))` that applies `ι` to the coefficients, for fields in any universes.

## Main results

* `exists_finset_linearIndependent_restrict`: restriction to finitely many points.
* `linearIndependent_coeffRingHom` and `algebraicIndependent_coeffRingHom`: linear and algebraic independence survive the change of coefficients.

## Choices

`Charts.mapCoeff` asks `F` and `κ` to lie in one universe; `coeffRingHom` does not, so that `F` can be `ZMod p` while `κ` is any field.
-/

open HahnSeries

namespace Singularity.Monomialization

section Restrict

variable {ι Γ K : Type*} [Field K] [Finite ι]

/-- **Remark 14.1.7 of Volume 10, finitely many points.** Finitely many functions `v_i : Γ → K` that are linearly independent over `K` stay linearly independent on some finite set `S ⊆ Γ`: the subspaces `N_S` of coefficient vectors `c` with `∑ c_i v_i = 0` on `S` decrease with `S`, so one of them is minimal, and it is `0`. -/
theorem exists_finset_linearIndependent_restrict {v : ι → Γ → K} (hv : LinearIndependent K v) :
    ∃ S : Finset Γ, LinearIndependent K (fun i (g : S) => v i g) := by
  classical
  cases nonempty_fintype ι
  let φ : Γ → (ι → K) →ₗ[K] K := fun g =>
    (LinearMap.proj g).comp (Fintype.linearCombination K v)
  have hφ : ∀ g c, φ g c = ∑ i, c i * v i g := fun g c => by
    simp [φ, Fintype.linearCombination_apply, Finset.sum_apply]
  let N : Finset Γ → Submodule K (ι → K) := fun S => ⨅ g ∈ S, LinearMap.ker (φ g)
  obtain ⟨-, ⟨S, rfl⟩, hS⟩ :=
    (wellFounded_lt (α := Submodule K (ι → K))).has_min (Set.range N) ⟨_, ⟨∅, rfl⟩⟩
  refine ⟨S, Fintype.linearIndependent_iff.2 fun c hc => ?_⟩
  have hcS : c ∈ N S := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker]
    intro g hg
    rw [hφ]
    simpa [Finset.sum_apply] using congr_fun hc ⟨g, hg⟩
  have hall : ∀ g, φ g c = 0 := fun g => by
    have hle : N (insert g S) ≤ N S := biInf_mono fun x hx => Finset.mem_insert_of_mem hx
    have heq : N (insert g S) = N S := by
      by_contra hne
      exact hS _ ⟨_, rfl⟩ (lt_of_le_of_ne hle hne)
    have hc' : c ∈ N (insert g S) := heq ▸ hcS
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker] at hc'
    exact hc' g (Finset.mem_insert_self g S)
  refine Fintype.linearIndependent_iff.1 hv c (funext fun g => ?_)
  have h := hall g
  rw [hφ] at h
  simpa [Finset.sum_apply] using h

end Restrict

section Coefficients

variable {F κ : Type*} [Field F] [Field κ]

/-- The map `F((t^ℝ)) → κ((t^ℝ))` that applies a field embedding `ι : F → κ` to the coefficients, for fields in any universes. -/
noncomputable def coeffRingHom (ι : F →+* κ) : HahnSeries ℝ F →+* HahnSeries ℝ κ where
  toFun f := f.map ι
  map_one' := HahnSeries.map_one (ι : F →*₀ κ)
  map_mul' _ _ := HahnSeries.map_mul (ι : F →ₙ+* κ)
  map_zero' := HahnSeries.map_zero (ι : ZeroHom F κ)
  map_add' _ _ := HahnSeries.map_add (ι : F →+ κ)

/-- The coefficients of `ι(f)` are the images of those of `f`. -/
theorem coeff_coeffRingHom (ι : F →+* κ) (f : HahnSeries ℝ F) (j : ℝ) :
    (coeffRingHom ι f).coeff j = ι (f.coeff j) :=
  rfl

/-- The coefficients of a series, as a linear map. -/
private def coeffLin (R : Type*) [Field R] : HahnSeries ℝ R →ₗ[R] (ℝ → R) where
  toFun f := f.coeff
  map_add' f g := by
    ext
    simp
  map_smul' c f := by
    ext
    simp

private theorem coeffLin_injective (R : Type*) [Field R] : Function.Injective (coeffLin R) :=
  fun _ _ h => HahnSeries.ext h

/-- **Remark 14.1.7 of Volume 10, linear independence.** Series of `F((t^ℝ))` that are linearly independent over `F` stay linearly independent over `κ` after a field embedding `ι : F → κ` is applied to their coefficients. -/
theorem linearIndependent_coeffRingHom (ι : F →+* κ) {T : Type*} {v : T → HahnSeries ℝ F}
    (hv : LinearIndependent F v) : LinearIndependent κ (fun t => coeffRingHom ι (v t)) := by
  let _ : Algebra F κ := ι.toAlgebra
  have : FaithfulSMul F κ := (faithfulSMul_iff_algebraMap_injective F κ).2 ι.injective
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => ?_
  have h1 : LinearIndependent F (coeffLin F ∘ v ∘ (Subtype.val : s → T)) :=
    (hv.comp _ Subtype.val_injective).map' (coeffLin F)
      (LinearMap.ker_eq_bot.2 (coeffLin_injective F))
  obtain ⟨S, hS⟩ := exists_finset_linearIndependent_restrict h1
  have h2 := (linearIndependent_algebraMap_comp_iff (S := κ)).2 hS
  refine LinearIndependent.of_comp (coeffLin κ)
    (LinearIndependent.of_comp (LinearMap.funLeft κ κ (Subtype.val : S → ℝ)) ?_)
  convert h2 using 1
  funext t
  funext g
  rfl

variable {k : Type*} [Field k] [Algebra k κ]

/-- **Remark 14.1.7 of Volume 10.** Series of `F((t^ℝ))` that are algebraically independent over `F` stay algebraically independent over every field `k` with `k → κ`, after a field embedding `ι : F → κ` is applied to their coefficients. -/
theorem algebraicIndependent_coeffRingHom (ι : F →+* κ) {σ : Type*} {x : σ → HahnSeries ℝ F}
    (hx : AlgebraicIndependent F x) :
    AlgebraicIndependent k (fun i => coeffRingHom ι (x i)) := by
  have : FaithfulSMul k κ :=
    (faithfulSMul_iff_algebraMap_injective k κ).2 (algebraMap k κ).injective
  have hmon : LinearIndependent F (fun d : σ →₀ ℕ => d.prod fun i n => x i ^ n) := by
    have h := (MvPolynomial.basisMonomials σ F).linearIndependent.map'
      (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
    convert h using 1
    funext d
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
  have hk : LinearIndependent k
      (fun d : σ →₀ ℕ => coeffRingHom ι (d.prod fun i n => x i ^ n)) :=
    (linearIndependent_coeffRingHom ι hmon).restrict_scalars' k
  have heq : ∀ P : MvPolynomial σ k, MvPolynomial.aeval (fun i => coeffRingHom ι (x i)) P =
      Finsupp.linearCombination k (fun d : σ →₀ ℕ => coeffRingHom ι (d.prod fun i n => x i ^ n))
        ((MvPolynomial.basisMonomials σ k).repr P) := fun P => by
    have h : (MvPolynomial.aeval (fun i => coeffRingHom ι (x i))).toLinearMap =
        (Finsupp.linearCombination k
          (fun d : σ →₀ ℕ => coeffRingHom ι (d.prod fun i n => x i ^ n))).comp
            (MvPolynomial.basisMonomials σ k).repr.toLinearMap := by
      refine (MvPolynomial.basisMonomials σ k).ext fun d => ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
        Finsupp.linearCombination_single, one_smul]
      simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, map_finsuppProd]
    exact LinearMap.congr_fun h P
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q h
  rw [heq, heq] at h
  exact (MvPolynomial.basisMonomials σ k).repr.injective (hk h)

end Coefficients

end Singularity.Monomialization
