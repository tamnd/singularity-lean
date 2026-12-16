/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Flows.Taylor
import Singularity.Flows.Proof.Polydisc.AlgHomExt

/-!
# Commuting two flows by a substitution

This file proves step (G19c) of item PC.7f of the plan for Statement P (issue #1432). Let `k ⊆ K` be fields and let `φ : K → K[[X]]` and `α : K → K[[Y]]` be `k`-algebra maps with constant term the identity, in finitely many variables `X_i` and `Y_j`. The double expansion `A₁ = α` then `φ` applies `α` and then `φ` to each coefficient, a map `K → K[[Y, X]]`; the double expansion `A₂ = φ` then `α` is the map `K → K[[X, Y]]` in the other order. In `K[[Y, X]]` the variables `Y_j` are `X (inl j)` and `X_i` is `X (inr i)`.

Suppose that `K` is separable algebraic over `k(x, v)` for frame coordinates `x_i` and `v_j`, that `φ(x_i) = x_i + w_i X_i` with `w_i ≠ 0`, and that `φ` and `α` fix every `v_j`. Then `A₁` is obtained from `A₂` by a substitution that keeps `Y` and sends `X_i` to an explicit series `g_i = (A₁(x_i) - α(x_i)) α(w_i)⁻¹` (`Singularity.Hartogs.doubleExpand_eq_subst_commuteSubst`), where `α(x_i)` and `α(w_i)⁻¹` are read as series in `Y` alone. Indeed both sides are `k`-algebra maps `K → K[[Y, X]]` with constant term the identity, they agree on every `v_j`, and on `x_i` the right side is `α(x_i) + α(w_i) g_i = A₁(x_i)`. So they agree on `K` (`Singularity.Polydisc.algHom_ext_of_isSeparable`). The series `g_i` has no terms in `Y` alone (`Singularity.Hartogs.coeff_commuteSubst_of_X_eq_zero`), and its terms in `X` alone are those of `X_i` (`Singularity.Hartogs.coeff_commuteSubst_of_Y_eq_zero`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

section Rename

variable {σ τ R : Type*} [CommRing R]

/-- The coefficient of `X^a Y^b` in a series in the first block of variables alone. -/
theorem coeff_rename_inl [DecidableEq τ] (G : MvPowerSeries σ R) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff ((sumSplit σ τ).symm (a, b)) (rename (Function.Embedding.inl : σ ↪ σ ⊕ τ) G) =
      if b = 0 then coeff a G else 0 := by
  split_ifs with hb
  · subst hb
    have h : (sumSplit σ τ).symm (a, 0) = a.embDomain Function.Embedding.inl := by
      rw [AddEquiv.symm_apply_eq]
      ext i
      · exact (Finsupp.embDomain_apply_self _ a i).symm
      · exact (Finsupp.embDomain_of_notMem_range _ a _ fun ⟨_, h⟩ => Sum.inl_ne_inr h).symm
    rw [h, coeff_embDomain_rename]
  · refine coeff_rename_eq_zero _ G fun ⟨y, hy⟩ => hb ?_
    ext j
    have h1 : (sumSplit σ τ).symm (a, b) (Sum.inr j) = b j := rfl
    rw [← hy, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inl_ne_inr h] at h1
    exact h1.symm

/-- The coefficient of `X^a Y^b` in a series in the second block of variables alone. -/
theorem coeff_rename_inr [DecidableEq σ] (F : MvPowerSeries τ R) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff ((sumSplit σ τ).symm (a, b)) (rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) F) =
      if a = 0 then coeff b F else 0 := by
  split_ifs with ha
  · subst ha
    have h : (sumSplit σ τ).symm (0, b) = b.embDomain Function.Embedding.inr := by
      rw [AddEquiv.symm_apply_eq]
      ext i
      · exact (Finsupp.embDomain_of_notMem_range _ b _ fun ⟨_, h⟩ => Sum.inr_ne_inl h).symm
      · exact (Finsupp.embDomain_apply_self _ b i).symm
    rw [h, coeff_embDomain_rename]
  · refine coeff_rename_eq_zero _ F fun ⟨y, hy⟩ => ha ?_
    ext j
    have h1 : (sumSplit σ τ).symm (a, b) (Sum.inl j) = a j := rfl
    rw [← hy, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inr_ne_inl h] at h1
    exact h1.symm

/-- Flattening a constant series in `Y` is renaming its variables into the second block. -/
theorem sumFlatten_C_eq_rename (F : MvPowerSeries τ R) :
    sumFlatten (C F : MvPowerSeries σ (MvPowerSeries τ R)) =
      rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) F := by
  classical
  ext n
  obtain ⟨⟨a, b⟩, rfl⟩ := (sumSplit σ τ).symm.surjective n
  rw [coeff_sumFlatten, AddEquiv.apply_symm_apply, coeff_rename_inr, coeff_C]
  split_ifs <;> simp

/-- Applying `θ` coefficientwise to a constant `c` gives `θ c` renamed into the second block. -/
theorem extendCoeffwise_C_eq_rename (θ : R →+* MvPowerSeries τ R) (c : R) :
    extendCoeffwise θ (C c : MvPowerSeries σ R) = rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (θ c) := by
  rw [extendCoeffwise, RingHom.comp_apply, map_C, sumFlatten_C_eq_rename]

/-- Applying `θ` coefficientwise to a variable gives the same variable in the first block. -/
theorem extendCoeffwise_X (θ : R →+* MvPowerSeries τ R) (i : σ) :
    extendCoeffwise θ (X i : MvPowerSeries σ R) = X (Sum.inl i) := by
  rw [extendCoeffwise, RingHom.comp_apply, map_X, sumFlatten_X]

end Rename

namespace Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σX σY : Type*}

/-- The double expansion of `α` then `φ`: apply `α`, then `φ` to each coefficient. The variables of `α` come first. -/
def doubleExpand (α : K →ₐ[k] MvPowerSeries σY K) (φ : K →ₐ[k] MvPowerSeries σX K) :
    K →ₐ[k] MvPowerSeries (σY ⊕ σX) K where
  toRingHom := (extendCoeffwise (φ : K →+* MvPowerSeries σX K)).comp (α : K →+* MvPowerSeries σY K)
  commutes' c := by
    change extendCoeffwise (φ : K →+* MvPowerSeries σX K) (α (algebraMap k K c)) = _
    simp only [AlgHom.commutes, MvPowerSeries.algebraMap_apply, extendCoeffwise,
      RingHom.comp_apply, map_C, RingHom.coe_coe, sumFlatten_C_C]

theorem doubleExpand_apply (α : K →ₐ[k] MvPowerSeries σY K) (φ : K →ₐ[k] MvPowerSeries σX K)
    (f : K) : doubleExpand α φ f = extendCoeffwise (φ : K →+* MvPowerSeries σX K) (α f) := rfl

variable {φ : K →ₐ[k] MvPowerSeries σX K} {α : K →ₐ[k] MvPowerSeries σY K}

theorem constantCoeff_doubleExpand (hφ0 : ∀ f, constantCoeff (φ f) = f)
    (hα0 : ∀ f, constantCoeff (α f) = f) (f : K) : constantCoeff (doubleExpand α φ f) = f := by
  rw [doubleExpand_apply, constantCoeff_extendCoeffwise, RingHom.coe_coe, hα0, hφ0]

/-- The substitution that sends `X_i` to `g_i` and keeps `Y`. -/
def substFamily (g : σX → MvPowerSeries (σY ⊕ σX) K) : σX ⊕ σY → MvPowerSeries (σY ⊕ σX) K :=
  Sum.elim g fun j => X (Sum.inl j)

/-- Substituting into a series in `Y` alone keeps it. -/
theorem subst_substFamily_rename (g : σX → MvPowerSeries (σY ⊕ σX) K)
    (hs : HasSubst (substFamily g)) (F : MvPowerSeries σY K) :
    subst (substFamily g) (rename (Function.Embedding.inr : σY ↪ σX ⊕ σY) F) =
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) F := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hs, rename_eq_subst]
  congr 1
  funext j
  exact subst_X hs (Sum.inr j)

variable (φ α) in
/-- The series `g_i = (A₁(x_i) - α(x_i)) α(w_i)⁻¹` that carries the double expansion of `φ` then `α` to that of `α` then `φ`. -/
def commuteSubst (x w : σX → K) (i : σX) : MvPowerSeries (σY ⊕ σX) K :=
  (doubleExpand α φ (x i) - rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (x i))) *
    rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i))⁻¹

theorem constantCoeff_commuteSubst (hφ0 : ∀ f, constantCoeff (φ f) = f)
    (hα0 : ∀ f, constantCoeff (α f) = f) (x w : σX → K) (i : σX) :
    constantCoeff (commuteSubst φ α x w i) = 0 := by
  rw [commuteSubst, map_mul, map_sub, constantCoeff_doubleExpand hφ0 hα0, constantCoeff_rename,
    hα0, sub_self, zero_mul]

/-- **Step (G19c).** If `K` is separable algebraic over `k(x, v)`, `φ(x_i) = x_i + w_i X_i` with `w_i ≠ 0`, and `φ` and `α` fix every `v_j`, then the double expansion of `α` then `φ` is that of `φ` then `α` with `g_i` substituted for `X_i`. -/
theorem doubleExpand_eq_subst_commuteSubst [Finite σX] [Finite σY]
    (φ : K →ₐ[k] MvPowerSeries σX K) (α : K →ₐ[k] MvPowerSeries σY K)
    (hφ0 : ∀ f, constantCoeff (φ f) = f) (hα0 : ∀ f, constantCoeff (α f) = f) {ι : Type*}
    (x : σX → K) (v : ι → K) [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (Sum.elim x v))) K]
    (w : σX → K) (hw : ∀ i, w i ≠ 0) (hφx : ∀ i, φ (x i) = C (x i) + C (w i) * X i)
    (hφv : ∀ j, φ (v j) = C (v j)) (hαv : ∀ j, α (v j) = C (v j)) (f : K) :
    doubleExpand α φ f = subst (substFamily (commuteSubst φ α x w)) (doubleExpand φ α f) := by
  have hs0 : ∀ s, constantCoeff (substFamily (commuteSubst φ α x w) s) = 0 := by
    rintro (i | j)
    · exact constantCoeff_commuteSubst hφ0 hα0 x w i
    · exact constantCoeff_X _
  have hs : HasSubst (substFamily (commuteSubst φ α x w)) := hasSubst_of_constantCoeff_zero hs0
  set g := ((substAlgHom hs).restrictScalars k).comp (doubleExpand φ α) with hg
  have h0 : ∀ f, constantCoeff (doubleExpand α φ f) = constantCoeff (g f) := fun f => by
    rw [constantCoeff_doubleExpand hφ0 hα0, hg, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      coe_substAlgHom, constantCoeff_subst_of_constantCoeff_zero hs hs0,
      constantCoeff_doubleExpand hα0 hφ0]
  have ht : ∀ t, doubleExpand α φ (Sum.elim x v t) = g (Sum.elim x v t) := by
    rintro (i | j)
    · rw [Sum.elim_inl, hg, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom,
        doubleExpand_apply φ α, hφx, map_add, map_mul, extendCoeffwise_C_eq_rename, extendCoeffwise_C_eq_rename,
        extendCoeffwise_X, subst_add hs, subst_mul hs, subst_substFamily_rename _ hs,
        subst_substFamily_rename _ hs, subst_X hs, substFamily, Sum.elim_inl, RingHom.coe_coe,
        commuteSubst]
      have hV : rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i)) *
          rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i))⁻¹ = 1 := by
        rw [← map_mul, MvPowerSeries.mul_inv_cancel _ (by rw [hα0]; exact hw i), map_one]
      linear_combination (rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (x i)) -
        doubleExpand α φ (x i)) * hV
    · simp only [Sum.elim_inr, hg, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        coe_substAlgHom, doubleExpand_apply, hαv, hφv, extendCoeffwise_C_eq_rename, RingHom.coe_coe,
        rename_C, subst_C]
  have := DFunLike.congr_fun (Polydisc.algHom_ext_of_isSeparable (Sum.elim x v) _ _ h0 ht) f
  rwa [hg, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom] at this

/-- The series `g_i` has no terms in `Y` alone. -/
theorem coeff_commuteSubst_of_X_eq_zero (hφ0 : ∀ f, constantCoeff (φ f) = f) (x w : σX → K)
    (i : σX) (d : σY ⊕ σX →₀ ℕ) (hd : ∀ l, d (Sum.inr l) = 0) :
    coeff d (commuteSubst φ α x w i) = 0 := by
  classical
  have hD : ∀ e : σY ⊕ σX →₀ ℕ, (∀ l, e (Sum.inr l) = 0) → coeff e (doubleExpand α φ (x i) -
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (x i))) = 0 := by
    intro e he
    have he' : e = (sumSplit σY σX).symm ((sumSplit σY σX e).1, 0) := by
      rw [AddEquiv.eq_symm_apply]
      ext l
      · rfl
      · exact he l
    rw [map_sub, he', doubleExpand_apply, coeff_extendCoeffwise, coeff_rename_inl, ite_eq_left rfl,
      AddEquiv.apply_symm_apply]
    dsimp only
    rw [coeff_zero_eq_constantCoeff_apply, RingHom.coe_coe, hφ0, sub_self]
  rw [commuteSubst, coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [hD p.1 fun l => ?_, zero_mul]
  have h := congrArg (· (Sum.inr l)) (Finset.mem_antidiagonal.mp hp)
  change p.1 (Sum.inr l) + p.2 (Sum.inr l) = d (Sum.inr l) at h
  rw [hd l] at h
  omega

/-- The terms of `g_i` in `X` alone are those of `X_i`. -/
theorem coeff_commuteSubst_of_Y_eq_zero (hα0 : ∀ f, constantCoeff (α f) = f) (x w : σX → K)
    (hw : ∀ i, w i ≠ 0) (hφx : ∀ i, φ (x i) = C (x i) + C (w i) * X i) (i : σX)
    (d : σY ⊕ σX →₀ ℕ) (hd : ∀ j, d (Sum.inl j) = 0) :
    coeff d (commuteSubst φ α x w i) = coeff d (X (Sum.inr i)) := by
  classical
  obtain ⟨b, rfl⟩ : ∃ b, d = (sumSplit σY σX).symm (0, b) := ⟨(sumSplit σY σX d).2, by
    rw [AddEquiv.eq_symm_apply]
    ext l
    exacts [hd l, rfl]⟩
  have hR : (X (Sum.inr i) : MvPowerSeries (σY ⊕ σX) K) =
      rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) (X i) :=
    (rename_X (Function.Embedding.inr : σX ↪ σY ⊕ σX) i).symm
  rw [hR, coeff_rename_inr, ite_eq_left rfl, commuteSubst, coeff_mul,
    Finset.sum_eq_single ((sumSplit σY σX).symm (0, b), 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_rename, constantCoeff_inv, hα0, map_sub,
      doubleExpand_apply, coeff_extendCoeffwise, coeff_rename_inl, AddEquiv.apply_symm_apply]
    dsimp only
    rw [coeff_zero_eq_constantCoeff_apply, RingHom.coe_coe, hα0, hφx, map_add, coeff_C,
      coeff_C_mul, add_sub_cancel_left, mul_right_comm, mul_inv_cancel₀ (hw i), one_mul]
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    obtain ⟨⟨a', b'⟩, hq⟩ := (sumSplit σY σX).symm.surjective p.2
    have ha' : a' = 0 := by
      ext j
      have h := congrArg (· (Sum.inl j)) hp'
      change p.1 (Sum.inl j) + p.2 (Sum.inl j) = 0 at h
      have h2 : p.2 (Sum.inl j) = a' j := by rw [← hq]; rfl
      change a' j = 0
      omega
    have hb' : b' ≠ 0 := by
      rintro rfl
      have h0 : p.2 = 0 := by rw [← hq, ha', Prod.mk_zero_zero, map_zero]
      exact hne (Prod.ext (by simpa [h0] using hp') h0)
    rw [← hq, coeff_rename_inl, ite_eq_right hb', mul_zero]
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h

end Hartogs

end Singularity
