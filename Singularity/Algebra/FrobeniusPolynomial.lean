/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusPushforward
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The Frobenius push-forward of a polynomial ring

Volume 10, Theorem 9.1.4, Step 2 of the handbook, the torsion part of the injectivity. Let `B` be a ring of characteristic `p` and `A = B[x_σ]` a polynomial ring in finitely many variables. As an `A`-module, `F_*A` is the direct sum of `p^|σ|` copies of `A ⊗_B F_*B`: the copy with index `α ∈ {0, ..., p - 1}^σ` is `x^α A^p F_*B`, and `c x^(p γ + α)` is `x^α (x^γ)^p c`. So for an `A`-algebra `R`, `R ⊗_A F_*A` is the direct sum of `p^|σ|` copies of `R ⊗_B F_*B`. If `B` is a domain and `R` is flat over `B`, then `R ⊗_B F_*B` has no `R`-torsion, and so `F_*A ⊗_A R` has none.

## Main definitions

* `Singularity.Algebra.frobeniusMvPolynomialEquiv`: the `A`-linear isomorphism `(σ → Fin p) → A ⊗_B F_*B ≃ F_*A`, `(a_α ⊗ c_α) ↦ Σ x^α a_α^p c_α`.

## Main results

* `Singularity.Algebra.isTorsionFree_tensor_of_flat`: if `B` is a domain, `R` a flat `B`-algebra and `M` a torsion-free `B`-module, then `R ⊗_B M` is a torsion-free `R`-module.
* `Singularity.Algebra.isTorsionFree_tensor_frobeniusPushforward_mvPolynomial`: if `B` is a domain of characteristic `p` and `R` an algebra over `A = B[x_σ]` that is flat over `B`, then `R ⊗_A F_*A` is a torsion-free `R`-module.
* `Singularity.Algebra.eq_zero_of_includeRight_mul_eq_zero`: the same for `F_*A ⊗_A R`: if `R` is a domain, `r ≠ 0` and `(1 ⊗ r) x = 0`, then `x = 0`.
-/

open TensorProduct MvPolynomial

namespace Singularity.Algebra

open FrobeniusPushforward

section Exponents

variable {σ : Type*} [Fintype σ] (p : ℕ)

/-- The exponent `p γ + α` for `α ∈ {0, ..., p - 1}^σ` and `γ ∈ ℕ^σ`. -/
noncomputable def expShift (α : σ → Fin p) (γ : σ →₀ ℕ) : σ →₀ ℕ :=
  p • γ + Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

variable {p}

theorem expShift_apply (α : σ → Fin p) (γ : σ →₀ ℕ) (i : σ) :
    expShift p α γ i = p * γ i + α i := by
  simp [expShift]

theorem expShift_inj [NeZero p] {α α' : σ → Fin p} {γ γ' : σ →₀ ℕ} :
    expShift p α γ = expShift p α' γ' ↔ α = α' ∧ γ = γ' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hi : ∀ i, p * γ i + α i = p * γ' i + α' i := fun i => by
    rw [← expShift_apply, ← expShift_apply, h]
  have hα : α = α' := funext fun i => Fin.ext <| by
    have := congrArg (· % p) (hi i)
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (α i).2, Nat.mod_eq_of_lt (α' i).2] using this
  subst hα
  refine ⟨rfl, Finsupp.ext fun i => ?_⟩
  have := hi i
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p)) (by omega)

theorem expShift_surjective [NeZero p] (β : σ →₀ ℕ) : ∃ α γ, expShift p α γ = β := by
  refine ⟨fun i => ⟨β i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩,
    Finsupp.equivFunOnFinite.symm fun i => β i / p, Finsupp.ext fun i => ?_⟩
  rw [expShift_apply]
  simp [Nat.div_add_mod]

end Exponents

section Decomposition

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- The map `f ↦ x^α f(x^p)` from `B[x_σ]` to itself, with the coefficients read in `F_*B`. -/
noncomputable def shiftExpand (α : σ → Fin p) (f : MvPolynomial σ (FrobeniusPushforward B p)) :
    MvPolynomial σ B :=
  monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1 *
    expand p (map (of B p).symm.toRingHom f)

omit hp [CharP B p] [DecidableEq σ] in
theorem shiftExpand_add (α : σ → Fin p) (f g : MvPolynomial σ (FrobeniusPushforward B p)) :
    shiftExpand α (f + g) = shiftExpand α f + shiftExpand α g := by
  simp [shiftExpand, mul_add]

omit hp [CharP B p] [DecidableEq σ] in
theorem shiftExpand_monomial (α : σ → Fin p) (γ : σ →₀ ℕ) (c : FrobeniusPushforward B p) :
    shiftExpand α (monomial γ c) = monomial (expShift p α γ) ((of B p).symm c) := by
  simp [shiftExpand, expand_monomial, monomial_mul_monomial, expShift, add_comm]

omit hp [CharP B p] in
theorem shiftExpand_eq_sum (α : σ → Fin p) (f : MvPolynomial σ (FrobeniusPushforward B p)) :
    shiftExpand α f = ∑ γ ∈ f.support, monomial (expShift p α γ) ((of B p).symm (f.coeff γ)) := by
  conv_lhs => rw [f.as_sum]
  induction f.support using Finset.induction_on with
  | empty => simp [shiftExpand]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, shiftExpand_add, ih, shiftExpand_monomial]

omit [CharP B p] in
theorem coeff_shiftExpand (α α' : σ → Fin p) (γ : σ →₀ ℕ)
    (f : MvPolynomial σ (FrobeniusPushforward B p)) :
    (shiftExpand α' f).coeff (expShift p α γ) = if α' = α then (of B p).symm (f.coeff γ) else 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [shiftExpand_eq_sum, coeff_sum]
  simp only [coeff_monomial, expShift_inj]
  split_ifs with h
  · subst h
    simp only [true_and]
    rw [Finset.sum_ite_eq' f.support γ]
    split_ifs with hγ
    · rfl
    · rw [notMem_support_iff.mp hγ, map_zero]
  · simp [h]

omit [DecidableEq σ] in
theorem shiftExpand_mul (α : σ → Fin p) (a : MvPolynomial σ B)
    (f : MvPolynomial σ (FrobeniusPushforward B p)) :
    shiftExpand α (map (algebraMap B (FrobeniusPushforward B p)) a * f) =
      a ^ p * shiftExpand α f := by
  have hcomp : ((of B p).symm.toRingHom).comp (algebraMap B (FrobeniusPushforward B p)) =
      frobenius B p := rfl
  simp only [shiftExpand, map_mul]
  rw [MvPolynomial.map_map, hcomp, ← MvPolynomial.map_expand p (frobenius B p), map_frobenius_expand]
  ring

/-- The identification `A ⊗_B F_*B = F_*B[x_σ]` for `A = B[x_σ]`. -/
noncomputable def tensorFrobeniusEquiv :
    MvPolynomial σ B ⊗[B] FrobeniusPushforward B p ≃ₐ[B]
      MvPolynomial σ (FrobeniusPushforward B p) :=
  (Algebra.TensorProduct.comm B _ _).trans
    ((algebraTensorAlgEquiv B (FrobeniusPushforward B p)).restrictScalars B)

omit [Fintype σ] [DecidableEq σ] in
theorem tensorFrobeniusEquiv_tmul (a : MvPolynomial σ B) (c : FrobeniusPushforward B p) :
    tensorFrobeniusEquiv (a ⊗ₜ c) = c • map (algebraMap B (FrobeniusPushforward B p)) a := by
  simp [tensorFrobeniusEquiv]

omit [Fintype σ] [DecidableEq σ] in
theorem tensorFrobeniusEquiv_smul (a : MvPolynomial σ B)
    (x : MvPolynomial σ B ⊗[B] FrobeniusPushforward B p) :
    tensorFrobeniusEquiv (a • x) =
      map (algebraMap B (FrobeniusPushforward B p)) a * tensorFrobeniusEquiv x := by
  refine TensorProduct.inductionOn x (fun a' c => ?_) fun x y hx hy => ?_
  · rw [TensorProduct.smul_tmul', smul_eq_mul, tensorFrobeniusEquiv_tmul,
      tensorFrobeniusEquiv_tmul, map_mul, mul_smul_comm]
  · rw [smul_add, map_add, hx, hy, map_add, mul_add]

variable (p B σ) in
/-- The `A`-linear map `(σ → Fin p) → A ⊗_B F_*B → F_*A`, `(a_α ⊗ c_α) ↦ Σ x^α a_α^p c_α`, for `A = B[x_σ]`. -/
noncomputable def frobeniusMvPolynomialMap :
    ((σ → Fin p) → MvPolynomial σ B ⊗[B] FrobeniusPushforward B p) →ₗ[MvPolynomial σ B]
      FrobeniusPushforward (MvPolynomial σ B) p where
  toFun f := of _ p (∑ α, shiftExpand α (tensorFrobeniusEquiv (f α)))
  map_add' f g := by
    simp only [Pi.add_apply, map_add, shiftExpand_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, tensorFrobeniusEquiv_smul, shiftExpand_mul, RingHom.id_apply,
      smul_of, Finset.mul_sum]

theorem frobeniusMvPolynomialMap_injective :
    Function.Injective (frobeniusMvPolynomialMap p B σ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  funext α
  apply (tensorFrobeniusEquiv (p := p) (B := B) (σ := σ)).injective
  rw [Pi.zero_apply, map_zero]
  ext γ
  have h := congrArg (fun F => ((of _ p).symm F).coeff (expShift p α γ)) hf
  simp only [frobeniusMvPolynomialMap, LinearMap.coe_mk, AddHom.coe_mk, RingEquiv.symm_apply_apply,
    coeff_sum, coeff_shiftExpand, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa using congrArg (of B p) h

theorem frobeniusMvPolynomialMap_surjective :
    Function.Surjective (frobeniusMvPolynomialMap p B σ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro F
  obtain ⟨F, rfl⟩ := (of _ p).surjective F
  induction F using MvPolynomial.induction_on' with
  | monomial β b =>
    obtain ⟨α, γ, rfl⟩ := expShift_surjective (p := p) β
    refine ⟨Pi.single α (tensorFrobeniusEquiv.symm (monomial γ (of B p b))), ?_⟩
    simp only [frobeniusMvPolynomialMap, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    rw [Finset.sum_eq_single α]
    · simp [shiftExpand_monomial]
    · intro α' _ hα'
      simp [Pi.single_eq_of_ne hα', shiftExpand]
    · simp
  | add F G hF hG =>
    obtain ⟨f, hf⟩ := hF
    obtain ⟨g, hg⟩ := hG
    exact ⟨f + g, by rw [map_add, hf, hg, map_add]⟩

variable (p B σ) in
/-- **The Frobenius push-forward of a polynomial ring.** For `A = B[x_σ]` with `σ` finite, the `A`-linear isomorphism `(σ → Fin p) → A ⊗_B F_*B ≃ F_*A`, `(a_α ⊗ c_α) ↦ Σ x^α a_α^p c_α` (Theorem 9.1.4, Step 2 of Volume 10 of the handbook). -/
noncomputable def frobeniusMvPolynomialEquiv :
    ((σ → Fin p) → MvPolynomial σ B ⊗[B] FrobeniusPushforward B p) ≃ₗ[MvPolynomial σ B]
      FrobeniusPushforward (MvPolynomial σ B) p :=
  LinearEquiv.ofBijective (frobeniusMvPolynomialMap p B σ)
    ⟨frobeniusMvPolynomialMap_injective, frobeniusMvPolynomialMap_surjective⟩

end Decomposition

section TorsionFree

/-- If `B` is a domain, `R` a flat `B`-algebra and `M` a torsion-free `B`-module, then `R ⊗_B M` is a torsion-free `R`-module. The module `M` embeds in its localization `V` at the nonzero elements of `B`, a flat `B`-module, so `R ⊗_B M` embeds in the flat `R`-module `R ⊗_B V`. -/
theorem isTorsionFree_tensor_of_flat {B R M : Type*} [CommRing B] [IsDomain B] [CommRing R]
    [Algebra B R] [Module.Flat B R] [AddCommGroup M] [Module B M] [Module.IsTorsionFree B M] :
    Module.IsTorsionFree R (R ⊗[B] M) := by
  let S := nonZeroDivisors B
  let f := LocalizedModule.mkLinearMap S M
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S f).mp hm
    have hreg : IsRegular (s : B) := IsRegular.of_ne_zero' (nonZeroDivisors.coe_ne_zero s)
    exact hreg.isSMulRegular (by simpa [Submonoid.smul_def] using hs)
  have : Module.Flat B (Localization S) := IsLocalization.flat _ S
  have : Module.Flat B (LocalizedModule S M) :=
    Module.Flat.trans B (Localization S) (LocalizedModule S M)
  have hinj : Function.Injective (f.baseChange R) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R) f hf
  exact hinj.moduleIsTorsionFree _ fun r x => map_smul _ r x

variable {p : ℕ} [hp : Fact p.Prime]

instance (B : Type*) [CommRing B] [CharP B p] :
    Module.IsTorsionFree B (FrobeniusPushforward B p) where
  isSMulRegular _ hr _ _ h := (hr.pow p).1 h

/-- Theorem 9.1.4, Step 2 of Volume 10 of the handbook, no torsion. Let `B` be a domain of characteristic `p`, `A = B[x_σ]` with `σ` finite, and `R` an `A`-algebra that is flat over `B`. Then `R ⊗_A F_*A` is a torsion-free `R`-module: it is the direct sum of `p^|σ|` copies of `R ⊗_B F_*B`. -/
theorem isTorsionFree_tensor_frobeniusPushforward_mvPolynomial {B R : Type*} [CommRing B]
    [IsDomain B] [CharP B p] [CommRing R] (σ : Type*) [Fintype σ] [Algebra (MvPolynomial σ B) R]
    [Algebra B R] [IsScalarTower B (MvPolynomial σ B) R] [Module.Flat B R] :
    Module.IsTorsionFree R (R ⊗[MvPolynomial σ B] FrobeniusPushforward (MvPolynomial σ B) p) := by
  classical
  let A := MvPolynomial σ B
  let e : R ⊗[A] FrobeniusPushforward A p ≃ₗ[R] ((σ → Fin p) → R ⊗[B] FrobeniusPushforward B p) :=
    (LinearEquiv.baseChange A R _ _ (frobeniusMvPolynomialEquiv p B σ).symm) ≪≫ₗ
      TensorProduct.piRight A R R (fun _ : σ → Fin p => A ⊗[B] FrobeniusPushforward B p) ≪≫ₗ
      LinearEquiv.piCongrRight fun _ =>
        TensorProduct.AlgebraTensorModule.cancelBaseChange B A R R (FrobeniusPushforward B p)
  have : Module.IsTorsionFree R (R ⊗[B] FrobeniusPushforward B p) := isTorsionFree_tensor_of_flat
  exact e.injective.moduleIsTorsionFree _ fun r x => map_smul e r x

/-- Theorem 9.1.4, Step 2 of Volume 10 of the handbook, no torsion, for `F_*A ⊗_A R`. Let `B` be a domain of characteristic `p`, `A = B[x_σ]` with `σ` finite, and `R` a domain that is an `A`-algebra flat over `B`. If `r ≠ 0` in `R` and `(1 ⊗ r) x = 0` in `F_*A ⊗_A R`, then `x = 0`. -/
theorem eq_zero_of_includeRight_mul_eq_zero {B R : Type*} [CommRing B] [IsDomain B] [CharP B p]
    [CommRing R] [IsDomain R] (σ : Type*) [Fintype σ] [Algebra (MvPolynomial σ B) R]
    [Algebra B R] [IsScalarTower B (MvPolynomial σ B) R] [Module.Flat B R] {r : R} (hr : r ≠ 0)
    {x : FrobeniusPushforward (MvPolynomial σ B) p ⊗[MvPolynomial σ B] R}
    (hx : Algebra.TensorProduct.includeRight r * x = 0) : x = 0 := by
  have := isTorsionFree_tensor_frobeniusPushforward_mvPolynomial (p := p) (B := B) (R := R) σ
  let c := Algebra.TensorProduct.comm (MvPolynomial σ B)
    (FrobeniusPushforward (MvPolynomial σ B) p) R
  have h : r • c x = 0 := by
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    have := congrArg c hx
    rwa [map_mul, map_zero, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.comm_tmul] at this
  rw [smul_eq_zero_iff_right hr] at h
  exact c.injective (by rw [h, map_zero])

end TorsionFree

end Singularity.Algebra
