/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The residue degree bound for kill rows

This file is part of the plan for Statement F (issue #1434), item F41, for the kill rows of a frame
(Handbook Section 19.3, subsection "The descent on levels"). It is pure algebra over a field `κ`.

Let `R` be a domain that is a `κ`-algebra, `V` a finite-dimensional `κ`-subspace of `R` and `y` an
element of `R` transcendental over `κ`. Then multiplication by a large power of `y` moves every
nonzero element of `V` out of `V`, and this stays true after base change to every `κ`-algebra `L`,
for the same bound.

The proof uses no valuation. Through `y`, `R` is a torsion-free module over `κ[X]`, so the
`κ[X]`-span `M` of `V` is free of finite rank. The coordinates of the elements of `V` in a basis of
`M` have bounded degree, and multiplication by `y ^ n` multiplies every coordinate by `X ^ n`.
The base change follows from right exactness of the tensor product and flatness over a field.

The independence of several kill rows modulo `V` is not proved here: it fails in general. For an
odd prime `p`, a non-square `c` in `κ = 𝔽_p`, `R = 𝔽_p[u, s] / (u ^ 2 - c)`, `y₁ = s` and
`y₂ = u s`, one has `y₂ ^ (q + 1) = ± c y₁ ^ (q + 1)` for every `q = p ^ e`.

## Main results

* `Singularity.exists_forall_mul_pow_mem_eq_zero`: there is `n₀` such that for `n ≥ n₀` and
  `w ∈ V`, `w * y ^ n ∈ V` implies `w = 0`.
* `Singularity.mul_pow_mem_baseChange_eq_zero`: the same conclusion for one `n` in `L ⊗[κ] R`,
  for `V.baseChange L` and `1 ⊗ y`, for every `κ`-algebra `L`.
* `Singularity.exists_forall_mul_pow_mem_baseChange_eq_zero`: one `n₀` for every `κ`-algebra `L`.
* `Singularity.exists_forall_mul_pow_prime_pow_mem_baseChange_eq_zero`: the same for
  `n = p ^ e` with `e ≥ e₀`.
-/

open Polynomial TensorProduct

universe v

namespace Singularity

variable {κ R : Type*} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

/-- The residue degree bound: for a finite-dimensional subspace `V` of a domain `R` over `κ` and
`y ∈ R` transcendental over `κ`, there is `n₀` such that for `n ≥ n₀` no nonzero `w ∈ V` has
`w * y ^ n ∈ V`. -/
theorem exists_forall_mul_pow_mem_eq_zero (V : Submodule κ R) [FiniteDimensional κ V] {y : R}
    (hy : Transcendental κ y) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ V, w * y ^ n ∈ V → w = 0 := by
  classical
  letI : Algebra κ[X] R := (aeval y).toRingHom.toAlgebra
  have hsmul : ∀ (f : κ[X]) (r : R), f • r = aeval y f * r := fun _ _ => rfl
  haveI : IsScalarTower κ κ[X] R := IsScalarTower.of_algebraMap_eq fun c => (aeval_C y c).symm
  haveI : Module.IsTorsionFree κ[X] R :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (transcendental_iff_injective.1 hy)
  let b₀ := Module.finBasis κ V
  let s : Set R := Set.range fun i => (b₀ i : R)
  let M : Submodule κ[X] R := Submodule.span κ[X] s
  haveI : Module.Finite κ[X] M := Module.Finite.span_of_finite _ (Set.finite_range _)
  haveI : Module.Free κ[X] M := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis κ[X] M
  have hVs : V = Submodule.span κ s := by
    rw [← Submodule.map_subtype_top V, ← b₀.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have hsM : ∀ {r : R}, r ∈ Submodule.span κ s → r ∈ M := fun hr =>
    Submodule.span_le_restrictScalars κ κ[X] s hr
  have hVM : ∀ {r : R}, r ∈ V → r ∈ M := fun hr => hsM (hVs ▸ hr)
  let D : ℕ := Finset.univ.sup fun i =>
    (b.repr ⟨b₀ i, hsM (Submodule.subset_span ⟨i, rfl⟩)⟩).support.sup fun j =>
      (b.repr ⟨b₀ i, hsM (Submodule.subset_span ⟨i, rfl⟩)⟩ j).natDegree
  have hD : ∀ (r : R) (hr : r ∈ Submodule.span κ s) (j : _),
      (b.repr ⟨r, hsM hr⟩ j).natDegree ≤ D := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro j
      by_cases hj : j ∈ (b.repr ⟨b₀ i, hsM (Submodule.subset_span ⟨i, rfl⟩)⟩).support
      · exact le_trans (Finset.le_sup (f := fun j =>
          (b.repr ⟨b₀ i, hsM (Submodule.subset_span ⟨i, rfl⟩)⟩ j).natDegree) hj)
          (Finset.le_sup (f := fun i => (b.repr ⟨b₀ i,
            hsM (Submodule.subset_span ⟨i, rfl⟩)⟩).support.sup fun j =>
              (b.repr ⟨b₀ i, hsM (Submodule.subset_span ⟨i, rfl⟩)⟩ j).natDegree)
            (Finset.mem_univ i))
      · rw [Finsupp.notMem_support_iff.1 hj, natDegree_zero]
        exact Nat.zero_le _
    | zero =>
      intro j
      have : (⟨0, hsM (Submodule.zero_mem _)⟩ : M) = 0 := rfl
      rw [this, map_zero, Finsupp.zero_apply, natDegree_zero]
      exact Nat.zero_le _
    | add x z hx hz ihx ihz =>
      intro j
      have : (⟨x + z, hsM (Submodule.add_mem _ hx hz)⟩ : M) = ⟨x, hsM hx⟩ + ⟨z, hsM hz⟩ := rfl
      rw [this, map_add, Finsupp.add_apply]
      exact (natDegree_add_le _ _).trans (max_le (ihx j) (ihz j))
    | smul a x hx ihx =>
      intro j
      have : (⟨a • x, hsM (Submodule.smul_mem _ a hx)⟩ : M) = C a • ⟨x, hsM hx⟩ := by
        ext
        simp only [SetLike.val_smul, hsmul, aeval_C, Algebra.smul_def]
      rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact natDegree_C_mul_le _ _ |>.trans (ihx j)
  refine ⟨D + 1, fun n hn w hw hwy => ?_⟩
  by_contra hw0
  have hmul : (⟨w * y ^ n, hVM hwy⟩ : M) = (X ^ n : κ[X]) • ⟨w, hVM hw⟩ := by
    ext
    simp only [SetLike.val_smul, hsmul, map_pow, aeval_X, mul_comm]
  have hne : b.repr ⟨w, hVM hw⟩ ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact fun h => hw0 (congrArg Subtype.val h)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hne
  have hdeg := hD _ (hVs ▸ hwy) j
  have hval : (b.repr ⟨w * y ^ n, hsM (hVs ▸ hwy)⟩ j) = X ^ n * b.repr ⟨w, hVM hw⟩ j := by
    rw [hmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hval, natDegree_mul (pow_ne_zero _ X_ne_zero) hj, natDegree_X_pow] at hdeg
  omega

omit [IsDomain R] in
/-- Multiplication by `1 ⊗ y ^ n` on the base change, as the base change of multiplication by
`y ^ n` on `V`. -/
theorem one_tmul_mul_lTensor_subtype (V : Submodule κ R) (L : Type*) [CommRing L] [Algebra κ L]
    (r : R) (x : L ⊗[κ] V) :
    ((1 : L) ⊗ₜ[κ] r) * V.subtype.lTensor L x =
      ((LinearMap.mulRight κ r).comp V.subtype).lTensor L x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul a w => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  | add x z hx hz => rw [map_add, mul_add, hx, hz, map_add]

omit [IsDomain R] in
/-- The bound for one exponent `n` passes to the base change `L ⊗[κ] R` over every `κ`-algebra
`L`: if `w * y ^ n ∈ V` forces `w = 0` for `w ∈ V`, then `(1 ⊗ y ^ n) * w ∈ V.baseChange L`
forces `w = 0` for `w ∈ V.baseChange L`. -/
theorem mul_pow_mem_baseChange_eq_zero (V : Submodule κ R) {y : R} {n : ℕ}
    (h : ∀ w ∈ V, w * y ^ n ∈ V → w = 0) (L : Type*) [CommRing L] [Algebra κ L] :
    ∀ w ∈ V.baseChange L, ((1 : L) ⊗ₜ[κ] (y ^ n)) * w ∈ V.baseChange L → w = 0 := by
  let f : V →ₗ[κ] R ⧸ V := V.mkQ ∘ₗ (LinearMap.mulRight κ (y ^ n)).comp V.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw' : (w : R) * y ^ n ∈ V := (Submodule.Quotient.mk_eq_zero V).1 hw
    exact Subtype.ext (h w w.2 hw')
  haveI : Module.Flat κ L := Module.Flat.of_free
  have hfL := Module.Flat.lTensor_preserves_injective_linearMap (M := L) f hf
  have hex := lTensor_exact L (LinearMap.exact_subtype_mkQ V) (Submodule.mkQ_surjective V)
  have e1 : ∀ t, V.subtype.baseChange L t = V.subtype.lTensor L t := fun t => by
    rw [LinearMap.baseChange_eq_lTensor]
  rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
  rw [e1] at hz ⊢
  rw [e1] at hz
  have h0 := (hex (((LinearMap.mulRight κ (y ^ n)).comp V.subtype).lTensor L x)).2
    ⟨z, hz.trans (one_tmul_mul_lTensor_subtype V L (y ^ n) x)⟩
  rw [← LinearMap.lTensor_comp_apply] at h0
  change f.lTensor L x = 0 at h0
  rw [hfL (h0.trans (map_zero _).symm), map_zero]

/-- The residue degree bound after base change, with one `n₀` for every `κ`-algebra `L`. -/
theorem exists_forall_mul_pow_mem_baseChange_eq_zero (V : Submodule κ R) [FiniteDimensional κ V]
    {y : R} (hy : Transcendental κ y) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (L : Type v) [CommRing L] [Algebra κ L],
      ∀ w ∈ V.baseChange L, ((1 : L) ⊗ₜ[κ] (y ^ n)) * w ∈ V.baseChange L → w = 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_mul_pow_mem_eq_zero V hy
  exact ⟨n₀, fun n hn L _ _ => mul_pow_mem_baseChange_eq_zero V (hn₀ n hn) L⟩

/-- The residue degree bound after base change for the exponents `q = p ^ e`, `e ≥ e₀`, with one
`e₀` for every `κ`-algebra `L`. -/
theorem exists_forall_mul_pow_prime_pow_mem_baseChange_eq_zero (V : Submodule κ R)
    [FiniteDimensional κ V] {y : R} (hy : Transcendental κ y) {p : ℕ} (hp : 1 < p) :
    ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ (L : Type v) [CommRing L] [Algebra κ L],
      ∀ w ∈ V.baseChange L, ((1 : L) ⊗ₜ[κ] (y ^ p ^ e)) * w ∈ V.baseChange L → w = 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_mul_pow_mem_baseChange_eq_zero.{v} V hy
  refine ⟨n₀, fun e he => hn₀ _ ?_⟩
  exact (Nat.lt_pow_self hp).le.trans (Nat.pow_le_pow_right (by omega) he)

end Singularity
