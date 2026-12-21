/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseChange

/-!
# The projective norm on a tensor product of valued fields

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `(P, w)` be a spherically complete valued field whose valuation takes every value
in `ℝ≥0`, and let `(E, wE)` and `(N, wN)` be valued fields over `P` whose valuations extend `w`.
The projective norm of `z ∈ E ⊗[P] N` is the infimum, over all ways of writing
`z = ∑ y t ⊗ n t`, of the largest product `wE (y t) * wN (n t)`.

A family `e` of `E` is orthonormal over `P` when `wE (∑ a i e i) = max |a i|` for all
coefficients. Every element of `E ⊗[P] N` can be written as `∑ e i ⊗ m i` with `e` orthonormal
(`Singularity.Model.exists_orthonormal_span`), and then every `wN (m i)` is at most the projective
norm of the sum. To see this, take any other way `∑ y t ⊗ n t` of writing it, extend `e` to an
orthonormal family whose span holds every `y t` (`Singularity.Model.exists_orthonormal_extend`),
and apply the coordinate form of the `i`-th vector, which has absolute value at most `wE (y t)`
at `y t`. With this coefficient bound, the projective norm is `wE x * wN n` on a pure tensor, it
is ultrametric and submultiplicative, and it vanishes only at `0`.

## Main results

* `Singularity.Model.exists_orthonormal_extend`: a family orthonormal over `P` is part of an
  orthonormal family whose span contains a given finite set.
* `Singularity.Spectrum.projectiveNorm`: the projective norm.
* `Singularity.Spectrum.valuation_le_projectiveNorm`: the coefficients along an orthonormal
  family are bounded by the projective norm.
* `Singularity.Spectrum.exists_orthonormal_eq_sum_tmul`: every element is a sum along an
  orthonormal family.
* `Singularity.Spectrum.projectiveNorm_tmul`, `Singularity.Spectrum.projectiveNorm_add_le`,
  `Singularity.Spectrum.projectiveNorm_mul_le`,
  `Singularity.Spectrum.eq_zero_of_projectiveNorm_eq_zero`: the value on pure tensors, the
  ultrametric inequality, submultiplicativity and definiteness.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct Singularity.Model

namespace Singularity.Model

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}
  (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)

include hφ in
/-- **Orthonormal extensions.** Over a spherically complete field `P` whose absolute value takes
all values, a family `e₀` of an isometric extension `Q` that is orthonormal over `P` is part of an
orthonormal family whose span over `P` contains a given finite set of `Q`. -/
theorem exists_orthonormal_extend (hP : IsSphericallyComplete w) (hw : Function.Surjective w)
    {r₀ : ℕ} {e₀ : Fin r₀ → Q} (he₀ : ∀ a : Fin r₀ → P, w' (∑ i, φ (a i) * e₀ i) = rowNorm w a)
    (s : Finset Q) : ∃ (r : ℕ) (e : Fin r → Q) (f : Fin r₀ → Fin r), Function.Injective f ∧
      (∀ i, e (f i) = e₀ i) ∧ (∀ a : Fin r → P, w' (∑ i, φ (a i) * e i) = rowNorm w a) ∧
        ∀ x ∈ s, ∃ a : Fin r → P, x = ∑ i, φ (a i) * e i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r₀, e₀, id, Function.injective_id, fun _ => rfl, he₀, by simp⟩
  | insert x s _ ih =>
    obtain ⟨r, e, f, hf, hfe, he, hs⟩ := ih
    obtain ⟨z, hz⟩ := exists_best_approx_of_orthonormal φ hP he x
    set d := x - ∑ i, φ (z i) * e i with hd_def
    by_cases hd : d = 0
    · refine ⟨r, e, f, hf, hfe, he, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨z, sub_eq_zero.1 hd⟩
      · exact hs y hy
    obtain ⟨c, hc⟩ := hw (w' d)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Valuation.zero_iff] at hc
      exact hd hc
    have hφc : φ c ≠ 0 := (map_ne_zero φ).2 hc0
    refine ⟨r + 1, Fin.snoc e (d * (φ c)⁻¹), Fin.castSucc ∘ f, (Fin.castSucc_injective r).comp hf,
      fun i => by simp only [Function.comp_apply, Fin.snoc_castSucc, hfe], fun a => ?_,
      fun y hy => ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      set a' : Fin r → P := fun i => a (Fin.castSucc i)
      set b := a (Fin.last r)
      rw [rowNorm_eq_max_last]
      change w' (∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹)) = max (rowNorm w a') (w b)
      by_cases hb : b = 0
      · rw [hb, map_zero, zero_mul, add_zero, he, map_zero, max_eq_left zero_le]
      set β := b * c⁻¹
      have hβ : β ≠ 0 := mul_ne_zero hb (inv_ne_zero hc0)
      have hφβ : φ β ≠ 0 := (map_ne_zero φ).2 hβ
      have h1 : ∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹) =
          φ β * (x - ∑ i, φ ((z - β⁻¹ • a') i) * e i) := by
        have hb' : φ b = φ β * φ c := by
          rw [← map_mul]
          congr 1
          simp only [β]
          field_simp
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_inv₀, sub_mul,
          Finset.sum_sub_distrib, hb', hd_def]
        rw [show ∑ i, (φ β)⁻¹ * φ (a' i) * e i = (φ β)⁻¹ * ∑ i, φ (a' i) * e i by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring]
        field_simp
        ring
      have hwβ : w β * w' d = w b := by
        rw [← hc]
        simp only [β, map_mul, map_inv₀]
        field_simp [(Valuation.ne_zero_iff w).2 hc0]
      have hV : w b ≤ w' (∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹)) := by
        rw [h1, map_mul, hφ, ← hwβ]
        exact mul_le_mul' le_rfl (hz _)
      have hlast : w' (φ b * (d * (φ c)⁻¹)) = w b := by
        rw [map_mul, map_mul, map_inv₀, hφ, hφ, ← hc]
        field_simp [(Valuation.ne_zero_iff w).2 hc0]
      refine le_antisymm ?_ (max_le ?_ hV)
      · refine (w'.map_add _ _).trans (max_le_max ?_ hlast.le)
        rw [he]
      · rw [← he]
        have hX := w'.map_sub (∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹)) (φ b * (d * (φ c)⁻¹))
        rw [add_sub_cancel_right] at hX
        exact hX.trans (max_le le_rfl (hlast.le.trans hV))
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · refine ⟨Fin.snoc z c, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hd_def]
        field_simp
        ring
      · obtain ⟨a, rfl⟩ := hs y hy
        refine ⟨Fin.snoc a 0, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp

end Singularity.Model

namespace Singularity.Spectrum

/-- Every element of a tensor product is a sum of pure tensors indexed by some `Fin m`. -/
theorem exists_eq_sum_tmul {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (z : M ⊗[R] M') :
    ∃ (m : ℕ) (y : Fin m → M) (n : Fin m → M'), z = ∑ t, y t ⊗ₜ[R] n t := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  refine ⟨S.card, fun t => (S.equivFin.symm t).1.1, fun t => (S.equivFin.symm t).1.2, ?_⟩
  rw [← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv S.equivFin _ _ fun x => by simp

/-- A linearly independent family has coordinate forms: for each index `j` a linear form that is
`1` at the `j`-th vector and `0` at the others. -/
theorem exists_coordForm {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    {e : ι → V} (he : LinearIndependent K e) (j : ι) :
    ∃ ψ : V →ₗ[K] K, ∀ i, ψ (e i) = if j = i then 1 else 0 := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ((Module.Basis.span he).coord j)
  refine ⟨ψ, fun i => ?_⟩
  have h := LinearMap.congr_fun hψ (Module.Basis.span he i)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coe_span_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
  exact h.trans (if_congr eq_comm rfl rfl)

variable {P E N : Type*} [Field P] [Field E] [Field N] [Algebra P E] [Algebra P N]
  {w : Valuation P ℝ≥0} (wE : Valuation E ℝ≥0) (wN : Valuation N ℝ≥0)

/-- An orthonormal family is linearly independent. -/
theorem linearIndependent_of_orthonormal {r : ℕ} {e : Fin r → E}
    (he : ∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) = rowNorm w a) :
    LinearIndependent P e := by
  refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
  have h0 : rowNorm w a = 0 := by
    rw [← he]
    simp only [← Algebra.smul_def, ha, map_zero]
  exact congr_fun (rowNorm_eq_zero_iff.1 h0) i

/-- The members of an orthonormal family have absolute value `1`. -/
theorem valuation_eq_one_of_orthonormal {r : ℕ} {e : Fin r → E}
    (he : ∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) = rowNorm w a) (i : Fin r) :
    wE (e i) = 1 := by
  have h := he (Pi.single i 1)
  rwa [rowNorm_single, Fintype.sum_eq_single i fun j hj => by simp [hj], Pi.single_eq_same,
    map_one, one_mul] at h

/-- **The projective norm.** The norm of `z ∈ E ⊗[P] N` is the infimum, over all ways of writing
`z = ∑ y t ⊗ n t`, of the largest product `wE (y t) * wN (n t)`. -/
noncomputable def projectiveNorm (z : E ⊗[P] N) : ℝ≥0 :=
  sInf {C | ∃ (m : ℕ) (y : Fin m → E) (n : Fin m → N),
    z = ∑ t, y t ⊗ₜ[P] n t ∧ ∀ t, wE (y t) * wN (n t) ≤ C}

/-- A way of writing `z` as a sum of pure tensors bounds the projective norm of `z`. -/
theorem projectiveNorm_le {z : E ⊗[P] N} {m : ℕ} {y : Fin m → E} {n : Fin m → N}
    (hz : z = ∑ t, y t ⊗ₜ[P] n t) {C : ℝ≥0} (hC : ∀ t, wE (y t) * wN (n t) ≤ C) :
    projectiveNorm wE wN z ≤ C :=
  csInf_le (OrderBot.bddBelow _) ⟨m, y, n, hz, hC⟩

/-- The projective norm of `0` is `0`. -/
theorem projectiveNorm_zero : projectiveNorm wE wN (0 : E ⊗[P] N) = 0 :=
  le_zero_iff.1 (projectiveNorm_le wE wN (m := 0) (y := Fin.elim0) (n := Fin.elim0) (by simp)
    fun t => t.elim0)

variable {wE wN}

/-- The projective norm of a sum along an orthonormal family is at most each bound for the
coefficients. -/
theorem projectiveNorm_le_of_orthonormal {r : ℕ} {e : Fin r → E}
    (he : ∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) = rowNorm w a) (m₀ : Fin r → N)
    {C : ℝ≥0} (hC : ∀ i, wN (m₀ i) ≤ C) : projectiveNorm wE wN (∑ i, e i ⊗ₜ[P] m₀ i) ≤ C :=
  projectiveNorm_le wE wN rfl fun i => by
    rw [valuation_eq_one_of_orthonormal wE he, one_mul]
    exact hC i

variable (hE : ∀ c, wE (algebraMap P E c) = w c) (hN : ∀ c, wN (algebraMap P N c) = w c)
  (hP : IsSphericallyComplete w) (hw : Function.Surjective w)

include hE hN hP hw in
/-- **The coefficient bound.** If `e` is orthonormal over `P`, then each coefficient `m₀ q` of
`∑ e i ⊗ m₀ i` has absolute value at most the projective norm of the sum. -/
theorem valuation_le_projectiveNorm {r : ℕ} {e : Fin r → E}
    (he : ∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) = rowNorm w a) (m₀ : Fin r → N)
    (q : Fin r) : wN (m₀ q) ≤ projectiveNorm wE wN (∑ i, e i ⊗ₜ[P] m₀ i) := by
  classical
  obtain ⟨m, y, n, hz⟩ := exists_eq_sum_tmul (∑ i, e i ⊗ₜ[P] m₀ i)
  refine le_csInf ⟨_, m, y, n, hz, fun t => Finset.le_sup (f := fun t => wE (y t) * wN (n t))
    (Finset.mem_univ t)⟩ ?_
  rintro C ⟨m, y, n, hz, hC⟩
  obtain ⟨r', e', f, hf, hfe, he', hs⟩ :=
    exists_orthonormal_extend (algebraMap P E) hE hP hw he (Finset.univ.image y)
  obtain ⟨ψ, hψ⟩ := exists_coordForm (linearIndependent_of_orthonormal wE he') (f q)
  have hy : ∀ t, w (ψ (y t)) ≤ wE (y t) := fun t => by
    obtain ⟨a, ha⟩ := hs (y t) (Finset.mem_image_of_mem y (Finset.mem_univ t))
    have hψa : ψ (y t) = a (f q) := by
      simp only [ha, ← Algebra.smul_def, map_sum, map_smul, hψ, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hψa, ha, he' a]
    exact valuation_le_rowNorm a (f q)
  have hcon := congrArg (fun z => TensorProduct.lid P N (ψ.rTensor N z)) hz
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← hfe, hψ, hf.eq_iff,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hcon
  rw [hcon]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [Algebra.smul_def, map_mul, hN]
  exact (mul_le_mul' (hy t) le_rfl).trans (hC t)

include hE hP hw in
/-- **Orthonormal sums.** Every element of `E ⊗[P] N` is a sum `∑ e i ⊗ m₀ i` along a family `e`
of `E` orthonormal over `P`. -/
theorem exists_orthonormal_eq_sum_tmul (z : E ⊗[P] N) :
    ∃ (r : ℕ) (e : Fin r → E) (m₀ : Fin r → N),
      (∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) = rowNorm w a) ∧
        z = ∑ i, e i ⊗ₜ[P] m₀ i := by
  classical
  obtain ⟨m, y, n, rfl⟩ := exists_eq_sum_tmul z
  obtain ⟨r, e, he, hs⟩ := exists_orthonormal_span (algebraMap P E) hE hP hw (Finset.univ.image y)
  choose A hA using fun t => hs (y t) (Finset.mem_image_of_mem y (Finset.mem_univ t))
  refine ⟨r, e, fun i => ∑ t, A t i • n t, he, ?_⟩
  simp only [hA, ← Algebra.smul_def, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul]
  exact Finset.sum_comm

include hE hN hP hw

/-- **Pure tensors.** The projective norm of `x ⊗ n` is `wE x * wN n`. -/
theorem projectiveNorm_tmul (x : E) (n : N) :
    projectiveNorm wE wN (x ⊗ₜ[P] n) = wE x * wN n := by
  refine le_antisymm (projectiveNorm_le wE wN (m := 1) (y := fun _ => x) (n := fun _ => n)
    (by rw [Fin.sum_univ_one]) fun _ => le_rfl) ?_
  by_cases hx : x = 0
  · simp [hx]
  have hx0 : wE x ≠ 0 := (Valuation.ne_zero_iff wE).2 hx
  obtain ⟨l, hl⟩ := hw (wE x)
  have hl0 : algebraMap P E l ≠ 0 := by
    rw [← (Valuation.ne_zero_iff wE), hE, hl]
    exact hx0
  set u := (algebraMap P E l)⁻¹ * x with hu_def
  have hu : ∀ a : Fin 1 → P, wE (∑ i, algebraMap P E (a i) * (fun _ => u) i) = rowNorm w a :=
    fun a => by
      rw [Fin.sum_univ_one, map_mul, hE, hu_def, map_mul, map_inv₀, hE, hl,
        inv_mul_cancel₀ hx0, mul_one]
      exact le_antisymm (valuation_le_rowNorm a 0)
        (rowNorm_le_iff.2 fun i => by rw [Subsingleton.elim i 0])
  have hxn : x ⊗ₜ[P] n = ∑ i : Fin 1, (fun _ => u) i ⊗ₜ[P] (fun _ => l • n) i := by
    rw [Fin.sum_univ_one, ← TensorProduct.smul_tmul, Algebra.smul_def, hu_def,
      mul_inv_cancel_left₀ hl0]
  have h := valuation_le_projectiveNorm hE hN hP hw hu (fun _ => l • n) 0
  rwa [← hxn, Algebra.smul_def, map_mul, hN, hl] at h

/-- **The ultrametric inequality** for the projective norm. -/
theorem projectiveNorm_add_le (z z' : E ⊗[P] N) :
    projectiveNorm wE wN (z + z') ≤ max (projectiveNorm wE wN z) (projectiveNorm wE wN z') := by
  obtain ⟨r, e, m₀, he, rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z
  obtain ⟨r', e', m₀', he', rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z'
  refine projectiveNorm_le wE wN (y := Fin.append e e') (n := Fin.append m₀ m₀')
    (by rw [Fin.sum_univ_add]; simp) fun t => ?_
  induction t using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left, valuation_eq_one_of_orthonormal wE he, one_mul]
    exact (valuation_le_projectiveNorm hE hN hP hw he m₀ i).trans (le_max_left _ _)
  | right i =>
    rw [Fin.append_right, Fin.append_right, valuation_eq_one_of_orthonormal wE he', one_mul]
    exact (valuation_le_projectiveNorm hE hN hP hw he' m₀' i).trans (le_max_right _ _)

/-- **Definiteness.** Only `0` has projective norm `0`. -/
theorem eq_zero_of_projectiveNorm_eq_zero {z : E ⊗[P] N} (hz : projectiveNorm wE wN z = 0) :
    z = 0 := by
  obtain ⟨r, e, m₀, he, rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z
  have hm : ∀ i, m₀ i = 0 := fun i => by
    have h := valuation_le_projectiveNorm hE hN hP hw he m₀ i
    rwa [hz, nonpos_iff_eq_zero, Valuation.zero_iff] at h
  simp [hm]

/-- **Submultiplicativity.** The projective norm of `z * z'` is at most the product of the
projective norms. -/
theorem projectiveNorm_mul_le (z z' : E ⊗[P] N) :
    projectiveNorm wE wN (z * z') ≤ projectiveNorm wE wN z * projectiveNorm wE wN z' := by
  obtain ⟨r, e, m₀, he, rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z
  obtain ⟨r', e', m₀', he', rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z'
  let g := (finProdFinEquiv (m := r) (n := r')).symm
  refine projectiveNorm_le wE wN (y := fun t => e (g t).1 * e' (g t).2)
    (n := fun t => m₀ (g t).1 * m₀' (g t).2) ?_ fun t => ?_
  · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    simp only [g, Equiv.symm_apply_apply, Algebra.TensorProduct.tmul_mul_tmul]
  · simp only [map_mul, valuation_eq_one_of_orthonormal wE he,
      valuation_eq_one_of_orthonormal wE he', one_mul]
    exact mul_le_mul' (valuation_le_projectiveNorm hE hN hP hw he m₀ _)
      (valuation_le_projectiveNorm hE hN hP hw he' m₀' _)

end Singularity.Spectrum
