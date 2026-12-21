/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicDisjoint
import Singularity.Flows.Proof.Action.GaussReduce
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.Spectrum.ProjectiveNorm

/-!
# Multiplicativity of the projective norm

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `(P, w)` be an algebraically closed spherically complete valued field whose
valuation takes every value in `ℝ≥0`, and let `(E, wE)` and `(N, wN)` be valued fields over `P`
whose valuations extend `w`. Then the projective norm on `E ⊗[P] N` is multiplicative, so it is a
valuation, `E ⊗[P] N` is a domain, and the projective norm extends to its field of fractions.

For the lower bound on `z * z'`, write `z = ∑ e i ⊗ m i` and `z' = ∑ e' j ⊗ m' j` along
orthonormal families and scale the coefficients so that the largest has absolute value `1`. Write
each `e i * e' j` along an orthonormal family `g`. The coefficients of `z * z'` along `g` are
bounded by its projective norm. If that norm were too small, then reducing to residue fields
would give `X * X' = 0` in `kE ⊗[kP] kN`, where `X = ∑ res (e i) ⊗ res (m i)` and `X'` is the
same for `z'`. The residues of an orthonormal family are independent over `kP`, so `X` and `X'`
are nonzero. Since `kP` is algebraically closed, `kE ⊗[kP] kN` is a domain, a contradiction.

## Main results

* `Singularity.Spectrum.linearIndependent_res`: the residues of an orthonormal family are
  linearly independent.
* `Singularity.Spectrum.projectiveNorm_mul`: the projective norm is multiplicative.
* `Singularity.Spectrum.tensorValuation`: the projective norm as a valuation.
* `Singularity.Spectrum.exists_field_valuation`: a valued field into which `E ⊗[P] N` maps, with
  the projective norm as the pulled back valuation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct Singularity.Model Singularity.LargeField

universe u

namespace Singularity.Spectrum

/-- **Nonzero sums of pure tensors.** If `e` is linearly independent and `m q ≠ 0`, then
`∑ e i ⊗ m i` is nonzero. -/
theorem sum_tmul_ne_zero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {r : ℕ} {e : Fin r → V} (he : LinearIndependent K e) (m : Fin r → W) {q : Fin r}
    (hq : m q ≠ 0) : ∑ i, e i ⊗ₜ[K] m i ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_coordForm he q
  intro h
  have h' := congrArg (fun z => TensorProduct.lid K W (ψ.rTensor W z)) h
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_zero] at h'
  exact hq h'

/-- **Expanding a product.** If each `e i * e' j` is `∑ c i j k • g k`, then the product of
`∑ e i ⊗ m i` and `∑ e' j ⊗ m' j` is `∑ g k ⊗ ∑ c i j k • (m i * m' j)`. -/
theorem sum_tmul_mul_sum_tmul {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {r r' r'' : ℕ} {e : Fin r → A} {e' : Fin r' → A} {g : Fin r'' → A}
    (c : Fin r → Fin r' → Fin r'' → K) (hc : ∀ i j, e i * e' j = ∑ k, c i j k • g k)
    (m : Fin r → B) (m' : Fin r' → B) :
    (∑ i, e i ⊗ₜ[K] m i) * ∑ j, e' j ⊗ₜ[K] m' j =
      ∑ k, g k ⊗ₜ[K] ∑ i, ∑ j, c i j k • (m i * m' j) := by
  simp only [Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, hc, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul, TensorProduct.tmul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

variable {P E N : Type u} [Field P] [Field E] [Field N] [Algebra P E] [Algebra P N]
  {w : Valuation P ℝ≥0} {wE : Valuation E ℝ≥0} {wN : Valuation N ℝ≥0}
  (hE : ∀ c, wE (algebraMap P E c) = w c) (hN : ∀ c, wN (algebraMap P N c) = w c)
  (hP : IsSphericallyComplete w) (hw : Function.Surjective w)

include hE in
/-- **Independent residues.** The residues of a family of `E` orthonormal over `P` are linearly
independent over the residue field of `P`, for an algebra structure that maps the residue of `c`
to the residue of its image in `E`. -/
theorem linearIndependent_res [Algebra (ResidueField w) (ResidueField wE)]
    (hr : ∀ c, algebraMap (ResidueField w) (ResidueField wE) (res w c) =
      res wE (algebraMap P E c))
    {r : ℕ} {e : Fin r → E} (he : ∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) =
      rowNorm w a) : LinearIndependent (ResidueField w) fun i => res wE (e i) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  choose a ha using fun i => exists_res_eq (g i)
  have he1 := valuation_eq_one_of_orthonormal wE he
  have hle : ∀ i, wE (algebraMap P E (a i) * e i) ≤ 1 := fun i => by
    rw [Valuation.map_mul, hE, he1, mul_one]
    exact (ha i).1
  have hres : res wE (∑ i, algebraMap P E (a i) * e i) = 0 := by
    rw [res_sum _ fun i _ => hle i]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hg
    rw [res_mul ((hE _).trans_le (ha i).1) (he1 i).le, ← hr (a i), (ha i).2,
      Algebra.smul_def]
  have hlt : rowNorm w a < 1 := by
    rw [← he a]
    exact (res_eq_zero_iff (Valuation.map_sum_le _ fun i _ => hle i)).1 hres
  rw [← (ha i).2]
  exact (res_eq_zero_iff (ha i).1).2 ((valuation_le_rowNorm a i).trans_lt hlt)

include hE hN hP hw

/-- The projective norm of a nonzero orthonormal sum is the absolute value of some coefficient. -/
theorem exists_valuation_eq_projectiveNorm {r : ℕ} {e : Fin r → E}
    (he : ∀ a : Fin r → P, wE (∑ i, algebraMap P E (a i) * e i) = rowNorm w a) (m₀ : Fin r → N)
    (hz : ∑ i, e i ⊗ₜ[P] m₀ i ≠ 0) :
    ∃ q, wN (m₀ q) = projectiveNorm wE wN (∑ i, e i ⊗ₜ[P] m₀ i) := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hz (by simp only [h, Finset.sum_empty])
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun i => wN (m₀ i)) hne
  exact ⟨q, le_antisymm (valuation_le_projectiveNorm hE hN hP hw he m₀ q)
    (projectiveNorm_le_of_orthonormal he m₀ fun i => hq i (Finset.mem_univ i))⟩

/-- **The lower bound.** Over an algebraically closed `P`, the projective norm of `z * z'` is at
least the product of the projective norms. -/
theorem le_projectiveNorm_mul [IsAlgClosed P] (z z' : E ⊗[P] N) :
    projectiveNorm wE wN z * projectiveNorm wE wN z' ≤ projectiveNorm wE wN (z * z') := by
  classical
  by_cases hz : z = 0
  · simp [hz, projectiveNorm_zero]
  by_cases hz' : z' = 0
  · simp [hz', projectiveNorm_zero]
  obtain ⟨r, e, m₀, he, rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z
  obtain ⟨r', e', m₀', he', rfl⟩ := exists_orthonormal_eq_sum_tmul hE hP hw (N := N) z'
  obtain ⟨q, hq⟩ := exists_valuation_eq_projectiveNorm hE hN hP hw he m₀ hz
  obtain ⟨q', hq'⟩ := exists_valuation_eq_projectiveNorm hE hN hP hw he' m₀' hz'
  have hρ : wN (m₀ q) ≠ 0 := fun h =>
    hz (eq_zero_of_projectiveNorm_eq_zero hE hN hP hw (hq.symm.trans h))
  have hρ' : wN (m₀' q') ≠ 0 := fun h =>
    hz' (eq_zero_of_projectiveNorm_eq_zero hE hN hP hw (hq'.symm.trans h))
  rw [← hq, ← hq']
  by_contra hlt
  rw [not_le] at hlt
  -- Write each product `e i * e' j` along an orthonormal family `g`.
  obtain ⟨r'', g, hg, hs⟩ := exists_orthonormal_span (algebraMap P E) hE hP hw
    (Finset.univ.image fun p : Fin r × Fin r' => e p.1 * e' p.2)
  choose A hA using fun i j =>
    hs (e i * e' j) (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have he1 := valuation_eq_one_of_orthonormal wE he
  have he1' := valuation_eq_one_of_orthonormal wE he'
  have hg1 := valuation_eq_one_of_orthonormal wE hg
  have hA1 : ∀ i j k, w (A i j k) ≤ 1 := fun i j k => by
    have h := valuation_le_rowNorm (w := w) (A i j) k
    rwa [← hg, ← hA i j, Valuation.map_mul, he1, he1', one_mul] at h
  have hexp := sum_tmul_mul_sum_tmul (e := e) (e' := e') (g := g) A
    (fun i j => by rw [hA i j]; simp only [Algebra.smul_def]) m₀ m₀'
  -- The coefficients along `g` are bounded by the projective norm of `z * z'`.
  have hM : ∀ k, wN (∑ i, ∑ j, A i j k • (m₀ i * m₀' j)) < wN (m₀ q) * wN (m₀' q') := by
    intro k
    refine (valuation_le_projectiveNorm hE hN hP hw hg
      (fun k => ∑ i, ∑ j, A i j k • (m₀ i * m₀' j)) k).trans_lt ?_
    rw [← hexp]
    exact hlt
  -- Scale the coefficients so that the largest has absolute value `1`.
  obtain ⟨l, hl⟩ := hw (wN (m₀ q))⁻¹
  obtain ⟨l', hl'⟩ := hw (wN (m₀' q'))⁻¹
  obtain ⟨μ, hμdef⟩ : ∃ μ : Fin r → N, ∀ i, μ i = algebraMap P N l * m₀ i := ⟨_, fun _ => rfl⟩
  obtain ⟨μ', hμdef'⟩ : ∃ μ' : Fin r' → N, ∀ j, μ' j = algebraMap P N l' * m₀' j :=
    ⟨_, fun _ => rfl⟩
  have hμ : ∀ i, wN (μ i) ≤ 1 := fun i => by
    rw [hμdef, Valuation.map_mul, hN, hl]
    exact (inv_mul_le_one₀ (pos_iff_ne_zero.2 hρ)).2
      ((valuation_le_projectiveNorm hE hN hP hw he m₀ i).trans hq.ge)
  have hμ' : ∀ j, wN (μ' j) ≤ 1 := fun j => by
    rw [hμdef', Valuation.map_mul, hN, hl']
    exact (inv_mul_le_one₀ (pos_iff_ne_zero.2 hρ')).2
      ((valuation_le_projectiveNorm hE hN hP hw he' m₀' j).trans hq'.ge)
  have hμq : wN (μ q) = 1 := by rw [hμdef, Valuation.map_mul, hN, hl, inv_mul_cancel₀ hρ]
  have hμq' : wN (μ' q') = 1 := by rw [hμdef', Valuation.map_mul, hN, hl', inv_mul_cancel₀ hρ']
  -- Pass to the residue fields.
  letI : Algebra (ResidueField w) (ResidueField wE) := (resMap (algebraMap P E) hE).toAlgebra
  letI : Algebra (ResidueField w) (ResidueField wN) := (resMap (algebraMap P N) hN).toAlgebra
  haveI : IsAlgClosed (ResidueField w) := isAlgClosed_residueField
  haveI : IsDomain (ResidueField wE ⊗[ResidueField w] ResidueField wN) :=
    Dimension.isDomain_tensorProduct_of_isAlgClosed
  have hrE : ∀ c, algebraMap (ResidueField w) (ResidueField wE) (res w c) =
      res wE (algebraMap P E c) := fun c => resMap_res _ hE c
  have hrN : ∀ c, algebraMap (ResidueField w) (ResidueField wN) (res w c) =
      res wN (algebraMap P N c) := fun c => resMap_res _ hN c
  have hcres : ∀ i j, res wE (e i) * res wE (e' j) = ∑ k, res w (A i j k) • res wE (g k) := by
    intro i j
    have hle : ∀ k ∈ Finset.univ, wE (algebraMap P E (A i j k) * g k) ≤ 1 := fun k _ => by
      rw [Valuation.map_mul, hE, hg1 k, mul_one]
      exact hA1 i j k
    rw [← res_mul (he1 i).le (he1' j).le, hA i j, res_sum _ hle]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [res_mul ((hE _).trans_le (hA1 i j k)) (hg1 k).le, ← hrE (A i j k), Algebra.smul_def]
  have hzero : ∀ k, ∑ i, ∑ j, res w (A i j k) • (res wN (μ i) * res wN (μ' j)) = 0 := by
    intro k
    have hle : ∀ i j, wN (algebraMap P N (A i j k) * (μ i * μ' j)) ≤ 1 := fun i j => by
      rw [Valuation.map_mul, Valuation.map_mul, hN]
      exact mul_le_one₀ (hA1 i j k) zero_le (mul_le_one₀ (hμ i) zero_le (hμ' j))
    have hsum : ∑ i, ∑ j, algebraMap P N (A i j k) * (μ i * μ' j) =
        algebraMap P N l * algebraMap P N l' * ∑ i, ∑ j, A i j k • (m₀ i * m₀' j) := by
      simp only [hμdef, hμdef', Finset.mul_sum, Algebra.smul_def]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hlt1 : wN (∑ i, ∑ j, algebraMap P N (A i j k) * (μ i * μ' j)) < 1 := by
      rw [hsum, Valuation.map_mul, Valuation.map_mul, hN, hN, hl, hl', ← mul_inv,
        inv_mul_lt_one₀ (mul_pos (pos_iff_ne_zero.2 hρ) (pos_iff_ne_zero.2 hρ'))]
      exact hM k
    have hle' : ∀ i ∈ Finset.univ, wN (∑ j, algebraMap P N (A i j k) * (μ i * μ' j)) ≤ 1 :=
      fun i _ => Valuation.map_sum_le _ fun j _ => hle i j
    have h0 := (res_eq_zero_iff (Valuation.map_sum_le _ hle')).2 hlt1
    rw [res_sum _ hle'] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [res_sum _ fun j _ => hle i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [res_mul ((hN _).trans_le (hA1 i j k))
        ((Valuation.map_mul _ _ _).trans_le (mul_le_one₀ (hμ i) zero_le (hμ' j))),
      res_mul (hμ i) (hμ' j), ← hrN (A i j k), Algebra.smul_def]
  -- The reductions of `z` and `z'` are nonzero, but their product is `0`.
  have hX := sum_tmul_ne_zero (linearIndependent_res hE hrE he) (fun i => res wN (μ i))
    (q := q) ((res_ne_zero_iff (hμ q)).2 hμq)
  have hX' := sum_tmul_ne_zero (linearIndependent_res hE hrE he') (fun j => res wN (μ' j))
    (q := q') ((res_ne_zero_iff (hμ' q')).2 hμq')
  refine mul_ne_zero hX hX' ?_
  rw [sum_tmul_mul_sum_tmul (fun i j k => res w (A i j k)) hcres]
  simp only [hzero, TensorProduct.tmul_zero, Finset.sum_const_zero]

/-- The projective norm of `1` is `1`. -/
theorem projectiveNorm_one : projectiveNorm wE wN (1 : E ⊗[P] N) = 1 := by
  rw [Algebra.TensorProduct.one_def, projectiveNorm_tmul hE hN hP hw, map_one, map_one, one_mul]

/-- **Multiplicativity.** Over an algebraically closed `P`, the projective norm of `z * z'` is the
product of the projective norms. -/
theorem projectiveNorm_mul [IsAlgClosed P] (z z' : E ⊗[P] N) :
    projectiveNorm wE wN (z * z') = projectiveNorm wE wN z * projectiveNorm wE wN z' :=
  le_antisymm (projectiveNorm_mul_le hE hN hP hw z z') (le_projectiveNorm_mul hE hN hP hw z z')

/-- **The tensor valuation.** Over an algebraically closed `P`, the projective norm is a valuation
on `E ⊗[P] N`. -/
noncomputable def tensorValuation [IsAlgClosed P] : Valuation (E ⊗[P] N) ℝ≥0 where
  toFun := projectiveNorm wE wN
  map_zero' := projectiveNorm_zero wE wN
  map_one' := projectiveNorm_one hE hN hP hw
  map_mul' := projectiveNorm_mul hE hN hP hw
  map_add_le_max' := projectiveNorm_add_le hE hN hP hw

/-- The tensor valuation is the projective norm. -/
theorem tensorValuation_apply [IsAlgClosed P] (z : E ⊗[P] N) :
    tensorValuation hE hN hP hw z = projectiveNorm wE wN z :=
  rfl

/-- Over an algebraically closed `P`, the tensor product `E ⊗[P] N` is a domain. -/
theorem isDomain_tensorProduct_of_isSphericallyComplete [IsAlgClosed P] :
    IsDomain (E ⊗[P] N) := by
  have h1 : (1 : E ⊗[P] N) ≠ 0 := fun h => by
    have h' := projectiveNorm_one hE hN hP hw (E := E) (N := N)
    rw [h, projectiveNorm_zero] at h'
    exact zero_ne_one h'
  haveI : Nontrivial (E ⊗[P] N) := ⟨⟨1, 0, h1⟩⟩
  haveI : NoZeroDivisors (E ⊗[P] N) := ⟨fun {a b} hab => by
    have h := congrArg (projectiveNorm wE wN) hab
    rw [projectiveNorm_mul hE hN hP hw, projectiveNorm_zero, mul_eq_zero] at h
    exact h.imp (eq_zero_of_projectiveNorm_eq_zero hE hN hP hw)
      (eq_zero_of_projectiveNorm_eq_zero hE hN hP hw)⟩
  exact NoZeroDivisors.to_isDomain _

/-- **The big extension.** Over an algebraically closed `P`, there are a valued field `(H, v)`
and a ring map `ψ : E ⊗[P] N → H` with `v (ψ z)` equal to the projective norm of `z`. -/
theorem exists_field_valuation [IsAlgClosed P] :
    ∃ (H : Type u) (_ : Field H) (v : Valuation H ℝ≥0) (ψ : E ⊗[P] N →+* H),
      ∀ z, v (ψ z) = projectiveNorm wE wN z := by
  haveI := isDomain_tensorProduct_of_isSphericallyComplete hE hN hP hw (E := E) (N := N)
  refine ⟨FractionRing (E ⊗[P] N), inferInstance,
    (tensorValuation hE hN hP hw).extendToLocalization (S := nonZeroDivisors (E ⊗[P] N))
      (fun s hs h => nonZeroDivisors.ne_zero hs (eq_zero_of_projectiveNorm_eq_zero hE hN hP hw
        (by rw [← tensorValuation_apply hE hN hP hw]; exact (Valuation.mem_supp_iff _ _).1 h))) _,
    algebraMap _ _, fun z => ?_⟩
  exact Valuation.extendToLocalization_apply_map_apply _ _ _ z

end Singularity.Spectrum
