/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.MonomialMax
import Singularity.Link.MonomialValuation
import Singularity.Link.ToricResolutionComponents

/-!
# Proposition 7.5.4(3): monomial seminorms on a regular toric chart

Let `τ = ⟨b_j, j ∈ t⟩` be a regular cone, `b` a basis of `ℤ^r`, and `ε` the dual basis. The local ring of `U_τ` at the generic point of the closed orbit is the localization of `k[S_τ]` at the prime `I_{τ,τ}`, with regular parameters `χ^{ε_j}`, `j ∈ t`. For weights `α_j ≥ 0` the monomial seminorm `|·|_α` in these parameters is the toric seminorm `|·|_n` of Proposition 7.5.4(1) at `n = ∑ α_j b_j` (`Singularity.Toric.monomialNorm_algebraMap_eq_toricNorm`). This is the computation behind the cells of Proposition 7.5.4(3) of Volume 10.

## The proof

* Every character is `χ^m = ∏_j (χ^{ε_j})^{⟨m, b_j⟩} χ^w` with `⟨w, b_j⟩ = 0` for `j ∈ t`, and `χ^w` is a unit (`Singularity.Toric.exists_single_eq_prod_mul`). The monomial `∏_j (χ^{ε_j})^{⟨m, b_j⟩}` has weight `∑ α_j ⟨m, b_j⟩ = ⟨m, n⟩`, so a function whose characters have weight at least `s` lies in the ideal `I_s` of Definition 7.2.1, and `|f|_α ≤ |f|_n`.
* Conversely, if `f ∈ I_s` in the local ring, then `f q ∈ I_s` in `k[S_τ]` for some `q ∉ I_{τ,τ}`. The seminorm `|·|_n` is multiplicative and ultrametric, `|χ^{ε_j}|_n = e^{-α_j}`, and `|q|_n = 1` since `q` has a character vanishing on `τ`. So `|f|_n = |f q|_n ≤ e^{-s}`, and `|f|_n ≤ |f|_α`.
-/

open scoped Matrix NNReal

universe u

namespace Singularity

namespace Toric

variable {k : Type u} [Field k] {r : ℕ} {τ : PointedCone ℝ (Fin r → ℝ)}
  {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}

variable (k) in
/-- The character `χ^{ε_l}` of the vector `ε_l` of the dual basis, in `k[S_τ]` for `τ = ⟨b_j, j ∈ t⟩`. -/
noncomputable def dualChar (hτ : τ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))))
    (l : Fin r) : toricRing k τ :=
  AddMonoidAlgebra.single (⟨dualVec b l, dualVec_mem hτ l⟩ : monoid τ) 1

variable (hτ : τ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))))
  {ι : Type*} [Fintype ι] {j : ι → Fin r}

include hτ in
theorem toReal_basis_mem {l : Fin r} (hl : l ∈ t) : toReal (b l) ∈ τ := by
  rw [hτ]
  exact Submodule.subset_span ⟨b l, ⟨l, hl, rfl⟩, rfl⟩

include hτ in
/-- For `α ≥ 0`, the vector `∑ α_i b_{j_i}` lies in `τ`. -/
theorem sum_smul_toReal_basis_mem (hjt : ∀ i, j i ∈ t) {α : ι → ℝ} (hα : 0 ≤ α) :
    ∑ i, α i • toReal (b (j i)) ∈ τ :=
  Submodule.sum_mem _ fun i _ => PointedCone.smul_mem τ (hα i) (toReal_basis_mem hτ (hjt i))

omit [Fintype ι] in
theorem dotProduct_sum_smul_toReal (s : Finset ι) (m : Fin r → ℤ) (α : ι → ℝ) :
    toReal m ⬝ᵥ ∑ i ∈ s, α i • toReal (b (j i)) = ∑ i ∈ s, α i * ((m ⬝ᵥ b (j i) : ℤ) : ℝ) := by
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, toReal_dotProduct, smul_eq_mul]

theorem dualVec_dotProduct_sum (hj : Function.Injective j) (α : ι → ℝ) (i : ι) :
    toReal (dualVec b (j i)) ⬝ᵥ ∑ i', α i' • toReal (b (j i')) = α i := by
  rw [dotProduct_sum_smul_toReal, Finset.sum_eq_single i]
  · rw [dualVec_dotProduct, Pi.single_eq_same, Int.cast_one, mul_one]
  · intro i' _ hi'
    rw [dualVec_dotProduct, Pi.single_eq_of_ne (hj.ne hi'), Int.cast_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

include hτ in
/-- For `m ∈ S_τ`, `χ^m = ∏_i (χ^{ε_{j_i}})^{⟨m, b_{j_i}⟩} χ^w` with `⟨w, b_l⟩ = 0` for `l ∈ t`, where `j` enumerates `t`. -/
theorem exists_single_eq_prod_mul (hj : Function.Injective j) (hjt : ∀ i, j i ∈ t)
    (htj : ∀ l ∈ t, ∃ i, j i = l) (m : monoid τ) :
    ∃ w : monoid τ, (∀ l ∈ t, (w : Fin r → ℤ) ⬝ᵥ b l = 0) ∧
      AddMonoidAlgebra.single m (1 : k) =
        (∏ i, dualChar k hτ (j i) ^ ((m : Fin r → ℤ) ⬝ᵥ b (j i)).toNat) *
          AddMonoidAlgebra.single w 1 := by
  classical
  set n : ι → ℕ := fun i => ((m : Fin r → ℤ) ⬝ᵥ b (j i)).toNat with hn_def
  have hn : ∀ i, (n i : ℤ) = (m : Fin r → ℤ) ⬝ᵥ b (j i) := fun i =>
    Int.toNat_of_nonneg ((mem_monoid_basis_iff hτ).1 m.2 (j i) (hjt i))
  set e : Fin r → ℤ := ∑ i, n i • dualVec b (j i) with he_def
  have he : ∀ l ∈ t, e ⬝ᵥ b l = (m : Fin r → ℤ) ⬝ᵥ b l := by
    intro l hl
    obtain ⟨i₀, rfl⟩ := htj l hl
    rw [he_def, sum_dotProduct, Finset.sum_eq_single i₀]
    · rw [smul_dotProduct, dualVec_dotProduct, Pi.single_eq_same, nsmul_one, hn]
    · intro i _ hi
      rw [smul_dotProduct, dualVec_dotProduct, Pi.single_eq_of_ne (hj.ne hi).symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hw : (m : Fin r → ℤ) - e ∈ monoid τ := by
    rw [mem_monoid_basis_iff hτ]
    intro l hl
    rw [sub_dotProduct, he l hl, sub_self]
  refine ⟨⟨_, hw⟩, fun l hl => ?_, ?_⟩
  · change ((m : Fin r → ℤ) - e) ⬝ᵥ b l = 0
    rw [sub_dotProduct, he l hl, sub_self]
  · simp only [dualChar, AddMonoidAlgebra.single_pow, one_pow]
    rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, AddMonoidAlgebra.single_mul_single,
      mul_one]
    congr 1
    refine Subtype.ext ?_
    rw [AddSubmonoid.coe_add, AddSubmonoid.coe_finsetSum]
    simp only [AddSubmonoidClass.coe_nsmul]
    change (m : Fin r → ℤ) = e + ((m : Fin r → ℤ) - e)
    rw [add_sub_cancel]

include hτ in
/-- A character `χ^w` with `⟨w, b_l⟩ = 0` for `l ∈ t` is a unit of `k[S_τ]`. -/
theorem isUnit_single_of_dotProduct_eq_zero {w : monoid τ}
    (hw : ∀ l ∈ t, (w : Fin r → ℤ) ⬝ᵥ b l = 0) :
    IsUnit (AddMonoidAlgebra.single w (1 : k)) := by
  have hneg : -(w : Fin r → ℤ) ∈ monoid τ := by
    rw [mem_monoid_basis_iff hτ]
    intro l hl
    rw [neg_dotProduct, hw l hl, neg_zero]
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (⟨_, hneg⟩ : monoid τ) 1) ?_
  rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  exact Subtype.ext (add_neg_cancel (w : Fin r → ℤ))

/-- `|χ^{ε_{j_i}}|_n = e^{-α_i}` for `n = ∑ α_i b_{j_i}`. -/
theorem toricNorm_dualChar (hj : Function.Injective j) (α : ι → ℝ) (i : ι) :
    toricNorm (∑ i', α i' • toReal (b (j i'))) (dualChar k hτ (j i)) = Real.exp (-α i) := by
  rw [dualChar, toricNorm_single _ _ one_ne_zero, weight]
  change Real.exp (-(toReal (dualVec b (j i)) ⬝ᵥ _)) = _
  rw [dualVec_dotProduct_sum hj]

/-- For `n ∈ τ`, a function outside the prime `I_{τ,τ}` has `|f|_n = 1`: one of its characters vanishes on `τ`. -/
theorem toricNorm_eq_one_of_notMem_orbitIdeal {n : Fin r → ℝ} (hn : n ∈ τ) {q : toricRing k τ}
    (hq : q ∉ orbitIdeal k τ τ) : toricNorm n q = 1 := by
  rw [mem_orbitIdeal_iff le_rfl] at hq
  push Not at hq
  obtain ⟨m, hm, h0⟩ := hq
  refine le_antisymm (toricNorm_le_one hn q) ?_
  have h := le_toricNorm n hm
  rwa [weight, h0 n hn, neg_zero, Real.exp_zero] at h

include hτ in
/-- The character `χ^m` lies in the ideal `I_s` of the parameters `χ^{ε_{j_i}}` with weights `α` for `s ≤ ⟨m, ∑ α_i b_{j_i}⟩`. -/
theorem single_mem_monomialIdeal_dualChar (hj : Function.Injective j) (hjt : ∀ i, j i ∈ t)
    (htj : ∀ l ∈ t, ∃ i, j i = l) (α : ι → ℝ) (m : monoid τ) {s : ℝ}
    (hs : s ≤ weight (∑ i, α i • toReal (b (j i))) m) :
    AddMonoidAlgebra.single m (1 : k) ∈
      Singularity.monomialIdeal (fun i => dualChar k hτ (j i)) α s := by
  obtain ⟨w, -, e⟩ := exists_single_eq_prod_mul (k := k) hτ hj hjt htj m
  rw [e]
  refine Ideal.mul_mem_right _ _ (Ideal.subset_span
    ⟨fun i => ((m : Fin r → ℤ) ⬝ᵥ b (j i)).toNat, ?_, rfl⟩)
  refine hs.trans (le_of_eq ?_)
  rw [weight, dotProduct_sum_smul_toReal, exponentWeight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_natCast, Int.toNat_of_nonneg ((mem_monoid_basis_iff hτ).1 m.2 (j i) (hjt i))]

include hτ in
/-- **The monomial seminorm on a regular chart.** Let `τ = ⟨b_l, l ∈ t⟩` with `b` a basis of `ℤ^r`, `j` an enumeration of `t`, and `P = I_{τ,τ}`. For weights `α ≥ 0`, the monomial seminorm `|·|_α` of the local ring `k[S_τ]_P` in the parameters `χ^{ε_{j_i}}` is the toric seminorm `|·|_n` at `n = ∑ α_i b_{j_i}` on `k[S_τ]`. -/
theorem monomialNorm_algebraMap_eq_toricNorm (hj : Function.Injective j) (hjt : ∀ i, j i ∈ t)
    (htj : ∀ l ∈ t, ∃ i, j i = l) (P : Ideal (toricRing k τ)) [P.IsPrime]
    (hP : P = orbitIdeal k τ τ) {α : ι → ℝ} (hα : 0 ≤ α) (g : toricRing k τ) :
    monomialNorm (fun i => algebraMap (toricRing k τ) (Localization.AtPrime P)
        (dualChar k hτ (j i))) α (algebraMap (toricRing k τ) (Localization.AtPrime P) g) =
      toricNorm (∑ i, α i • toReal (b (j i))) g := by
  classical
  set n := ∑ i, α i • toReal (b (j i)) with hn_def
  have hn : n ∈ τ := sum_smul_toReal_basis_mem hτ hjt hα
  have hmap : ∀ s : ℝ, (Singularity.monomialIdeal (fun i => dualChar k hτ (j i)) α s).map
      (algebraMap (toricRing k τ) (Localization.AtPrime P)) =
        Singularity.monomialIdeal (fun i => algebraMap (toricRing k τ) (Localization.AtPrime P)
          (dualChar k hτ (j i))) α s := fun s =>
    map_monomialIdeal (algebraMap (toricRing k τ) (Localization.AtPrime P)) _ α s
  apply le_antisymm
  · rcases eq_or_ne g 0 with rfl | hg
    · rw [map_zero, monomialNorm_zero, toricNorm_zero]
    obtain ⟨m₁, hm₁, hmin⟩ := g.coeff.support.exists_min_image (weight n)
      (Finsupp.support_nonempty_iff.2 (mt AddMonoidAlgebra.coeff_eq_zero.1 hg))
    rw [toricNorm_eq_of_min n hm₁ hmin]
    have hmem :
        g ∈ Singularity.monomialIdeal (fun i => dualChar k hτ (j i)) α (weight n m₁) := by
      rw [← AddMonoidAlgebra.sum_coeff_single g]
      refine Ideal.sum_mem _ fun m hm => ?_
      have e : AddMonoidAlgebra.single m (g.coeff m) =
          AddMonoidAlgebra.single 0 (g.coeff m) * AddMonoidAlgebra.single m 1 := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [e]
      exact Ideal.mul_mem_left _ _
        (single_mem_monomialIdeal_dualChar hτ hj hjt htj α m (hmin m hm))
    have h := Ideal.mem_map_of_mem (algebraMap (toricRing k τ) (Localization.AtPrime P)) hmem
    rw [hmap] at h
    exact monomialNorm_le_exp _ α (t := ⟨weight n m₁, weight_nonneg hn m₁⟩) h
  · have : Nonempty {s : ℝ≥0 // algebraMap (toricRing k τ) (Localization.AtPrime P) g ∈
        Singularity.monomialIdeal (fun i => algebraMap (toricRing k τ) (Localization.AtPrime P)
          (dualChar k hτ (j i))) α s} :=
      ⟨⟨0, by rw [NNReal.coe_zero]; exact mem_monomialIdeal_zero _ α _⟩⟩
    rw [monomialNorm]
    refine le_ciInf fun s => ?_
    obtain ⟨s, hs⟩ := s
    rw [← hmap] at hs
    obtain ⟨⟨a, q⟩, hq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)).1 hs
    rw [← map_mul] at hq
    have e : g * q = a :=
      IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors hq
    have hv : toricNorm n (a : toricRing k τ) ≤ Real.exp (-(s : ℝ)) :=
      apply_le_exp_of_mem_monomialIdeal (toricSeminorm k τ n) (fun x y => toricNorm_add_le n x y)
        (toricNorm_le_one hn) (fun i => (toricNorm_dualChar hτ hj α i).le) a.2
    have hq1 : toricNorm n (q : toricRing k τ) = 1 :=
      toricNorm_eq_one_of_notMem_orbitIdeal hn (by rw [← hP]; exact q.2)
    rw [← e, toricNorm_mul, hq1, mul_one] at hv
    exact hv

end Toric

end Singularity
