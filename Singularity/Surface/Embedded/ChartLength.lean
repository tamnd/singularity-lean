/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.Delta
import Singularity.Surface.Embedded.ContactDrop
import Singularity.Algebra.QuadraticTransform

/-!
# The chart facts of Lemma 3.1.7 on the chart ring

Handbook: Volume 4, Lemma 3.1.7, parts 2, 3 and 5.

Let `R` be a regular local ring of dimension `2` with `𝔪 = (u, v)`, and let `f ∈ 𝔪^m` with
`f ∉ (u) + 𝔪^(m+1)`. This says that `f` has order `m` and that `u` is transversal to `C = V(f)`:
in `f = ∑ a_ij u^i v^j` the coefficient `a_0m` is a unit. Let `B = R[𝔪/u]` be the chart of the
blowup, `t = v/u`, `f' = f/u^m` the strict transform, `O' = B/(f')` and `O = R/(f)`.

The file proves the chart facts of Lemma 3.1.7 from the chart lemmas, with no hypothesis on `O'`.

* `O'` is spanned over `R` by `1, t, ..., t^(m-1)` (part 2).
* The map `R → O'` has kernel `(f)`, so `O ⊆ O'` (part 2).
* `u` is a nonzerodivisor on `O'` (part 2).
* `O'/uO' ≅ κ[T]/(f_m(1, T))` has length `m` over `R` (part 3).
* `u^(m-1) O' = 𝔪^(m-1) O` (part 3).
* `ℓ_R(O'/O) = m(m-1)/2` (part 3).
* For every `R`-module `M` that contains `O'`, `ℓ(M/O) = m(m-1)/2 + ℓ(M/O')` (part 5, in a
  module form).

## Main results

* `Singularity.Algebra.chartCurve_span_pow_eq_top`: part 2, the span.
* `Singularity.Algebra.algebraMap_chartCurve_eq_zero_iff`: part 2, the kernel of `R → O'`.
* `Singularity.Algebra.isSMulRegular_chartCurve`: part 2, `u` is a nonzerodivisor on `O'`.
* `Singularity.Algebra.length_chartCurve_quotient_smul`: part 3, `ℓ(O'/uO') = m`.
* `Singularity.Algebra.pow_smul_top_chartCurve_eq_map`: part 3, `u^(m-1) O' = 𝔪^(m-1) O`.
* `Singularity.Algebra.length_chartCurve_quotient_range`: part 3, `ℓ(O'/O) = m(m-1)/2`.
* `Singularity.Algebra.length_quotient_map_chartCurve`: part 5, in a module form.
* `Singularity.Algebra.blowupCurve_chart_lengths`: part 3 as the book states it, for `𝔪 = (u, v)`
  and `dim R = 2`: `ℓ(O'/uO') = m`, the kernel of `R → O'` is `(f)` and `ℓ(O'/O) = m(m-1)/2`.
* `Singularity.Algebra.blowupCurve_chart_length_eq_choose_add`: part 5, in a module form, for
  `𝔪 = (u, v)` and `dim R = 2`.

## What is not proved

The lengths are over `R`. Since `R → O` is surjective, they are also the lengths over `O`. The
inclusion `O' ⊆ Õ` of part 2 is not proved here. In part 5 the module `M` is any `R`-module that
contains `O'`. The decomposition `ℓ(Õ/O') = ∑_Q δ_Q(C')` over the points `Q` of `C'` over `P` is
not proved, so the right side has `ℓ(M/O')` in place of this sum.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing Ideal
open scoped Pointwise

variable {R : Type u} [CommRing R]

section Dehomogenize

/-- The polynomial `F(1, T)` over `R` of a polynomial `F` in two variables: the sum of
`a_s T^(s 1)` over the monomials `s` of `F`. -/
noncomputable def chartPolynomial (P : MvPolynomial (Fin (1 + 1)) R) : Polynomial R :=
  ∑ s ∈ P.support, Polynomial.C (P.coeff s) * Polynomial.X ^ (s 1)

private theorem sum_eq_of_mem_support {a : ℕ} {P : MvPolynomial (Fin (1 + 1)) R}
    (hP : P.IsHomogeneous a) {s : Fin (1 + 1) →₀ ℕ} (hs : s ∈ P.support) : s 0 + s 1 = a := by
  have hs' := Finset.mem_finsuppAntidiag.mp
    (mem_finsuppAntidiag_of_coeff_ne_zero hP (MvPolynomial.mem_support_iff.mp hs))
  rw [Fin.sum_univ_two] at hs'
  exact hs'.1

private theorem eq_single_of_eq_zero {a : ℕ} {s : Fin (1 + 1) →₀ ℕ} (hs : s 0 + s 1 = a)
    (h0 : s 0 = 0) : s = Finsupp.single 1 a :=
  Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp; omega⟩)

theorem natDegree_chartPolynomial_le {a : ℕ} {P : MvPolynomial (Fin (1 + 1)) R}
    (hP : P.IsHomogeneous a) : (chartPolynomial P).natDegree ≤ a := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  have := sum_eq_of_mem_support hP hs
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_chartPolynomial_self {a : ℕ} {P : MvPolynomial (Fin (1 + 1)) R}
    (hP : P.IsHomogeneous a) : (chartPolynomial P).coeff a = P.coeff (Finsupp.single 1 a) := by
  rw [chartPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Finsupp.single 1 a)]
  · simp
  · intro s hs hne
    rw [ite_eq_right_iff]
    intro has
    have := sum_eq_of_mem_support hP hs
    exact absurd (eq_single_of_eq_zero this (by omega)) hne
  · intro hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, ite_self]

variable [IsRegularLocalRing R]

/-- If `f = P(u, v)` with `P` homogeneous of degree `a` and `f ∉ (u) + 𝔪^(a+1)`, then the
coefficient `a_0a` of `v^a` in `P` is a unit. -/
theorem coeff_single_notMem_maximalIdeal {x : R} {y : Fin 1 → R} {a : ℕ} {f : R}
    {P : MvPolynomial (Fin (1 + 1)) R} (hP : P.IsHomogeneous a)
    (hPf : MvPolynomial.aeval (Fin.cons x y : Fin (1 + 1) → R) P = f)
    (hy : y 0 ∈ maximalIdeal R) (ht : f ∉ span {x} ⊔ maximalIdeal R ^ (a + 1)) :
    P.coeff (Finsupp.single 1 a) ∉ maximalIdeal R := by
  intro hc
  apply ht
  rw [← hPf, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Ideal.sum_mem _ fun s hs => ?_
  have hsa := sum_eq_of_mem_support hP hs
  rw [Fin.prod_univ_two, Algebra.algebraMap_self, RingHom.id_apply,
    show (Fin.cons x y : Fin (1 + 1) → R) 0 = x from rfl,
    show (Fin.cons x y : Fin (1 + 1) → R) 1 = y 0 from rfl]
  by_cases h0 : s 0 = 0
  · apply Ideal.mem_sup_right
    have hs1 := eq_single_of_eq_zero hsa h0
    rw [h0, pow_zero, one_mul, show s 1 = a by omega, hs1, pow_succ']
    exact Ideal.mul_mem_mul hc (Ideal.pow_mem_pow hy a)
  · apply Ideal.mem_sup_left
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self x) _ (Nat.pos_of_ne_zero h0)))

end Dehomogenize

variable [IsRegularLocalRing R]

section Chart

variable {x : R} {y : Fin 1 → R}

theorem algebraMap_x_mul_quadraticChartY
    (hg : maximalIdeal R = span (Set.range (Fin.cons x y : Fin (1 + 1) → R))) :
    algebraMap R (blowupChart R x) x * quadraticChartY hg =
      algebraMap R (blowupChart R x) (y 0) := by
  apply Subtype.ext
  show algebraMap R (Localization.Away x) x *
    (algebraMap R (Localization.Away x) (y 0) * IsLocalization.Away.invSelf x) =
      algebraMap R (Localization.Away x) (y 0)
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

/-- The ring `O' = B/(f')` of the strict transform of `C = V(f)` in the chart `B = R[𝔪/x]`, with
`f' = f/x^n`. -/
abbrev chartCurve (x : R) (n : ℕ) {f : R} (hf : f ∈ maximalIdeal R ^ n) : Type u :=
  blowupChart R x ⧸ span {quadraticStrictTransform x n hf}

/-- The image of `r ∈ R` in `O'` is the image of `r` in `B`. -/
theorem algebraMap_chartCurve_apply {n : ℕ} {f : R} (hf : f ∈ maximalIdeal R ^ n) (r : R) :
    algebraMap R (chartCurve x n hf) r =
      Ideal.Quotient.mk _ (algebraMap R (blowupChart R x) r) := rfl

/-- The action of `r ∈ R` on `O'` is the multiplication by the image of `r` in `B`. -/
theorem smul_chartCurve_mk {n : ℕ} {f : R} (hf : f ∈ maximalIdeal R ^ n) (r : R)
    (b : blowupChart R x) :
    r • (Ideal.Quotient.mk (span {quadraticStrictTransform x n hf}) b : chartCurve x n hf) =
      Ideal.Quotient.mk _ (algebraMap R (blowupChart R x) r * b) := by
  rw [← Algebra.smul_def]
  first
  | rfl
  | exact (map_smul (Ideal.Quotient.mkₐ R (span {quadraticStrictTransform x n hf})) r b).symm

theorem notMem_span_of_notMem_sup {f : R} {n : ℕ}
    (ht : f ∉ span {x} ⊔ maximalIdeal R ^ (n + 1)) : f ∉ span {x} :=
  fun h => ht (Ideal.mem_sup_left h)

theorem notMem_pow_of_notMem_sup {f : R} {n : ℕ}
    (ht : f ∉ span {x} ⊔ maximalIdeal R ^ (n + 1)) : f ∉ maximalIdeal R ^ (n + 1) :=
  fun h => ht (Ideal.mem_sup_right h)

variable (hd : ringKrullDim R = (1 + 1 : ℕ))
  (hg : maximalIdeal R = span (Set.range (Fin.cons x y : Fin (1 + 1) → R)))
include hd hg

/-- If `f ∈ 𝔪^n` and `f ∉ (x) + 𝔪^(n+1)`, then `f' = G(t)` for a polynomial `G` over `R` of
degree at most `n` whose coefficient of `T^n` is a unit. -/
theorem exists_quadraticStrictTransform_eq_aeval {n : ℕ} {f : R} (hf : f ∈ maximalIdeal R ^ n)
    (ht : f ∉ span {x} ⊔ maximalIdeal R ^ (n + 1)) :
    ∃ G : Polynomial R, G.natDegree ≤ n ∧ IsUnit (G.coeff n) ∧
      quadraticStrictTransform x n hf = Polynomial.aeval (quadraticChartY hg) G := by
  obtain ⟨P, hP, hPf⟩ := exists_isHomogeneous_aeval_eq hg hf
  refine ⟨chartPolynomial P, natDegree_chartPolynomial_le hP, ?_, ?_⟩
  · rw [coeff_chartPolynomial_self hP, ← IsLocalRing.notMem_maximalIdeal]
    exact coeff_single_notMem_maximalIdeal hP hPf (mem_maximalIdeal_of_span_fin_cons hg 0) ht
  · rw [quadraticStrictTransform_eq_sum hd hg hf hP hPf, chartPolynomial, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]

/-- The map `B → κ[T]` composed with the evaluation at `t` is the reduction of the coefficients. -/
theorem quadraticChartResidue_aeval (G : Polynomial R) :
    quadraticChartResidue hd hg (Polynomial.aeval (quadraticChartY hg) G) =
      G.map (residue R) := by
  have h : (quadraticChartResidue hd hg).comp
      (Polynomial.aeval (quadraticChartY hg)).toRingHom = Polynomial.mapRingHom (residue R) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact quadraticChartResidue_algebraMap hd hg c
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, Polynomial.coe_mapRingHom, Polynomial.map_X]
      exact quadraticChartResidue_Y hd hg
  exact congrArg (fun φ => φ G) h

variable {n : ℕ} {f : R} (hf : f ∈ maximalIdeal R ^ n)
  (ht : f ∉ span {x} ⊔ maximalIdeal R ^ (n + 1))
include hf ht

/-- **Volume 4, Lemma 3.1.7, part 2, the span.** The ring `O' = B/(f')` is spanned over `R` by
`1, t, ..., t^(n-1)`. -/
theorem chartCurve_span_pow_eq_top (hn : n ≠ 0) :
    Submodule.span R (Set.range fun i : Fin n =>
      Ideal.Quotient.mkₐ R (span {quadraticStrictTransform x n hf}) (quadraticChartY hg ^ (i : ℕ)))
      = ⊤ := by
  obtain ⟨G, hGdeg, hGu, hG⟩ := exists_quadraticStrictTransform_eq_aeval hd hg hf ht
  set π := Ideal.Quotient.mkₐ R (span {quadraticStrictTransform x n hf})
  set t := quadraticChartY hg
  set S := Submodule.span R (Set.range fun i : Fin n => π (t ^ (i : ℕ)))
  have hmem : ∀ i < n, π (t ^ i) ∈ S := fun i hi =>
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have htn : π (t ^ n) ∈ S := by
    have h0 : π (Polynomial.aeval t G) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← hG]
      exact Ideal.mem_span_singleton_self _
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hGdeg), Finset.sum_range_succ,
      map_add, map_sum, map_smul] at h0
    have h1 : G.coeff n • π (t ^ n) ∈ S := by
      rw [← neg_eq_of_add_eq_zero_right h0]
      refine S.neg_mem (S.sum_mem fun i hi => ?_)
      rw [map_smul]
      exact S.smul_mem _ (hmem i (Finset.mem_range.mp hi))
    have h2 : π (t ^ n) = (↑hGu.unit⁻¹ : R) • (G.coeff n • π (t ^ n)) := by
      rw [smul_smul, IsUnit.val_inv_mul, one_smul]
    rw [h2]
    exact S.smul_mem _ h1
  have hmul : ∀ z ∈ S, z * π t ∈ S := by
    intro z hz
    refine Submodule.span_induction (fun z hz => ?_) ?_ (fun a b _ _ ha hb => ?_)
      (fun r a _ ha => ?_) hz
    · obtain ⟨i, rfl⟩ := hz
      rw [← map_mul, ← pow_succ]
      rcases Nat.lt_or_ge ((i : ℕ) + 1) n with h | h
      · exact hmem _ h
      · rw [show (i : ℕ) + 1 = n by omega]
        exact htn
    · rw [zero_mul]
      exact S.zero_mem
    · rw [add_mul]
      exact S.add_mem ha hb
    · rw [smul_mul_assoc]
      exact S.smul_mem r ha
  have hX : ∀ hy : ∀ i, y i ∈ maximalIdeal R,
      blowupChartAeval x hy (MvPolynomial.X 0) = t := fun hy => by
    rw [blowupChartAeval, MvPolynomial.aeval_X]
    rfl
  rw [eq_top_iff]
  intro z _
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ z
  obtain ⟨F, rfl⟩ := blowupChartAeval_surjective hg b
  refine MvPolynomial.induction_on
    (motive := fun F => π (blowupChartAeval x (mem_maximalIdeal_of_span_fin_cons hg) F) ∈ S) F
    (fun r => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · rw [MvPolynomial.algHom_C, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    have h1 := hmem 0 (Nat.pos_of_ne_zero hn)
    rw [pow_zero, map_one] at h1
    exact S.smul_mem r h1
  · rw [map_add, map_add]
    exact S.add_mem hp hq
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [map_mul, map_mul, hX]
    exact hmul _ hp

/-- **Volume 4, Lemma 3.1.7, part 2, `O ⊆ O'`.** The kernel of `R → O'` is `(f)`. -/
theorem algebraMap_chartCurve_eq_zero_iff (r : R) :
    algebraMap R (chartCurve x n hf) r = 0 ↔ r ∈ span {f} := by
  have := isDomain_of_isRegularLocalRing R
  have hx0 := x_ne_zero_of_span hd hg
  have hx := x_mem_maximalIdeal_of_span_fin_cons hg
  rw [algebraMap_chartCurve_apply hf, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨k, c, hc, hbc⟩ := (mem_blowupChart_iff hx).mp b.2
    have hf' := congrArg Subtype.val (algebraMap_eq_pow_mul_quadraticStrictTransform x n hf)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap] at hf'
    have hb' := congrArg Subtype.val hb
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at hb'
    have key : algebraMap R (Localization.Away x) (r * x ^ (n + k)) =
        algebraMap R (Localization.Away x) (f * c) := by
      rw [map_mul, map_mul, map_pow, ← hb', hf', ← hbc, pow_add]
      ring
    have key' := algebraMap_away_injective hx0 key
    have hprime : Prime x := by
      have hq := (quotient_span_singleton hx (x_notMem_maximalIdeal_sq_of_span hd hg)).1
      have := isDomain_of_isRegularLocalRing (R ⧸ span {x})
      exact (Ideal.span_singleton_prime hx0).mp
        ((Ideal.Quotient.isDomain_iff_prime _).mp this)
    have hfx : ¬ x ∣ f := fun h => notMem_span_of_notMem_sup ht (Ideal.mem_span_singleton.mpr h)
    obtain ⟨c', rfl⟩ := hprime.pow_dvd_of_dvd_mul_left (n + k) hfx ⟨r, by rw [← key']; ring⟩
    have : r = f * c' := mul_right_cancel₀ (pow_ne_zero (n + k) hx0) (by rw [key']; ring)
    exact Ideal.mem_span_singleton.mpr ⟨c', this⟩
  · intro hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, algebraMap_eq_pow_mul_quadraticStrictTransform x n hf]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Volume 4, Lemma 3.1.7, part 2, `u` is a nonzerodivisor on `O'`.** -/
theorem isSMulRegular_chartCurve : IsSMulRegular (chartCurve x n hf) x := by
  have := isDomain_quadraticChart hd hg
  have hprime := span_x_isPrime hd hg
  have hnot := quadraticStrictTransform_notMem_span hd hg hf (notMem_pow_of_notMem_sup ht)
  intro z₁ z₂ h
  obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  have h' : x • (Ideal.Quotient.mk (span {quadraticStrictTransform x n hf}) b₁ :
      chartCurve x n hf) = x • Ideal.Quotient.mk _ b₂ := h
  rw [smul_chartCurve_mk hf, smul_chartCurve_mk hf, Ideal.Quotient.eq] at h'
  rw [Ideal.Quotient.eq]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h'
  have hcx : c * quadraticStrictTransform x n hf ∈ span {algebraMap R (blowupChart R x) x} :=
    hc ▸ Ideal.mem_span_singleton'.mpr ⟨b₁ - b₂, by ring⟩
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp
    ((hprime.mem_or_mem hcx).resolve_right hnot)
  refine Ideal.mem_span_singleton'.mpr ⟨d, ?_⟩
  apply mul_left_cancel₀ (algebraMap_x_ne_zero hd hg)
  rw [mul_sub, ← hc]
  ring

/-- **Volume 4, Lemma 3.1.7, part 3, `ℓ(O'/uO') = m`.** The quotient `O'/xO'` is
`κ[T]/(f_n(1, T))`, and the polynomial `f_n(1, T)` has degree `n`. -/
theorem length_chartCurve_quotient_smul :
    Module.length R (chartCurve x n hf ⧸ (x • (⊤ : Submodule R (chartCurve x n hf)))) = n := by
  obtain ⟨G, hGdeg, hGu, hG⟩ := exists_quadraticStrictTransform_eq_aeval hd hg hf ht
  set ψ := quadraticChartResidue hd hg
  set f' := quadraticStrictTransform x n hf
  set g := ψ f' with hg_def
  have hgG : g = G.map (residue R) := by
    rw [hg_def, hG]
    exact quadraticChartResidue_aeval hd hg G
  have hgdeg : g.natDegree ≤ n := hgG ▸ (Polynomial.natDegree_map_le).trans hGdeg
  have hgn : g.coeff n ≠ 0 := by
    rw [hgG, Polynomial.coeff_map]
    exact ((residue R).isUnit_map hGu).ne_zero
  let φ : blowupChart R x →ₐ[R] AdjoinRoot g :=
    { toRingHom := (AdjoinRoot.mk g).comp ψ
      commutes' := fun r => by
        show AdjoinRoot.mk g (ψ (algebraMap R (blowupChart R x) r)) = _
        rw [quadraticChartResidue_algebraMap hd hg]
        rfl }
  have hφ : ∀ b, φ b = AdjoinRoot.mk g (ψ b) := fun _ => rfl
  have hφf : ∀ a ∈ span {f'}, φ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h0 : φ f' = 0 := AdjoinRoot.mk_self
    rw [map_mul, h0, mul_zero]
  let φ' := Ideal.Quotient.liftₐ (span {f'}) φ hφf
  have hφ' : ∀ b, φ' (Ideal.Quotient.mk _ b) = AdjoinRoot.mk g (ψ b) := fun _ => rfl
  have hsurj : Function.Surjective φ'.toLinearMap := by
    intro w
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
    obtain ⟨b, rfl⟩ := quadraticChartResidue_surjective hd hg p
    exact ⟨Ideal.Quotient.mk _ b, hφ' b⟩
  have hker : LinearMap.ker φ'.toLinearMap = x • (⊤ : Submodule R (chartCurve x n hf)) := by
    ext z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, hφ', AdjoinRoot.mk_eq_zero,
      ← Ideal.mem_span_singleton, ← mem_span_pair_iff_quadraticChartResidue hd hg,
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hb
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hb
      refine ⟨Ideal.Quotient.mk _ c, Submodule.mem_top, ?_⟩
      rw [smul_chartCurve_mk hf, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.mpr ⟨-d, by ring⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [smul_chartCurve_mk hf, Ideal.Quotient.eq] at hw
      obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp hw
      refine Ideal.mem_span_pair.mpr ⟨c, -d, ?_⟩
      change c * _ + -d * quadraticStrictTransform x n hf = b
      linear_combination -hd'
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)
  rw [e.length_eq]
  exact blowupCurve_length_adjoinRoot (k := ResidueField R) IsLocalRing.residue_surjective
    hgdeg hgn

/-- **Volume 4, Lemma 3.1.7, part 3, `u^(m-1) O' = 𝔪^(m-1) O`.** -/
theorem pow_smul_top_chartCurve_eq_map (hn : n ≠ 0) :
    x ^ (n - 1) • (⊤ : Submodule R (chartCurve x n hf)) =
      Submodule.map (Algebra.linearMap R (chartCurve x n hf)) (maximalIdeal R ^ (n - 1)) := by
  have hx := x_mem_maximalIdeal_of_span_fin_cons hg
  have hy := mem_maximalIdeal_of_span_fin_cons hg 0
  set π := Ideal.Quotient.mkₐ R (span {quadraticStrictTransform x n hf})
  set T := Submodule.map (Algebra.linearMap R (chartCurve x n hf)) (maximalIdeal R ^ (n - 1))
  apply le_antisymm
  · intro z hz
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    have hw : w ∈ Submodule.span R (Set.range fun i : Fin n => π (quadraticChartY hg ^ (i : ℕ))) :=
      by rw [chartCurve_span_pow_eq_top hd hg hf ht hn]; exact Submodule.mem_top
    refine Submodule.span_induction (fun z hz => ?_) ?_ (fun a b _ _ ha hb => ?_)
      (fun r a _ ha => ?_) hw
    · obtain ⟨i, rfl⟩ := hz
      have hi := i.isLt
      refine ⟨x ^ (n - 1 - i) * y 0 ^ (i : ℕ), ?_, ?_⟩
      · have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (n - 1 - i))
          (Ideal.pow_mem_pow hy (i : ℕ))
        rwa [← pow_add, show n - 1 - i + i = n - 1 by omega] at h
      · have hB : algebraMap R (blowupChart R x) (x ^ (n - 1 - i) * y 0 ^ (i : ℕ)) =
            algebraMap R (blowupChart R x) (x ^ (n - 1)) * quadraticChartY hg ^ (i : ℕ) := by
          rw [map_mul, map_pow, map_pow, map_pow, ← algebraMap_x_mul_quadraticChartY hg, mul_pow,
            ← mul_assoc, ← pow_add, show n - 1 - i + i = n - 1 by omega]
        change algebraMap R (chartCurve x n hf) _ = x ^ (n - 1) •
          Ideal.Quotient.mk (span {quadraticStrictTransform x n hf}) (quadraticChartY hg ^ (i : ℕ))
        rw [smul_chartCurve_mk hf, algebraMap_chartCurve_apply hf, hB]
    · rw [smul_zero]
      exact T.zero_mem
    · rw [smul_add]
      exact T.add_mem ha hb
    · rw [smul_comm]
      exact T.smul_mem r ha
  · rintro z ⟨r, hr, rfl⟩
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨Ideal.Quotient.mk _ (quadraticStrictTransform x (n - 1) hr), Submodule.mem_top, ?_⟩
    rw [Algebra.linearMap_apply, smul_chartCurve_mk hf, algebraMap_chartCurve_apply hf, map_pow,
      ← algebraMap_eq_pow_mul_quadraticStrictTransform x (n - 1) hr]

/-- The image of `r ∈ R` lies in `u^(m-1) O'` if and only if `r ∈ 𝔪^(m-1)`. -/
theorem algebraMap_mem_pow_smul_top_iff (hn : n ≠ 0) (r : R) :
    algebraMap R (chartCurve x n hf) r ∈ x ^ (n - 1) • (⊤ : Submodule R (chartCurve x n hf)) ↔
      r ∈ maximalIdeal R ^ (n - 1) := by
  rw [pow_smul_top_chartCurve_eq_map hd hg hf ht hn]
  constructor
  · rintro ⟨s, hs, hsr⟩
    rw [Algebra.linearMap_apply] at hsr
    have h0 : algebraMap R (chartCurve x n hf) (r - s) = 0 := by rw [map_sub, hsr, sub_self]
    have h1 := (algebraMap_chartCurve_eq_zero_iff hd hg hf ht _).mp h0
    have h2 : r - s ∈ maximalIdeal R ^ (n - 1) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_le_pow_right (Nat.sub_le n 1) hf) h1
    simpa using Ideal.add_mem _ h2 hs
  · intro hr
    exact ⟨r, hr, rfl⟩

/-- **Volume 4, Lemma 3.1.7, part 3, `ℓ(O'/O) = m(m-1)/2`.** Here `O` is the image of `R` in
`O'`, which is `R/(f)`. -/
theorem length_chartCurve_quotient_range (hn : n ≠ 0) :
    Module.length R (chartCurve x n hf ⧸
      LinearMap.range (Algebra.linearMap R (chartCurve x n hf))) = n.choose 2 := by
  have hR : ringKrullDim R = 2 := by
    rw [hd]
    first
    | rfl
    | norm_num
  set O' := chartCurve x n hf
  set N := LinearMap.range (Algebra.linearMap R O')
  set L := x ^ (n - 1) • (⊤ : Submodule R O')
  have hN : L ≤ N :=
    (pow_smul_top_chartCurve_eq_map hd hg hf ht hn).trans_le LinearMap.map_le_range
  let π₂ : R →ₗ[R] N ⧸ L.comap N.subtype :=
    (L.comap N.subtype).mkQ ∘ₗ (Algebra.linearMap R O').rangeRestrict
  have hs : Function.Surjective π₂ :=
    (Submodule.mkQ_surjective _).comp (LinearMap.surjective_rangeRestrict _)
  have hker : LinearMap.ker π₂ = maximalIdeal R ^ (n - 1) := by
    ext r
    rw [LinearMap.mem_ker]
    show (Submodule.Quotient.mk ((Algebra.linearMap R O').rangeRestrict r) :
      N ⧸ L.comap N.subtype) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact algebraMap_mem_pow_smul_top_iff hd hg hf ht hn r
  let e : (N ⧸ L.comap N.subtype) ≃ₗ[R] R ⧸ maximalIdeal R ^ (n - 1) :=
    ((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (LinearMap.quotKerEquivOfSurjective π₂ hs)).symm
  exact blowupCurve_length_quotient_eq_choose hR (isSMulRegular_chartCurve hd hg hf ht)
    (length_chartCurve_quotient_smul hd hg hf ht) N hN e

/-- **Volume 4, Lemma 3.1.7, part 5, in a module form.** Let `M` be an `R`-module that contains
`O'`, through an injective map `ι`. Then `ℓ(M/O) = m(m-1)/2 + ℓ(M/O')`. With `M = Õ`, this is
`δ_P(C) = m(m-1)/2 + ℓ(Õ/O')`. -/
theorem length_quotient_map_chartCurve (hn : n ≠ 0) {M : Type*} [AddCommGroup M] [Module R M]
    (ι : chartCurve x n hf →ₗ[R] M) (hι : Function.Injective ι) :
    Module.length R (M ⧸ (LinearMap.range (Algebra.linearMap R (chartCurve x n hf))).map ι) =
      n.choose 2 + Module.length R (M ⧸ LinearMap.range ι) := by
  set N := LinearMap.range (Algebra.linearMap R (chartCurve x n hf))
  rw [length_quotient_eq_add_length_quotient_of_le
    (LinearMap.map_le_range : N.map ι ≤ LinearMap.range ι)]
  congr 1
  rw [← length_chartCurve_quotient_range hd hg hf ht hn]
  refine (Submodule.Quotient.equiv N _ (LinearEquiv.ofInjective ι hι) ?_).length_eq.symm
  ext ⟨z, hz⟩
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, congrArg Subtype.val h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Subtype.ext h⟩

end Chart

section Book

variable {x y : R} (hd : ringKrullDim R = 2) (hg : maximalIdeal R = span {x, y})
  {n : ℕ} {f : R} (hf : f ∈ maximalIdeal R ^ n) (ht : f ∉ span {x} ⊔ maximalIdeal R ^ (n + 1))
include hd hg hf ht

/-- **Volume 4, Lemma 3.1.7, part 3.** Let `R` be a regular local ring of dimension `2` with
`𝔪 = (u, v)`, let `f ∈ 𝔪^m` with `f ∉ (u) + 𝔪^(m+1)`, and let `O' = B/(f')` in the chart
`B = R[𝔪/u]`, with `O` the image of `R` in `O'`. Then `ℓ(O'/uO') = m`, the kernel of `R → O'`
is `(f)`, and `ℓ(O'/O) = m(m-1)/2`. -/
theorem blowupCurve_chart_lengths (hn : n ≠ 0) :
    Module.length R (chartCurve x n hf ⧸ (x • (⊤ : Submodule R (chartCurve x n hf)))) = n ∧
      RingHom.ker (algebraMap R (chartCurve x n hf)) = span {f} ∧
      Module.length R (chartCurve x n hf ⧸
        LinearMap.range (Algebra.linearMap R (chartCurve x n hf))) = n.choose 2 := by
  have hd' : ringKrullDim R = (1 + 1 : ℕ) := by
    rw [hd]
    rfl
  have hg' := maximalIdeal_eq_span_range_cons hg
  refine ⟨length_chartCurve_quotient_smul hd' hg' hf ht, ?_,
    length_chartCurve_quotient_range hd' hg' hf ht hn⟩
  ext r
  rw [RingHom.mem_ker]
  exact algebraMap_chartCurve_eq_zero_iff hd' hg' hf ht r

/-- **Volume 4, Lemma 3.1.7, part 5, in a module form.** In the setting of
`blowupCurve_chart_lengths`, let `M` be an `R`-module that contains `O'`. Then
`ℓ(M/O) = m(m-1)/2 + ℓ(M/O')`. -/
theorem blowupCurve_chart_length_eq_choose_add (hn : n ≠ 0) {M : Type*} [AddCommGroup M]
    [Module R M] (ι : chartCurve x n hf →ₗ[R] M) (hι : Function.Injective ι) :
    Module.length R (M ⧸ (LinearMap.range (Algebra.linearMap R (chartCurve x n hf))).map ι) =
      n.choose 2 + Module.length R (M ⧸ LinearMap.range ι) := by
  have hd' : ringKrullDim R = (1 + 1 : ℕ) := by
    rw [hd]
    rfl
  exact length_quotient_map_chartCurve hd' (maximalIdeal_eq_span_range_cons hg) hf ht hn ι hι

end Book

end Singularity.Algebra
