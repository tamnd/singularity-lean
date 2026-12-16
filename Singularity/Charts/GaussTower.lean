/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.GaussExtension
import Singularity.Charts.Henselization

/-!
# Towers of Gauss tuples

Operation (G2) of Section 20.2 of Volume 10, which is also Lemma 21.1.7(a). Let `a` be a tuple of radii `c` and `b` a tuple of radii `c'` in `Ω`, and `F` a subfield of `Ω`.

* If `a` is a Gauss tuple of radii `c` over `F` and `b` is a Gauss tuple of radii `c'` over `F(a)`, then `(a, b)` is a Gauss tuple of radii `(c, c')` over `F`.
* Conversely, if `(a, b)` is a Gauss tuple of radii `(c, c')` over `F`, then `a` is a Gauss tuple of radii `c` over `F` by (G1), `b` is a Gauss tuple of radii `c'` over `F(a)`, and over the henselization `F(a)^h`.

The pair `(a, b)` is the tuple `Sum.elim a b` indexed by `ι ⊕ ι'`.

## Main results

* `Charts.IsGaussTuple.sumElim`: (G2), the first assertion.
* `Charts.IsGaussTuple.of_sumElim`: (G2), the converse.
* `Charts.IsGaussTuple.of_sumElim_henselization`: Lemma 21.1.7(a), the converse over `F(a)^h`.

## The proof

The book groups a polynomial `P` over `F` in `Y, Z` as `P = ∑_{d'} Q_{d'}(Y) Z^{d'}`. For the first assertion this file evaluates `Q_{d'}` at `a`, which gives a polynomial over `F(a)` with value `P(a, b)` at `b`; every term of `P` is bounded by a term of it. For the converse it clears the denominators of the coefficients of a polynomial over `F(a)` with one polynomial `D(a)` (`Charts.exists_mul_eq_aeval_of_mem_adjoinTuple`) and reads the Gauss property of `(a, b)` for the resulting polynomial over `F`. Every element of `F(a)^h` is a limit of elements of `F(a)`, so the last assertion is (G3).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {ι ι' : Type*}

/-- The product over a monomial in the variables `ι ⊕ ι'` splits into the products over its two parts. -/
theorem prod_eq_prod_fst_mul_prod_snd {M : Type*} [CommMonoid M] (e : ι ⊕ ι' →₀ ℕ)
    (g : ι ⊕ ι' → ℕ → M) :
    e.prod g = (Finsupp.sumFinsuppEquivProdFinsupp e).1.prod (fun i => g (Sum.inl i)) *
      (Finsupp.sumFinsuppEquivProdFinsupp e).2.prod fun j => g (Sum.inr j) := by
  conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply e]
  exact Finsupp.prod_sumElim _ _ _

/-- The coefficient of `∑_{j ∈ s} x_j Y^{m_j}` at `Y^{m_j}` is `x_j` when the exponents `m_j` are distinct. -/
theorem coeff_sum_monomial {R α : Type*} [CommSemiring R] {s : Finset α} {m : α → ι →₀ ℕ}
    (hm : Set.InjOn m s) (x : α → R) {j : α} (hj : j ∈ s) :
    (∑ j ∈ s, MvPolynomial.monomial (m j) (x j)).coeff (m j) = x j := by
  classical
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro j' hj' hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (hm hj' hj h) hne
  · exact fun h => absurd hj h

namespace IsGaussTuple

variable {a : ι → HahnSeries ℝ κ} {b : ι' → HahnSeries ℝ κ} {c : ι → ℝ≥0} {c' : ι' → ℝ≥0}

/-- **(G2), towers** (Section 20.2 of Volume 10, and Lemma 21.1.7(a)). If `a` is a Gauss tuple of radii `c` over `F` and `b` is a Gauss tuple of radii `c'` over `F(a)`, then `(a, b)` is a Gauss tuple of radii `(c, c')` over `F`. -/
theorem sumElim (ha : IsGaussTuple F a c) (hb : IsGaussTuple (adjoinTuple F a) b c') :
    IsGaussTuple F (Sum.elim a b) (Sum.elim c c') := by
  classical
  intro P
  refine le_antisymm (absVal_aeval_le_gaussNorm (fun x => ?_) P) ?_
  · rcases x with i | j
    · exact (ha.absVal_eq i).le
    · exact (hb.absVal_eq j).le
  change gaussNorm P _ ≤ _
  set σ : (ι ⊕ ι' →₀ ℕ) ≃ (ι →₀ ℕ) × (ι' →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp with hσ
  -- `R d'` is the coefficient `Q_{d'}` of `Z^{d'}` in `P = ∑_{d'} Q_{d'}(Y) Z^{d'}`.
  set R : (ι' →₀ ℕ) → MvPolynomial ι F := fun d' =>
    ∑ e ∈ P.support.filter (fun e => (σ e).2 = d'), MvPolynomial.monomial (σ e).1 (P.coeff e) with hR
  have hRmem : ∀ d', MvPolynomial.aeval a (R d') ∈ adjoinTuple F a := fun d' =>
    aeval_mem_of_le (le_adjoinTuple F a) (mem_adjoinTuple F a) (R d')
  set Q : MvPolynomial ι' (adjoinTuple F a) := ∑ d' ∈ P.support.image fun e => (σ e).2,
    MvPolynomial.monomial d' ⟨MvPolynomial.aeval a (R d'), hRmem d'⟩ with hQ
  have hQb : MvPolynomial.aeval b Q = MvPolynomial.aeval (Sum.elim a b) P := by
    calc MvPolynomial.aeval b Q
        = ∑ d' ∈ P.support.image (fun e => (σ e).2), ∑ e ∈ P.support.filter (fun e => (σ e).2 = d'),
            (P.coeff e : HahnSeries ℝ κ) * ((σ e).1.prod fun i n => a i ^ n) *
              (σ e).2.prod fun j n => b j ^ n := by
          rw [hQ, map_sum]
          refine Finset.sum_congr rfl fun d' _ => ?_
          rw [MvPolynomial.aeval_monomial, IntermediateField.algebraMap_apply]
          change MvPolynomial.aeval a (R d') * _ = _
          simp only [hR, map_sum, MvPolynomial.aeval_monomial, IntermediateField.algebraMap_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [(Finset.mem_filter.1 he).2]
      _ = ∑ e ∈ P.support, (P.coeff e : HahnSeries ℝ κ) * ((σ e).1.prod fun i n => a i ^ n) *
            (σ e).2.prod fun j n => b j ^ n :=
          Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem _ he) _
      _ = MvPolynomial.aeval (Sum.elim a b) P := by
          conv_rhs => rw [P.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [MvPolynomial.aeval_monomial, prod_eq_prod_fst_mul_prod_snd, ← mul_assoc]
          rfl
  refine gaussNorm_le fun d => ?_
  by_cases hd : d ∈ P.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hd, ZeroMemClass.coe_zero, map_zero, zero_mul]
    exact zero_le
  have hinj : ∀ d', Set.InjOn (fun e => (σ e).1) (P.support.filter fun e => (σ e).2 = d') :=
    fun d' e he e' he' h => σ.injective (Prod.ext h
      (((Finset.mem_filter.1 he).2).trans ((Finset.mem_filter.1 he').2).symm))
  have hRd : (R (σ d).2).coeff (σ d).1 = P.coeff d :=
    coeff_sum_monomial (hinj (σ d).2) (fun e => P.coeff e) (Finset.mem_filter.2 ⟨hd, rfl⟩)
  have hQd : Q.coeff (σ d).2 = ⟨MvPolynomial.aeval a (R (σ d).2), hRmem _⟩ :=
    coeff_sum_monomial (m := id) (Set.injOn_id _)
      (fun d' => (⟨MvPolynomial.aeval a (R d'), hRmem d'⟩ : adjoinTuple F a))
      (Finset.mem_image_of_mem _ hd)
  calc absVal (P.coeff d : HahnSeries ℝ κ) * d.prod (fun x n => Sum.elim c c' x ^ n)
      = absVal ((R (σ d).2).coeff (σ d).1 : HahnSeries ℝ κ) * ((σ d).1.prod fun i n => c i ^ n) *
          (σ d).2.prod fun j n => c' j ^ n := by
        rw [hRd, prod_eq_prod_fst_mul_prod_snd, ← mul_assoc]
        rfl
    _ ≤ gaussNorm (R (σ d).2) c * (σ d).2.prod fun j n => c' j ^ n :=
        mul_le_mul_left (coeff_mul_le_gaussNorm _ c _) _
    _ = absVal (Q.coeff (σ d).2 : HahnSeries ℝ κ) * (σ d).2.prod fun j n => c' j ^ n := by
        rw [hQd]
        exact congrArg (· * _) (ha (R (σ d).2)).symm
    _ ≤ gaussNorm Q c' := coeff_mul_le_gaussNorm Q c' _
    _ = absVal (MvPolynomial.aeval (Sum.elim a b) P) := by rw [← hQb]; exact (hb Q).symm

/-- **(G2), the converse** (Section 20.2 of Volume 10, and Lemma 21.1.7(a)). If `(a, b)` is a Gauss tuple of radii `(c, c')` over `F`, then `b` is a Gauss tuple of radii `c'` over `F(a)`. That `a` is a Gauss tuple of radii `c` over `F` is (G1), `h.comp Sum.inl_injective`. -/
theorem of_sumElim (h : IsGaussTuple F (Sum.elim a b) (Sum.elim c c')) :
    IsGaussTuple (adjoinTuple F a) b c' := by
  classical
  have ha := h.comp Sum.inl_injective
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at ha
  have hb := (h.comp Sum.inr_injective).absVal_eq
  rw [Sum.elim_comp_inr, Sum.elim_comp_inr] at hb
  intro P
  refine le_antisymm (absVal_aeval_le_gaussNorm (fun j => (hb j).le) P) ?_
  change gaussNorm P c' ≤ _
  obtain ⟨D, hD, hN⟩ := exists_mul_eq_aeval_of_mem_adjoinTuple
    (P.support.image fun d' => (P.coeff d' : HahnSeries ℝ κ)) fun y hy => by
      obtain ⟨d', -, rfl⟩ := Finset.mem_image.1 hy
      exact (P.coeff d').2
  replace hN : ∀ d' ∈ P.support, ∃ N : MvPolynomial ι F,
      MvPolynomial.aeval a D * P.coeff d' = MvPolynomial.aeval a N := fun d' hd' => by
    obtain ⟨N, hN⟩ := hN _ (Finset.mem_image_of_mem _ hd')
    exact ⟨N, by rw [mul_comm, hN]⟩
  choose! N hN using hN
  -- `P̃ = ∑_{d'} N_{d'}(Y) Z^{d'}` over `F`, with `P̃(a, b) = D(a) P(b)`.
  set S := P.support.sigma fun d' => (N d').support with hS
  set Pt : MvPolynomial (ι ⊕ ι') F := ∑ x ∈ S, MvPolynomial.monomial (Finsupp.sumElim x.2 x.1)
    ((N x.1).coeff x.2) with hPt
  have hinj : Set.InjOn (fun x : (_ : ι' →₀ ℕ) × (ι →₀ ℕ) => Finsupp.sumElim x.2 x.1) S := by
    rintro ⟨d₁, e₁⟩ _ ⟨d₂, e₂⟩ _ h
    have h₁ := congrArg (fun f => f.comapDomain Sum.inl Sum.inl_injective.injOn) h
    have h₂ := congrArg (fun f => f.comapDomain Sum.inr Sum.inr_injective.injOn) h
    simp only [Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim] at h₁ h₂
    subst h₁ h₂
    rfl
  have hPtab : MvPolynomial.aeval (Sum.elim a b) Pt = MvPolynomial.aeval a D * MvPolynomial.aeval b P := by
    rw [hPt, map_sum, Finset.sum_sigma]
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [MvPolynomial.aeval_monomial, IntermediateField.algebraMap_apply, ← mul_assoc, hN d' hd']
    conv_rhs => rw [(N d').as_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_sumElim, IntermediateField.algebraMap_apply,
      mul_assoc, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have hD0 : 0 < absVal (MvPolynomial.aeval a D) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hD)
  refine gaussNorm_le fun d' => ?_
  by_cases hd' : d' ∈ P.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hd', ZeroMemClass.coe_zero, map_zero, zero_mul]
    exact zero_le
  rw [← mul_le_mul_iff_of_pos_left hD0, ← mul_assoc, ← map_mul, hN d' hd', ha (N d'),
    NNReal.finset_sup_mul, ← map_mul, ← hPtab, h Pt]
  refine Finset.sup_le fun e he => ?_
  have hcoeff : Pt.coeff (Finsupp.sumElim e d') = (N d').coeff e :=
    coeff_sum_monomial (j := ⟨d', e⟩) (m := fun x : (_ : ι' →₀ ℕ) × (ι →₀ ℕ) => Finsupp.sumElim x.2 x.1) hinj
      (fun x => (N x.1).coeff x.2) (Finset.mem_sigma.2 ⟨hd', he⟩)
  have := coeff_mul_le_gaussNorm Pt (Sum.elim c c') (Finsupp.sumElim e d')
  rw [hcoeff, Finsupp.prod_sumElim, ← mul_assoc] at this
  exact this

/-- **Lemma 21.1.7(a), the converse over the henselization.** If `(a, b)` is a Gauss tuple of radii `(c, c')` over `F`, then `b` is a Gauss tuple of radii `c'` over `F(a)^h`, since every element of `F(a)^h` is a limit of elements of `F(a)` (G3). -/
theorem of_sumElim_henselization (h : IsGaussTuple F (Sum.elim a b) (Sum.elim c c')) :
    IsGaussTuple (henselizationField (adjoinTuple F a)) b c' :=
  h.of_sumElim.of_limit fun _ hf => (mem_henselizationField.1 hf).2

end IsGaussTuple

end Singularity.Charts
