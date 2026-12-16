/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PIndependence
import Singularity.Flows.Bridge
import Singularity.Monomialization.Chart.Gauss

/-!
# Gauss extensions of thick valuations

Proposition 16.4.5 of Volume 10 of the handbook. Let `L` be a subfield of `Ω` with a `p`-basis `x_1, ..., x_r` over `k` and a thickness constant `C` for it, and let `z ∈ Ω` be a non-zero Gauss element over `L`: `|∑_n g_n z^n| = max_n |g_n| |z|^n` for `g_n ∈ L`. Then `x_1, ..., x_r, z` is a `p`-basis of `L(z)` over `k`, and `C` is a thickness constant for it. So the valuation of `L(z)` is thick when the valuation of `L` is.

## Main definitions

* `gaussPBasis B z`: the set `x_1, ..., x_r, z` in `L(z)`, for a finite set `B = {x_1, ..., x_r}` of `L`.
* `gaussPBasisExponentEquiv`: for `z ∉ L`, the exponents of `gaussPBasis B z` are the pairs `(α, i)` of an exponent `α` of `B` and `0 ≤ i < p`, with `p`-monomial `x^α z^i`.

## Main results

* `IsThicknessConstant.mul_absVal_le_of_isGaussTuple`: the inequality of thickness on `L(z)`, for families `(c_{α, i})` of elements of `L(z)`.
* `isThicknessConstant_gaussPBasis`, `isPBasis_gaussPBasis`, `IsThickValuation.adjoinOne_of_isGaussTuple`: Proposition 16.4.5.

## Choices

The book adjoins a transcendental `z` with the Gauss absolute value of radius `γ > 0`. Here `z` is an element of `Ω` and the Gauss condition is `IsGaussTuple L (fun _ : Unit => z) (fun _ => |z|)`, as in `Singularity/Monomialization/Chart/Gauss.lean`, so `γ = |z|`. The field `L(z)` is `adjoinOne L z`. The ground field `k` is perfect, as in the book, for the `p`-basis claim; the inequality of thickness does not use it.

## Proof

As in the book. Write `c_{α, i} = P_{α, i}(z) / h(z)` with polynomials over `L` and a common denominator `h`. Both sides of the inequality scale by `|h(z)|^p`, so we may take `c_{α, i} = P_{α, i}(z)`. In characteristic `p` the coefficient of `z^{pn + i}` in `F = ∑_{α, i} P_{α, i}(z)^p x^α z^i` is `∑_α P_{α, i, n}^p x^α`. Thickness of `L` bounds it below by `C |P_{α, i, n}^p x^α|`, and the Gauss condition gives `|F| ≥ |∑_α P_{α, i, n}^p x^α| |z|^{pn + i}` and `|P_{α, i}(z)| = |P_{α, i, n}| |z|^n` for some `n`. The `p`-monomials of `x_1, ..., x_r, z` are linearly independent over `L(z)^p` by thickness, and they span `L(z)` over `L(z)^p` because their span is a field containing `L` and `z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Singularity.Algebra Polynomial
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  {L : IntermediateField k (HahnSeries ℝ κ)} {z : HahnSeries ℝ κ}

/-- In characteristic `p`, the coefficient of `X^m` in `P^p` is `P_{m/p}^p` if `p ∣ m` and `0` otherwise. -/
theorem coeff_pow_charP {R : Type*} [CommRing R] [hp : Fact p.Prime] [CharP R p] (P : R[X])
    (m : ℕ) : (P ^ p).coeff m = if p ∣ m then P.coeff (m / p) ^ p else 0 := by
  rw [← map_frobenius_expand (p := p) P, coeff_map, coeff_expand hp.out.pos]
  split_ifs <;> simp [frobenius_def, zero_pow hp.out.ne_zero]

open Classical in
/-- Proposition 16.4.5 for polynomials: if `C` is a thickness constant for `B` and `z` is a Gauss element over `L`, then every term of `F = ∑_{α, i} P_{α, i}(z)^p x^α z^i`, for polynomials `P_{α, i}` over `L` and `0 ≤ i < p`, has `C |P_{α, i}(z)^p x^α z^i| ≤ |F|`. -/
theorem IsThicknessConstant.mul_absVal_le_aeval [hp : Fact p.Prime] [CharP k p] {B : Finset L}
    {C : ℝ≥0} (hC : IsThicknessConstant L p B C)
    (hG : IsGaussTuple L (fun _ : Unit => z) fun _ => absVal z) (P : (B → Fin p) → Fin p → L[X])
    (α₀ : B → Fin p) (i₀ : Fin p) :
    C * absVal (aeval z (P α₀ i₀) ^ p * ((pMonomial B α₀ : L) : HahnSeries ℝ κ) * z ^ (i₀ : ℕ)) ≤
      absVal (∑ α, ∑ i : Fin p,
        aeval z (P α i) ^ p * ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ)) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  set Q : L[X] := ∑ α, ∑ i : Fin p, Polynomial.C (pMonomial B α) * (P α i ^ p * X ^ (i : ℕ)) with hQ
  have hQz : aeval z Q = ∑ α, ∑ i : Fin p,
      aeval z (P α i) ^ p * ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ) := by
    simp only [hQ, map_sum, map_mul, map_pow, aeval_C, aeval_X, IntermediateField.algebraMap_apply]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
  rw [← hQz]
  by_cases hP : P α₀ i₀ = 0
  · simp [hP, hp.out.ne_zero]
  obtain ⟨n, -, hn⟩ := exists_absVal_aeval_eq_of_isGaussTuple hG hP
  have key : ∀ i : Fin p, (i : ℕ) ≤ p * n + i₀ → p ∣ p * n + i₀ - i → i = i₀ := by
    intro i h1 ⟨t, ht⟩
    generalize hpn : p * n = a at h1 ht
    have e : p * t + i = a + i₀ := by omega
    subst hpn
    have := congrArg (· % p) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i₀.2] at this
    exact Fin.ext this
  have hcoeff : Q.coeff (p * n + i₀) = ∑ α, (P α i₀).coeff n ^ p * pMonomial B α := by
    simp only [hQ, finsetSum_coeff, coeff_C_mul, coeff_mul_X_pow', coeff_pow_charP]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [Nat.le_add_left, Nat.add_sub_cancel, dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left n hp.out.pos]
      exact mul_comm _ _
    · split_ifs with h1 h2
      · exact absurd (key i h1 h2) hi
      · exact mul_zero _
      · exact mul_zero _
  have h1 : C * absVal (((P α₀ i₀).coeff n ^ p * pMonomial B α₀ : L) : HahnSeries ℝ κ) ≤
      absVal (Q.coeff (p * n + i₀) : HahnSeries ℝ κ) := by
    rw [hcoeff]
    exact (mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun α =>
      absVal (((P α i₀).coeff n ^ p * pMonomial B α : L) : HahnSeries ℝ κ))
      (Finset.mem_univ α₀)) zero_le).trans (hC.2 fun α => (P α i₀).coeff n)
  calc C * absVal (aeval z (P α₀ i₀) ^ p * ((pMonomial B α₀ : L) : HahnSeries ℝ κ) * z ^ (i₀ : ℕ))
      = C * absVal (((P α₀ i₀).coeff n ^ p * pMonomial B α₀ : L) : HahnSeries ℝ κ) *
          absVal z ^ (p * n + i₀) := by
        simp only [map_mul, map_pow, hn, IntermediateField.coe_mul, IntermediateField.coe_pow]
        ring
    _ ≤ absVal (Q.coeff (p * n + i₀) : HahnSeries ℝ κ) * absVal z ^ (p * n + i₀) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ absVal (aeval z Q) := absVal_coeff_mul_le_of_isGaussTuple hG Q _

open Classical in
/-- Proposition 16.4.5: if `C` is a thickness constant for `B` and `z` is a Gauss element over `L`, then every term of `F = ∑_{α, i} c_{α, i}^p x^α z^i`, for elements `c_{α, i}` of `L(z)` and `0 ≤ i < p`, has `C |c_{α, i}^p x^α z^i| ≤ |F|`. -/
theorem IsThicknessConstant.mul_absVal_le_of_isGaussTuple [hp : Fact p.Prime] [CharP k p]
    {B : Finset L} {C : ℝ≥0} (hC : IsThicknessConstant L p B C)
    (hG : IsGaussTuple L (fun _ : Unit => z) fun _ => absVal z)
    (c : (B → Fin p) → Fin p → HahnSeries ℝ κ) (hc : ∀ α i, c α i ∈ adjoinOne L z)
    (α₀ : B → Fin p) (i₀ : Fin p) :
    C * absVal (c α₀ i₀ ^ p * ((pMonomial B α₀ : L) : HahnSeries ℝ κ) * z ^ (i₀ : ℕ)) ≤
      absVal (∑ α, ∑ i : Fin p, c α i ^ p * ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ)) := by
  have hPQ : ∀ α i, ∃ P Q : L[X], aeval z Q ≠ 0 ∧ c α i * aeval z Q = aeval z P := by
    intro α i
    obtain ⟨P, Q, h⟩ := exists_eq_div_of_mem_adjoinOne (hc α i)
    by_cases hQ : aeval z Q = 0
    · exact ⟨0, 1, by simp, by simp [h, hQ]⟩
    · exact ⟨P, Q, hQ, by rw [h, div_mul_cancel₀ _ hQ]⟩
  choose P Q hQ hPQ using hPQ
  set h : L[X] := ∏ j : (B → Fin p) × Fin p, Q j.1 j.2 with hh
  have hz : aeval z h ≠ 0 := by
    rw [hh, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hQ j.1 j.2
  have hP' : ∀ α i, aeval z (P α i * ∏ j ∈ Finset.univ.erase (α, i), Q j.1 j.2) =
      c α i * aeval z h := by
    intro α i
    rw [map_mul, map_prod, ← hPQ, mul_assoc, hh, map_prod,
      Finset.mul_prod_erase Finset.univ (fun j => aeval z (Q j.1 j.2)) (Finset.mem_univ (α, i))]
  have key := hC.mul_absVal_le_aeval hG
    (fun α i => P α i * ∏ j ∈ Finset.univ.erase (α, i), Q j.1 j.2) α₀ i₀
  simp only [hP'] at key
  have hsum : ∑ α, ∑ i : Fin p,
      (c α i * aeval z h) ^ p * ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ) =
      aeval z h ^ p * ∑ α, ∑ i : Fin p,
        c α i ^ p * ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at key
  have hpos : 0 < absVal (aeval z h) ^ p :=
    pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz)) _
  refine le_of_mul_le_mul_left ?_ hpos
  convert key using 1
  · simp only [map_mul, map_pow]
    ring
  · rw [map_mul, map_pow]

open Classical in
variable (L) in
/-- The set `x_1, ..., x_r, z` in `L(z)` for a finite set `B = {x_1, ..., x_r}` of `L` and `z ∈ Ω`: the image of `B` under the inclusion `L ⊆ L(z)`, with `z` added. -/
noncomputable def gaussPBasis (B : Finset L) (z : HahnSeries ℝ κ) : Finset (adjoinOne L z) :=
  insert ⟨z, IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)⟩
    (B.image (IntermediateField.inclusion fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx)))

/-- For `z ∉ L`, the elements of `gaussPBasis B z` are the elements of `B` and `z`. -/
noncomputable def gaussPBasisEquiv {B : Finset L} (hz : z ∉ L) : B ⊕ Unit ≃ gaussPBasis L B z :=
  Equiv.ofBijective
    (Sum.elim (fun b => ⟨⟨b, IntermediateField.subset_adjoin k _ (Or.inl b.1.2)⟩, by
      classical
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ b.2)⟩)
      fun _ => ⟨⟨z, IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)⟩, by
        classical
        exact Finset.mem_insert_self _ _⟩) <| by
    classical
    refine ⟨?_, fun y => ?_⟩
    · intro s s' h
      have h' := congrArg (fun y : gaussPBasis L B z => ((y : adjoinOne L z) : HahnSeries ℝ κ)) h
      rcases s with b | u <;> rcases s' with b' | u' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h'
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h'))
      · exact absurd (h' ▸ b.1.2) hz
      · exact absurd (h' ▸ b'.1.2) hz
      · rfl
    · obtain ⟨y, hy⟩ := y
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨Sum.inr (), rfl⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨Sum.inl ⟨b, hb⟩, rfl⟩

/-- For `z ∉ L`, the exponents of `gaussPBasis B z` are the pairs `(α, i)` of an exponent `α` of `B` and `0 ≤ i < p`: the exponent of `b ∈ B` is `α b` and the exponent of `z` is `i`. -/
noncomputable def gaussPBasisExponentEquiv {B : Finset L} (hz : z ∉ L) :
    (B → Fin p) × Fin p ≃ (gaussPBasis L B z → Fin p) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique Unit (Fin p)).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    ((gaussPBasisEquiv hz).arrowCongr (Equiv.refl _))

/-- The `p`-monomial of `gaussPBasis B z` with exponent `(α, i)` is `x^α z^i`. -/
theorem coe_pMonomial_gaussPBasisExponentEquiv {B : Finset L} (hz : z ∉ L) (α : B → Fin p)
    (i : Fin p) :
    ((pMonomial (gaussPBasis L B z) (gaussPBasisExponentEquiv hz (α, i)) : adjoinOne L z) :
      HahnSeries ℝ κ) = ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ) := by
  rw [pMonomial, ← Equiv.prod_comp (gaussPBasisEquiv hz), Fintype.prod_sum_type]
  simp [gaussPBasisExponentEquiv, pMonomial, gaussPBasisEquiv]
  rfl

/-- A non-zero Gauss element over `L` is not in `L`. -/
theorem not_mem_of_isGaussTuple (hG : IsGaussTuple L (fun _ : Unit => z) fun _ => absVal z)
    (hz : z ≠ 0) : z ∉ L := fun h =>
  transcendental_of_isGaussTuple hG hz (isAlgebraic_algebraMap (⟨z, h⟩ : L))

open Classical in
/-- Proposition 16.4.5: if `C` is a thickness constant for `B` and `z ≠ 0` is a Gauss element over `L`, then `C` is a thickness constant for `x_1, ..., x_r, z` in `L(z)`. -/
theorem isThicknessConstant_gaussPBasis [hp : Fact p.Prime] [CharP k p] {B : Finset L}
    {C : ℝ≥0} (hC : IsThicknessConstant L p B C)
    (hG : IsGaussTuple L (fun _ : Unit => z) fun _ => absVal z) (hz : z ≠ 0) :
    IsThicknessConstant (adjoinOne L z) p (gaussPBasis L B z) C := by
  set E := gaussPBasisExponentEquiv (p := p) (B := B) (not_mem_of_isGaussTuple hG hz)
  refine ⟨hC.1, fun c => ?_⟩
  have : Nonempty (gaussPBasis L B z → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
  obtain ⟨β, -, hβ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun β =>
    absVal ((c β ^ p * pMonomial (gaussPBasis L B z) β : adjoinOne L z) : HahnSeries ℝ κ)
  obtain ⟨⟨α₀, i₀⟩, rfl⟩ := E.surjective β
  have hsum : ((∑ β, c β ^ p * pMonomial (gaussPBasis L B z) β : adjoinOne L z) :
      HahnSeries ℝ κ) = ∑ α, ∑ i : Fin p,
        (c (E (α, i)) : HahnSeries ℝ κ) ^ p * ((pMonomial B α : L) : HahnSeries ℝ κ) * z ^ (i : ℕ) := by
    rw [← E.sum_comp, Fintype.sum_prod_type]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow,
      E, coe_pMonomial_gaussPBasisExponentEquiv, mul_assoc]
  rw [hβ, hsum, IntermediateField.coe_mul, IntermediateField.coe_pow,
    coe_pMonomial_gaussPBasisExponentEquiv, ← mul_assoc]
  exact hC.mul_absVal_le_of_isGaussTuple hG (fun α i => c (E (α, i))) (fun α i => (c _).2) α₀ i₀

open Classical in
/-- Proposition 16.4.5: if `B` is a `p`-basis of `L` over the perfect field `k` with a thickness constant and `z ≠ 0` is a Gauss element over `L`, then `x_1, ..., x_r, z` is a `p`-basis of `L(z)` over `k`. -/
theorem isPBasis_gaussPBasis [hp : Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    {C : ℝ≥0} (hB : IsPBasis k p B) (hC : IsThicknessConstant L p B C)
    (hG : IsGaussTuple L (fun _ : Unit => z) fun _ => absVal z) (hz : z ≠ 0) :
    IsPBasis k p (gaussPBasis L B z) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CharP (adjoinOne L z) p :=
    charP_of_injective_algebraMap (algebraMap k (adjoinOne L z)).injective p
  have hzL := not_mem_of_isGaussTuple hG hz
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg β => ?_, ?_⟩
  · choose d hd using fun β => exists_pow_eq_of_mem_pSubring (k := k) (g β).2
    have h0 : ∑ β, d β ^ p * pMonomial (gaussPBasis L B z) β = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hd, Subring.smul_def, smul_eq_mul]
    have hT := (isThicknessConstant_gaussPBasis hC hG hz).2 d
    rw [h0, ZeroMemClass.coe_zero, map_zero] at hT
    have hβ : d β ^ p * pMonomial (gaussPBasis L B z) β = 0 := by
      have h := (mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun β =>
        absVal ((d β ^ p * pMonomial (gaussPBasis L B z) β : adjoinOne L z) : HahnSeries ℝ κ))
        (Finset.mem_univ β)) zero_le).trans hT
      have h' := (mul_eq_zero.1 (le_antisymm h zero_le)).resolve_left hC.1.ne'
      rwa [Valuation.zero_iff, ZeroMemClass.coe_eq_zero] at h'
    have hm : pMonomial (gaussPBasis L B z) β ≠ 0 := by
      obtain ⟨⟨α, i⟩, rfl⟩ := (gaussPBasisExponentEquiv hzL).surjective β
      intro h
      have h' := congrArg (fun x : adjoinOne L z => (x : HahnSeries ℝ κ)) h
      simp only [coe_pMonomial_gaussPBasisExponentEquiv, ZeroMemClass.coe_zero] at h'
      refine mul_ne_zero ?_ (pow_ne_zero _ hz) h'
      exact (ZeroMemClass.coe_eq_zero).not.2 (hB.1.ne_zero α)
    exact Subtype.ext ((hd β).symm.trans ((mul_eq_zero.1 hβ).resolve_right hm))
  · rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring]
    set E := IntermediateField.adjoin (pSubring (K := adjoinOne L z) k p)
      ((gaussPBasis L B z : Finset (adjoinOne L z)) : Set (adjoinOne L z))
    have hle : L ≤ adjoinOne L z := fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
    have hL : ∀ x : L, IntermediateField.inclusion hle x ∈ E := by
      intro x
      rw [← sum_pBasis_repr hB x, map_sum]
      refine sum_mem fun α _ => ?_
      obtain ⟨d, hd⟩ :=
        exists_pow_eq_of_mem_pSubring (k := k) ((Module.Basis.mk hB.1 hB.2).repr x α).2
      rw [map_mul, ← hd, map_pow, pMonomial, map_prod]
      refine mul_mem (E.algebraMap_mem ⟨_, pow_mem_pSubring _⟩) (prod_mem fun b _ => ?_)
      rw [map_pow]
      exact pow_mem (IntermediateField.subset_adjoin _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ b.2))) _
    have hzE : (⟨z, IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)⟩ : adjoinOne L z) ∈ E :=
      IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self _ _)
    let M : IntermediateField k (HahnSeries ℝ κ) :=
      (E.toSubfield.map (adjoinOne L z).val.toRingHom).toIntermediateField fun c =>
        ⟨algebraMap k (adjoinOne L z) c,
          E.algebraMap_mem ⟨_, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩, rfl⟩
    have hM : adjoinOne L z ≤ M := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun x hx => ⟨_, hL ⟨x, hx⟩, rfl⟩) (Set.range_subset_iff.2 fun _ => ⟨_, hzE, rfl⟩))
    intro f _
    obtain ⟨g, hg, hgf⟩ := Subfield.mem_map.1 (hM f.2)
    rwa [show g = f from Subtype.ext hgf] at hg

/-- Proposition 16.4.5: if the valuation of `L` is thick for the `p`-basis `B` over the perfect field `k` and `z ≠ 0` is a Gauss element over `L`, then the valuation of `L(z)` is thick for the `p`-basis `x_1, ..., x_r, z`, with the same thickness constant. -/
theorem IsThickValuation.adjoinOne_of_isGaussTuple [Fact p.Prime] [CharP k p] [PerfectField k]
    {B : Finset L} (hL : IsThickValuation L p B)
    (hG : IsGaussTuple L (fun _ : Unit => z) fun _ => absVal z) (hz : z ≠ 0) :
    IsThickValuation (adjoinOne L z) p (gaussPBasis L B z) := by
  obtain ⟨hB, C, hC⟩ := hL
  exact ⟨isPBasis_gaussPBasis hB hC hG hz, C, isThicknessConstant_gaussPBasis hC hG hz⟩

end Singularity.Monomialization
