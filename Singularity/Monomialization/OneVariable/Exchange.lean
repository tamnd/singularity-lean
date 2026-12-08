/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Inside

/-!
# The exchange data of the inside case

Definition 16.6.2(b) to (d) of Volume 10 of the handbook. Let `S` be a chart of `F` with coordinates `z = (z_1, …, z_d)`, and suppose that `F = k(z)`, so that `S` needs no étale generator. Let `T = (U - c) / b` be the normalized variable at `(c, b)` with `c, b ∈ F` and `b ≠ 0`.

(b) The exchanged field in direction `i` is `l'_i = k(z_j : j ≠ i)(T)`, and `l'_i(z_i) = F(U)`.

(c) Since `c`, `b` and the coefficients of `ψ` lie in `k(z)`, `ψ(c + bT) = N(z, T) / D(z)` with `N ∈ k[z, T]` and `D ∈ k[z]`, `D(z) ≠ 0`. The exchange polynomial is `Φ_i(Y) = N(z_1, …, z_{i-1}, Y, z_{i+1}, …, z_d, T) ∈ l'_i[Y]`, and `ψ(U) = Φ_i(z_i) / D(z)`.

(d) Write `ã = A(z) / B(z)` with `A, B ∈ k[z]`. An exchange point in direction `i` is a zero `w_0 ∈ Ω` of the numerator `A(…, Y, …) - T^q B(…, Y, …)` of `ã(z_1, …, Y, …, z_d) - T^q`, with `|z_i - w_0|` as small as possible. When the numerator is not constant and `Ω` is algebraically closed, an exchange point exists.

## Main definitions

* `insideExchangedField S T i`: Definition 16.6.2(b), the exchanged field `l'_i`.
* `exchangeVar S T i` and `exchangePoly S T i N`: Definition 16.6.2(c), the substitution `z_j ↦ z_j` for `j ≠ i`, `z_i ↦ Y`, `T ↦ T`, and the exchange polynomial `Φ_i ∈ l'_i[Y]` of `N ∈ k[z, T]`.
* `exchangeNumerator S T i q A B` and `IsExchangePoint S T i q A B w₀`: Definition 16.6.2(d), the numerator `A - T^q B` over `l'_i` and the exchange points.

## Main results

* `adjoin_insert_insideExchangedField`: Definition 16.6.2(b), `l'_i(z_i) = F(U)` when `F = k(z)`.
* `exists_aeval_eq_div` and `exists_eval_add_mul_eq_div`: Definition 16.6.2(c), the polynomials `N` and `D` exist.
* `aeval_exchangePoly` and `eval_eq_aeval_exchangePoly_div`: Definition 16.6.2(c), `Φ_i(z_i) = N(z, T)` and `ψ(U) = Φ_i(z_i) / D(z)`.
* `exists_isExchangePoint`: Definition 16.6.2(d), an exchange point exists when the numerator is not constant.

## Choices

The coordinates are the `coord` of a `Chart`, indexed by `S.Idx`, and `F = k(z)` is `IntermediateField.adjoin k (Set.range S.coord)`. In `k[z, T]` the variable `T` is `none` and `z_j` is `some j`. The exchange point is taken among the zeros of the numerator `A - T^q B`, which the book uses to show that zeros exist.

## What is not proved

The checks that need the transcendence degree: that `z_1, …, z_d, T` are algebraically independent, so `l'_i` has transcendence degree `d` and `z_i` is transcendental over `l'_i`, and that the numerator `A - T^q B` is not constant in an exchange direction, are not formalized; the second is the hypothesis of `exists_isExchangePoint`. The exchanged field when the chart needs an étale generator is part of the sixth claim after Statement 16.6.4 and is open in the book.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {C : Chart k κ}
  {U c b T : HahnSeries ℝ κ}

/-- Definition 16.6.2(b), the exchanged field `l'_i = k(z_j : j ≠ i)(T)` in direction `i`. -/
noncomputable def insideExchangedField (C : Chart k κ) (T : HahnSeries ℝ κ) (i : C.Idx) :
    IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k (insert T (C.coord '' {i}ᶜ))

theorem mem_insideExchangedField_self (i : C.Idx) : T ∈ insideExchangedField C T i :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

theorem coord_mem_insideExchangedField {i j : C.Idx} (h : j ≠ i) :
    C.coord j ∈ insideExchangedField C T i :=
  IntermediateField.subset_adjoin _ _
    (Set.mem_insert_of_mem _ ⟨j, Set.mem_compl_singleton_iff.2 h, rfl⟩)

/-- Definition 16.6.2(b): if `F = k(z)`, `c, b ∈ F` and `b ≠ 0`, then `l'_i(z_i) = F(U)` for `T = (U - c) / b`. -/
theorem adjoin_insert_insideExchangedField
    (hc : c ∈ IntermediateField.adjoin k (Set.range C.coord))
    (hb : b ∈ IntermediateField.adjoin k (Set.range C.coord)) (hb0 : b ≠ 0) (i : C.Idx) :
    IntermediateField.adjoin k
        (insert (C.coord i) (insert (normalizedVar U c b) (C.coord '' {i}ᶜ))) =
      IntermediateField.adjoin k (insert U (Set.range C.coord)) := by
  set L := IntermediateField.adjoin k
    (insert (C.coord i) (insert (normalizedVar U c b) (C.coord '' {i}ᶜ)))
  set M := IntermediateField.adjoin k (insert U (Set.range C.coord))
  have hzL : ∀ j, C.coord j ∈ L := fun j => by
    by_cases h : j = i
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨j, Set.mem_compl_singleton_iff.2 h, rfl⟩))
  have hTL : normalizedVar U c b ∈ L :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hFL : IntermediateField.adjoin k (Set.range C.coord) ≤ L :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hzL)
  have hFM : IntermediateField.adjoin k (Set.range C.coord) ≤ M :=
    IntermediateField.adjoin_le_iff.2 fun _ hx =>
      IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
  have hUM : U ∈ M := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hU : U = c + normalizedVar U c b * b := by
    rw [normalizedVar, div_mul_cancel₀ _ hb0]
    ring
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro w (rfl | rfl | ⟨j, -, rfl⟩)
    · exact hFM (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    · exact div_mem (sub_mem hUM (hFM hc)) (hFM hb)
    · exact hFM (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  · rintro w (hw | ⟨j, rfl⟩)
    · have h := add_mem (hFL hc) (mul_mem hTL (hFL hb))
      rwa [← hU, ← hw] at h
    · exact hzL j

/-- Definition 16.6.2(c), the substitution into `k[z, T]` that gives the exchange polynomial: `T` (the variable `none`) and the `z_j` with `j ≠ i` go to their values in `l'_i`, and `z_i` goes to `Y`. -/
noncomputable def exchangeVar (C : Chart k κ) (T : HahnSeries ℝ κ) (i : C.Idx) :
    Option C.Idx → Polynomial (insideExchangedField C T i)
  | none => Polynomial.C ⟨T, mem_insideExchangedField_self i⟩
  | some j =>
    if h : j = i then X else Polynomial.C ⟨C.coord j, coord_mem_insideExchangedField h⟩

/-- Definition 16.6.2(c), the exchange polynomial `Φ_i(Y) = N(z_1, …, z_{i-1}, Y, z_{i+1}, …, z_d, T) ∈ l'_i[Y]` of `N ∈ k[z, T]`. -/
noncomputable def exchangePoly (C : Chart k κ) (T : HahnSeries ℝ κ) (i : C.Idx)
    (N : MvPolynomial (Option C.Idx) k) : Polynomial (insideExchangedField C T i) :=
  MvPolynomial.aeval (exchangeVar C T i) N

/-- Definition 16.6.2(c): `Φ_i(z_i) = N(z, T)`. -/
theorem aeval_exchangePoly (i : C.Idx) (N : MvPolynomial (Option C.Idx) k) :
    Polynomial.aeval (C.coord i) (exchangePoly C T i N) =
      MvPolynomial.aeval (fun o : Option C.Idx => o.elim T C.coord) N := by
  have h : ((Polynomial.aeval (C.coord i)).restrictScalars k).comp
      (MvPolynomial.aeval (exchangeVar C T i)) =
      MvPolynomial.aeval (fun o : Option C.Idx => o.elim T C.coord) := by
    refine MvPolynomial.algHom_ext fun o => ?_
    rcases o with _ | j
    · simp [exchangeVar]
    · by_cases h : j = i
      · subst h
        simp [exchangeVar]
      · simp [exchangeVar, h]
  exact DFunLike.congr_fun h N

/-- Definition 16.6.2(c), clearing denominators: a polynomial `φ` over `k(z)` is `N(z, T) / D(z)` with `N ∈ k[z, T]` and `D ∈ k[z]`, `D(z) ≠ 0`. -/
theorem exists_aeval_eq_div (φ : Polynomial (IntermediateField.adjoin k (Set.range C.coord))) :
    ∃ (N : MvPolynomial (Option C.Idx) k) (D : MvPolynomial C.Idx k),
      MvPolynomial.aeval C.coord D ≠ 0 ∧ ∀ t : HahnSeries ℝ κ,
        (φ.map (algebraMap _ (HahnSeries ℝ κ))).eval t =
          MvPolynomial.aeval (fun o : Option C.Idx => o.elim t C.coord) N /
            MvPolynomial.aeval C.coord D := by
  classical
  have hrs : ∀ n, ∃ r s : MvPolynomial C.Idx k, MvPolynomial.aeval C.coord s ≠ 0 ∧
      ((φ.coeff n : _) : HahnSeries ℝ κ) =
        MvPolynomial.aeval C.coord r / MvPolynomial.aeval C.coord s := fun n => by
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff k C.coord _).1 (φ.coeff n).2
    by_cases hs : MvPolynomial.aeval C.coord s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs, div_zero, map_zero, zero_div]⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrs
  set S := Finset.range (φ.natDegree + 1)
  refine ⟨∑ n ∈ S, MvPolynomial.rename some (r n * ∏ m ∈ S.erase n, s m) *
      MvPolynomial.X none ^ n, ∏ n ∈ S, s n, ?_, fun t => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun n _ => hs n
  · have hcomp : (fun o : Option C.Idx => o.elim t C.coord) ∘ some = C.coord := rfl
    rw [eval_eq_sum_range, natDegree_map, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hP : ∏ m ∈ S.erase n, MvPolynomial.aeval C.coord (s m) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun m _ => hs m
    simp only [coeff_map, IntermediateField.algebraMap_apply, hrs n, map_mul, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_rename, hcomp, map_prod, Option.elim_none]
    rw [← Finset.mul_prod_erase S (fun m => MvPolynomial.aeval C.coord (s m)) hn,
      div_mul_eq_mul_div, div_eq_div_iff (hs n) (mul_ne_zero (hs n) hP)]
    ring

/-- Definition 16.6.2(c): for `ψ ∈ F[Y]` with `F = k(z)` and `c, b ∈ F`, `ψ(c + bT) = N(z, T) / D(z)` with `N ∈ k[z, T]` and `D ∈ k[z]`, `D(z) ≠ 0`. -/
theorem exists_eval_add_mul_eq_div
    (ψ : Polynomial (IntermediateField.adjoin k (Set.range C.coord)))
    (c b : IntermediateField.adjoin k (Set.range C.coord)) :
    ∃ (N : MvPolynomial (Option C.Idx) k) (D : MvPolynomial C.Idx k),
      MvPolynomial.aeval C.coord D ≠ 0 ∧ ∀ t : HahnSeries ℝ κ,
        (ψ.map (algebraMap _ (HahnSeries ℝ κ))).eval ((c : HahnSeries ℝ κ) + b * t) =
          MvPolynomial.aeval (fun o : Option C.Idx => o.elim t C.coord) N /
            MvPolynomial.aeval C.coord D := by
  obtain ⟨N, D, hD, h⟩ := exists_aeval_eq_div (ψ.comp (Polynomial.C c + Polynomial.C b * X))
  refine ⟨N, D, hD, fun t => ?_⟩
  rw [← h, Polynomial.map_comp, eval_comp]
  simp

/-- Definition 16.6.2(c): with `T = (U - c) / b` and `ψ(c + bT) = N(z, T) / D(z)`, `ψ(U) = Φ_i(z_i) / D(z)`. -/
theorem eval_eq_aeval_exchangePoly_div {F : IntermediateField k (HahnSeries ℝ κ)}
    {ψ : Polynomial F} (hb0 : b ≠ 0) (i : C.Idx) {N : MvPolynomial (Option C.Idx) k}
    {D : MvPolynomial C.Idx k}
    (hN : ∀ t : HahnSeries ℝ κ, (ψ.map (algebraMap F (HahnSeries ℝ κ))).eval (c + b * t) =
      MvPolynomial.aeval (fun o : Option C.Idx => o.elim t C.coord) N /
        MvPolynomial.aeval C.coord D) :
    (ψ.map (algebraMap F (HahnSeries ℝ κ))).eval U =
      Polynomial.aeval (C.coord i) (exchangePoly C (normalizedVar U c b) i N) /
        MvPolynomial.aeval C.coord D := by
  have hU : c + b * normalizedVar U c b = U := by
    rw [normalizedVar, mul_comm, div_mul_cancel₀ _ hb0]
    ring
  rw [aeval_exchangePoly, ← hN, hU]

/-- Definition 16.6.2(d), the exchange numerator: for `ã = A(z) / B(z)`, the polynomial `A(z_1, …, Y, …, z_d) - T^q B(z_1, …, Y, …, z_d)` over `l'_i`, the numerator of `ã(z_1, …, Y, …, z_d) - T^q`. -/
noncomputable def exchangeNumerator (C : Chart k κ) (T : HahnSeries ℝ κ) (i : C.Idx) (q : ℕ)
    (A B : MvPolynomial C.Idx k) : Polynomial (insideExchangedField C T i) :=
  exchangePoly C T i
    (MvPolynomial.rename some A - MvPolynomial.X none ^ q * MvPolynomial.rename some B)

/-- Definition 16.6.2(d), an exchange point in direction `i`: a zero `w_0 ∈ Ω` of the exchange numerator with `|z_i - w_0|` as small as possible. -/
def IsExchangePoint (C : Chart k κ) (T : HahnSeries ℝ κ) (i : C.Idx) (q : ℕ)
    (A B : MvPolynomial C.Idx k) (w₀ : HahnSeries ℝ κ) : Prop :=
  w₀ ∈ ((exchangeNumerator C T i q A B).map (algebraMap _ (HahnSeries ℝ κ))).roots ∧
    ∀ w ∈ ((exchangeNumerator C T i q A B).map (algebraMap _ (HahnSeries ℝ κ))).roots,
      absVal (C.coord i - w₀) ≤ absVal (C.coord i - w)

/-- Definition 16.6.2(d): if `Ω` is algebraically closed and the exchange numerator is not constant, an exchange point exists. -/
theorem exists_isExchangePoint [IsAlgClosed (HahnSeries ℝ κ)] {i : C.Idx} {q : ℕ}
    {A B : MvPolynomial C.Idx k} (h : 0 < (exchangeNumerator C T i q A B).natDegree) :
    ∃ w₀, IsExchangePoint C T i q A B w₀ := by
  classical
  set P := (exchangeNumerator C T i q A B).map (algebraMap _ (HahnSeries ℝ κ))
  have hP : P ≠ 0 := Polynomial.map_ne_zero (ne_zero_of_natDegree_gt h)
  have hne : P.roots.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root P (by
      rw [degree_map]
      exact (natDegree_pos_iff_degree_pos.1 h).ne')
    exact ⟨w, Multiset.mem_toFinset.2 ((mem_roots hP).2 hw)⟩
  obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image P.roots.toFinset
    (fun w => absVal (C.coord i - w)) hne
  exact ⟨w₀, Multiset.mem_toFinset.1 hw₀, fun w hw => hmin w (Multiset.mem_toFinset.2 hw)⟩

end Singularity.Monomialization
