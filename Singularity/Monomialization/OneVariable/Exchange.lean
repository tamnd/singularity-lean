/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.StandardEtale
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
* `algebraicIndependent_normalizedVar`, `trdeg_insideExchangedField` and `transcendental_coord_insideExchangedField`: the first check after Definition 16.6.2, `z_1, …, z_d, T` are algebraically independent over `k`, `l'_i` has transcendence degree `d` and `z_i` is transcendental over `l'_i`.
* `natDegree_exchangeNumerator_pos` and `exists_isExchangePoint_of_isExchangeDirection`: the second check, in an exchange direction the numerator `A - T^q B` is not constant, so an exchange point exists.

## Choices

The coordinates are the `coord` of a `Chart`, indexed by `S.Idx`, and `F = k(z)` is `IntermediateField.adjoin k (Set.range S.coord)`. In `k[z, T]` the variable `T` is `none` and `z_j` is `some j`. The exchange point is taken among the zeros of the numerator `A - T^q B`, which the book uses to show that zeros exist.

## Proof notes

The book counts transcendence degrees: `trdeg F(U) = d + 1`, so `z_1, …, z_d, T` are algebraically independent. Here the independence of `z_1, …, z_d` is Lemma 13.3.3(a), `IsRegularLocalChart.algebraicIndependent_coord`, which uses (C4), and `T` is transcendental over `F` because `F(T) = F(U)` and `U` is transcendental over `F`. If `A - T^q B` were constant in `Y`, then `A(z) - t^q B(z)` would not depend on `z_i` for every `t`, so `ã` would lie in `k(z_j : j ≠ i)` and its log derivative `∂_i` would vanish, against the exchange direction.

## What is not proved

The exchanged field when the chart needs an étale generator is part of the sixth claim after Statement 16.6.4 and is open in the book.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u v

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

/-- Definition 16.6.2(c), the exchange polynomial at a point `w`: `Φ_i(w) = N(z_1, …, z_{i-1}, w, z_{i+1}, …, z_d, T)`. -/
theorem aeval_exchangePoly_update (i : C.Idx) (N : MvPolynomial (Option C.Idx) k)
    (w : HahnSeries ℝ κ) :
    Polynomial.aeval w (exchangePoly C T i N) = MvPolynomial.aeval
      (Function.update (fun o : Option C.Idx => o.elim T C.coord) (some i) w) N := by
  have h : ((Polynomial.aeval w).restrictScalars k).comp
      (MvPolynomial.aeval (exchangeVar C T i)) = MvPolynomial.aeval
        (Function.update (fun o : Option C.Idx => o.elim T C.coord) (some i) w) := by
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

/-- Definition 16.6.2(d): an element of `k(z)` is a rational function `A(z) / B(z)` with `A, B ∈ k[z]` and `B(z) ≠ 0`. -/
theorem exists_eq_aeval_div {f : HahnSeries ℝ κ}
    (hf : f ∈ IntermediateField.adjoin k (Set.range C.coord)) :
    ∃ A B : MvPolynomial C.Idx k, MvPolynomial.aeval C.coord B ≠ 0 ∧
      f = MvPolynomial.aeval C.coord A / MvPolynomial.aeval C.coord B := by
  obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff k C.coord _).1 hf
  by_cases hs : MvPolynomial.aeval C.coord s = 0
  · exact ⟨0, 1, by simp, by rw [h, hs, div_zero, map_zero, zero_div]⟩
  · exact ⟨r, s, hs, h⟩

/-- Definition 16.6.2(b), the check: if `z_1, …, z_d, T` are algebraically independent over `k`, then `z_i` is transcendental over `l'_i = k(z_j : j ≠ i)(T)`. -/
theorem transcendental_coord_insideExchangedField
    (hind : AlgebraicIndependent k fun o : Option C.Idx => o.elim T C.coord) (i : C.Idx) :
    Transcendental (insideExchangedField C T i) (C.coord i) := by
  set x := fun o : Option C.Idx => o.elim T C.coord with hx
  have himage : x '' {some i}ᶜ = insert T (C.coord '' {i}ᶜ) := by
    ext w
    constructor
    · rintro ⟨_ | j, hj, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, fun h => hj (congrArg some h), rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨none, by simp, rfl⟩
      · exact ⟨some j, by simpa using hj, rfl⟩
  have hon : AlgebraicIndepOn k x (insert (some i) {some i}ᶜ) :=
    hind.comp _ Subtype.val_injective
  have h := ((AlgebraicIndepOn.insert_iff
    (by simp : some i ∉ ({some i}ᶜ : Set (Option C.Idx)))).1 hon).2
  rw [himage] at h
  exact IntermediateField.transcendental_adjoin_iff.2 h

/-- The subfield generated over `k` by an algebraically independent family has transcendence degree the number of its elements: the family is a transcendence basis of it. -/
theorem lift_cardinalMk_eq_trdeg_adjoin {ι : Type v} {y : ι → HahnSeries ℝ κ}
    (hy : AlgebraicIndependent k y) :
    Cardinal.lift.{u} (Cardinal.mk ι) =
      Cardinal.lift.{v} (Algebra.trdeg k (IntermediateField.adjoin k (Set.range y))) := by
  set M := IntermediateField.adjoin k (Set.range y)
  let y' : ι → M := fun j => ⟨y j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hy' : AlgebraicIndependent k y' := hy.of_comp M.val
  have hmap : (IntermediateField.adjoin k (Set.range y')).map M.val = M := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin k (Set.range y') = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).1 (hmap.symm ▸ z.2 :
      (z : HahnSeries ℝ κ) ∈ (IntermediateField.adjoin k (Set.range y')).map M.val)
    rwa [Subtype.ext hwz] at hw
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y')) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop]
    exact ⟨fun z => isAlgebraic_algebraMap (⟨z, IntermediateField.mem_top⟩ :
      (⊤ : IntermediateField k M))⟩
  exact (hy'.isTranscendenceBasis_iff_isAlgebraic.2 this).lift_cardinalMk_eq_trdeg

/-- Definition 16.6.2(b), the check: if `z_1, …, z_d, T` are algebraically independent over `k`, then the exchanged field `l'_i = k(z_j : j ≠ i)(T)` has transcendence degree `d` over `k`, since it is generated by the `d` algebraically independent elements `T` and `z_j`, `j ≠ i`. -/
theorem trdeg_insideExchangedField
    (hind : AlgebraicIndependent k fun o : Option C.Idx => o.elim T C.coord) (i : C.Idx) :
    Algebra.trdeg k (insideExchangedField C T i) = Fintype.card C.Idx := by
  classical
  let e : C.Idx → Option C.Idx := fun j => if j = i then none else some j
  have he : Function.Injective e := by
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [e]
  have hrange : Set.range ((fun o : Option C.Idx => o.elim T C.coord) ∘ e) =
      insert T (C.coord '' {i}ᶜ) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      by_cases h : j = i
      · simp [e, h]
      · exact Set.mem_insert_of_mem _ ⟨j, h, by simp [e, h]⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, by simp [e]⟩
      · exact ⟨j, by simp [e, Set.mem_compl_singleton_iff.1 hj]⟩
  have h := lift_cardinalMk_eq_trdeg_adjoin (hind.comp e he)
  rw [hrange, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  exact h.symm

/-- Definition 16.6.2(d), the check: if `z_1, …, z_d, T` are algebraically independent over `k`, `q > 0` and `ã = A(z) / B(z)` does not lie in `k(z_j : j ≠ i)`, then the exchange numerator `A - T^q B` is not constant. If it were, then `A(z) - t^q B(z)` would not change when `z_i` is replaced by `0`, for every `t`, and `ã` would lie in `k(z_j : j ≠ i)`. -/
theorem natDegree_exchangeNumerator_pos
    (hind : AlgebraicIndependent k fun o : Option C.Idx => o.elim T C.coord) {i : C.Idx}
    {q : ℕ} (hq : 0 < q) {A B : MvPolynomial C.Idx k} {f : HahnSeries ℝ κ}
    (hf : f = MvPolynomial.aeval C.coord A / MvPolynomial.aeval C.coord B)
    (hi : f ∉ IntermediateField.adjoin k (C.coord '' {i}ᶜ)) :
    0 < (exchangeNumerator C T i q A B).natDegree := by
  set N : MvPolynomial (Option C.Idx) k :=
    MvPolynomial.rename some A - MvPolynomial.X none ^ q * MvPolynomial.rename some B with hNdef
  set σ : MvPolynomial (Option C.Idx) k →ₐ[k] MvPolynomial (Option C.Idx) k :=
    MvPolynomial.aeval (Function.update MvPolynomial.X (some i) 0) with hσdef
  set z' := Function.update C.coord i 0 with hz'
  -- evaluating after `σ` puts `z_i = 0`
  have hσ : ∀ y : Option C.Idx → HahnSeries ℝ κ,
      MvPolynomial.aeval y (σ N) = MvPolynomial.aeval (Function.update y (some i) 0) N := by
    intro y
    have h : (MvPolynomial.aeval y).comp σ =
        MvPolynomial.aeval (Function.update y (some i) 0) := by
      refine MvPolynomial.algHom_ext fun o => ?_
      by_cases h : o = some i
      · subst h
        simp [σ]
      · simp [σ, Function.update_of_ne h]
    exact DFunLike.congr_fun h N
  have hN : ∀ (t : HahnSeries ℝ κ) (g : C.Idx → HahnSeries ℝ κ),
      MvPolynomial.aeval (fun o : Option C.Idx => o.elim t g) N =
        MvPolynomial.aeval g A - t ^ q * MvPolynomial.aeval g B := by
    intro t g
    rw [hNdef, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_rename]
    rfl
  have hupd : ∀ t : HahnSeries ℝ κ,
      Function.update (fun o : Option C.Idx => o.elim t C.coord) (some i) 0 =
        fun o => o.elim t z' := by
    intro t
    funext o
    rcases o with _ | j
    · simp
    · simp [z', Function.update_apply]
  -- `A(z') - t^q B(z')` with `z' = (z_1, …, 0, …, z_d)` lies in `k(z_j : j ≠ i)`
  have hmem : ∀ P : MvPolynomial C.Idx k,
      MvPolynomial.aeval z' P ∈ IntermediateField.adjoin k (C.coord '' {i}ᶜ) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem _ a
    | add P R hP hR =>
      rw [map_add]
      exact add_mem hP hR
    | mul_X P j hP =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem hP ?_
      by_cases h : j = i
      · rw [h, hz', Function.update_self]
        exact zero_mem _
      · rw [hz', Function.update_of_ne h]
        exact IntermediateField.subset_adjoin _ _ ⟨j, h, rfl⟩
  by_contra h
  have h0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h)
  -- the numerator is constant in `Y`, so `N = σ N` by the algebraic independence
  have hNσ : N = σ N := by
    refine (algebraicIndependent_iff_injective_aeval.1 hind) ?_
    calc MvPolynomial.aeval (fun o : Option C.Idx => o.elim T C.coord) N
        = Polynomial.aeval (C.coord i) (exchangeNumerator C T i q A B) :=
          (aeval_exchangePoly i N).symm
      _ = Polynomial.aeval 0 (exchangeNumerator C T i q A B) := by
          rw [h0]
          simp
      _ = _ := aeval_exchangePoly_update i N 0
      _ = _ := (hσ _).symm
  have hAB : ∀ t : HahnSeries ℝ κ,
      MvPolynomial.aeval C.coord A - t ^ q * MvPolynomial.aeval C.coord B =
        MvPolynomial.aeval z' A - t ^ q * MvPolynomial.aeval z' B := by
    intro t
    rw [← hN, ← hN, ← hupd, ← hσ, ← hNσ]
  have hA : MvPolynomial.aeval C.coord A = MvPolynomial.aeval z' A := by
    simpa [zero_pow hq.ne'] using hAB 0
  have hB : MvPolynomial.aeval C.coord B = MvPolynomial.aeval z' B := by
    have h1 := hAB 1
    rw [one_pow, one_mul, one_mul, hA] at h1
    exact sub_right_injective h1
  apply hi
  rw [hf, hA, hB]
  exact div_mem (hmem A) (hmem B)

section Independence

variable {F : IntermediateField k (HahnSeries ℝ κ)}

/-- Definition 16.6.2(b), the check: if `S` is a regular local chart of `F`, `U` is transcendental over `F`, `c, b ∈ F` and `b ≠ 0`, then `z_1, …, z_d, T` are algebraically independent over `k`, for `T = (U - c) / b`. The book counts transcendence degrees: `F(U)` has transcendence degree `d + 1` and is generated by `z` and `T`. Here `z` is algebraically independent by Lemma 13.3.3(a), which uses the count (C4), and `T` is transcendental over `F ⊇ k[z]`, since `F(T) = F(U)`. -/
theorem algebraicIndependent_normalizedVar (hC : IsRegularLocalChart F C)
    (hU : Transcendental F U) (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0) :
    AlgebraicIndependent k fun o : Option C.Idx => o.elim (normalizedVar U c b) C.coord := by
  refine AlgebraicIndependent.option_iff.2
    ⟨Monomialization.IsRegularLocalChart.algebraicIndependent_coord hC, ?_⟩
  have hT : Transcendental F (normalizedVar U c b) := fun h => hU
    (isAlgebraic_of_mem_adjoinOne h (by
      rw [adjoinOne_normalizedVar hc hb hb0]
      exact mem_adjoinOne_self))
  have hle : Algebra.adjoin k (Set.range C.coord) ≤ F.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun m => hC.coord_mem m)
  exact Transcendental.of_tower_top_of_subalgebra_le hle hT

/-- Definition 16.6.2(d), the check: the log-dual derivation `d_i` of a regular local chart of `F` kills the elements of `k(z_j : j ≠ i)`, since it kills the `z_j` with `j ≠ i`. -/
theorem IsRegularLocalChart.logDual_eq_zero_of_mem_adjoin (hC : IsRegularLocalChart F C)
    {i : C.Idx} {f : F}
    (hf : (f : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (C.coord '' {i}ᶜ)) :
    IsRegularLocalChart.logDual hC i f = 0 := by
  have hle : IntermediateField.adjoin k (C.coord '' {i}ᶜ) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨j, -, rfl⟩
      exact hC.coord_mem j)
  suffices h : ∀ x (hx : x ∈ IntermediateField.adjoin k (C.coord '' {i}ᶜ)),
      IsRegularLocalChart.logDual hC i ⟨x, hle hx⟩ = 0 from h f hf
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j ≠ i := hj
    have h := IsRegularLocalChart.logDual_coord hC j i
    simp only [hj', ↓reduceIte] at h
    exact h
  | algebraMap a => exact (IsRegularLocalChart.logDual hC i).map_algebraMap a
  | add x y hx hy hx' hy' =>
    have e : (⟨x + y, hle (add_mem hx hy)⟩ : F) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
    rw [e, map_add, hx', hy', add_zero]
  | inv x hx hx' =>
    have e : (⟨x⁻¹, hle (inv_mem hx)⟩ : F) = (⟨x, hle hx⟩ : F)⁻¹ := rfl
    rw [e, Derivation.leibniz_inv, hx', smul_zero]
  | mul x y hx hy hx' hy' =>
    have e : (⟨x * y, hle (mul_mem hx hy)⟩ : F) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ := rfl
    rw [e, Derivation.leibniz, hx', hy', smul_zero, smul_zero, add_zero]

/-- Definition 16.6.2(d), the check: in an exchange direction `i` of `f ∈ F`, `d_i(f) ≠ 0`, so `f ∉ k(z_j : j ≠ i)`. -/
theorem IsExchangeDirection.notMem_adjoin {hC : IsRegularLocalChart F C} {f : F} {i : C.Idx}
    (hi : IsExchangeDirection hC f i) :
    (f : HahnSeries ℝ κ) ∉ IntermediateField.adjoin k (C.coord '' {i}ᶜ) := fun h => by
  have h1 := hi.1
  rw [IsRegularLocalChart.logDual_eq_zero_of_mem_adjoin hC h] at h1
  simp at h1

/-- Definition 16.6.2(d): if `S` is a regular local chart of `F`, `U` is transcendental over `F`, `i` is an exchange direction of `ã = A(z) / B(z)`, `q > 0` and `Ω` is algebraically closed, then an exchange point exists. The exchange numerator is not constant by `natDegree_exchangeNumerator_pos` and `algebraicIndependent_normalizedVar`. The book takes `ã` the normalized approximant and `q = p^j` with `j ≥ 1`. -/
theorem exists_isExchangePoint_of_isExchangeDirection [IsAlgClosed (HahnSeries ℝ κ)]
    (hC : IsRegularLocalChart F C) (hU : Transcendental F U) (hc : c ∈ F) (hb : b ∈ F)
    (hb0 : b ≠ 0) {f : F} {i : C.Idx} (hi : IsExchangeDirection hC f i) {q : ℕ} (hq : 0 < q)
    {A B : MvPolynomial C.Idx k}
    (hf : (f : HahnSeries ℝ κ) = MvPolynomial.aeval C.coord A / MvPolynomial.aeval C.coord B) :
    ∃ w₀, IsExchangePoint C (normalizedVar U c b) i q A B w₀ :=
  exists_isExchangePoint (natDegree_exchangeNumerator_pos
    (algebraicIndependent_normalizedVar hC hU hc hb hb0) hq hf hi.notMem_adjoin)

end Independence

end Singularity.Monomialization
