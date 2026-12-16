/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.NormalForm
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.Main.ZeroDistance
import Singularity.Valuation.GroundFieldTrdeg

/-!
# A monomial chart gives a terminal pair

Proposition 17.2.12 of Volume 10 of the handbook, for `Ω` algebraically closed. Let
`C = (R; x; y; W)` be a monomial chart of a function field `K` in `Ω` with `c ≥ 1` corank
coordinates. By Lemma 13.3.3(c) the ring `R` is the local ring at the centre of `k[z, θ]`, where
`z = (x, y, W)` and `θ ∈ R` is a root of a monic `G ∈ k[z][X]` with `|G'(θ)| = 1`. As in the
book, `θ` and `G` may be any such pair. Setting the
`x` and `y` equal to `0` in the coefficients of `G` gives a monic `G₀ ∈ k[W][X]`, with a Hensel
root `θ₀ ∈ K^h` near `θ`. Then `l = k(x, y_1, …, y_{c - 1}, W, θ₀)` and `T = y_c` form a terminal
pair for `K`, with `l ⊆ K^h` and `cork(l) = c - 1`.

## Main results

* `absVal_eval_sub_eval_lt_one`, `absVal_derivative_eval_sub_eval_lt_one`: the estimate (E1).
* `eq_of_eval_eq_zero_of_absVal_sub_lt_one`: a root `θ` of `G` with `|G'(θ)| = 1` is the only
  root of `G` in the open disc of radius `1` around `θ`.
* `c_eq_corank_of_isMonomialChart`: condition (C4), `c = cork(K)`.
* `exists_isTerminalPair_of_isMonomialChart_of_root`: Proposition 17.2.12, for every `θ` and `G`
  as in Lemma 13.3.3(c).
* `exists_isTerminalPair_of_isMonomialChart`: Proposition 17.2.12 for the `θ` and `G` that
  Lemma 13.3.3(c) constructs.
* `exists_isTerminalPair_of_corank_pos_of_isMonomialChart`: a function field of positive corank
  with a monomial chart has a terminal pair.

## The proof

The proof is the book's. Step 1: the coefficients of `G - G₀` have absolute value less than `1`,
since the `x_i` and `y_j` do and every element of `k[z]` has absolute value at most `1`. Here
this is `absVal_aeval_sub_aeval_lt_one`, by induction on the polynomial over `k`. Step 2: the
root `θ₀` comes from `exists_root_henselizationIn` applied to `K`, `G₀` and `θ`, and it is a
Hensel root of `G₀` near `θ` over `k[z, θ]` (`IsHenselRootNear`). By (E2) for `G₀'` it is a simple
root, so its minimal polynomial over `k(W)`, a factor of `G₀`, has a nonzero derivative, and
`θ₀` is separable over `k(W)`. It is algebraic over `k(W)`, so `trdeg_k l = n - 1` (Step 3). Step 4: by `exists_root_henselizationIn` applied to
`l(T)`, `G` and `θ₀`, the polynomial `G` has a root in `l(T)^h` at distance less than `1` from
`θ₀`, and by uniqueness it is `θ`. So `K = Frac R ⊆ l(T)^h`, and the two henselizations agree.
Step 5: the inequalities `rr(l) ≤ rr(K)` and `s(l) ≤ s(K)` hold because every element of
`l ⊆ K^h` is a limit of elements of `K`, and the reverse ones because `x ∈ l` and `W ∈ l`.

The uniqueness of the Hensel root is proved directly: if `G(θ') = 0` with `h = θ' - θ ≠ 0` and
`|h| < 1`, then `0 = G'(θ) h + c h^2` with `|c| ≤ 1`, so `|G'(θ)| ≤ |h| < 1`.

The book assumes `cork(K) ≥ 1`. By (C4) this is `c ≥ 1`, and the main theorem assumes `c ≥ 1`;
`exists_isTerminalPair_of_corank_pos_of_isMonomialChart` assumes `cork(K) ≥ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Estimates

/-- Step 1 of the proof of Proposition 17.2.12: if `|u_i| ≤ 1`, `|u'_i| ≤ 1` and
`|u_i - u'_i| < 1` for all `i`, then `|P(u) - P(u')| < 1` for every polynomial `P` over `k`. -/
theorem absVal_aeval_sub_aeval_lt_one {ι : Type*} {u u' : ι → HahnSeries ℝ κ}
    (hu : ∀ i, absVal (u i) ≤ 1) (hu' : ∀ i, absVal (u' i) ≤ 1)
    (h : ∀ i, absVal (u i - u' i) < 1) (P : MvPolynomial ι k) :
    absVal (MvPolynomial.aeval u P - MvPolynomial.aeval u' P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, sub_self, map_zero]
    exact zero_lt_one
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact absVal.map_add_lt hp hq
  | mul_X p i hp =>
    have hp1 : absVal (MvPolynomial.aeval u' p) ≤ 1 := by
      refine absVal_le_one_of_mem_adjoin (k := k) (S := Set.range u') (by rintro _ ⟨j, rfl⟩; exact hu' j) ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact AlgHom.mem_range_self _ _
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      show MvPolynomial.aeval u p * u i - MvPolynomial.aeval u' p * u' i =
        (MvPolynomial.aeval u p - MvPolynomial.aeval u' p) * u i +
          MvPolynomial.aeval u' p * (u i - u' i) by ring]
    refine absVal.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hu i)) hp
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hp1) (h i)

/-- The estimate (E1): if the coefficients of `P - Q` have absolute value less than `1`, then
`|P(u) - Q(u)| < 1` for `|u| ≤ 1`. -/
theorem absVal_eval_sub_eval_lt_one {P Q : (HahnSeries ℝ κ)[X]}
    (h : ∀ i, absVal (P.coeff i - Q.coeff i) < 1) {u : HahnSeries ℝ κ} (hu : absVal u ≤ 1) :
    absVal (P.eval u - Q.eval u) < 1 := by
  rw [← eval_sub, eval_eq_sum_range]
  refine absVal.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow, coeff_sub]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hu)) (h i)

/-- The estimate (E1) for the derivatives: if the coefficients of `P - Q` have absolute value
less than `1`, then `|P'(u) - Q'(u)| < 1` for `|u| ≤ 1`. -/
theorem absVal_derivative_eval_sub_eval_lt_one {P Q : (HahnSeries ℝ κ)[X]}
    (h : ∀ i, absVal (P.coeff i - Q.coeff i) < 1) {u : HahnSeries ℝ κ} (hu : absVal u ≤ 1) :
    absVal (P.derivative.eval u - Q.derivative.eval u) < 1 := by
  refine absVal_eval_sub_eval_lt_one (fun i => ?_) hu
  have hi : absVal ((i : HahnSeries ℝ κ) + 1) ≤ 1 :=
    (add_mem (natCast_mem _ i) (one_mem _) : _ ∈ (absVal (κ := κ)).integer)
  rw [coeff_derivative, coeff_derivative, ← sub_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hi) (h (i + 1))

/-- If `|a - b| < 1` and `|b| = 1`, then `|a| = 1`. -/
theorem absVal_eq_one_of_absVal_sub_lt_one {a b : HahnSeries ℝ κ} (hab : absVal (a - b) < 1)
    (hb : absVal b = 1) : absVal a = 1 := by
  rw [show a = b + (a - b) by ring, absVal.map_add_eq_of_lt_left (hb ▸ hab), hb]

/-- The uniqueness of the Hensel root (Definition 13.3.1): let `G` have coefficients of absolute
value at most `1`, and let `θ` be a root of `G` with `|θ| ≤ 1` and `|G'(θ)| = 1`. Then `θ` is the
only root `θ'` of `G` with `|θ' - θ| < 1`. -/
theorem eq_of_eval_eq_zero_of_absVal_sub_lt_one {G : (HahnSeries ℝ κ)[X]}
    (hG : ∀ i, absVal (G.coeff i) ≤ 1) {θ θ' : HahnSeries ℝ κ} (hθ : absVal θ ≤ 1)
    (h0 : G.eval θ = 0) (hd : absVal (G.derivative.eval θ) = 1) (h0' : G.eval θ' = 0)
    (hθθ' : absVal (θ' - θ) < 1) : θ' = θ := by
  set O := (absVal (κ := κ)).integer
  have hθ'1 : absVal θ' ≤ 1 := by
    rw [show θ' = (θ' - θ) + θ by ring]
    exact absVal.map_add_le hθθ'.le hθ
  obtain ⟨q, rfl⟩ : ∃ q : O[X], q.map O.subtype = G :=
    (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hG n⟩, rfl⟩)
  have hev : ∀ (p : O[X]) (x : O), (p.map O.subtype).eval (x : HahnSeries ℝ κ) =
      ((p.eval x : O) : HahnSeries ℝ κ) := fun p x => by
    change (p.map O.subtype).eval (O.subtype x) = O.subtype (p.eval x)
    rw [eval_map, eval₂_at_apply]
  set a : O := ⟨θ, hθ⟩
  set b : O := ⟨θ', hθ'1⟩
  have ha0 : q.eval a = 0 := Subtype.ext (by rw [← hev]; exact h0)
  have hb0 : q.eval b = 0 := Subtype.ext (by rw [← hev]; exact h0')
  have hda : absVal ((q.derivative.eval a : O) : HahnSeries ℝ κ) = 1 := by
    rw [← hev, ← derivative_map]
    exact hd
  by_contra hne
  have hba : b - a ≠ 0 := sub_ne_zero.2 fun h => hne (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := binomExpansion q a (b - a)
  rw [add_sub_cancel, hb0, ha0] at hc
  have hq : q.derivative.eval a = -(c * (b - a)) := by
    have : (b - a) * (q.derivative.eval a + c * (b - a)) = 0 := by linear_combination -hc
    linear_combination (mul_eq_zero.1 this).resolve_left hba
  have hq' : absVal ((q.derivative.eval a : O) : HahnSeries ℝ κ) =
      absVal (c : HahnSeries ℝ κ) * absVal ((b : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) := by
    rw [hq, NegMemClass.coe_neg, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, Valuation.map_neg,
      map_mul]
  rw [hda] at hq'
  have hlt : absVal ((b : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) < 1 := hθθ'
  have hle := mul_le_of_le_one_left zero_le (c.2 : absVal (c : HahnSeries ℝ κ) ≤ 1)
    (b := absVal ((b : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)))
  rw [← hq'] at hle
  exact absurd (hle.trans_lt hlt) (lt_irrefl 1)

end Estimates

section Proposition

/-- Condition (C4) of a monomial chart: the number `c` of corank coordinates is `cork(K)`. -/
theorem c_eq_corank_of_isMonomialChart {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart K C) : C.c = corank K := by
  rw [corank, ← hC.card_eq_trdeg, ← hC.r_eq, ← hC.s_eq]
  simp only [Cardinal.toNat_natCast]
  omega

variable [IsAlgClosed (HahnSeries ℝ κ)] {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Proposition 17.2.12** (a monomial chart gives a terminal pair). Let `K` be a function field
in `Ω` and `C = (R; x_1, …, x_r; y_1, …, y_c; W_1, …, W_s)` a monomial chart of `K` with `c ≥ 1`.
Let `θ` and `G` be as in Lemma 13.3.3(c): `θ ∈ R`, `G` is monic with coefficients in
`k[z] = k[x, y, W]`, `G(θ) = 0`, `|G'(θ)| = 1` and `R` is the local ring at the centre of
`k[z, θ]`. Here `G` is `q` evaluated at `z`, for any monic `q` with coefficients in the polynomial
ring over `k` in the coordinates, and `G₀ ∈ k[W][X]` is `q` evaluated at `(0, 0, W)`, the
polynomial obtained from `G` by setting the `x_i` and `y_j` equal to `0` in its coefficients.
Then `G₀` has a Hensel root `θ₀` near `θ` over `k[z, θ]`, with `|θ₀ - θ| < 1`; it lies in `K^h`
and is separable algebraic over `k(W)`. The field
`l = k(x_1, …, x_r, y_1, …, y_{c - 1}, W_1, …, W_s, θ₀)` and `T = y_c` form a terminal pair
`(l, T)` for `K`, with `l ⊆ K^h` and `cork(l) = c - 1`. -/
theorem exists_isTerminalPair_of_isMonomialChart_of_root (hK : IsFunctionFieldIn K)
    (hC : IsMonomialChart K C) (hc : 0 < C.c) {θ : HahnSeries ℝ κ} (hθR : θ ∈ C.ring)
    {q : (MvPolynomial C.Idx k)[X]} (hqm : q.Monic)
    (hGθ : (q.map (MvPolynomial.aeval C.coord).toRingHom).eval θ = 0)
    (hG'θ : absVal ((q.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))) :
    ∃ θ₀ ∈ henselizationIn K,
      IsHenselRootNear (Algebra.adjoin k (insert θ (Set.range C.coord)))
        (q.map (MvPolynomial.aeval
          (Sum.elim 0 (Sum.elim 0 C.w) : C.Idx → HahnSeries ℝ κ)).toRingHom) θ θ₀ ∧
      absVal (θ₀ - θ) < 1 ∧ IsSeparable (IntermediateField.adjoin k (Set.range C.w)) θ₀ ∧
    ∃ l : IntermediateField k (HahnSeries ℝ κ),
      l = IntermediateField.adjoin k (insert θ₀ (Set.range fun m :
        {m : C.Idx // m ≠ Sum.inr (Sum.inl ⟨C.c - 1, by omega⟩)} => C.coord m)) ∧
      IsTerminalPair K l (C.y ⟨C.c - 1, by omega⟩) ∧ l ≤ henselizationIn K ∧
      corank l = C.c - 1 := by
  classical
  have hR := hC.toIsRegularLocalChart
  set last : C.Idx := Sum.inr (Sum.inl ⟨C.c - 1, by omega⟩) with hlast
  set T := C.y ⟨C.c - 1, by omega⟩ with hT
  set S := Algebra.adjoin k (Set.range C.coord) with hS
  have hcoordK : ∀ m, C.coord m ∈ K := fun m =>
    hR.model.localRing_subset (IsRegularLocalChart.coord_mem hR m)
  have hcoord1 : ∀ m, absVal (C.coord m) ≤ 1 := fun m =>
    hR.model.absVal_le_one (IsRegularLocalChart.coord_mem hR m)
  have hS1 : ∀ a ∈ S, absVal a ≤ 1 := fun a ha =>
    hR.model.absVal_le_one (IsRegularLocalChart.adjoin_coord_le hR ha)
  -- The polynomial `G` and its coefficients in `k[z]`.
  set G := q.map (MvPolynomial.aeval C.coord).toRingHom
  have hGcoeff : ∀ i, G.coeff i = MvPolynomial.aeval C.coord (q.coeff i) := fun i =>
    coeff_map _ _
  have hGS : ∀ i, G.coeff i ∈ S := fun i => by
    rw [hGcoeff, hS, Algebra.adjoin_range_eq_range_aeval]
    exact AlgHom.mem_range_self _ _
  have hG1 : ∀ i, absVal (G.coeff i) ≤ 1 := fun i => hS1 _ (hGS i)
  -- The polynomial `G₀`: the coordinates `x` and `y` are set equal to `0`.
  have hind := IsRegularLocalChart.algebraicIndependent_coord hR
  set w' : C.Idx → HahnSeries ℝ κ := Sum.elim 0 (Sum.elim 0 C.w) with hw'
  have hw'1 : ∀ m, absVal (w' m) ≤ 1 := by
    rintro (i | j | j)
    · simp [hw']
    · simp [hw']
    · exact hcoord1 (Sum.inr (Sum.inr j))
  have hdiff : ∀ m, absVal (C.coord m - w' m) < 1 := by
    rintro (i | j | j)
    · simpa [hw', Chart.coord] using hR.absVal_z_lt_one i
    · simpa [hw', Chart.coord] using hR.absVal_y_lt_one j
    · simp [hw', Chart.coord]
  have hw'W : ∀ P : MvPolynomial C.Idx k,
      MvPolynomial.aeval w' P ∈ Algebra.adjoin k (Set.range C.w) := fun P => by
    have hmem : MvPolynomial.aeval w' P ∈ Algebra.adjoin k (Set.range w') := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact AlgHom.mem_range_self _ _
    refine Algebra.adjoin_le ?_ hmem
    rintro _ ⟨i | j | j, rfl⟩
    · exact zero_mem _
    · exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
  set G₀ := q.map (MvPolynomial.aeval w').toRingHom
  have hG₀coeff : ∀ i, G₀.coeff i = MvPolynomial.aeval w' (q.coeff i) := fun i =>
    coeff_map _ _
  have hG₀m : G₀.Monic := hqm.map _
  have hGG₀ : ∀ i, absVal (G.coeff i - G₀.coeff i) < 1 := fun i => by
    rw [hGcoeff, hG₀coeff]
    exact absVal_aeval_sub_aeval_lt_one hcoord1 hw'1 hdiff _
  have hG₀G : ∀ i, absVal (G₀.coeff i - G.coeff i) < 1 := fun i => by
    rw [Valuation.map_sub_swap]
    exact hGG₀ i
  have hG₀1 : ∀ i, absVal (G₀.coeff i) ≤ 1 := fun i => by
    rw [show G₀.coeff i = G.coeff i - (G.coeff i - G₀.coeff i) by ring]
    exact absVal.map_sub_le (hG1 i) (hGG₀ i).le
  -- Step 2: the Hensel root `θ₀` of `G₀` near `θ`.
  have hθK : θ ∈ K := hR.model.localRing_subset hθR
  have hθ1 : absVal θ ≤ 1 := hR.model.absVal_le_one hθR
  have hWK : Algebra.adjoin k (Set.range C.w) ≤ K.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hcoordK (Sum.inr (Sum.inr j)))
  obtain ⟨θ₀, hθ₀K, hG₀θ₀, hθ₀θ⟩ := exists_root_henselizationIn K hG₀m
    (fun i => le_henselizationIn K (by rw [hG₀coeff]; exact hWK (hw'W _))) hG₀1
    (le_henselizationIn K hθK) hθ1
    (by
      have := absVal_eval_sub_eval_lt_one hG₀G hθ1
      rwa [hGθ, sub_zero] at this)
    (absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hG₀G hθ1) hG'θ)
  have hθ₀1 : absVal θ₀ ≤ 1 := by
    rw [show θ₀ = (θ₀ - θ) + θ by ring]
    exact absVal.map_add_le hθ₀θ.le hθ1
  -- Step 3: the field `l` and its transcendence degree.
  set f : {m : C.Idx // m ≠ last} → HahnSeries ℝ κ := fun m => C.coord m with hf
  set l := IntermediateField.adjoin k (insert θ₀ (Set.range f)) with hl
  set E := IntermediateField.adjoin k (Set.range f) with hE
  have hcl : ∀ m, m ≠ last → C.coord m ∈ l := fun m hm =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨⟨m, hm⟩, rfl⟩)
  have hθ₀l : θ₀ ∈ l := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hlK : l ≤ henselizationIn K := IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨hθ₀K, by
      rintro _ ⟨m, rfl⟩
      exact le_henselizationIn K (hcoordK m)⟩)
  have hWE : Algebra.adjoin k (Set.range C.w) ≤ E.toSubalgebra := Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨⟨Sum.inr (Sum.inr j), by simp [hlast]⟩, rfl⟩)
  have hθ₀E : IsAlgebraic E θ₀ := by
    obtain ⟨p, hp⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts (f := algebraMap E _) G₀).2
      fun n => ⟨⟨G₀.coeff n, by rw [hG₀coeff]; exact hWE (hw'W _)⟩, rfl⟩)
    refine ⟨p, fun h0 => hG₀m.ne_zero (by rw [← hp, h0, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, ← eval_map, hp, hG₀θ₀]
  have hEl : E ≤ l := IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)
  have hlE : ∀ y ∈ l, IsAlgebraic E y := fun y hy => by
    refine isAlgebraic_of_mem_adjoin ?_ hy
    rintro t (rfl | ⟨m, rfl⟩)
    · exact hθ₀E
    · exact isAlgebraic_algebraMap (⟨f m, IntermediateField.subset_adjoin k _ ⟨m, rfl⟩⟩ : E)
  have hindf : AlgebraicIndependent k f := hind.comp _ Subtype.val_injective
  have htl : Algebra.trdeg k l = ((C.r + C.c + C.s - 1 : ℕ) : Cardinal) := by
    rw [trdeg_eq_of_isAlgebraic hEl hlE]
    have h := (isTranscendenceBasis_adjoinRangeElem hindf).lift_cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unique] at h
    simp only [Cardinal.lift_natCast, Cardinal.lift_id'] at h
    rw [← Cardinal.lift_inj.{u, 0}, ← h]
    simp only [Cardinal.lift_natCast]
    congr 1
    omega
  -- Condition 1 and the function field `l`.
  have hr : 0 < C.r := by
    obtain ⟨g, hg, h0, h1⟩ := hK.2
    have hg0 : g ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have hord : g.order ≠ 0 := fun h => h1 (by rw [absVal_of_ne_zero hg0, h]; simp)
    have hpos : 0 < ratRank K := by
      rw [ratRank, rank_pos_iff_exists_ne_zero]
      exact ⟨⟨_, Submodule.subset_span ⟨g, hg, hg0, rfl⟩⟩, fun h => hord (congrArg Subtype.val h)⟩
    rw [← hC.r_eq] at hpos
    exact_mod_cast hpos
  have hlfun : IsFunctionFieldIn l :=
    ⟨IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).insert _), C.z ⟨0, hr⟩,
      hcl (Sum.inl ⟨0, hr⟩) (by simp [hlast]), (Valuation.ne_zero_iff _).2 (hR.z_ne_zero _),
      (hR.absVal_z_lt_one _).ne⟩
  have htrdeg : Algebra.trdeg k l + 1 = Algebra.trdeg k K := by
    rw [htl, ← hR.card_eq_trdeg]
    norm_cast
    omega
  -- Step 4: `l(T)^h = K^h`.
  set M := adjoinOne l T with hM
  have hcoordM : ∀ m, C.coord m ∈ M := fun m => by
    by_cases hm : m = last
    · rw [hm]
      exact mem_adjoinOne_self
    · exact le_adjoinOne l T (hcl m hm)
  have hMH := le_henselizationIn M
  have hSM : S ≤ M.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact hcoordM m)
  have hG'int : ∀ i, G.coeff i ∈ (absVal (κ := κ)).integer := hG1
  obtain ⟨θ', hθ'M, hGθ', hθ'θ₀⟩ := exists_root_henselizationIn M (hqm.map _)
    (fun i => hMH (hSM (hGS i))) hG1
    (hMH (le_adjoinOne l T hθ₀l)) hθ₀1
    (by
      have := absVal_eval_sub_eval_lt_one hGG₀ hθ₀1
      rwa [hG₀θ₀, sub_zero] at this)
    (absVal_eq_one_of_absVal_sub_lt_one
      ((absVal_eval_sub_eval_le _ (coeff_derivative_mem_integer hG'int) hθ₀1 hθ1).trans_lt hθ₀θ)
      hG'θ)
  have hθ'θ : θ' = θ := eq_of_eval_eq_zero_of_absVal_sub_lt_one hG1 hθ1 hGθ hG'θ hGθ'
    (by
      rw [show θ' - θ = (θ' - θ₀) + (θ₀ - θ) by ring]
      exact absVal.map_add_lt hθ'θ₀ hθ₀θ)
  rw [hθ'θ] at hθ'M
  have hB : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ (henselizationIn M).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθ'M, by
      rintro _ ⟨m, rfl⟩
      exact hMH (hcoordM m)⟩)
  have hmodel : ∀ y ∈ C.model, y ∈ henselizationIn M := fun y hy => by
    have hy' : y ∈ C.ring := mem_localRing_of_mem hy
    rw [hring] at hy'
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hy'
    exact div_mem (hB ha) (hB hs)
  have hKM : K ≤ henselizationIn M := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hR.model.2.2.1 x hx
    exact div_mem (hmodel a ha) (hmodel b hb)
  have hMK : M ≤ henselizationIn K := adjoinOne_le hlK (le_henselizationIn K (hcoordK last))
  have hhens : henselizationIn M = henselizationIn K := le_antisymm
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn K) hMK)
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn M) hKM)
  -- Step 5: the invariants.
  have happrox : ∀ z ∈ l, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K, absVal (z - c) < ε := fun z hz ε hε =>
    (mem_henselizationIn_iff.1 (hlK hz)).2 ε hε
  have hrr : ratRank l = ratRank K := by
    refine le_antisymm (ratRank_le_of_forall_exists_absVal_sub_lt happrox) ?_
    rw [← hC.r_eq]
    have hv : LinearIndependent ℚ fun i => (C.z i).order :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).1 hC.order_linearIndependent
    have hle : Submodule.span ℚ (Set.range fun i => (C.z i).order) ≤
        Submodule.span ℚ {x : ℝ | ∃ g ∈ l, g ≠ 0 ∧ g.order = x} :=
      Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨C.z i, hcl (Sum.inl i) (by simp [hlast]), hR.z_ne_zero i, rfl⟩)
    have hrank := Submodule.rank_mono hle
    rw [rank_span hv, Cardinal.mk_range_eq _ hv.injective, Cardinal.mk_fin] at hrank
    exact hrank
  have hss : residueTrdeg l = residueTrdeg K := by
    refine le_antisymm (residueTrdeg_le_of_forall_exists_absVal_sub_lt happrox) ?_
    rw [← hC.s_eq]
    have hW : AlgebraicIndependent k fun j =>
        (⟨residue (C.w j), IntermediateField.subset_adjoin k _
          ⟨C.w j, ⟨hcl (Sum.inr (Sum.inr j)) (by simp [hlast]), hcoord1 (Sum.inr (Sum.inr j))⟩,
            rfl⟩⟩ : IntermediateField.adjoin k (residueSet l)) :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin k (residueSet l)).val
        hR.residue_algebraicIndependent
    have h : (C.s : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (residueSet l)) := by
      simpa using hW.lift_cardinalMk_le_trdeg
    exact h
  have hcork : corank l = C.c - 1 := by
    rw [corank, htl, hrr, hss, ← hC.r_eq, ← hC.s_eq]
    simp only [Cardinal.toNat_natCast]
    omega
  -- Step 2, the rest: `θ₀` is a Hensel root of `G₀` near `θ`, a simple root, and separable over
  -- `k(W)`.
  have hG₀'θ : absVal (G₀.derivative.eval θ) = 1 :=
    absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hG₀G hθ1) hG'θ
  have hG₀int : ∀ i, G₀.coeff i ∈ (absVal (κ := κ)).integer := hG₀1
  have hG₀'θ₀ : absVal (G₀.derivative.eval θ₀) = 1 :=
    absVal_eq_one_of_absVal_sub_lt_one
      ((absVal_eval_sub_eval_le _ (coeff_derivative_mem_integer hG₀int) hθ₀1 hθ1).trans_lt hθ₀θ)
      hG₀'θ
  set A := Algebra.adjoin k (insert θ (Set.range C.coord)) with hA
  have hWA : Algebra.adjoin k (Set.range C.w) ≤ A :=
    Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩
      exact Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr j), rfl⟩)
  have hHR : IsHenselRootNear A G₀ θ θ₀ :=
    ⟨fun i => by rw [hG₀coeff]; exact hWA (hw'W _), hG₀m, Algebra.subset_adjoin (Set.mem_insert _ _),
      by
        rw [hG₀'θ, one_pow]
        have := absVal_eval_sub_eval_lt_one hG₀G hθ1
        rwa [hGθ, sub_zero] at this,
      hG₀θ₀, by rw [hG₀'θ]; exact hθ₀θ⟩
  set EW := IntermediateField.adjoin k (Set.range C.w) with hEW
  have hWEW : Algebra.adjoin k (Set.range C.w) ≤ EW.toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin k _
  obtain ⟨pW, hpW⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts (f := algebraMap EW _) G₀).2
    fun n => ⟨⟨G₀.coeff n, by rw [hG₀coeff]; exact hWEW (hw'W _)⟩, rfl⟩)
  have hsep : IsSeparable EW θ₀ := by
    have hpW0 : pW ≠ 0 := fun h0 => hG₀m.ne_zero (by rw [← hpW, h0, Polynomial.map_zero])
    have hroot : aeval θ₀ pW = 0 := by rw [aeval_def, ← eval_map, hpW, hG₀θ₀]
    have hint : IsIntegral EW θ₀ := (isAlgebraic_iff_isIntegral).1 ⟨pW, hpW0, hroot⟩
    obtain ⟨h, hh⟩ := minpoly.dvd EW θ₀ hroot
    show (minpoly EW θ₀).Separable
    refine (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun hm => ?_
    have hd : aeval θ₀ (derivative pW) = 0 := by
      rw [hh, derivative_mul, hm, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
    rw [aeval_def, ← eval_map, ← derivative_map, hpW] at hd
    rw [hd, map_zero] at hG₀'θ₀
    exact zero_ne_one hG₀'θ₀
  refine ⟨θ₀, hθ₀K, hHR, hθ₀θ, hsep, l, rfl, ⟨hlfun, htrdeg, ?_, hrr, hss⟩, hlK, hcork⟩
  rw [henselization_eq_henselizationIn, henselization_eq_henselizationIn, hhens]


/-- **Proposition 17.2.12** for the element `θ` and the polynomial `G` given by Lemma 13.3.3(c),
with `G` the image of the minimal polynomial of `θ` over `k(z)`: such `θ` and `G` exist, and
`exists_isTerminalPair_of_isMonomialChart_of_root` applies to them. -/
theorem exists_isTerminalPair_of_isMonomialChart (hK : IsFunctionFieldIn K)
    (hC : IsMonomialChart K C) (hc : 0 < C.c) :
    ∃ θ ∈ C.ring, ∃ q : (MvPolynomial C.Idx k)[X], q.Monic ∧
      (q.map (MvPolynomial.aeval C.coord).toRingHom).eval θ = 0 ∧
      absVal ((q.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
    ∃ θ₀ ∈ henselizationIn K,
      IsHenselRootNear (Algebra.adjoin k (insert θ (Set.range C.coord)))
        (q.map (MvPolynomial.aeval
          (Sum.elim 0 (Sum.elim 0 C.w) : C.Idx → HahnSeries ℝ κ)).toRingHom) θ θ₀ ∧
      absVal (θ₀ - θ) < 1 ∧ IsSeparable (IntermediateField.adjoin k (Set.range C.w)) θ₀ ∧
    ∃ l : IntermediateField k (HahnSeries ℝ κ),
      l = IntermediateField.adjoin k (insert θ₀ (Set.range fun m :
        {m : C.Idx // m ≠ Sum.inr (Sum.inl ⟨C.c - 1, by omega⟩)} => C.coord m)) ∧
      IsTerminalPair K l (C.y ⟨C.c - 1, by omega⟩) ∧ l ≤ henselizationIn K ∧
      corank l = C.c - 1 := by
  classical
  have hR := hC.toIsRegularLocalChart
  set S := Algebra.adjoin k (Set.range C.coord)
  -- Lemma 13.3.3(c): the element `θ` and its polynomial `G`.
  obtain ⟨θ, hθR, hcoeff, hd, hring⟩ := IsRegularLocalChart.exists_minpoly_root hR
  set F := IntermediateField.adjoin k (Set.range C.coord)
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h] at hd
    simp at hd
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap S (HahnSeries ℝ κ))
    ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, by rw [coeff_map]; rfl⟩)
    ((minpoly.monic hint).map (algebraMap F (HahnSeries ℝ κ)))
  -- The same polynomial with coefficients in the polynomial ring in the coordinates.
  have hind := IsRegularLocalChart.algebraicIndependent_coord hR
  set q' := q.map (hind.aevalEquiv.symm : S →+* MvPolynomial C.Idx k) with hq'
  have hGq : q'.map (MvPolynomial.aeval C.coord).toRingHom = q.map (algebraMap S _) := by
    rw [hq', Polynomial.map_map]
    congr 1
    refine RingHom.ext fun s => ?_
    change MvPolynomial.aeval C.coord (hind.aevalEquiv.symm s) = (s : HahnSeries ℝ κ)
    rw [← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  have hGθ : (q'.map (MvPolynomial.aeval C.coord).toRingHom).eval θ = 0 := by
    rw [hGq, hq, eval_map, ← aeval_def, minpoly.aeval]
  have hG'θ : absVal ((q'.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ) = 1 := by
    rw [hGq, hq, derivative_map, eval_map, ← aeval_def]
    exact hd
  exact ⟨θ, hθR, q', hqm.map _, hGθ, hG'θ, hring,
    exists_isTerminalPair_of_isMonomialChart_of_root hK hC hc hθR (hqm.map _) hGθ hG'θ hring⟩

/-- Proposition 17.2.12, the form used for Statement T: a function field `K` in `Ω` with
`cork(K) ≥ 1` and a monomial chart has a terminal pair `(l, T)`, with `l ⊆ K^h` and
`cork(l) = cork(K) - 1`. -/
theorem exists_isTerminalPair_of_corank_pos_of_isMonomialChart (hK : IsFunctionFieldIn K)
    (hC : IsMonomialChart K C) (h : 0 < corank K) :
    ∃ l T, IsTerminalPair K l T ∧ l ≤ henselizationIn K ∧ corank l = corank K - 1 := by
  rw [← c_eq_corank_of_isMonomialChart hC] at h ⊢
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, l, -, hl, hlK, hcork⟩ :=
    exists_isTerminalPair_of_isMonomialChart hK hC h
  exact ⟨l, _, hl, hlK, hcork⟩

end Proposition

end Singularity.Monomialization
