/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Main.ChartTerminalPair

/-!
# A tower inside the henselization from a monomial chart

Let `C = (R; x; y; W)` be a monomial chart of a function field `K` in `Ω` with `c ≥ 1`. Proposition 17.2.12 (`Monomialization.exists_isTerminalPair_of_isMonomialChart_of_root`) gives a Hensel root `θ₀ ∈ K^h` of `G₀`, the polynomial `G` of Lemma 13.3.3(c) with the `x` and `y` set to `0`. This file repackages its output as a tower of fields inside `K^h`:

`L_j = k(θ₀, x, y_1, …, y_j, W)` for `0 ≤ j ≤ c`, with `L_{j+1} = L_j(y_{j+1})`, `cork(L_j) = j`, `L_c ⊆ K^h` and `K ⊆ L_c^h`.

So the bottom field `L_0` has corank `0`, and `K` lies in the henselization of the top field `L_c`. The tower also records what a map defined on `L_c` needs in order to reach `K`. Here `G` is the minimal polynomial of `θ` over `k(z)`, with `z = (x, y, W)`, and `K = k(z)(θ)`. The pair `(G₀, θ₀)` is a polynomial model of `L_c`, since `|G₀'(θ₀)| = 1`. And `θ` is the Hensel root of `G` near `θ₀`, since `|G(θ₀)| < 1` and `|G'(θ₀)| = 1`.

## Main definitions and results

* `Charts.Chart.IsTowerIdx`: the coordinates kept at level `j`, namely every `x` and `W` and the `y_i` with `i < j`.
* `Charts.towerField`: the field `L_j = k(θ₀, x, y_1, …, y_j, W)`.
* `Charts.towerField_succ`: `L_{j+1} = L_j(y_{j+1})`.
* `Charts.exists_henselTower_of_isMonomialChart`: the tower, with `cork(L_j) = j`, `L_c ⊆ K^h` and `K ⊆ L_c^h`.

## The proof

The minimal polynomial of `θ` over `k(z)` has coefficients in `k[z]` and a unit derivative at `θ` (Lemma 13.3.3(c), `IsRegularLocalChart.exists_minpoly_root`), so Proposition 17.2.12 applies to it. The estimates on `G`, `G₀`, `θ` and `θ₀` follow from `|θ - θ₀| < 1` and from the coefficients of `G - G₀` having absolute value less than `1`. For `j ≤ c` the field `L_j` is algebraic over `k` adjoined `r + j + s` algebraically independent coordinates, which gives its transcendence degree. Its rational rank is `r` and its residue transcendence degree is `s`: the upper bounds hold because `L_j ⊆ K^h`, and the lower bounds because `x` and `W` lie in `L_j`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Chart

/-- The coordinates kept at level `j` of the tower: every monomial coordinate `x`, every residue
coordinate `W`, and the coordinates `y_i` with `i < j`. -/
def IsTowerIdx (C : Chart k κ) (j : ℕ) : C.Idx → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inl i) => (i : ℕ) < j
  | Sum.inr (Sum.inr _) => True

theorem IsTowerIdx.mono {C : Chart k κ} {j j' : ℕ} (h : j ≤ j') {m : C.Idx}
    (hm : C.IsTowerIdx j m) : C.IsTowerIdx j' m := by
  rcases m with i | i | i
  · trivial
  · exact lt_of_lt_of_le (show (i : ℕ) < j from hm) h
  · trivial

/-- The coordinates of level `j ≤ c`, indexed by `Fin r ⊕ (Fin j ⊕ Fin s)`. -/
def towerCoord (C : Chart k κ) {j : ℕ} (hj : j ≤ C.c) :
    Fin C.r ⊕ (Fin j ⊕ Fin C.s) → HahnSeries ℝ κ :=
  C.coord ∘ Sum.map id (Sum.map (Fin.castLE hj) id)

theorem image_isTowerIdx_eq_range (C : Chart k κ) {j : ℕ} (hj : j ≤ C.c) :
    C.coord '' {m | C.IsTowerIdx j m} = Set.range (C.towerCoord hj) := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases m with i | i | i
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨i, hm⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr i), rfl⟩
  · rintro ⟨i | i | i, rfl⟩
    · exact ⟨Sum.inl i, trivial, rfl⟩
    · exact ⟨Sum.inr (Sum.inl (Fin.castLE hj i)), show (i : ℕ) < j from i.2, rfl⟩
    · exact ⟨Sum.inr (Sum.inr i), trivial, rfl⟩

end Chart

/-- The field `L_j = k(θ₀, x, y_1, …, y_j, W)` of the tower of a chart `C` and an element `θ₀`. -/
noncomputable def towerField (C : Chart k κ) (θ₀ : HahnSeries ℝ κ) (j : ℕ) :
    IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k (insert θ₀ (C.coord '' {m | C.IsTowerIdx j m}))

variable {C : Chart k κ} {θ₀ : HahnSeries ℝ κ}

theorem coord_mem_towerField {j : ℕ} {m : C.Idx} (hm : C.IsTowerIdx j m) :
    C.coord m ∈ towerField C θ₀ j :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩)

theorem mem_towerField_self (j : ℕ) : θ₀ ∈ towerField C θ₀ j :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

theorem towerField_mono {j j' : ℕ} (h : j ≤ j') : towerField C θ₀ j ≤ towerField C θ₀ j' :=
  IntermediateField.adjoin.mono k _ _ (Set.insert_subset_insert
    (Set.image_mono fun _ hm => Chart.IsTowerIdx.mono h hm))

theorem towerField_fg (j : ℕ) : (towerField C θ₀ j).FG :=
  IntermediateField.fg_adjoin_of_finite (((Set.toFinite _).image _).insert _)

/-- The top of the tower is `L_c = k(θ₀, z)`. -/
theorem towerField_c : towerField C θ₀ C.c =
    IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) := by
  have h : {m | C.IsTowerIdx C.c m} = Set.univ := by
    ext m
    rcases m with i | i | i
    · exact iff_of_true trivial trivial
    · exact iff_of_true (show (i : ℕ) < C.c from i.2) trivial
    · exact iff_of_true trivial trivial
  rw [towerField, h, Set.image_univ]

/-- **The steps of the tower:** `L_{j+1} = L_j(y_{j+1})`. -/
theorem towerField_succ (j : Fin C.c) :
    towerField C θ₀ (j + 1) = adjoinOne (towerField C θ₀ j) (C.y j) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
    (adjoinOne_le (towerField_mono (Nat.le_succ _))
      (coord_mem_towerField (m := Sum.inr (Sum.inl j)) (Nat.lt_succ_self _)))
  rintro _ (rfl | ⟨m, hm, rfl⟩)
  · exact le_adjoinOne _ _ (mem_towerField_self _)
  rcases m with i | i | i
  · exact le_adjoinOne _ _ (coord_mem_towerField trivial)
  · by_cases hij : (i : ℕ) < j
    · exact le_adjoinOne _ _ (coord_mem_towerField hij)
    · have : i = j := Fin.ext (by have : (i : ℕ) < j + 1 := hm; omega)
      subst this
      exact mem_adjoinOne_self
  · exact le_adjoinOne _ _ (coord_mem_towerField trivial)

section Tower

variable [IsAlgClosed (HahnSeries ℝ κ)] {K : IntermediateField k (HahnSeries ℝ κ)}

/-- A subfield `M ⊆ K^h` that contains the monomial and residue coordinates of a monomial chart
of `K` has rational rank `r` and residue transcendence degree `s`. -/
theorem ratRank_eq_and_residueTrdeg_eq_of_le_henselizationIn (hC : IsMonomialChart K C)
    {M : IntermediateField k (HahnSeries ℝ κ)} (hMK : M ≤ henselizationIn K)
    (hz : ∀ i, C.z i ∈ M) (hw : ∀ l, C.w l ∈ M) :
    ratRank M = C.r ∧ residueTrdeg M = C.s := by
  have hR := hC.toIsRegularLocalChart
  have happrox : ∀ z ∈ M, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K, absVal (z - c) < ε := fun z hz ε hε =>
    (mem_henselizationIn_iff.1 (hMK hz)).2 ε hε
  refine ⟨le_antisymm (hC.r_eq ▸ ratRank_le_of_forall_exists_absVal_sub_lt happrox) ?_,
    le_antisymm (hC.s_eq ▸ residueTrdeg_le_of_forall_exists_absVal_sub_lt happrox) ?_⟩
  · have hv : LinearIndependent ℚ fun i => (C.z i).order :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).1 hC.order_linearIndependent
    have hle : Submodule.span ℚ (Set.range fun i => (C.z i).order) ≤
        Submodule.span ℚ {x : ℝ | ∃ g ∈ M, g ≠ 0 ∧ g.order = x} :=
      Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨C.z i, hz i, hR.z_ne_zero i, rfl⟩)
    have hrank := Submodule.rank_mono hle
    rw [rank_span hv, Cardinal.mk_range_eq _ hv.injective, Cardinal.mk_fin] at hrank
    exact hrank
  · have hcoord1 : ∀ m, absVal (C.coord m) ≤ 1 := fun m =>
      hR.model.absVal_le_one (IsRegularLocalChart.coord_mem hR m)
    have hW : AlgebraicIndependent k fun j =>
        (⟨residue (C.w j), IntermediateField.subset_adjoin k _
          ⟨C.w j, ⟨hw j, hcoord1 (Sum.inr (Sum.inr j))⟩, rfl⟩⟩ :
            IntermediateField.adjoin k (residueSet M)) :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin k (residueSet M)).val
        hR.residue_algebraicIndependent
    exact (by simpa using hW.lift_cardinalMk_le_trdeg :
      (C.s : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (residueSet M)))

/-- **A tower inside the henselization from a monomial chart** (Proposition 17.2.12, repackaged).
Let `C` be a monomial chart of a function field `K` in `Ω` with `c ≥ 1`. There are `θ ∈ R`, the
polynomial `q` over `k[z]` whose image `G` is the minimal polynomial of `θ` over `k(z)`, with
`R = k[z, θ]` localized and `K = k(z, θ)`, and the Hensel root `θ₀ ∈ K^h` of `G₀ = q(0, 0, W)`
near `θ`, such that:

* `G₀(θ₀) = 0` and `|G₀'(θ₀)| = 1`, `|θ₀| ≤ 1` and `|θ - θ₀| < 1`;
* `|G(θ₀)| < 1` and `|G'(θ₀)| = 1`, so `θ` is the Hensel root of `G` near `θ₀`;
* the fields `L_j = k(θ₀, x, y_1, …, y_j, W)` are finitely generated, `L_{j+1} = L_j(y_{j+1})`,
  `cork(L_j) = j` for `j ≤ c`, `L_c = k(θ₀, z)`, `L_c ⊆ K^h` and `K ⊆ L_c^h`. -/
theorem exists_henselTower_of_isMonomialChart (hK : IsFunctionFieldIn K)
    (hC : IsMonomialChart K C) (hc : 0 < C.c) :
    ∃ θ ∈ C.ring, ∃ θ₀ ∈ henselizationIn K, ∃ q : (MvPolynomial C.Idx k)[X], q.Monic ∧
      (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).map (algebraMap _ _) =
        q.map (MvPolynomial.aeval C.coord).toRingHom ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      K = IntermediateField.adjoin k (insert θ (Set.range C.coord)) ∧
      (q.map (MvPolynomial.aeval
        (Sum.elim 0 (Sum.elim 0 C.w) : C.Idx → HahnSeries ℝ κ)).toRingHom).eval θ₀ = 0 ∧
      absVal ((q.map (MvPolynomial.aeval
        (Sum.elim 0 (Sum.elim 0 C.w) : C.Idx → HahnSeries ℝ κ)).toRingHom).derivative.eval θ₀) =
          1 ∧
      absVal θ₀ ≤ 1 ∧ absVal (θ - θ₀) < 1 ∧
      absVal ((q.map (MvPolynomial.aeval C.coord).toRingHom).eval θ₀) < 1 ∧
      absVal ((q.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ₀) = 1 ∧
      (∀ j, (towerField C θ₀ j).FG) ∧
      (∀ j : Fin C.c, towerField C θ₀ (j + 1) = adjoinOne (towerField C θ₀ j) (C.y j)) ∧
      (∀ j ≤ C.c, corank (towerField C θ₀ j) = j) ∧
      towerField C θ₀ C.c = IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) ∧
      towerField C θ₀ C.c ≤ henselizationIn K ∧ K ≤ henselizationIn (towerField C θ₀ C.c) := by
  classical
  have hR := hC.toIsRegularLocalChart
  set S := Algebra.adjoin k (Set.range C.coord) with hS
  set F := IntermediateField.adjoin k (Set.range C.coord)
  -- Lemma 13.3.3(c): `θ` and its minimal polynomial over `k(z)`, with coefficients in `k[z]`.
  obtain ⟨θ, hθR, hcoeff, hd, hring⟩ := IsRegularLocalChart.exists_minpoly_root hR
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h] at hd
    simp at hd
  obtain ⟨q₁, hq₁, -, hq₁m⟩ := lifts_and_degree_eq_and_monic (f := algebraMap S (HahnSeries ℝ κ))
    ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, by rw [coeff_map]; rfl⟩)
    ((minpoly.monic hint).map (algebraMap F (HahnSeries ℝ κ)))
  have hind := IsRegularLocalChart.algebraicIndependent_coord hR
  set q := q₁.map (hind.aevalEquiv.symm : S →+* MvPolynomial C.Idx k) with hq
  have hGq : q.map (MvPolynomial.aeval C.coord).toRingHom = q₁.map (algebraMap S _) := by
    rw [hq, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun s => ?_
    change MvPolynomial.aeval C.coord (hind.aevalEquiv.symm s) = (s : HahnSeries ℝ κ)
    rw [← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  have hqm : q.Monic := hq₁m.map _
  set G := q.map (MvPolynomial.aeval C.coord).toRingHom with hGdef
  have hmin : (minpoly F θ).map (algebraMap F _) = G := hq₁.symm.trans hGq.symm
  have hGθ : G.eval θ = 0 := by rw [← hmin, eval_map, ← aeval_def, minpoly.aeval]
  have hG'θ : absVal (G.derivative.eval θ) = 1 := by
    rw [← hmin, derivative_map, eval_map, ← aeval_def]
    exact hd
  -- Proposition 17.2.12.
  obtain ⟨θ₀, hθ₀K, hHR, hθ₀θ, -, l, hl, hlT, hlK, -⟩ :=
    exists_isTerminalPair_of_isMonomialChart_of_root hK hC hc hθR hqm hGθ hG'θ hring
  -- The estimates.
  have hcoordK : ∀ m, C.coord m ∈ K := fun m =>
    hR.model.localRing_subset (IsRegularLocalChart.coord_mem hR m)
  have hcoord1 : ∀ m, absVal (C.coord m) ≤ 1 := fun m =>
    hR.model.absVal_le_one (IsRegularLocalChart.coord_mem hR m)
  have hS1 : ∀ a ∈ S, absVal a ≤ 1 := fun a ha =>
    hR.model.absVal_le_one (IsRegularLocalChart.adjoin_coord_le hR ha)
  have hG1 : ∀ i, absVal (G.coeff i) ≤ 1 := fun i => hS1 _ (by
    rw [hGdef, coeff_map, hS, Algebra.adjoin_range_eq_range_aeval]
    exact AlgHom.mem_range_self _ _)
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
  set G₀ := q.map (MvPolynomial.aeval w').toRingHom with hG₀def
  have hGG₀ : ∀ i, absVal (G.coeff i - G₀.coeff i) < 1 := fun i => by
    have key : ∀ p : (MvPolynomial C.Idx k)[X],
        absVal ((p.map (MvPolynomial.aeval C.coord).toRingHom).coeff i -
          (p.map (MvPolynomial.aeval w').toRingHom).coeff i) < 1 := fun p => by
      rw [coeff_map, coeff_map]
      exact absVal_aeval_sub_aeval_lt_one hcoord1 hw'1 hdiff _
    exact key q
  have hG₀G : ∀ i, absVal (G₀.coeff i - G.coeff i) < 1 := fun i => by
    rw [Valuation.map_sub_swap]
    exact hGG₀ i
  have hG₀1 : ∀ i, absVal (G₀.coeff i) ≤ 1 := fun i => by
    rw [show G₀.coeff i = G.coeff i - (G.coeff i - G₀.coeff i) by ring]
    exact absVal.map_sub_le (hG1 i) (hGG₀ i).le
  have hθ1 : absVal θ ≤ 1 := hR.model.absVal_le_one hθR
  have hG₀θ₀ : G₀.eval θ₀ = 0 := hHR.2.2.2.2.1
  have hθ₀1 : absVal θ₀ ≤ 1 := by
    rw [show θ₀ = (θ₀ - θ) + θ by ring]
    exact absVal.map_add_le hθ₀θ.le hθ1
  have hθθ₀ : absVal (θ - θ₀) < 1 := by rwa [Valuation.map_sub_swap]
  have hG₀'θ : absVal (G₀.derivative.eval θ) = 1 :=
    absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hG₀G hθ1) hG'θ
  have hG₀'θ₀ : absVal (G₀.derivative.eval θ₀) = 1 :=
    absVal_eq_one_of_absVal_sub_lt_one
      ((absVal_eval_sub_eval_le _ (coeff_derivative_mem_integer hG₀1) hθ₀1 hθ1).trans_lt hθ₀θ)
      hG₀'θ
  have hGθ₀ : absVal (G.eval θ₀) < 1 := by
    have := absVal_eval_sub_eval_lt_one hGG₀ hθ₀1
    rwa [hG₀θ₀, sub_zero] at this
  have hG'θ₀ : absVal (G.derivative.eval θ₀) = 1 :=
    absVal_eq_one_of_absVal_sub_lt_one
      ((absVal_eval_sub_eval_le _ (coeff_derivative_mem_integer hG1) hθ₀1 hθ1).trans_lt hθ₀θ)
      hG'θ
  -- `K = k(z, θ)`.
  have hKeq : K = IntermediateField.adjoin k (insert θ (Set.range C.coord)) := by
    refine le_antisymm (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨hR.model.localRing_subset hθR, by
        rintro _ ⟨m, rfl⟩
        exact hcoordK m⟩))
    have hsub : (C.ring : Set (HahnSeries ℝ κ)) ⊆
        IntermediateField.adjoin k (insert θ (Set.range C.coord)) := by
      rw [hring]
      rintro _ ⟨a, ha, b, hb, -, rfl⟩
      exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ ha)
        (IntermediateField.algebra_adjoin_le_adjoin k _ hb)
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hR.model.2.2.1 x hx
    exact div_mem (hsub (mem_localRing_of_mem ha)) (hsub (mem_localRing_of_mem hb))
  -- The tower inside `K^h`.
  have hLK : ∀ j, towerField C θ₀ j ≤ henselizationIn K := fun j =>
    IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨hθ₀K, by
      rintro _ ⟨m, -, rfl⟩
      exact le_henselizationIn K (hcoordK m)⟩)
  have hlLc : adjoinOne l (C.y ⟨C.c - 1, by omega⟩) ≤ towerField C θ₀ C.c := by
    refine adjoinOne_le ?_ (coord_mem_towerField (m := Sum.inr (Sum.inl _))
      (show C.c - 1 < C.c by omega))
    rw [hl]
    exact IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨mem_towerField_self _, by
      rintro _ ⟨m, rfl⟩
      exact coord_mem_towerField (Chart.IsTowerIdx.mono (j := C.c) le_rfl (by
        rcases m with ⟨i | i | i, -⟩
        · trivial
        · exact show (i : ℕ) < C.c from i.2
        · trivial))⟩)
  have hKLc : K ≤ henselizationIn (towerField C θ₀ C.c) := fun x hx => by
    have hx' : x ∈ (henselizationIn K : Set (HahnSeries ℝ κ)) := le_henselizationIn K hx
    rw [← henselization_eq_henselizationIn, ← hlT.henselization_eq,
      henselization_eq_henselizationIn] at hx'
    exact henselizationIn_mono hlLc hx'
  -- The corank of `L_j`.
  have hcork : ∀ j ≤ C.c, corank (towerField C θ₀ j) = j := by
    intro j hj
    set E := IntermediateField.adjoin k (Set.range (C.towerCoord hj)) with hE
    have hLj : towerField C θ₀ j =
        IntermediateField.adjoin k (insert θ₀ (Set.range (C.towerCoord hj))) := by
      rw [towerField, Chart.image_isTowerIdx_eq_range]
    have hEL : E ≤ towerField C θ₀ j := by
      rw [hLj]
      exact IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)
    have hwE : ∀ P : MvPolynomial C.Idx k, MvPolynomial.aeval w' P ∈ E := fun P => by
      have hmem : MvPolynomial.aeval w' P ∈ Algebra.adjoin k (Set.range w') := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact AlgHom.mem_range_self _ _
      refine (Algebra.adjoin_le ?_ : Algebra.adjoin k (Set.range w') ≤ E.toSubalgebra) hmem
      rintro _ ⟨i | i | i, rfl⟩
      · exact zero_mem E
      · exact zero_mem E
      · exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (Sum.inr i), rfl⟩
    have hθ₀E : IsAlgebraic E θ₀ := by
      obtain ⟨p, hp⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts (f := algebraMap E _) G₀).2
        fun n => ⟨⟨G₀.coeff n, by rw [hG₀def, coeff_map]; exact hwE _⟩, rfl⟩)
      refine ⟨p, fun h0 => (hqm.map _).ne_zero (by rw [← hG₀def, ← hp, h0, Polynomial.map_zero]),
        ?_⟩
      rw [aeval_def, ← eval_map, hp, hG₀θ₀]
    have hLE : ∀ y ∈ towerField C θ₀ j, IsAlgebraic E y := fun y hy => by
      rw [hLj] at hy
      refine isAlgebraic_of_mem_adjoin ?_ hy
      rintro t (rfl | ⟨m, rfl⟩)
      · exact hθ₀E
      · exact isAlgebraic_algebraMap
          (⟨C.towerCoord hj m, IntermediateField.subset_adjoin k _ ⟨m, rfl⟩⟩ : E)
    have hindj : AlgebraicIndependent k (C.towerCoord hj) :=
      hind.comp _ (Sum.map_injective.2 ⟨Function.injective_id,
        Sum.map_injective.2 ⟨Fin.castLE_injective hj, Function.injective_id⟩⟩)
    have htr : Algebra.trdeg k (towerField C θ₀ j) = ((C.r + j + C.s : ℕ) : Cardinal) := by
      rw [trdeg_eq_of_isAlgebraic hEL hLE]
      have h := (isTranscendenceBasis_adjoinRangeElem hindj).lift_cardinalMk_eq_trdeg
      rw [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at h
      simp only [Cardinal.lift_natCast, Cardinal.lift_id'] at h
      rw [← Cardinal.lift_inj.{u, 0}, ← h]
      simp only [Nat.cast_add, add_assoc]
    obtain ⟨hrr, hss⟩ := ratRank_eq_and_residueTrdeg_eq_of_le_henselizationIn hC (hLK j)
      (fun i => coord_mem_towerField (m := Sum.inl i) trivial)
      (fun l => coord_mem_towerField (m := Sum.inr (Sum.inr l)) trivial)
    rw [corank, htr, hrr, hss]
    simp only [Cardinal.toNat_natCast]
    omega
  refine ⟨θ, hθR, θ₀, hθ₀K, q, hqm, hmin, hring, hKeq, hG₀θ₀, hG₀'θ₀, hθ₀1, hθθ₀, hGθ₀, hG'θ₀,
    towerField_fg, towerField_succ, hcork, towerField_c, hLK _, hKLc⟩

end Tower

end Singularity.Charts
