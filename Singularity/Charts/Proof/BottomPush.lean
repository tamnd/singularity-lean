/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.FarDistance
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.HenselRootExtend
import Singularity.Charts.Proof.HenselTower
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.Chart.StandardEtale
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.Main.ChartTerminalPair
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# The bottom push in the e = 1 case

The bottom push of the proof of Statement C (Volume 10, Chapter 21, Section 21.3, item B3 of the plan of #1435) moves one coordinate `y` of a monomial chart to `y + u` with `|u| ≤ c`. It must keep the size of finitely many given elements of the field. Each of them is a quotient `p(y) / q(y)` of polynomials over the field `M` of the other coordinates, and this file shows that the shift does not change its size when every root of `p q` is farther than `c` from `y` (Lemma FIL).

**The proof.** Over the algebraically closed field `Ω`, the polynomial `p` is `a ∏ (X - β_i)`, so `|p(y + u)| = |a| ∏ |y + u - β_i|`. Each factor has `|y - β_i| > c ≥ |u|`, so `|y + u - β_i| = |y - β_i|` by the ultrametric inequality. A quotient is handled one polynomial at a time, since the roots of `p` and of `q` are roots of `p q`.

## Main results

* `Charts.absVal_aeval_add_eq_of_lt`: `|p(y + u)| = |p(y)|` when `|u| ≤ c` and every root of `p` is farther than `c` from `y`.
* `Charts.absVal_aeval_div_add_eq_of_lt`: the same for a quotient `p(y) / q(y)`, with the condition on the roots of `p q`.
* `Charts.adjoinTupleHom`: for tuples `a` and `b` algebraically independent over `N`, the `k`-embedding of `N(a)` that fixes `N` and sends `a` to `b`.
* `Charts.exists_shift_of_isMonomialChart`: on the top field `k(θ₀, z)` of the tower of a monomial chart, the embedding that sends `y` to `y + u` and fixes `θ₀` and the other coordinates moves the local ring by at most `c`, lands in `E(u)^h` and drops the corank, because `y + u - δ` has size `c`, a value off the span of the values of the other coordinates.
* `Charts.exists_bottomPush`: the bottom push with the rebase in the e = 1 case. The shift is extended from `k(θ₀, z)` to `K` through the Hensel root `θ` by `Charts.exists_extend_of_henselRoot`, and Lemma FIL keeps the sizes of the given quotients `p(y) / q(y)`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Lemma FIL: a shift `y ↦ y + u` with `|u| ≤ c` keeps `|p(y)|` when every root of `p` is farther than `c` from `y`. The polynomial `p` has coefficients in an intermediate field `M` of `Ω / k`, and its roots are taken in `Ω`. -/
theorem absVal_aeval_add_eq_of_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {M : IntermediateField k (HahnSeries ℝ κ)} {y u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : absVal u ≤ c) (p : Polynomial M)
    (hp : ∀ β ∈ p.rootSet (HahnSeries ℝ κ), c < absVal (y - β)) :
    absVal (Polynomial.aeval (y + u) p) = absVal (Polynomial.aeval y p) := by
  have hs : (p.map (algebraMap M (HahnSeries ℝ κ))).Splits := IsAlgClosed.splits _
  rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, hs.eval_eq_prod_roots,
    hs.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine congrArg _ (Multiset.map_congr rfl fun β hβ => ?_)
  have hβ' : β ∈ p.rootSet (HahnSeries ℝ κ) := by
    have h0 := ne_zero_of_mem_roots hβ
    rw [mem_rootSet]
    refine ⟨fun h => h0 (by simp [h]), ?_⟩
    rw [aeval_def, eval₂_eq_eval_map]
    exact ((mem_roots h0).mp hβ).eq_zero
  change absVal (y + u - β) = absVal (y - β)
  rw [show y + u - β = (y - β) + u by ring]
  exact Valuation.map_add_eq_of_lt_left _ (hu.trans_lt (hp β hβ'))

/-- Lemma FIL for a quotient: a shift `y ↦ y + u` with `|u| ≤ c` keeps `|p(y) / q(y)|` when every root of `p q` is farther than `c` from `y`. -/
theorem absVal_aeval_div_add_eq_of_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {M : IntermediateField k (HahnSeries ℝ κ)} {y u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : absVal u ≤ c) (p q : Polynomial M)
    (hpq : ∀ β ∈ (p * q).rootSet (HahnSeries ℝ κ), c < absVal (y - β)) :
    absVal (Polynomial.aeval (y + u) p / Polynomial.aeval (y + u) q) =
      absVal (Polynomial.aeval y p / Polynomial.aeval y q) := by
  by_cases h0 : p * q = 0
  · rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
  have hroot : ∀ r : Polynomial M, r ∣ p * q →
      ∀ β ∈ r.rootSet (HahnSeries ℝ κ), c < absVal (y - β) := by
    rintro r ⟨s, hs⟩ β hβ
    refine hpq β ?_
    rw [mem_rootSet] at hβ ⊢
    exact ⟨h0, by rw [hs, map_mul, hβ.2, zero_mul]⟩
  rw [map_div₀, map_div₀, absVal_aeval_add_eq_of_lt hu p (hroot p (dvd_mul_right p q)),
    absVal_aeval_add_eq_of_lt hu q (hroot q (dvd_mul_left q p))]

/-- The field `k(z_m : m ∈ S)` generated by some of the coordinates of a chart. -/
def Chart.coordField (C : Chart k κ) (S : Set C.Idx) : IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k (C.coord '' S)

section Shift

variable {N : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {a b : ι → HahnSeries ℝ κ}

/-- For tuples `a` and `b` algebraically independent over `N`, the `k`-embedding of `N(a)` that fixes `N` and sends `a` to `b`. -/
def adjoinTupleHom (ha : AlgebraicIndependent N a) (hb : AlgebraicIndependent N b) :
    adjoinTuple N a →ₐ[k] HahnSeries ℝ κ where
  toRingHom := (adjoinTuple N b).val.toRingHom.comp
    ((adjoinTupleEquiv hb).symm.toRingHom.comp (adjoinTupleEquiv ha).toRingHom)
  commutes' r := by
    change (((adjoinTupleEquiv hb).symm (adjoinTupleEquiv ha (algebraMap k _ r)) :
      adjoinTuple N b) : HahnSeries ℝ κ) = _
    rw [adjoinTupleEquiv_eq_algebraMap ha (P := MvPolynomial.C (algebraMap k N r))
      (by rw [MvPolynomial.aeval_C]; rfl), coe_adjoinTupleEquiv_symm_algebraMap,
      MvPolynomial.aeval_C]
    rfl

/-- The embedding `adjoinTupleHom` sends `P(a)` to `P(b)`. -/
theorem adjoinTupleHom_apply (ha : AlgebraicIndependent N a) (hb : AlgebraicIndependent N b)
    {x : adjoinTuple N a} {P : MvPolynomial ι N} (hx : (x : HahnSeries ℝ κ) = MvPolynomial.aeval a P) :
    adjoinTupleHom ha hb x = MvPolynomial.aeval b P := by
  change (((adjoinTupleEquiv hb).symm (adjoinTupleEquiv ha x) : adjoinTuple N b) :
    HahnSeries ℝ κ) = _
  rw [adjoinTupleEquiv_eq_algebraMap ha hx, coe_adjoinTupleEquiv_symm_algebraMap]

end Shift

/-- **The shift on the top of the tower**, the e = 1 case of the bottom push. Let `C` be a monomial chart of `K ≤ E`, `y = y_j` a non-monomial coordinate, `M` the field of the other coordinates, and `L = k(θ₀, z)` with `θ₀ ∈ K^h` algebraic over `M`, `|θ₀| ≤ 1` and `cork L = c(C)`, as for the top of the tower of `Charts.exists_henselTower_of_isMonomialChart`. Let `u` be Gauss of radius `c < 1` over `E` with `-log c` off the value span of `K`, and let `δ` be algebraic over `M` with `|y - δ| < c`. The `k`-embedding `Q₀` of `L` that fixes `θ₀` and the other coordinates and sends `y` to `y + u` moves the local ring of `k[θ₀, z]` by at most `c`, has its image in `E(u)^h`, has corank less than `c(C)`, and sends `p(y) / q(y)` to `p(y + u) / q(y + u)` for `p`, `q` over `M`. The corank drops because `y + u - δ` has size `c`, a value off the span of the values of `M`. -/
theorem exists_shift_of_isMonomialChart [IsAlgClosed (HahnSeries ℝ κ)]
    {K E : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart K C) (hKE : K ≤ E) (j : Fin C.c) {c : ℝ≥0} (hc1 : c < 1)
    (hspan : -Real.log c ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ K, f ≠ 0 ∧ f.order = x})
    {u : HahnSeries ℝ κ} (hu : IsGaussTuple E (fun _ : Fin 1 => u) fun _ => c)
    {δ : HahnSeries ℝ κ} (hδ : IsAlgebraic (C.coordField {m | m ≠ Sum.inr (Sum.inl j)}) δ)
    (hyδ : absVal (C.y j - δ) < c) {θ₀ : HahnSeries ℝ κ} (hθ₀K : θ₀ ∈ henselizationIn K)
    (hθ₀ : IsAlgebraic (C.coordField {m | m ≠ Sum.inr (Sum.inl j)}) θ₀) (hθ₀1 : absVal θ₀ ≤ 1)
    (hcork : corank (IntermediateField.adjoin k (insert θ₀ (Set.range C.coord))) = C.c) :
    ∃ Q₀ : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) →ₐ[k] HahnSeries ℝ κ,
      (∀ (a : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord))) m,
        (a : HahnSeries ℝ κ) = C.coord m →
        Q₀ a = C.coord m + if m = Sum.inr (Sum.inl j) then u else 0) ∧
      (∀ a : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)),
        (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ₀ (Set.range C.coord))) →
        absVal (Q₀ a - (a : HahnSeries ℝ κ)) ≤ c) ∧
      (Q₀.fieldRange : Set (HahnSeries ℝ κ)) ⊆ henselization (adjoinTuple E fun _ : Fin 1 => u) ∧
      corank Q₀.fieldRange < C.c ∧
      ∀ (p q : Polynomial (C.coordField {m | m ≠ Sum.inr (Sum.inl j)}))
        (a : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord))),
        (a : HahnSeries ℝ κ) = Polynomial.aeval (C.y j) p / Polynomial.aeval (C.y j) q →
          Q₀ a = Polynomial.aeval (C.y j + u) p / Polynomial.aeval (C.y j + u) q := by
  classical
  set m₀ : C.Idx := Sum.inr (Sum.inl j) with hm₀
  set M := C.coordField {m | m ≠ m₀}
  set L := IntermediateField.adjoin k (insert θ₀ (Set.range C.coord))
  set N := IntermediateField.adjoin k (insert θ₀ (C.coord '' {m | m ≠ m₀})) with hN
  have hym : C.coord m₀ = C.y j := rfl
  have hR := hC.toIsRegularLocalChart
  have hcoordK : ∀ m, C.coord m ∈ K := IsRegularLocalChart.coord_mem hR
  have hcoord1 : ∀ m, absVal (C.coord m) ≤ 1 := IsRegularLocalChart.absVal_coord_le_one hR
  have hMcoord : ∀ m, m ≠ m₀ → C.coord m ∈ M := fun m hm =>
    IntermediateField.subset_adjoin k _ ⟨m, hm, rfl⟩
  have hMN : M ≤ N := IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)
  have hNL : N ≤ L :=
    IntermediateField.adjoin.mono k _ _ (Set.insert_subset_insert (Set.image_subset_range _ _))
  have hyL : C.y j ∈ L := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨m₀, rfl⟩)
  have hMK : M ≤ K := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨m, -, rfl⟩; exact hcoordK m)
  -- `u` has size `c > 0` and is transcendental over `E`.
  have huc : absVal u = c := hu.absVal_eq 0
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hspan (by simp)
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← huc, h, map_zero])
  have huE : Transcendental E u := transcendental_of_isGaussTuple
    (by rw [huc]; exact hu.comp (f := fun _ : Unit => (0 : Fin 1)) fun _ _ _ => rfl) hu0
  -- `y` and `y + u` are transcendental over `N`.
  have hNM : ∀ x ∈ N, IsAlgebraic M x := fun x hx => Monomialization.isAlgebraic_of_mem_adjoin (by
    rintro t (rfl | ⟨m, hm, rfl⟩)
    · exact hθ₀
    · exact isAlgebraic_algebraMap (⟨C.coord m, hMcoord m hm⟩ : M)) hx
  have hyN : Transcendental N (C.y j) := fun h =>
    (IntermediateField.transcendental_adjoin_iff.2
      ((IsRegularLocalChart.algebraicIndependent_coord hR).transcendental_adjoin
        (s := {m | m ≠ m₀}) (i := m₀) (by simp)))
      (Monomialization.isAlgebraic_trans hMN hNM h)
  have hNK : ∀ x ∈ N, IsAlgebraic K x := fun x hx => Monomialization.isAlgebraic_of_mem_adjoin (by
    rintro t (rfl | ⟨m, -, rfl⟩)
    · exact (mem_henselizationIn_iff.1 hθ₀K).1.isIntegral.isAlgebraic
    · exact isAlgebraic_algebraMap (⟨C.coord m, hcoordK m⟩ : K)) hx
  have hyuN : Transcendental N (C.y j + u) := fun h => by
    set A := (algebraicClosure K (HahnSeries ℝ κ)).restrictScalars k
    have hA : ∀ x ∈ A, IsAlgebraic K x := fun x hx =>
      mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars k).1 hx)
    have hle : ∀ {F : IntermediateField k (HahnSeries ℝ κ)}, (∀ x ∈ F, IsAlgebraic K x) → F ≤ A :=
      fun hF x hx => (IntermediateField.mem_restrictScalars k).2 (mem_algebraicClosure_iff.2 (hF x hx))
    have h1 : IsAlgebraic K (C.y j + u) := Monomialization.isAlgebraic_trans
      (hle fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : K)) hA
      (Monomialization.isAlgebraic_of_le (hle hNK) h)
    have h2 : IsAlgebraic K (C.y j) := isAlgebraic_algebraMap (⟨C.y j, hcoordK m₀⟩ : K)
    refine huE (Monomialization.isAlgebraic_of_le hKE ?_)
    simpa using (h1.isIntegral.sub h2.isIntegral).isAlgebraic
  -- The shift `Q₀` on `L = N(y)`.
  have hLeq : L = adjoinTuple N fun _ : Unit => C.y j := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · rintro t (rfl | ⟨m, rfl⟩)
      · exact le_adjoinTuple N _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
      · by_cases hm : m = m₀
        · rw [hm]
          exact mem_adjoinTuple N _ ()
        · exact le_adjoinTuple N _
            (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩))
    · rintro t (ht | ⟨-, rfl⟩)
      exacts [hNL ht, hyL]
  have hy' := (algebraicIndependent_unique_type_iff (x := fun _ : Unit => C.y j)).2 hyN
  have hyu' := (algebraicIndependent_unique_type_iff (x := fun _ : Unit => C.y j + u)).2 hyuN
  let Q₀ : L →ₐ[k] HahnSeries ℝ κ :=
    (adjoinTupleHom hy' hyu').comp (IntermediateField.inclusion hLeq.le)
  have hQ₀ : ∀ (a : L) (P : MvPolynomial Unit N),
      (a : HahnSeries ℝ κ) = MvPolynomial.aeval (fun _ => C.y j) P →
        Q₀ a = MvPolynomial.aeval (fun _ => C.y j + u) P := fun a P ha =>
    adjoinTupleHom_apply hy' hyu' ha
  have hfix : ∀ a : L, (a : HahnSeries ℝ κ) ∈ N → Q₀ a = a := fun a ha => by
    rw [hQ₀ a (MvPolynomial.C ⟨a, ha⟩) (by rw [MvPolynomial.aeval_C]; rfl), MvPolynomial.aeval_C]
    rfl
  let : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
  have : IsScalarTower M N (HahnSeries ℝ κ) := .of_algebraMap_eq fun _ => rfl
  have hpoly : ∀ (a : L) (p : Polynomial M), (a : HahnSeries ℝ κ) = Polynomial.aeval (C.y j) p →
      Q₀ a = Polynomial.aeval (C.y j + u) p := by
    intro a p ha
    have key : ∀ z : HahnSeries ℝ κ, MvPolynomial.aeval (fun _ : Unit => z)
        (Polynomial.aeval (MvPolynomial.X ()) (p.map (algebraMap M N))) = Polynomial.aeval z p :=
      fun z => by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]
    rw [hQ₀ a _ (ha.trans (key _).symm), key]
  have hcoordQ : ∀ (a : L) m, (a : HahnSeries ℝ κ) = C.coord m →
      Q₀ a = C.coord m + if m = m₀ then u else 0 := by
    intro a m ha
    by_cases hm : m = m₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm),
        hpoly a Polynomial.X (by rw [ha, hm, hym, Polynomial.aeval_X]),
        Polynomial.aeval_X, hm, hym]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), add_zero, hfix a (by
        rw [ha]
        exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩)), ha]
  have hθ₀Q : ∀ a : L, (a : HahnSeries ℝ κ) = θ₀ → Q₀ a = θ₀ := fun a ha => by
    rw [hfix a (by rw [ha]; exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)), ha]
  refine ⟨Q₀, hcoordQ, fun a ha => ?_, ?_, ?_, fun p q a ha => ?_⟩
  -- Locality.
  · refine absVal_sub_le_of_mem_localRing_adjoin (IntermediateField.subset_adjoin k _) ?_ hc1 Q₀
      (fun a ha => ?_) a ha
    · rintro s (rfl | ⟨m, rfl⟩)
      exacts [hθ₀1, hcoord1 m]
    · rcases ha with ha | ⟨m, hm⟩
      · rw [hθ₀Q a ha, ha, sub_self, map_zero]
        exact zero_le
      · rw [hcoordQ a m hm.symm, ← hm, add_sub_cancel_left]
        split_ifs
        exacts [huc.le, by rw [map_zero]; exact zero_le]
  -- The image lies in `E(u)^h`.
  · have hKE' : K ≤ adjoinTuple E fun _ : Fin 1 => u := hKE.trans (le_adjoinTuple E _)
    have h := fieldRange_le_of_forall_mem Q₀
      (H := henselizationIn (adjoinTuple E fun _ : Fin 1 => u)) fun a ha => by
        rcases ha with ha | ⟨m, hm⟩
        · rw [hθ₀Q a ha]
          exact henselizationIn_mono hKE' hθ₀K
        · rw [hcoordQ a m hm.symm]
          refine le_henselizationIn _ (add_mem (hKE' (hcoordK m)) ?_)
          split_ifs
          exacts [mem_adjoinTuple E _ 0, zero_mem _]
    rw [henselization_eq_henselizationIn]
    exact fun x hx => h hx
  -- The corank drops.
  · have hLFG : L.FG :=
      ⟨_, congrArg (IntermediateField.adjoin k) ((Set.finite_range C.coord).insert θ₀).coe_toFinset⟩
    have hMFG : M.FG :=
      ⟨_, congrArg (IntermediateField.adjoin k) (Set.toFinite (C.coord '' {m | m ≠ m₀})).coe_toFinset⟩
    have hMR : M ≤ Q₀.fieldRange := fun x hx => by
      have h : Q₀ ⟨x, hNL (hMN hx)⟩ ∈ Q₀.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      rwa [hfix _ (hMN hx)] at h
    have hyuR : C.y j + u ∈ Q₀.fieldRange := by
      have h : Q₀ ⟨C.y j, hyL⟩ ∈ Q₀.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      rwa [hcoordQ _ m₀ rfl, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    have hb : absVal (C.y j + u - δ) = c := by
      rw [show C.y j + u - δ = u + (C.y j - δ) by ring,
        Valuation.map_add_eq_of_lt_left _ (hyδ.trans_eq huc.symm), huc]
    have hb0 : C.y j + u - δ ≠ 0 := fun h => hc0 (by rw [← hb, h, map_zero])
    have hbord : (C.y j + u - δ).order = -Real.log c := by
      have h := absVal_of_ne_zero hb0
      rw [hb] at h
      rw [h, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg]
    obtain ⟨S, hS0, hS⟩ := exists_finset_ratRank_lt hMFG
    obtain ⟨hrr, hss⟩ := hS (adjoinOne Q₀.fieldRange δ)
      (fun s hs => ⟨s, le_adjoinTuple _ _ (hMR s.2), by
        rw [sub_self, map_zero, Valuation.pos_iff]
        exact fun h => hS0 ((Subtype.ext h : s = 0) ▸ hs)⟩)
      (C.y j + u - δ) (sub_mem (le_adjoinTuple _ _ hyuR) (mem_adjoinTuple _ _ ())) hb0
      (fun h => hspan (by
        rw [← hbord]
        refine Submodule.span_mono ?_ h
        rintro x ⟨f, hf, hf0, hfx⟩
        exact ⟨f, hMK hf, hf0, hfx⟩))
    have hlR : ∀ x ∈ adjoinOne Q₀.fieldRange δ, IsAlgebraic Q₀.fieldRange x := fun x hx =>
      Monomialization.isAlgebraic_of_mem_adjoin
        (T := (Q₀.fieldRange : Set (HahnSeries ℝ κ)) ∪ Set.range fun _ : Unit => δ) (by
          rintro t (ht | ⟨-, rfl⟩)
          · exact isAlgebraic_algebraMap (⟨t, ht⟩ : Q₀.fieldRange)
          · exact Monomialization.isAlgebraic_of_le hMR hδ) hx
    have hzM : ∀ i, C.z i ∈ M := fun i => hMcoord (Sum.inl i) Sum.inl_ne_inr
    have hwM : ∀ l, C.w l ∈ M := fun l => hMcoord (Sum.inr (Sum.inr l)) (by simp [hm₀])
    obtain ⟨hrM, hsM⟩ := ratRank_eq_and_residueTrdeg_eq_of_le_henselizationIn hC
      (hMK.trans (le_henselizationIn K)) hzM hwM
    have hLK : L ≤ henselizationIn K := IntermediateField.adjoin_le_iff.2 (by
      rintro t (rfl | ⟨m, rfl⟩)
      exacts [hθ₀K, le_henselizationIn K (hcoordK m)])
    obtain ⟨hrL, hsL⟩ := ratRank_eq_and_residueTrdeg_eq_of_le_henselizationIn hC hLK
      (fun i => hMN.trans hNL (hzM i)) (fun l => hMN.trans hNL (hwM l))
    have h1 : ((C.r + 1 : ℕ) : Cardinal) ≤ ratRank Q₀.fieldRange := by
      rw [Nat.cast_succ, ← hrM]
      exact hrr.trans (ratRank_le_of_isAlgebraic hlR)
    have h2 : ((C.s : ℕ) : Cardinal) ≤ residueTrdeg Q₀.fieldRange := by
      rw [← hsM]
      exact hss.trans (residueTrdeg_le_of_isAlgebraic hlR)
    obtain ⟨hr', hs', -⟩ := ratRank_add_residueTrdeg_le (fg_fieldRange hLFG Q₀)
    have h1' := Cardinal.toNat_le_toNat h1 hr'
    have h2' := Cardinal.toNat_le_toNat h2 hs'
    rw [Cardinal.toNat_natCast] at h1' h2'
    rw [corank, hrL, hsL, Cardinal.toNat_natCast, Cardinal.toNat_natCast] at hcork
    have hc := j.pos
    rw [corank, trdeg_fieldRange Q₀]
    omega
  -- The quotients `p(y) / q(y)`.
  · have hML : M ≤ L := hMN.trans hNL
    rw [show a = ⟨_, polynomial_aeval_mem_of_le hML hyL p⟩ / ⟨_, polynomial_aeval_mem_of_le hML hyL q⟩ from Subtype.ext ha,
      map_div₀, hpoly _ p rfl, hpoly _ q rfl]

/-- **The bottom push with the rebase**, the e = 1 case (Volume 10, Section 21.3, item B3 of the plan of #1435). Let `C` be a monomial chart of a function field `K ≤ E`, `y = y_j` a non-monomial coordinate, `M` the field of the other coordinates and `L₀ = k(x, W)`. Let `β ∈ M^alg` (the rebase `y' = y - β`) with `dist(y', L₀^alg) < c`, which is the hypothesis `hwin`, and let `F` be a finite set of rational functions of `y` over `M` whose numerator and denominator roots are all farther than `c` from `y`. For `c < 1` with `-log c` off the value span of `K` and `u` Gauss of radius `c` over `E`, there is a `k`-embedding `Q` of `K` with `Q(y) = y + u` fixing the other coordinates, moving the chart ring by at most `c`, with image in `E(u)^h`, with `cork Q(K) < cork K`, and isometric on `F`. This is the e = 1 case: a single Gauss element `u` moves the single coordinate `y`. -/
theorem exists_bottomPush [IsAlgClosed (HahnSeries ℝ κ)]
    {K E : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hK : IsFunctionFieldIn K) (hC : IsMonomialChart K C) (hKE : K ≤ E) (j : Fin C.c)
    {c : ℝ≥0} (hc1 : c < 1)
    (hspan : -Real.log c ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ K, f ≠ 0 ∧ f.order = x})
    {u : HahnSeries ℝ κ} (hu : IsGaussTuple E (fun _ : Fin 1 => u) fun _ => c)
    {β : HahnSeries ℝ κ}
    (hβ : IsAlgebraic (C.coordField {m | m ≠ Sum.inr (Sum.inl j)}) β)
    (hwin : ∃ γ, IsAlgebraic (C.coordField {m | C.IsTowerIdx 0 m}) γ ∧
      absVal (C.y j - β - γ) < c)
    (F : Finset K)
    (hF : ∀ f ∈ F, ∃ p q : Polynomial (C.coordField {m | m ≠ Sum.inr (Sum.inl j)}),
      (f : HahnSeries ℝ κ) = Polynomial.aeval (C.y j) p / Polynomial.aeval (C.y j) q ∧
      ∀ γ ∈ (p * q).rootSet (HahnSeries ℝ κ), c < absVal (C.y j - γ)) :
    ∃ Q : K →ₐ[k] HahnSeries ℝ κ,
      (∀ (a : K) (m : C.Idx), (a : HahnSeries ℝ κ) = C.coord m →
        Q a = C.coord m + if m = Sum.inr (Sum.inl j) then u else 0) ∧
      (∀ a : K, (a : HahnSeries ℝ κ) ∈ C.ring → absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) ∧
      (Q.fieldRange : Set (HahnSeries ℝ κ)) ⊆ henselization (adjoinTuple E fun _ : Fin 1 => u) ∧
      corank Q.fieldRange < corank K ∧
      ∀ f ∈ F, absVal (Q f) = absVal (f : HahnSeries ℝ κ) := by
  classical
  have hR := hC.toIsRegularLocalChart
  have hcoord1 : ∀ m, absVal (C.coord m) ≤ 1 := IsRegularLocalChart.absVal_coord_le_one hR
  obtain ⟨θ, -, θ₀, hθ₀K, q, hq, hmin, hring, hKeq, hG₀, hG₀', hθ₀1, hθθ₀, -, hG', -, -, hcork,
    hLc, -, -⟩ := exists_henselTower_of_isMonomialChart hK hC j.pos
  set M := C.coordField {m | m ≠ Sum.inr (Sum.inl j)}
  have hMcoord : ∀ m, m ≠ Sum.inr (Sum.inl j) → C.coord m ∈ M := fun m hm =>
    IntermediateField.subset_adjoin k _ ⟨m, hm, rfl⟩
  -- `θ₀` is algebraic over `k(x, W) ≤ M`.
  set w' : C.Idx → HahnSeries ℝ κ := Sum.elim 0 (Sum.elim 0 C.w)
  set G₀ := q.map (MvPolynomial.aeval w').toRingHom with hG₀def
  have hwM : ∀ P : MvPolynomial C.Idx k, MvPolynomial.aeval w' P ∈ M := fun P => by
    have hmem : MvPolynomial.aeval w' P ∈ Algebra.adjoin k (Set.range w') := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact AlgHom.mem_range_self _ _
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin k (Set.range w') ≤ M.toSubalgebra) hmem
    rintro _ ⟨i | i | i, rfl⟩
    · exact zero_mem M
    · exact zero_mem M
    · exact hMcoord (Sum.inr (Sum.inr i)) (by simp)
  have hθ₀M : IsAlgebraic M θ₀ := by
    obtain ⟨p, hp⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts (f := algebraMap M _) G₀).2
      fun n => ⟨⟨G₀.coeff n, by rw [hG₀def, coeff_map]; exact hwM _⟩, rfl⟩)
    refine ⟨p, fun h0 => (hq.map _).ne_zero (by rw [← hG₀def, ← hp, h0, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, ← eval_map, hp, hG₀]
  -- The shift on `k(θ₀, z)`, with `δ = β + γ`.
  obtain ⟨γ, hγ, hyγ⟩ := hwin
  have hTM : C.coordField {m | C.IsTowerIdx 0 m} ≤ M :=
    IntermediateField.adjoin.mono k _ _ (Set.image_mono fun m hm h => by
      subst h
      exact Nat.not_lt_zero _ hm)
  have hδ : IsAlgebraic M (β + γ) :=
    (hβ.isIntegral.add (Monomialization.isAlgebraic_of_le hTM hγ).isIntegral).isAlgebraic
  obtain ⟨Q₀, hQ₀c, hQ₀loc, hQ₀M, hQ₀cork, hQ₀F⟩ := exists_shift_of_isMonomialChart hC hKE j hc1
    hspan hu hδ (by rwa [sub_add_eq_sub_sub]) hθ₀K hθ₀M hθ₀1 (by rw [← hLc]; exact hcork C.c le_rfl)
  -- The extension through the Hensel root `θ`.
  obtain ⟨Q, hQagree, hQloc, hQM, hQcork⟩ := exists_extend_of_henselRoot hq (monic_towerBase hq)
    hcoord1 hmin hKeq hθ₀1 hθθ₀ hG' (by rw [map_towerBase]; exact hG₀)
    (by rw [map_towerBase]; exact hG₀') hc1 Q₀ hQ₀loc hQ₀M
  have hzL : IntermediateField.adjoin k (Set.range C.coord) ≤
      IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) :=
    IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)
  refine ⟨Q, fun a m ha => ?_, fun a ha => hQloc a (hring ▸ ha), hQM, ?_, fun f hf => ?_⟩
  · have hmz : C.coord m ∈ IntermediateField.adjoin k (Set.range C.coord) :=
      IntermediateField.subset_adjoin k _ ⟨m, rfl⟩
    rw [hQagree a ⟨_, hzL hmz⟩ ha (ha ▸ hmz)]
    exact hQ₀c _ m rfl
  · rw [hQcork, ← c_eq_corank_of_isMonomialChart hC]
    exact hQ₀cork
  · obtain ⟨p, q', hfpq, hroot⟩ := hF f hf
    have hz : ∀ r : Polynomial M, Polynomial.aeval (C.y j) r ∈
        IntermediateField.adjoin k (Set.range C.coord) := fun r =>
      polynomial_aeval_mem_of_le (IntermediateField.adjoin.mono k _ _ (Set.image_subset_range _ _))
        (IntermediateField.subset_adjoin k (Set.range C.coord) ⟨Sum.inr (Sum.inl j), rfl⟩) r
    have hfz : (f : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (Set.range C.coord) := by
      rw [hfpq]
      exact div_mem (hz p) (hz q')
    rw [hQagree f ⟨f, hzL hfz⟩ rfl hfz, hQ₀F p q' _ hfpq, hfpq]
    exact absVal_aeval_div_add_eq_of_lt (hu.absVal_eq 0).le p q' hroot

end

end Singularity.Charts
