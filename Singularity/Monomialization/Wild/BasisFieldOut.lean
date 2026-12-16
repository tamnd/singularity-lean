/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.OutsideNewState
import Singularity.Monomialization.Wild.ReducedPolyIdeal
import Singularity.Monomialization.Wild.ResidueSectionIdeal
import Singularity.Monomialization.Wild.UnimodularExchangeOut

/-!
# The claims of the outside case for the unimodular exchange

The second, third and fourth claims after Statement 16.5.6 of Volume 10 of the handbook (items
O3, O4 and O5 of the plan for Statement M) for the exchanged field of a unimodular exchange. Let
`(l, U)` be a state, `C` a monomial chart of `l`, `c_0 ∈ l`, `u = U - c_0`, and let `B` be a basis
of `ℤ × ℤ^r` with `B none = (e, -g)`, where `ℤ(e, -g)` is the group of exponents `b` with
`|(u, x)^b| = 1`. The new coordinates are `ζ = (u, x)^{B none}` and `w_j = (u, x)^{B j}`, and the
exchanged field is `l' = basisFieldOut C u B θ_1 = k(θ_1, w_1, …, w_r, y, W)`, where `θ_1` is the
residue section of the étale generator `θ` of `C`. The files `ExchangedFieldOut`, `ReducedPoly`
and `OutsideNewState` prove the same claims for the exchange by a Bezout pair `A g_m + B e = 1`.

## Main results

* `trdeg_basisFieldOut`, `transcendental_basisFieldOut`, `henselizationIn_adjoinOne_basisFieldOut`,
  `ratRank_basisFieldOut`, `residueTrdeg_basisFieldOut` and `isFunctionFieldIn_basisFieldOut`:
  the third claim, `l'` has the invariants of `l`, `ζ` is transcendental over `l'` and
  `l(U)^h = l'(ζ)^h`.
* `exists_reducedPoly_basisFieldOut`: the second claim with the error in `(x_1, …, x_r)^N`, a
  reduced polynomial `ψ'` over `l'` with `p pot(l', ζ, ψ') ≤ pot(l, U, ψ)` and the exact identity
  `ψ(U) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L ∑_{|ν| = N} (∑_n t_{n,ν} M_n) x^ν)`.
* `exists_outsideNewState_basis`: the new state `(l', ζ - c')` and the charts for it given by the
  hypothesis on charts of Statement 16.5.6, together with the data of the residue section.

## Proof notes

The proofs are those for the Bezout exchange, with `k(ζ, w, y, W) = k(u, x, y, W)`
(`adjoin_insert_basisCoordOut`) in place of `adjoin_insert_exchangedCoord`. The exponent of `ζ`
in `(u, x)^b` is the coordinate `B.repr b none`, and `(u, x)^b ζ^{-B.repr b none}` is a Laurent
monomial in the `w_j`. The orders of the `w_j` are independent: if `∑ a_j ord(w_j) = 0`, then
`∑ a_j B j` lies in the kernel `ℤ B none`, so every `a_j` is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Basic

variable {C : Chart k κ} {u θ₁ : HahnSeries ℝ κ}
  {B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))} {e : ℕ} {g : Fin C.r → ℤ}

/-- The section ring `k[y, W, θ_1]` localized lies in the exchanged field. -/
theorem mem_basisFieldOut_of_mem_sectionRing {x : HahnSeries ℝ κ}
    (hx : x ∈ sectionRing C θ₁) : x ∈ basisFieldOut C u B θ₁ := by
  have hadj : Algebra.adjoin k (insert θ₁ (Set.range (Sum.elim C.y C.w))) ≤
      (basisFieldOut C u B θ₁).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨self_mem_basisFieldOut B θ₁, by
      rintro _ ⟨j, rfl⟩
      exact basisCoordOut_mem_basisFieldOut B θ₁ (Sum.inr j)⟩)
  obtain ⟨a, ha, s, hs, -, rfl⟩ := hx
  exact div_mem (hadj ha) (hadj hs)

/-- `(u, x)^b ζ^{-B.repr b none}` is a Laurent monomial in the `w_j`, so it lies in `l'`. -/
theorem adjMonomial_mul_zpow_mem_basisFieldOut (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hB : B none = ((e : ℤ), -g)) (b : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C u b * adjMonomial C u ((e : ℤ), -g) ^ (-B.repr b none) ∈
      basisFieldOut C u B θ₁ := by
  rw [adjMonomial_eq_basis hu hz B b, hB, mul_comm, ← mul_assoc,
    ← zpow_add₀ (adjMonomial_ne_zero hu hz _), neg_add_cancel, zpow_zero, one_mul]
  exact prod_mem fun j _ => zpow_mem (basisCoordOut_mem_basisFieldOut B θ₁ (Sum.inl j)) _

/-- The exponent of `ζ` in `ζ^j` is `j`. -/
theorem basis_repr_zsmul_none (hB : B none = ((e : ℤ), -g)) (j : ℤ) :
    (fun b => B.repr b none) (j • ((e : ℤ), -g)) = j := by
  show B.repr (j • _) none = j
  rw [← hB, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- If the kernel of `ω` is `ℤ B none`, the orders of the new coordinates `w_1, …, w_r` are
linearly independent over `ℤ`. -/
theorem linearIndependent_order_basisCoordOut (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hker : ∀ b, adjOrder C u b = 0 → ∃ t : ℤ, b = t • B none) :
    LinearIndependent ℤ fun j => (basisCoordOut C u B (Sum.inl j)).order := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have h0 : adjOrder C u (∑ i, a i • B (some i)) = 0 := by
    rw [map_sum, ← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← order_adjMonomial hu hz]
    rfl
  obtain ⟨t, ht⟩ := hker _ h0
  have h := congrArg (fun b => B.repr b (some j)) ht
  simp only [map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, Option.some_inj, reduceCtorEq, ite_false,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The elements of `l'` are algebraic over `k(w, y, W)`, since `θ_1` is a root of the monic `G₀`
with coefficients in `k[y, W]`. -/
theorem isAlgebraic_of_mem_basisFieldOut {G₀ : (HahnSeries ℝ κ)[X]}
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic) (hG₀θ₁ : G₀.eval θ₁ = 0) {y : HahnSeries ℝ κ}
    (hy : y ∈ basisFieldOut C u B θ₁) :
    IsAlgebraic (IntermediateField.adjoin k (Set.range (basisCoordOut C u B))) y := by
  set E := IntermediateField.adjoin k (Set.range (basisCoordOut C u B))
  have hYW : Algebra.adjoin k (Set.range (Sum.elim C.y C.w)) ≤ E.toSubalgebra :=
    Algebra.adjoin_le (by
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin k _ ⟨Sum.inr j, rfl⟩)
  have hθ₁ : IsAlgebraic E θ₁ := by
    obtain ⟨p, hp⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts (f := algebraMap E _) G₀).2
      fun n => ⟨⟨G₀.coeff n, hYW (hG₀S n)⟩, rfl⟩)
    refine ⟨p, fun h0 => hG₀m.ne_zero (by rw [← hp, h0, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, ← eval_map, hp, hG₀θ₁]
  refine isAlgebraic_of_mem_adjoin ?_ hy
  rintro t (rfl | ⟨i, rfl⟩)
  · exact hθ₁
  · exact isAlgebraic_algebraMap (⟨_, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : E)

end Basic

section Transcendence

variable {l : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {U c₀ θ₁ : HahnSeries ℝ κ}
  (B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ)))

/-- If `C` is a regular local chart of `l`, `U` is transcendental over `l` and `c_0 ∈ l`, then
`ζ, w_1, …, w_r, y, W` are algebraically independent over `k`, for `u = U - c_0`. -/
theorem algebraicIndependent_basisCoordOut (hC : IsRegularLocalChart l C)
    (hU : Transcendental l U) (hc₀ : c₀ ∈ l) :
    AlgebraicIndependent k fun o : Option C.Idx =>
      o.elim (adjMonomial C (U - c₀) (B none)) (basisCoordOut C (U - c₀) B) := by
  have hu : Transcendental l (U - c₀) := fun h => hU (by
    have h' := h.isIntegral.add (isIntegral_algebraMap (R := l) (x := (⟨c₀, hc₀⟩ : l)))
    rw [show U - c₀ + algebraMap l (HahnSeries ℝ κ) ⟨c₀, hc₀⟩ = U by simp] at h'
    exact h'.isAlgebraic)
  have hu0 : U - c₀ ≠ 0 := fun h => hu (by rw [h]; exact isAlgebraic_zero)
  have hle : Algebra.adjoin k (Set.range C.coord) ≤ l.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hC.coord_mem i)
  have hx : AlgebraicIndependent k fun o : Option C.Idx => o.elim (U - c₀) C.coord :=
    AlgebraicIndependent.option_iff.2
      ⟨Monomialization.IsRegularLocalChart.algebraicIndependent_coord hC,
        Transcendental.of_tower_top_of_subalgebra_le hle hu⟩
  have hr : ∀ (a : HahnSeries ℝ κ) (f : C.Idx → HahnSeries ℝ κ),
      Set.range (fun o : Option C.Idx => o.elim a f) = insert a (Set.range f) := fun a f => by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff, Option.exists, Option.elim_none,
      Option.elim_some]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
  refine algebraicIndependent_of_adjoin_eq hx ?_
  rw [hr, hr]
  exact adjoin_insert_basisCoordOut hC.z_ne_zero hu0 B

/-- The third claim after Statement 16.5.6 for the unimodular exchange, the transcendence degree:
`trdeg_k l' = trdeg_k l`. The field `l'` is algebraic over `k(w, y, W)`, which has the
transcendence basis `w_1, …, w_r, y, W` of `r + c + s = trdeg_k l` elements. -/
theorem trdeg_basisFieldOut (hC : IsRegularLocalChart l C) (hU : Transcendental l U)
    (hc₀ : c₀ ∈ l) {G₀ : (HahnSeries ℝ κ)[X]}
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic) (hG₀θ₁ : G₀.eval θ₁ = 0) :
    Algebra.trdeg k (basisFieldOut C (U - c₀) B θ₁) = Algebra.trdeg k l := by
  show Algebra.trdeg k (IntermediateField.adjoin k
    (insert θ₁ (Set.range (basisCoordOut C (U - c₀) B)))) = _
  rw [trdeg_eq_of_isAlgebraic (IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _))
    fun y hy => isAlgebraic_of_mem_basisFieldOut hG₀S hG₀m hG₀θ₁ hy, ← hC.card_eq_trdeg]
  have hind := (AlgebraicIndependent.option_iff.1
    (algebraicIndependent_basisCoordOut B hC hU hc₀)).1
  have h := (isTranscendenceBasis_adjoinRangeElem hind).lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at h
  simp only [Cardinal.lift_natCast, Cardinal.lift_id'] at h
  rw [← h, add_assoc]

/-- The third claim after Statement 16.5.6 for the unimodular exchange: `ζ` is transcendental
over `l'`, since it is transcendental over `k(w, y, W)` and `l'` is algebraic over it. -/
theorem transcendental_basisFieldOut (hC : IsRegularLocalChart l C) (hU : Transcendental l U)
    (hc₀ : c₀ ∈ l) {G₀ : (HahnSeries ℝ κ)[X]}
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic) (hG₀θ₁ : G₀.eval θ₁ = 0) :
    Transcendental (basisFieldOut C (U - c₀) B θ₁) (adjMonomial C (U - c₀) (B none)) := by
  have h : Transcendental (IntermediateField.adjoin k (Set.range (basisCoordOut C (U - c₀) B)))
      (adjMonomial C (U - c₀) (B none)) :=
    IntermediateField.transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1
      (algebraicIndependent_basisCoordOut B hC hU hc₀)).2
  exact fun hζ => h (isAlgebraic_trans (IntermediateField.adjoin.mono k _ _
    (Set.subset_insert _ _)) (fun y hy => isAlgebraic_of_mem_basisFieldOut hG₀S hG₀m hG₀θ₁ hy) hζ)

/-- The third claim after Statement 16.5.6 for the unimodular exchange: `l'` is a function field
in `Ω`. It is finitely generated, and since `rr(l) = r` is positive, `w_1` exists and has a
non-zero order. -/
theorem isFunctionFieldIn_basisFieldOut (hC : IsMonomialChart l C) (hl : IsFunctionFieldIn l)
    {u : HahnSeries ℝ κ} (hu : u ≠ 0) (hker : ∀ b, adjOrder C u b = 0 → ∃ t : ℤ, b = t • B none) :
    IsFunctionFieldIn (basisFieldOut C u B θ₁) := by
  have hr : 0 < C.r := by
    obtain ⟨f, hf, h0, h1⟩ := hl.2
    have hf0 : f ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have hord : f.order ≠ 0 := fun h => h1 (by rw [absVal_of_ne_zero hf0, h]; simp)
    have hpos : 0 < ratRank l := by
      rw [ratRank, rank_pos_iff_exists_ne_zero]
      exact ⟨⟨_, Submodule.subset_span ⟨f, hf, hf0, rfl⟩⟩, fun h => hord (congrArg Subtype.val h)⟩
    rw [← hC.r_eq] at hpos
    exact_mod_cast hpos
  have hx0 : basisCoordOut C u B (Sum.inl ⟨0, hr⟩) ≠ 0 := adjMonomial_ne_zero hu hC.z_ne_zero _
  have hord := (linearIndependent_order_basisCoordOut hC.z_ne_zero hu hker).ne_zero ⟨0, hr⟩
  refine ⟨IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).insert _), _,
    basisCoordOut_mem_basisFieldOut B θ₁ (Sum.inl ⟨0, hr⟩), (Valuation.ne_zero_iff _).2 hx0,
    fun h => hord ?_⟩
  rwa [absVal_of_ne_zero hx0, Real.toNNReal_eq_one, Real.exp_eq_one_iff, neg_eq_zero] at h

end Transcendence

section Henselization

variable [IsAlgClosed (HahnSeries ℝ κ)] {l : IntermediateField k (HahnSeries ℝ κ)}
  {C : Chart k κ} {U c₀ θ θ₁ : HahnSeries ℝ κ} {G G₀ : (HahnSeries ℝ κ)[X]}
  (B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ)))

/-- The third claim after Statement 16.5.6 for the unimodular exchange, the henselizations:
`l(U)^h = l'(ζ)^h`. Hensel's lemma for `G` over `l'(ζ)` near `θ_1` gives `θ ∈ l'(ζ)^h`, so
`l ⊆ l'(ζ)^h`, and Hensel's lemma for `G₀` over `l(U)` near `θ` gives `θ_1 ∈ l(U)^h`. -/
theorem henselizationIn_adjoinOne_basisFieldOut (hC : IsRegularLocalChart l C)
    (hc₀ : c₀ ∈ l) (hu : U - c₀ ≠ 0) (hθR : θ ∈ C.ring)
    (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic)
    (hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        G.coeff n - G₀.coeff n = ∑ i, C.z i * h i)
    (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθθ₁ : absVal (θ - θ₁) < 1) :
    henselizationIn (adjoinOne l U) =
      henselizationIn (adjoinOne (basisFieldOut C (U - c₀) B θ₁)
        (adjMonomial C (U - c₀) (B none))) := by
  set u := U - c₀ with hu_def
  set ζ := adjMonomial C u (B none) with hζ
  set l' := basisFieldOut C u B θ₁ with hl'
  set M := adjoinOne l U with hM
  set N := adjoinOne l' ζ with hN
  set S := Algebra.adjoin k (Set.range C.coord) with hS
  have hcoordl : ∀ i, C.coord i ∈ l := fun i => hC.coord_mem i
  have hS1 : ∀ a ∈ S, absVal a ≤ 1 := fun a ha =>
    hC.model.absVal_le_one (IsRegularLocalChart.adjoin_coord_le hC ha)
  have hSl : S ≤ l.toSubalgebra := Algebra.adjoin_le (Set.range_subset_iff.2 hcoordl)
  have hYW : Algebra.adjoin k (Set.range (Sum.elim C.y C.w)) ≤ S :=
    Algebra.adjoin_mono (range_residueCoord_subset C)
  have hG1 : ∀ n, absVal (G.coeff n) ≤ 1 := fun n => hS1 _ (hGS n)
  have hG₀1 : ∀ n, absVal (G₀.coeff n) ≤ 1 := fun n => hS1 _ (hYW (hG₀S n))
  have hGG₀ : ∀ n, absVal (G.coeff n - G₀.coeff n) < 1 := fun n => by
    obtain ⟨h, hh, he⟩ := hdiff n
    rw [he]
    exact absVal_sum_z_mul_lt_one C hC.absVal_z_lt_one fun i => hS1 _ (hh i)
  have hG₀G : ∀ n, absVal (G₀.coeff n - G.coeff n) < 1 := fun n => by
    rw [Valuation.map_sub_swap]
    exact hGG₀ n
  have hθ1 : absVal θ ≤ 1 := hC.model.absVal_le_one hθR
  have hθl : θ ∈ l := hC.model.localRing_subset hθR
  have hθ₁1 : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = θ - (θ - θ₁) by ring]
    exact absVal.map_sub_le hθ1 hθθ₁.le
  -- `k(ζ, w, y, W) = k(u, x, y, W)`.
  have hKeq := adjoin_insert_basisCoordOut hC.z_ne_zero hu B
  -- `l(U) ⊆ l'(ζ)^h`.
  have hKN : IntermediateField.adjoin k (insert u (Set.range C.coord)) ≤ N := by
    rw [← hKeq]
    refine IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, ?_⟩)
    rintro _ ⟨i, rfl⟩
    exact le_adjoinOne l' ζ (basisCoordOut_mem_basisFieldOut B θ₁ i)
  have huN : u ∈ N := hKN (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hcoordN : ∀ i, C.coord i ∈ N := fun i =>
    hKN (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hNH := le_henselizationIn N
  have hSN : S ≤ N.toSubalgebra := Algebra.adjoin_le (Set.range_subset_iff.2 hcoordN)
  have hθ₁N : θ₁ ∈ N := le_adjoinOne l' ζ (self_mem_basisFieldOut B θ₁)
  obtain ⟨θ', hθ'N, hGθ', hθ'θ₁⟩ := exists_root_henselizationIn N hGm
    (fun n => hNH (hSN (hGS n))) hG1 (hNH hθ₁N) hθ₁1
    (by
      have := absVal_eval_sub_eval_lt_one hGG₀ hθ₁1
      rwa [hG₀θ₁, sub_zero] at this)
    (absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hGG₀ hθ₁1) hG₀')
  have hθ'θ : θ' = θ := eq_of_eval_eq_zero_of_absVal_sub_lt_one hG1 hθ1 hGθ hG' hGθ'
    (by
      rw [show θ' - θ = (θ' - θ₁) + (θ₁ - θ) by ring]
      exact absVal.map_add_lt hθ'θ₁ (by rwa [Valuation.map_sub_swap]))
  rw [hθ'θ] at hθ'N
  have hB : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ (henselizationIn N).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθ'N, by
      rintro _ ⟨i, rfl⟩
      exact hNH (hcoordN i)⟩)
  have hmodel : ∀ y ∈ C.model, y ∈ henselizationIn N := fun y hy => by
    have hy' : y ∈ C.ring := mem_localRing_of_mem hy
    rw [hring] at hy'
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hy'
    exact div_mem (hB ha) (hB hs)
  have hlN : l ≤ henselizationIn N := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 x hx
    exact div_mem (hmodel a ha) (hmodel b hb)
  have hMN : M ≤ henselizationIn N := adjoinOne_le hlN (by
    rw [show U = u + c₀ by rw [hu_def, sub_add_cancel]]
    exact add_mem (hNH huN) (hlN hc₀))
  -- `l'(ζ) ⊆ l(U)^h`.
  have hMH := le_henselizationIn M
  have hlM := le_adjoinOne l U
  have huM : u ∈ M := sub_mem mem_adjoinOne_self (hlM hc₀)
  have hKM : IntermediateField.adjoin k (insert u (Set.range C.coord)) ≤ M :=
    IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨huM, by
      rintro _ ⟨i, rfl⟩
      exact hlM (hcoordl i)⟩)
  rw [← hKeq] at hKM
  obtain ⟨θ'', hθ''M, hG₀θ'', hθ''θ⟩ := exists_root_henselizationIn M hG₀m
    (fun n => hMH (hlM (hSl (hYW (hG₀S n))))) hG₀1 (hMH (hlM hθl)) hθ1
    (by
      have := absVal_eval_sub_eval_lt_one hG₀G hθ1
      rwa [hGθ, sub_zero] at this)
    (absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hG₀G hθ1) hG')
  have hθ''θ₁ : θ'' = θ₁ := eq_of_eval_eq_zero_of_absVal_sub_lt_one hG₀1 hθ₁1 hG₀θ₁ hG₀' hG₀θ''
    (by
      rw [show θ'' - θ₁ = (θ'' - θ) + (θ - θ₁) by ring]
      exact absVal.map_add_lt hθ''θ hθθ₁)
  rw [hθ''θ₁] at hθ''M
  have hl'M : l' ≤ henselizationIn M := IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨hθ''M, by
      rintro _ ⟨i, rfl⟩
      exact hMH (hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))⟩)
  have hNM : N ≤ henselizationIn M :=
    adjoinOne_le hl'M (hMH (hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))))
  exact le_antisymm
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn N) hMN)
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn M) hNM)

/-- The third claim after Statement 16.5.6 for the unimodular exchange, the rational rank:
`rr(l') = rr(l)`. The orders of `w_1, …, w_r` are independent, so `rr(l') ≥ r = rr(l)`, and
`rr(l') ≤ rr(l'(ζ)^h) = rr(l(U)^h) = rr(l)` since `(l, U)` is a state. -/
theorem ratRank_basisFieldOut (hC : IsMonomialChart l C) (hU : IsState l U) (hc₀ : c₀ ∈ l)
    (hker : ∀ b, adjOrder C (U - c₀) b = 0 → ∃ t : ℤ, b = t • B none)
    (hθR : θ ∈ C.ring) (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic)
    (hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        G.coeff n - G₀.coeff n = ∑ i, C.z i * h i)
    (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθθ₁ : absVal (θ - θ₁) < 1) :
    ratRank (basisFieldOut C (U - c₀) B θ₁) = ratRank l := by
  have hu : U - c₀ ≠ 0 := fun h => hU.transcendental (by
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap (⟨c₀, hc₀⟩ : l))
  have hh := henselizationIn_adjoinOne_basisFieldOut B hC.toIsRegularLocalChart hc₀ hu hθR
    hGS hGm hGθ hG' hring hG₀S hG₀m hdiff hG₀θ₁ hG₀' hθθ₁
  refine le_antisymm ?_ ?_
  · calc ratRank (basisFieldOut C (U - c₀) B θ₁)
        ≤ ratRank (adjoinOne (basisFieldOut C (U - c₀) B θ₁)
          (adjMonomial C (U - c₀) (B none))) := ratRank_mono (le_adjoinOne _ _)
      _ = ratRank l := by
        rw [← ratRank_henselizationIn, ← hh, ratRank_henselizationIn, hU.ratRank_eq]
  · rw [← hC.r_eq]
    have hv : LinearIndependent ℚ fun j => (basisCoordOut C (U - c₀) B (Sum.inl j)).order :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).1
        (linearIndependent_order_basisCoordOut hC.z_ne_zero hu hker)
    have hle : Submodule.span ℚ (Set.range fun j =>
        (basisCoordOut C (U - c₀) B (Sum.inl j)).order) ≤
        Submodule.span ℚ {x : ℝ | ∃ f ∈ basisFieldOut C (U - c₀) B θ₁, f ≠ 0 ∧ f.order = x} :=
      Submodule.span_mono (by
        rintro _ ⟨j, rfl⟩
        exact ⟨_, basisCoordOut_mem_basisFieldOut B θ₁ (Sum.inl j),
          adjMonomial_ne_zero hu hC.z_ne_zero _, rfl⟩)
    have hrank := Submodule.rank_mono hle
    rw [rank_span hv, Cardinal.mk_range_eq _ hv.injective, Cardinal.mk_fin] at hrank
    exact hrank

/-- The third claim after Statement 16.5.6 for the unimodular exchange, the residue transcendence
degree: `rtd(l') = rtd(l)`. The residues of `W` are algebraically independent, so
`rtd(l') ≥ s = rtd(l)`, and `rtd(l') ≤ rtd(l'(ζ)^h) = rtd(l(U)^h) = rtd(l)`. -/
theorem residueTrdeg_basisFieldOut (hC : IsMonomialChart l C) (hU : IsState l U)
    (hc₀ : c₀ ∈ l) (hθR : θ ∈ C.ring)
    (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic)
    (hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        G.coeff n - G₀.coeff n = ∑ i, C.z i * h i)
    (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθθ₁ : absVal (θ - θ₁) < 1) :
    Charts.residueTrdeg (basisFieldOut C (U - c₀) B θ₁) = Charts.residueTrdeg l := by
  have hu : U - c₀ ≠ 0 := fun h => hU.transcendental (by
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap (⟨c₀, hc₀⟩ : l))
  have hh := henselizationIn_adjoinOne_basisFieldOut B hC.toIsRegularLocalChart hc₀ hu hθR
    hGS hGm hGθ hG' hring hG₀S hG₀m hdiff hG₀θ₁ hG₀' hθθ₁
  set l' := basisFieldOut C (U - c₀) B θ₁ with hl'
  refine le_antisymm ?_ ?_
  · calc Charts.residueTrdeg l'
        ≤ Charts.residueTrdeg (adjoinOne l' (adjMonomial C (U - c₀) (B none))) :=
          residueTrdeg_mono (le_adjoinOne _ _)
      _ = Charts.residueTrdeg l := by
        rw [← residueTrdeg_henselizationIn, ← hh, residueTrdeg_henselizationIn,
          hU.residueTrdeg_eq]
  · rw [← hC.s_eq]
    have hwl : ∀ j, C.w j ∈ l' := fun j =>
      basisCoordOut_mem_basisFieldOut B θ₁ (Sum.inr (Sum.inr j))
    have hw1 : ∀ j, absVal (C.w j) ≤ 1 := fun j => hC.model.absVal_le_one (hC.w_mem j)
    have hW : AlgebraicIndependent k fun j =>
        (⟨residue (C.w j), IntermediateField.subset_adjoin k _ ⟨C.w j, ⟨hwl j, hw1 j⟩, rfl⟩⟩ :
          IntermediateField.adjoin k (residueSet l')) :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin k (residueSet l')).val
        hC.residue_algebraicIndependent
    have h : (C.s : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (residueSet l')) := by
      simpa using hW.lift_cardinalMk_le_trdeg
    exact h

end Henselization

section Claim

variable [IsAlgClosed (HahnSeries ℝ κ)] {p i : ℕ} [hp : Fact p.Prime] [CharP k p]
  {l : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {U θ₁ : HahnSeries ℝ κ}
  {g : Fin C.r → ℤ} {B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))}

/-- **The second claim after Statement 16.5.6 for the unimodular exchange** (the reduced
polynomial of order `N`). Let `C` be a monomial chart of `l`, `U` transcendental over `l`,
`c_0 ∈ l` with `|U - c_0|` outside the value set of `l`, `u = U - c_0`, let the kernel of
`b ↦ |(u, x)^b|` be `ℤ(p^i, -g)` with `i ≥ 1`, and let `B` be a basis of `ℤ × ℤ^r` with
`B none = (p^i, -g)`. Let `ψ ≠ 0` over `l` with monomial coefficients of `φ = ψ(Y + c_0)`, and
let the expansion of the first claim have its error in `(x_1, …, x_r)^N` over a subalgebra `T` of
elements of absolute value at most `1` containing the `x_i`. Then there are a non-zero `ψ'` over
`l' = basisFieldOut C u B θ_1` with coefficients of absolute value at most `1` and
`p pot(l', ζ, ψ') ≤ pot(l, U, ψ)`, `L ≥ 0`, monomials `M_n = u^{n - n_0} x^{β_n}` of absolute
value at most `1` and `t_{n,ν} ∈ T` with
`ψ(U) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L ∑_{|ν| = N} (∑_n t_{n,ν} M_n) x^ν)`. -/
theorem exists_reducedPoly_basisFieldOut (hC : IsMonomialChart l C) (hU : Transcendental l U)
    {c₀ : l} (hv : absVal (U - (c₀ : HahnSeries ℝ κ)) ∉ valueSet l) (hi : 1 ≤ i)
    (hker : ∀ b, absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    (hB : B none = (((p ^ i : ℕ) : ℤ), -g)) {ψ : Polynomial l} (hψ : ψ ≠ 0)
    (hφ : ∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support,
      Charts.IsMonomial C ((ψ.comp (X + Polynomial.C c₀)).coeff n : HahnSeries ℝ κ))
    (hθ₁ : absVal θ₁ ≤ 1) {T : Subalgebra k (HahnSeries ℝ κ)} (hT : ∀ y ∈ T, absVal y ≤ 1)
    (hzT : ∀ i, C.z i ∈ T)
    (hexp : ∀ f ∈ C.ring, ∀ N : ℕ,
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ T) ∧
          f = MvPolynomial.eval C.z c +
            ∑ ν ∈ Finset.Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i)
    (N : ℕ) :
    ∃ (ψ' : Polynomial (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)) (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      p * pot (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)
          (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ψ' ≤
        pot l U ψ ∧
      ∃ (M : ℕ → HahnSeries ℝ κ) (t : ℕ → (Fin C.r → ℕ) → HahnSeries ℝ κ),
        (∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support, absVal (M n) ≤ 1 ∧
          ∃ β : Fin C.r → ℤ, M n = adjMonomial C (U - (c₀ : HahnSeries ℝ κ))
            ((n : ℤ) - leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ)),
              β)) ∧
        (∀ n ν, t n ν ∈ T) ∧
        aeval U ψ * adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ L =
          ((ψ.comp (X + Polynomial.C c₀)).coeff
              (leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ))) :
              HahnSeries ℝ κ) * (U - (c₀ : HahnSeries ℝ κ)) ^
              leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ)) *
            (aeval (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ψ' +
              adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ L *
                ∑ ν ∈ Finset.Nat.antidiagonalTuple C.r N,
                  (∑ n ∈ (ψ.comp (X + Polynomial.C c₀)).support, t n ν * M n) *
                    ∏ i, C.z i ^ ν i) := by
  have hUl : U ∉ l := fun h => hU (isAlgebraic_algebraMap (⟨U, h⟩ : l))
  have hu : U - (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h => hUl (by rw [sub_eq_zero.1 h]; exact c₀.2)
  have hφ0 : ψ.comp (X + Polynomial.C c₀) ≠ 0 := fun h => hψ (comp_X_add_C_eq_zero_iff.1 h)
  have hcomp : ((ψ.comp (X + Polynomial.C c₀)).map (algebraMap l (HahnSeries ℝ κ))).eval
      (U - (c₀ : HahnSeries ℝ κ)) = aeval U ψ := by
    rw [Polynomial.map_comp, eval_comp, ← eval_map_algebraMap]
    simp
  have hψU : aeval U ψ ≠ 0 := fun h => hU ⟨ψ, hψ, h⟩
  have hζ1 : absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) = 1 :=
    (hker _).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨ψ', L, h0, h1, -, -, hcard, M, t, hM, ht, hid⟩ :=
    exists_reducedPoly_of_comp_ideal_of_exchange hC hu (pow_pos hp.out.pos i) hker
      (fun _ => mem_basisFieldOut_of_mem_sectionRing) (fun b => B.repr b none)
      (adjMonomial_mul_zpow_mem_basisFieldOut hC.z_ne_zero hu hB) (basis_repr_zsmul_none hB)
      hφ0 hφ (hcomp ▸ hψU) hθ₁ hT hzT hexp N one_pos
  have hpot := pot_eq_mul_rootMultiplicity hC hUl hv hker hψ hφ
  rw [← hcard] at hpot
  refine ⟨ψ', L, h0, h1, ?_, M, t, hM, ht, ?_⟩
  · rw [hpot]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) p) (pot_le_card_roots_filter hζ1 ψ')
  · rw [← hcomp, ← eval_map_algebraMap ψ']
    exact hid

/-- **The new state of the outside case for the unimodular exchange**, on the first four claims
after Statement 16.5.6. Let `C` be a monomial chart of a state `(l, U)` of transcendence degree
`d`, `c_0 ∈ l` with `|U - c_0|` outside the value set of `l`, let the unit monomials at
`u = U - c_0` be the powers of `ζ = u^{p^i} x^{-g}`, and let `B` be a basis of `ℤ × ℤ^r` with
`B none = (p^i, -g)`. Assume the hypothesis on charts of Statement 16.5.6 for `ψ`. Then there are
an étale generator `θ ∈ R` of `C`, a root of `G`, and a residue section `θ_1`, a simple root of
`G₀` with `|θ - θ_1| < 1` (the first claim), such that `l' = basisFieldOut C u B θ_1` has
transcendence degree `d`, `l(U)^h = l'(ζ)^h`, and `(l', ζ - c')` is a state for some `c' ∈ l'`
with `c' = 0` or `|ζ - c'| < 1`. If moreover `ψ ≠ 0` has monomial coefficients at `c_0`, then for
every `N` there is a reduced polynomial `ψ'` as in `exists_reducedPoly_basisFieldOut`, with the
error ring `T` the local ring of `k[x, y, W, θ, θ_1]`, and `RC(l', ζ - c', ψ'(Y + c'))` holds. -/
theorem exists_outsideNewState_basis (hC : IsMonomialChart l C) (hU : IsState l U) {d : ℕ}
    (hd : Algebra.trdeg k l = d) {c₀ : l}
    (hv : absVal (U - (c₀ : HahnSeries ℝ κ)) ∉ valueSet l) (hi : 1 ≤ i)
    (hker : ∀ b, absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    (hB : B none = (((p ^ i : ℕ) : ℤ), -g)) {ψ : Polynomial l}
    (hRC : ∀ (l'' : IntermediateField k (HahnSeries ℝ κ)) (U'' : HahnSeries ℝ κ),
      IsState l'' U'' → Algebra.trdeg k l'' = d → ∀ ψ'' : Polynomial l'', ψ'' ≠ 0 →
        p * pot l'' U'' ψ'' ≤ pot l U ψ → ResolvingChartsExist l'' U'' ψ'') :
    ∃ θ ∈ C.ring, ∃ (G G₀ : (HahnSeries ℝ κ)[X]) (θ₁ : HahnSeries ℝ κ),
      (∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord)) ∧ G.Monic ∧ G.eval θ = 0 ∧
      absVal (G.derivative.eval θ) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      (∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w))) ∧ G₀.Monic ∧
      (∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
        (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
          G.coeff n - G₀.coeff n = ∑ i, C.z i * h i) ∧
      G₀.eval θ₁ = 0 ∧ absVal (G₀.derivative.eval θ₁) = 1 ∧ absVal (θ - θ₁) < 1 ∧
      Algebra.trdeg k (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁) = d ∧
      henselizationIn (adjoinOne l U) =
        henselizationIn (adjoinOne (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)
          (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g))) ∧
      ∃ c' : basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁,
        IsState (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)
          (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) -
            (c' : HahnSeries ℝ κ)) ∧
        ((c' : HahnSeries ℝ κ) = 0 ∨
          absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) -
            (c' : HahnSeries ℝ κ)) < 1) ∧
        (ψ ≠ 0 → (∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support,
          Charts.IsMonomial C ((ψ.comp (X + Polynomial.C c₀)).coeff n : HahnSeries ℝ κ)) →
          ∀ N : ℕ,
          ∃ (ψ' : Polynomial (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)) (L : ℕ),
            ψ' ≠ 0 ∧ (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
            p * pot (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)
                (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ψ' ≤
              pot l U ψ ∧
            ResolvingChartsExist (basisFieldOut C (U - (c₀ : HahnSeries ℝ κ)) B θ₁)
              (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) -
                (c' : HahnSeries ℝ κ)) (ψ'.comp (X + Polynomial.C c')) ∧
            ∃ (M : ℕ → HahnSeries ℝ κ) (t : ℕ → (Fin C.r → ℕ) → HahnSeries ℝ κ),
              (∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support, absVal (M n) ≤ 1 ∧
                ∃ β : Fin C.r → ℤ, M n = adjMonomial C (U - (c₀ : HahnSeries ℝ κ))
                  ((n : ℤ) - leastDominant (ψ.comp (X + Polynomial.C c₀))
                    (U - (c₀ : HahnSeries ℝ κ)), β)) ∧
              (∀ n ν, t n ν ∈ expansionRing C θ θ₁) ∧
              aeval U ψ * adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ L =
                ((ψ.comp (X + Polynomial.C c₀)).coeff
                    (leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ))) :
                    HahnSeries ℝ κ) * (U - (c₀ : HahnSeries ℝ κ)) ^
                    leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ)) *
                  (aeval (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ψ' +
                    adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ L *
                      ∑ ν ∈ Finset.Nat.antidiagonalTuple C.r N,
                        (∑ n ∈ (ψ.comp (X + Polynomial.C c₀)).support, t n ν * M n) *
                          ∏ i, C.z i ^ ν i)) := by
  have hR := hC.toIsRegularLocalChart
  obtain ⟨θ, hθR, G, G₀, θ₁, hGS, hGm, hGθ, hG', hring, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁,
    -, hexp⟩ := exists_residueSection_ideal hR
  have hUl : U ∉ l := fun h => hU.transcendental (isAlgebraic_algebraMap (⟨U, h⟩ : l))
  have hu : U - (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h => hUl (by rw [sub_eq_zero.1 h]; exact c₀.2)
  have hker' : ∀ b, adjOrder C (U - (c₀ : HahnSeries ℝ κ)) b = 0 → ∃ t : ℤ, b = t • B none :=
    fun b hb => by
      rw [hB]
      exact (hker b).1 ((absVal_adjMonomial_eq_one_iff hu hC.z_ne_zero b).2 hb)
  have hcoord1 : ∀ m, absVal (C.coord m) ≤ 1 := fun m =>
    hC.model.absVal_le_one (IsRegularLocalChart.adjoin_coord_le hR (Algebra.subset_adjoin ⟨m, rfl⟩))
  have hθ : absVal θ ≤ 1 := absVal_le_one_of_mem_localRing hC.model.2.2.2 hθR
  have hθ₁ : absVal θ₁ ≤ 1 := by
    have h := Valuation.map_sub absVal θ (θ - θ₁)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le hθ hθθ₁.le)
  have hζ1 : absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) = 1 :=
    (hker _).2 ⟨1, (one_smul _ _).symm⟩
  have hl' := isFunctionFieldIn_basisFieldOut B (θ₁ := θ₁) hC hU.isFunctionFieldIn hu hker'
  have htd := trdeg_basisFieldOut B hR hU.transcendental c₀.2 hG₀S hG₀m hG₀θ₁
  have hrr := ratRank_basisFieldOut B hC hU c₀.2 hker' hθR hGS hGm hGθ hG' hring hG₀S hG₀m hdiff
    hG₀θ₁ hG₀' hθθ₁
  have hs := residueTrdeg_basisFieldOut B hC hU c₀.2 hθR hGS hGm hGθ hG' hring hG₀S hG₀m hdiff
    hG₀θ₁ hG₀' hθθ₁
  have hζ := transcendental_basisFieldOut B hR hU.transcendental c₀.2 hG₀S hG₀m hG₀θ₁
  have hh := henselizationIn_adjoinOne_basisFieldOut B hR c₀.2 hu hθR hGS hGm hGθ hG' hring hG₀S
    hG₀m hdiff hG₀θ₁ hG₀' hθθ₁
  rw [hB] at hζ hh
  obtain ⟨c', hst, hc'⟩ := exists_isState_sub_of_henselizationIn_eq hU hl' hζ hζ1 hrr hs hh
  refine ⟨θ, hθR, G, G₀, θ₁, hGS, hGm, hGθ, hG', hring, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁,
    htd.trans hd, hh, c', hst, hc', fun hψ hφ N => ?_⟩
  obtain ⟨ψ', L, h0, h1, hpot, hred⟩ := exists_reducedPoly_basisFieldOut hC hU.transcendental hv
    hi hker hB hψ hφ hθ₁ (fun y hy => absVal_le_one_of_mem_expansionRing C hcoord1 hθ hθ₁ hy)
    (z_mem_expansionRing C θ θ₁) hexp N
  exact ⟨ψ', L, h0, h1, hpot, resolvingChartsExist_sub_of_pot_le hRC hst (htd.trans hd) h0 hpot,
    hred⟩

end Claim

end Singularity.Monomialization
