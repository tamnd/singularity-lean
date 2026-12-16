/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.OneVariable.BaseChange
import Singularity.Monomialization.OneVariable.Smallness

/-!
# Algebraic approximants

Lemma 14.1.3 and Lemma 15.4.4(a) of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))` with `κ` algebraically closed.

Lemma 14.1.3: let `F ⊆ F'` be subfields of `Ω` with `F` finitely generated over `k`, `rr(F) = rr(F')` and `s(F) = s(F')`, and let `z ∈ Ω^×` be algebraic over `F'`. Then some `c ∈ Ω` algebraic over `F` has `|z - c| < |z|`. The proof is the book's, in three steps. The value `ord z` lies in the `ℚ`-span of the values of `F'`, which is the span of the values of `F` since the two spans have the same finite dimension, so `|z|^N = |b|` for some `N ≥ 1` and `b ∈ F`, and a root `c_1` of `Y^N - b` has `|c_1| = |z|`. The residue of `w = z / c_1` is algebraic over `κ_{F'}`, which is algebraic over `κ_F` since the two have the same finite transcendence degree over `k`. A monic lift `G ∈ F[Y]` of the minimal polynomial of the residue of `w` has `|G(w)| < 1`, and `G` splits in `Ω`, so some root `c_2` of `G` has `|w - c_2| < 1`. Then `c = c_1 c_2` works.

Lemma 15.4.4(a) applies Lemma 14.1.3 to `F = l`, `F' = l(U)` and `z = U - τ`.

## Main results

* `exists_isAlgebraic_absVal_sub_lt`: Lemma 14.1.3.
* `IsState.exists_isAlgebraic_absVal_sub_lt`: Lemma 15.4.4(a).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal Cardinal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k]

/-- If `F ⊆ G` and `trdeg_k G = trdeg_k F` is finite, then `G` is algebraic over `F`. -/
theorem isAlgebraic_of_trdeg_eq {E : Type*} [Field E] [Algebra k E] {F G : IntermediateField k E}
    (h : F ≤ G) (htr : Algebra.trdeg k G = Algebra.trdeg k F) (hfin : Algebra.trdeg k F < ℵ₀)
    {y : E} (hy : y ∈ G) : IsAlgebraic F y := by
  let _ : Algebra F G := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F G := .of_algebraMap_eq fun _ => rfl
  have hadd := trdeg_add_eq k F (A := G)
  rw [htr] at hadd
  have h0 : Algebra.trdeg F G = 0 :=
    (Cardinal.add_eq_left_iff.1 hadd).resolve_left fun h' => ((le_max_left _ _).trans h').not_gt hfin
  have : Algebra.IsAlgebraic F G := trdeg_eq_zero_iff.1 h0
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F G E) Subtype.val_injective).2
    (Algebra.IsAlgebraic.isAlgebraic (⟨y, hy⟩ : G))

variable {κ : Type u} [Field κ] [Algebra k κ] {F F' : IntermediateField k (HahnSeries ℝ κ)}

section Value

/-- An integer multiple of the order of a non-zero element of `F` is the order of a non-zero element of `F`. -/
theorem exists_order_eq_intCast_mul {b : HahnSeries ℝ κ} (hb : b ∈ F) (hb0 : b ≠ 0) (n : ℤ) :
    ∃ c ∈ F, c ≠ 0 ∧ c.order = n * b.order := by
  have hinv : b⁻¹.order = -b.order := by
    have h := HahnSeries.order_mul hb0 (inv_ne_zero hb0)
    rw [mul_inv_cancel₀ hb0, HahnSeries.order_one] at h
    linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact ⟨b ^ m, pow_mem hb m, pow_ne_zero m hb0, by
      rw [HahnSeries.order_pow, nsmul_eq_mul, Int.cast_natCast]⟩
  · exact ⟨b⁻¹ ^ m, pow_mem (inv_mem hb) m, pow_ne_zero m (inv_ne_zero hb0), by
      rw [HahnSeries.order_pow, nsmul_eq_mul, hinv, Int.cast_neg, Int.cast_natCast]
      ring⟩

/-- An element of the `ℚ`-span of the orders of the non-zero elements of `F` has a positive multiple that is the order of a non-zero element of `F`. -/
theorem exists_order_eq_mul_of_mem_span {x : ℝ}
    (hx : x ∈ Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}) :
    ∃ N : ℕ, 0 < N ∧ ∃ b ∈ F, b ≠ 0 ∧ b.order = N * x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, hf0, rfl⟩ := hx
    exact ⟨1, one_pos, f, hf, hf0, by rw [Nat.cast_one, one_mul]⟩
  | zero => exact ⟨1, one_pos, 1, one_mem F, one_ne_zero, by rw [HahnSeries.order_one, mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, hN₁, b₁, hb₁, hb₁0, h₁⟩ := hx
    obtain ⟨N₂, hN₂, b₂, hb₂, hb₂0, h₂⟩ := hy
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, b₁ ^ N₂ * b₂ ^ N₁,
      mul_mem (pow_mem hb₁ _) (pow_mem hb₂ _),
      mul_ne_zero (pow_ne_zero _ hb₁0) (pow_ne_zero _ hb₂0), ?_⟩
    rw [HahnSeries.order_mul (pow_ne_zero _ hb₁0) (pow_ne_zero _ hb₂0), HahnSeries.order_pow,
      HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul, h₁, h₂]
    push_cast
    ring
  | smul q x _ hx =>
    obtain ⟨N, hN, b, hb, hb0, h⟩ := hx
    obtain ⟨c, hc, hc0, hc'⟩ := exists_order_eq_intCast_mul hb hb0 q.num
    refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, c, hc, hc0, ?_⟩
    rw [hc', h, Rat.smul_def, Rat.cast_def]
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    push_cast
    field_simp

/-- If `F ⊆ F'` have the same finite rational rank, the `ℚ`-spans of their orders are equal. -/
theorem span_order_eq_of_ratRank_eq (h : F ≤ F') (hr : ratRank F' = ratRank F)
    (hfin : ratRank F < ℵ₀) :
    Submodule.span ℚ {x : ℝ | ∃ f ∈ F', f ≠ 0 ∧ f.order = x} =
      Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x} := by
  have hle : Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x} ≤
      Submodule.span ℚ {x : ℝ | ∃ f ∈ F', f ≠ 0 ∧ f.order = x} :=
    Submodule.span_mono fun _ ⟨f, hf, hf0, hfx⟩ => ⟨f, h hf, hf0, hfx⟩
  have hrk : Module.rank ℚ (Submodule.span ℚ {x : ℝ | ∃ f ∈ F', f ≠ 0 ∧ f.order = x}) < ℵ₀ :=
    hr.trans_lt hfin
  have : Module.Finite ℚ (Submodule.span ℚ {x : ℝ | ∃ f ∈ F', f ≠ 0 ∧ f.order = x}) :=
    Module.rank_lt_aleph0_iff.1 hrk
  exact (Submodule.eq_of_le_of_finrank_eq hle (congrArg Cardinal.toNat hr.symm)).symm

end Value

/-- If `|∏ (w - θ)| < 1` for a multiset of `θ ∈ Ω`, then some `θ` has `|w - θ| < 1`. -/
theorem exists_absVal_sub_lt_one_of_prod (s : Multiset (HahnSeries ℝ κ)) (w : HahnSeries ℝ κ)
    (h : absVal (s.map (w - ·)).prod < 1) : ∃ θ ∈ s, absVal (w - θ) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons θ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases hθ : absVal (w - θ) < 1
    · exact ⟨θ, Multiset.mem_cons_self θ s, hθ⟩
    · obtain ⟨θ', hθ', hθ'w⟩ := ih (lt_of_le_of_lt (le_mul_of_one_le_left zero_le (not_lt.1 hθ)) h)
      exact ⟨θ', Multiset.mem_cons_of_mem hθ', hθ'w⟩

variable [IsAlgClosed κ]

/-- Proof of Lemma 14.1.3, Step 3: if the residue of `w ∈ Ω` with `|w| = 1` is algebraic over `κ_F`, some `c ∈ Ω` algebraic over `F` has `|w - c| < 1`. -/
theorem exists_isAlgebraic_absVal_sub_lt_one {w : HahnSeries ℝ κ} (hw : absVal w ≤ 1)
    (hres : IsAlgebraic (IntermediateField.adjoin k (residueSet F)) (residue w)) :
    ∃ c : HahnSeries ℝ κ, IsAlgebraic F c ∧ absVal (w - c) < 1 := by
  set R := IntermediateField.adjoin k (residueSet F)
  have hR : R ≤ residueField F := IntermediateField.adjoin_le_iff.2 fun _ hy => hy
  -- The ring `O` of the elements of `F` of absolute value at most `1`, and the residue map.
  set O := (absVal.comap (algebraMap F (HahnSeries ℝ κ))).integer
  have hO : ∀ x : O, absVal ((x : F) : HahnSeries ℝ κ) ≤ 1 := fun x => x.2
  let ι : O →+* absVal.integer :=
    ((algebraMap F (HahnSeries ℝ κ)).comp O.subtype).codRestrict _ hO
  -- A monic lift `G` of the minimal polynomial of the residue of `w`.
  set g := (minpoly R (residue w)).map (algebraMap R κ)
  have hg : g.Monic := (minpoly.monic hres.isIntegral).map _
  obtain ⟨G, hGg, -, hG⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := integerResidueHom.comp ι) g).2 fun n => by
      obtain ⟨f, ⟨hf, hf1⟩, hfn⟩ := hR ((minpoly R (residue w)).coeff n).2
      exact ⟨⟨⟨f, hf⟩, hf1⟩, by rw [coeff_map]; exact hfn⟩) hg
  -- `|G(w)| < 1`, since the residue of `G(w)` is `g(w̄) = 0`.
  set G' := (G.map O.subtype).map (algebraMap F (HahnSeries ℝ κ))
  have hG' : G'.Monic := (hG.map _).map _
  let u : absVal.integer := ⟨w, hw⟩
  have hev : ((eval₂ ι u G : absVal.integer) : HahnSeries ℝ κ) = G'.eval w := by
    rw [eval_map, eval₂_map]
    exact hom_eval₂ G ι (Subring.subtype _) u
  have hGw : absVal (G'.eval w) < 1 := by
    refine lt_of_le_of_ne (hev ▸ (eval₂ ι u G).2) fun h1 => residue_ne_zero_of_absVal_eq_one h1 ?_
    rw [← hev]
    change integerResidueHom (eval₂ ι u G) = 0
    rw [hom_eval₂, ← eval_map, hGg]
    exact (by rw [eval_map, ← aeval_def]; exact minpoly.aeval R (residue w) : g.eval (residue w) = 0)
  -- `G` splits in `Ω`, and one of its roots is close to `w`.
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG' IsAlgClosed.card_roots_eq_natDegree,
    eval_multiset_prod, Multiset.map_map] at hGw
  simp only [Function.comp_def, eval_sub, eval_X, eval_C] at hGw
  obtain ⟨θ, hθ, hθw⟩ := exists_absVal_sub_lt_one_of_prod G'.roots w hGw
  exact ⟨θ, isAlgebraic_of_mem_roots hθ, hθw⟩

/-- Lemma 14.1.3, approximants: let `F ⊆ F'` be subfields of `Ω` with `F` finitely generated over `k`, `rr(F') = rr(F)` and `s(F') = s(F)`, and let `z ∈ Ω^×` be algebraic over `F'`. Then some `c ∈ Ω` algebraic over `F` has `|z - c| < |z|`. -/
theorem exists_isAlgebraic_absVal_sub_lt (h : F ≤ F') (hF : F.FG)
    (hr : ratRank F' = ratRank F) (hs : residueTrdeg F' = residueTrdeg F)
    {z : HahnSeries ℝ κ} (hz : z ≠ 0) (hzF : IsAlgebraic F' z) :
    ∃ c : HahnSeries ℝ κ, IsAlgebraic F c ∧ absVal (z - c) < absVal z := by
  obtain ⟨hrF, hsF, -⟩ := ratRank_add_residueTrdeg_le hF
  have halg : ∀ {x : HahnSeries ℝ κ}, IsAlgebraic F x → IsAlgebraic F' x :=
    fun hx => isAlgebraic_of_le h hx
  -- Step 1: an element `c₁` algebraic over `F` with `|c₁| = |z|`.
  obtain ⟨N, hN, b, hb, hb0, hbz⟩ := exists_order_eq_mul_of_mem_span
    (span_order_eq_of_ratRank_eq h hr hrF ▸ order_mem_span_of_isAlgebraic hz hzF)
  obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq b hN
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    exact hb0 (by rw [← hc₁, zero_pow hN.ne'])
  have hc₁z : absVal c₁ = absVal z := by
    have ho := congrArg HahnSeries.order hc₁
    rw [HahnSeries.order_pow, nsmul_eq_mul, hbz] at ho
    rw [absVal_of_ne_zero hc₁0, absVal_of_ne_zero hz,
      mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne') ho]
  have hc₁F : IsAlgebraic F c₁ :=
    ⟨X ^ N - C ⟨b, hb⟩, (monic_X_pow_sub_C _ hN.ne').ne_zero, by simp [hc₁]⟩
  -- Step 2: the residue of `w = z / c₁` is algebraic over `κ_F`.
  set w := z / c₁ with hw
  have hz0 : absVal z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have hw1 : absVal w = 1 := by rw [hw, map_div₀, hc₁z, div_self hz0]
  have hwF' : IsAlgebraic F' w := mem_algebraicClosure_iff.1
    (div_mem (mem_algebraicClosure_iff.2 hzF) (mem_algebraicClosure_iff.2 (halg hc₁F)))
  have hRle : IntermediateField.adjoin k (residueSet F) ≤
      IntermediateField.adjoin k (residueSet F') :=
    IntermediateField.adjoin_le_iff.2 fun _ ⟨f, hf, hfr⟩ =>
      IntermediateField.subset_adjoin k _ ⟨f, ⟨h hf.1, hf.2⟩, hfr⟩
  have hres : IsAlgebraic (IntermediateField.adjoin k (residueSet F)) (residue w) :=
    isAlgebraic_trans hRle (fun _ hy => isAlgebraic_of_trdeg_eq hRle hs hsF hy)
      (isAlgebraic_residue_of_isAlgebraic hw1.le hwF')
  -- Step 3: an element `c₂` algebraic over `F` with `|w - c₂| < 1`.
  obtain ⟨c₂, hc₂F, hwc₂⟩ := exists_isAlgebraic_absVal_sub_lt_one hw1.le hres
  -- Step 4: `c = c₁ c₂`.
  refine ⟨c₁ * c₂, mem_algebraicClosure_iff.1 (mul_mem (mem_algebraicClosure_iff.2 hc₁F)
    (mem_algebraicClosure_iff.2 hc₂F)), ?_⟩
  have hzw : z = c₁ * w := by rw [hw, mul_div_cancel₀ _ hc₁0]
  rw [hzw, ← mul_sub, map_mul, map_mul, hw1, mul_one]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc₁0)) hwc₂

/-- Lemma 15.4.4(a), progress: let `(l, U)` be a state with distance `δ`. If some `τ ∈ Ω` algebraic over `l` has `|U - τ| ≤ δ`, then some `τ' ∈ Ω` algebraic over `l` has `|U - τ'| < δ`. -/
theorem IsState.exists_isAlgebraic_absVal_sub_lt {l : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} (hs : IsState l U) {τ : HahnSeries ℝ κ} (hτ : IsAlgebraic l τ)
    (hτU : absVal (U - τ) ≤ distance l U) :
    ∃ τ' : HahnSeries ℝ κ, IsAlgebraic l τ' ∧ absVal (U - τ') < distance l U := by
  have hz : U - τ ≠ 0 := fun h0 => hs.transcendental (sub_eq_zero.1 h0 ▸ hτ)
  have hzF : IsAlgebraic (adjoinOne l U) (U - τ) := mem_algebraicClosure_iff.1
    (sub_mem ((algebraicClosure (adjoinOne l U) (HahnSeries ℝ κ)).algebraMap_mem
      (⟨U, mem_adjoinOne_self⟩ : adjoinOne l U))
      (mem_algebraicClosure_iff.2 (isAlgebraic_of_le (le_adjoinOne l U) hτ)))
  obtain ⟨c, hc, hzc⟩ := Monomialization.exists_isAlgebraic_absVal_sub_lt (le_adjoinOne l U)
    hs.isFunctionFieldIn.1 hs.ratRank_eq hs.residueTrdeg_eq hz hzF
  refine ⟨τ + c, mem_algebraicClosure_iff.1
    (add_mem (mem_algebraicClosure_iff.2 hτ) (mem_algebraicClosure_iff.2 hc)), ?_⟩
  rw [← sub_sub]
  exact hzc.trans_le hτU

end Singularity.Monomialization
