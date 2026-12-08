/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# The invariants of a Gauss extension

Steps 1, 2 and 3 of the proof of Proposition 13.2.4 of Volume 10 of the handbook (Gauss extensions): the transcendence degree, the rational rank and the residue transcendence degree of `F(a)` for a Gauss element `a ≠ 0` over a subfield `F ⊆ Ω` of radius `|a|`.

* The transcendence degree goes up by one: `trdeg_k F(a) = trdeg_k F + 1` (`trdeg_adjoinOne_of_transcendental`), since `a` is transcendental over `F`. The general fact behind it is `trdeg_eq_add_one_of_transcendental`.
* The residues of the elements of `F` of absolute value at most `1` already form the residue field `κ_F` (`mem_residueSet_of_mem_adjoin`).
* If no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1` (Case 1 of the book), then `κ_{F(a)} = κ_F` and `s(F(a)) = s(F)` (`residueTrdeg_adjoinOne_of_isGaussTuple`).
* If `ζ = g₀ a^N` has absolute value `1` for some `g₀ ∈ F` and `N > 0`, and `N` divides every `n` with `|g a^n| = 1` for some `g ∈ F` (Case 2 of the book), then the residue `ζ̄` is transcendental over `κ_F` (`transcendental_residue_of_isGaussTuple`), `κ_{F(a)} = κ_F(ζ̄)`, and `s(F(a)) = s(F) + 1` (`residueTrdeg_adjoinOne_of_isGaussTuple_of_dvd`).
* For `a ≠ 0` one of the two cases holds (`case_one_or_case_two`), Step 2 of the book: the integers `n` with `|a|^n ∈ |F^×|` form a subgroup of `ℤ`, and Case 2 takes its positive generator `N`.
* The values of `F(a)` lie in the `ℚ`-span of those of `F` and `ord(a)` (`span_order_adjoinOne_le`). In Case 1, `ord(a)` is not in the `ℚ`-span of the values of `F`, so `rr(F(a)) = rr(F) + 1` (`ratRank_adjoinOne_of_isGaussTuple`); in Case 2, `N ord(a) = -ord(g₀)`, so `rr(F(a)) = rr(F)` (`ratRank_adjoinOne_of_isGaussTuple_of_absVal_eq_one`).
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Trdeg

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]

/-- Let `F ⊆ G` be subfields of `E` over `k`, and `t ∈ G` transcendental over `F` with `G ⊆ F(t)`. Then `trdeg_k G = trdeg_k F + 1`. -/
theorem trdeg_eq_add_one_of_transcendental {F G : IntermediateField k E} {t : E} (hFG : F ≤ G)
    (htG : t ∈ G) (ht : Transcendental F t)
    (hG : ∀ y ∈ G, y ∈ IntermediateField.adjoin F {t}) :
    Algebra.trdeg k G = Algebra.trdeg k F + 1 := by
  let _ : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F G := .of_algebraMap_eq fun _ => rfl
  let x : PUnit.{u + 1} → G := fun _ => ⟨t, htG⟩
  have hx : AlgebraicIndependent F x :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom F G E)
      (algebraicIndependent_unique_type_iff.2 ht)
  have hS : (IsScalarTower.toAlgHom F G E) '' Set.range x = {t} := by
    rw [Set.range_const, Set.image_singleton]
    rfl
  have htop : ∀ y : G, y ∈ IntermediateField.adjoin F (Set.range x) := by
    intro y
    have hy : (y : E) ∈ (IntermediateField.adjoin F (Set.range x)).map
        (IsScalarTower.toAlgHom F G E) := by
      rw [IntermediateField.adjoin_map, hS]
      exact hG y y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [@Subtype.val_injective _ _ z y hzy] at hz
  have hb : IsTranscendenceBasis F x := by
    refine hx.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    refine IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun y => ?_⟩
    exact isAlgebraic_algebraMap (⟨y, htop y⟩ : IntermediateField.adjoin F (Set.range x))
  rw [← trdeg_add_eq k F (A := G), ← hb.cardinalMk_eq_trdeg, Cardinal.mk_punit]

end Trdeg

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {a : HahnSeries ℝ κ}

/-- Proposition 13.2.4 of Volume 10, Step 3: `trdeg_k F(a) = trdeg_k F + 1` for `a` transcendental over `F`. -/
theorem trdeg_adjoinOne_of_transcendental (ha : Transcendental F a) :
    Algebra.trdeg k (adjoinOne F a) = Algebra.trdeg k F + 1 :=
  trdeg_eq_add_one_of_transcendental (le_adjoinOne F a) mem_adjoinOne_self ha fun y hy => by
    rwa [adjoinOne_eq_restrictScalars, IntermediateField.mem_restrictScalars] at hy

section Residue

/-- The residue of `u^n`, for `|u| = 1` and `n ∈ ℤ`, is `ū^n`. -/
theorem residue_zpow {u : HahnSeries ℝ κ} (hu : absVal u = 1) (n : ℤ) :
    residue (u ^ n) = residue u ^ n := by
  rcases n with m | m
  · simpa using residue_pow hu.le m
  · have hum : absVal (u ^ (m + 1)) = 1 := by rw [map_pow, hu, one_pow]
    have h1 : residue (1 : HahnSeries ℝ κ) = 1 := by simpa using residue_C (1 : κ)
    rw [zpow_negSucc, zpow_negSucc, ← one_div, ← one_div, residue_div (by simp) hum, h1,
      residue_pow hu.le]

/-- The residues of the elements of `L` of absolute value at most `1` form a field: every element of the residue field `κ_L` is such a residue. -/
theorem mem_residueSet_of_mem_adjoin {L : IntermediateField k (HahnSeries ℝ κ)} {x : κ}
    (hx : x ∈ IntermediateField.adjoin k (residueSet L)) : x ∈ residueSet L := by
  let R : IntermediateField k κ :=
    { carrier := residueSet L
      mul_mem' := by
        rintro _ _ ⟨f, ⟨hf, hf1⟩, rfl⟩ ⟨g, ⟨hg, hg1⟩, rfl⟩
        exact ⟨f * g, ⟨mul_mem hf hg, by rw [map_mul]; exact mul_le_one' hf1 hg1⟩,
          residue_mul hf1 hg1⟩
      add_mem' := by
        rintro _ _ ⟨f, ⟨hf, hf1⟩, rfl⟩ ⟨g, ⟨hg, hg1⟩, rfl⟩
        exact ⟨f + g, ⟨add_mem hf hg, (Valuation.map_add _ f g).trans (max_le hf1 hg1)⟩,
          residue_add f g⟩
      algebraMap_mem' := fun c => ⟨algebraMap k _ c, ⟨algebraMap_mem L c, by
          rw [HahnSeries.algebraMap_apply]; exact absVal_C_le_one _⟩, by
          rw [HahnSeries.algebraMap_apply, residue_C]⟩
      inv_mem' := by
        rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
        rcases hf1.lt_or_eq with h | h
        · rw [residue_eq_zero_of_absVal_lt_one h, inv_zero]
          exact ⟨0, ⟨zero_mem L, by simp⟩, HahnSeries.coeff_zero⟩
        · have h1 : residue (1 : HahnSeries ℝ κ) = 1 := by simpa using residue_C (1 : κ)
          refine ⟨f⁻¹, ⟨inv_mem hf, by rw [map_inv₀, h, inv_one]⟩, ?_⟩
          rw [← one_div, ← one_div, residue_div (by simp) h, h1] }
  exact (IntermediateField.adjoin_le_iff.2 le_rfl : IntermediateField.adjoin k (residueSet L) ≤ R) hx

variable (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a) (ha : a ≠ 0)
include hG ha

/-- Proposition 13.2.4 of Volume 10, Step 3, Case 1: if no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`, then the residue field of `F(a)` is that of `F`, so `s(F(a)) = s(F)`. -/
theorem residueTrdeg_adjoinOne_of_isGaussTuple
    (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) :
    residueTrdeg (adjoinOne F a) = residueTrdeg F := by
  have hle : IntermediateField.adjoin k (residueSet (adjoinOne F a)) ≤
      IntermediateField.adjoin k (residueSet F) := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
    refine IntermediateField.adjoin_le_iff.2 ?_ (residue_mem_of_mem_adjoinOne hG ha hf hf1)
    rintro _ ⟨_, ⟨g, hg, n, rfl, hgn⟩, rfl⟩
    obtain rfl := h1 g hg n hgn
    rw [zpow_zero, mul_one] at hgn ⊢
    exact IntermediateField.subset_adjoin k _ ⟨g, ⟨hg, hgn.le⟩, rfl⟩
  have hge : IntermediateField.adjoin k (residueSet F) ≤
      IntermediateField.adjoin k (residueSet (adjoinOne F a)) :=
    IntermediateField.adjoin_le_iff.2 fun _ ⟨f, hf, hr⟩ =>
      IntermediateField.subset_adjoin k _ ⟨f, ⟨le_adjoinOne F a hf.1, hf.2⟩, hr⟩
  exact congrArg (fun K : IntermediateField k κ => Algebra.trdeg k K) (le_antisymm hle hge)

section Dvd

variable {g₀ : HahnSeries ℝ κ} (hg₀ : g₀ ∈ F) {N : ℕ} (hN : 0 < N)
  (hζ : absVal (g₀ * a ^ N) = 1)

omit ha in
include hg₀ hN hζ in
/-- Proposition 13.2.4 of Volume 10, Step 3, Case 2: if `ζ = g₀ a^N` has absolute value `1` with `g₀ ∈ F` and `N > 0`, then its residue `ζ̄` is transcendental over the residue field `κ_F`. -/
theorem transcendental_residue_of_isGaussTuple :
    Transcendental (IntermediateField.adjoin k (residueSet F)) (residue (g₀ * a ^ N)) := by
  classical
  rintro ⟨p, hp, hpt⟩
  set ζ := g₀ * a ^ N with hζdef
  choose f hf using fun i => mem_residueSet_of_mem_adjoin (p.coeff i).2
  let c : ℕ → F := fun i => ⟨f i, (hf i).1.1⟩ * ⟨g₀, hg₀⟩ ^ i
  let d := p.natDegree
  let q : F[X] := ∑ i ∈ Finset.range (d + 1), monomial i (c i)
  set S := ∑ i ∈ Finset.range (d + 1), f i * ζ ^ i with hS
  have hSa : aeval a (expand F N q) = S := by
    rw [expand_aeval, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_monomial, IntermediateField.algebraMap_apply]
    simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, hζdef, mul_pow, ← pow_mul]
    ring
  have hS1 : absVal S ≤ 1 := Valuation.map_sum_le _ fun i _ => by
    rw [map_mul, map_pow, hζ, one_pow, mul_one]
    exact (hf i).1.2
  have hd : p.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hfd : absVal (f d) = 1 := by
    refine le_antisymm (hf d).1.2 (not_lt.1 fun h => hd ?_)
    have := residue_eq_zero_of_absVal_lt_one h
    rw [(hf d).2] at this
    exact_mod_cast this
  have hcd : q.coeff d = c d := by
    simp [q, coeff_monomial]
  have hge : 1 ≤ absVal S := by
    have := absVal_coeff_mul_le_of_isGaussTuple hG (expand F N q) (d * N)
    rw [coeff_expand_mul hN, hcd, hSa] at this
    refine le_trans (le_of_eq ?_) this
    rw [show ((c d : F) : HahnSeries ℝ κ) = f d * g₀ ^ d from rfl, map_mul, hfd, one_mul,
      map_pow, mul_comm d N, pow_mul, ← mul_pow, ← map_pow, ← map_mul, hζ, one_pow]
  have hres : residue S = 0 := by
    rw [hS, residue_sum, ← hpt, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hζi : absVal (ζ ^ i) ≤ 1 := by rw [map_pow, hζ, one_pow]
    rw [residue_mul (hf i).1.2 hζi, residue_pow hζ.le, (hf i).2, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
  exact residue_ne_zero_of_absVal_eq_one (le_antisymm hS1 hge) hres

include hg₀ hN hζ in
/-- Proposition 13.2.4 of Volume 10, Step 3, Case 2: if `ζ = g₀ a^N` has absolute value `1` with `g₀ ∈ F` and `N > 0`, and `N` divides every `n` with `|g a^n| = 1` for some `g ∈ F`, then `κ_{F(a)} = κ_F(ζ̄)` with `ζ̄` transcendental over `κ_F`, so `s(F(a)) = s(F) + 1`. -/
theorem residueTrdeg_adjoinOne_of_isGaussTuple_of_dvd
    (hdvd : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → (N : ℤ) ∣ n) :
    residueTrdeg (adjoinOne F a) = residueTrdeg F + 1 := by
  set t := residue (g₀ * a ^ N)
  set K := IntermediateField.adjoin k (residueSet F)
  have hg₀0 : g₀ ≠ 0 := fun h => by simp [h] at hζ
  have hFG : K ≤ IntermediateField.adjoin k (residueSet (adjoinOne F a)) :=
    IntermediateField.adjoin_le_iff.2 fun _ ⟨f, hf, hr⟩ =>
      IntermediateField.subset_adjoin k _ ⟨f, ⟨le_adjoinOne F a hf.1, hf.2⟩, hr⟩
  have htG : t ∈ IntermediateField.adjoin k (residueSet (adjoinOne F a)) :=
    IntermediateField.subset_adjoin k _ ⟨g₀ * a ^ N, ⟨mul_mem (le_adjoinOne F a hg₀)
      (pow_mem mem_adjoinOne_self N), hζ.le⟩, rfl⟩
  have hunits : residue '' gaussUnits F a ⊆
      ((IntermediateField.adjoin K {t}).restrictScalars k : Set κ) := by
    rintro _ ⟨_, ⟨g, hg, n, rfl, hgn⟩, rfl⟩
    obtain ⟨m, rfl⟩ := hdvd g hg n hgn
    have hζm : absVal ((g₀ * a ^ N) ^ m) = 1 := by rw [map_zpow₀, hζ, one_zpow]
    have heq : g * a ^ ((N : ℤ) * m) = (g * g₀ ^ (-m)) * (g₀ * a ^ N) ^ m := by
      rw [mul_zpow, zpow_mul, zpow_natCast, mul_assoc, ← mul_assoc (g₀ ^ (-m)), zpow_neg,
        inv_mul_cancel₀ (zpow_ne_zero _ hg₀0), one_mul]
    have hu : absVal (g * g₀ ^ (-m)) = 1 := by
      rw [heq, map_mul, hζm, mul_one] at hgn
      exact hgn
    rw [heq, residue_mul hu.le hζm.le, residue_zpow hζ m]
    refine mul_mem ?_ (zpow_mem (IntermediateField.mem_adjoin_simple_self K t) m)
    exact (IntermediateField.adjoin K {t}).algebraMap_mem
      (⟨_, IntermediateField.subset_adjoin k _
        ⟨_, ⟨mul_mem hg (zpow_mem hg₀ _), hu.le⟩, rfl⟩⟩ : K)
  refine trdeg_eq_add_one_of_transcendental hFG htG
    (transcendental_residue_of_isGaussTuple hG hg₀ hN hζ) fun y hy => ?_
  refine (IntermediateField.adjoin_le_iff.2 ?_ :
    IntermediateField.adjoin k (residueSet (adjoinOne F a)) ≤
      (IntermediateField.adjoin K {t}).restrictScalars k) hy
  rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
  exact IntermediateField.adjoin_le_iff.2 hunits (residue_mem_of_mem_adjoinOne hG ha hf hf1)

end Dvd

end Residue

section RatRank

/-- `ord(a^n) = n ord(a)` for `a ≠ 0` and `n ∈ ℤ`. -/
theorem order_zpow (ha : a ≠ 0) (n : ℤ) : (a ^ n).order = n * a.order := by
  rcases n with m | m
  · simp [HahnSeries.order_pow, nsmul_eq_mul]
  · have h1 : a ^ Int.negSucc m * a ^ (m + 1) = 1 := by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ ha)]
    have h2 := congrArg HahnSeries.order h1
    rw [HahnSeries.order_mul (zpow_ne_zero _ ha) (pow_ne_zero _ ha), HahnSeries.order_pow,
      HahnSeries.order_one, nsmul_eq_mul] at h2
    rw [Int.cast_negSucc]
    push_cast at h2 ⊢
    linarith

/-- An element `x` of the `ℚ`-span of the values of `L` has a positive multiple `d x` that is the order of a non-zero element of `L`. -/
theorem exists_mul_eq_order_of_mem_span {L : IntermediateField k (HahnSeries ℝ κ)} {x : ℝ}
    (hx : x ∈ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}) :
    ∃ d : ℕ, 0 < d ∧ ∃ f ∈ L, f ≠ 0 ∧ (d : ℝ) * x = f.order := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, hf0, rfl⟩ := hx
    exact ⟨1, one_pos, f, hf, hf0, by simp⟩
  | zero => exact ⟨1, one_pos, 1, one_mem L, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, f, hf, hf0, hx⟩ := hx
    obtain ⟨e, he, g, hg, hg0, hy⟩ := hy
    refine ⟨d * e, Nat.mul_pos hd he, f ^ e * g ^ d, mul_mem (pow_mem hf e) (pow_mem hg d),
      mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hg0), ?_⟩
    rw [HahnSeries.order_mul (pow_ne_zero _ hf0) (pow_ne_zero _ hg0), HahnSeries.order_pow,
      HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul, ← hx, ← hy]
    push_cast
    ring
  | smul q x _ hx =>
    obtain ⟨d, hd, f, hf, hf0, hx⟩ := hx
    refine ⟨q.den * d, Nat.mul_pos q.den_pos hd, f ^ q.num, zpow_mem hf _, zpow_ne_zero _ hf0, ?_⟩
    have hq : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    rw [order_zpow hf0, ← hx, Rat.smul_def]
    push_cast
    linear_combination ((d : ℝ) * x) * hq

variable (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a) (ha : a ≠ 0)
include hG ha

/-- Proposition 13.2.4 of Volume 10, Step 1: the values of `F(a)` lie in the `ℚ`-span of the values of `F` and `ord(a)`. -/
theorem span_order_adjoinOne_le :
    Submodule.span ℚ {x : ℝ | ∃ f ∈ adjoinOne F a, f ≠ 0 ∧ f.order = x} ≤
      Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x} ⊔ ℚ ∙ a.order := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, hf0, rfl⟩
  obtain ⟨g, hg, hg0, n, hfg⟩ := exists_absVal_eq_of_mem_adjoinOne hG ha hf hf0
  rw [order_eq_of_absVal_eq hf0 (mul_ne_zero hg0 (zpow_ne_zero _ ha)) hfg,
    HahnSeries.order_mul hg0 (zpow_ne_zero _ ha), order_zpow ha]
  refine Submodule.add_mem_sup (Submodule.subset_span ⟨g, hg, hg0, rfl⟩) ?_
  rw [show (n : ℝ) * a.order = (n : ℚ) • a.order by rw [Rat.smul_def]; push_cast; rfl]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Proposition 13.2.4 of Volume 10, Step 1, Case 1: if no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`, then `rr(F(a)) = rr(F) + 1`. -/
theorem ratRank_adjoinOne_of_isGaussTuple
    (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) :
    ratRank (adjoinOne F a) = ratRank F + 1 := by
  set V := Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}
  have hW : Submodule.span ℚ {x : ℝ | ∃ f ∈ adjoinOne F a, f ≠ 0 ∧ f.order = x} =
      V ⊔ ℚ ∙ a.order := by
    refine le_antisymm (span_order_adjoinOne_le hG ha) (sup_le (Submodule.span_mono ?_) ?_)
    · rintro _ ⟨f, hf, hf0, rfl⟩
      exact ⟨f, le_adjoinOne F a hf, hf0, rfl⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.subset_span ⟨a, mem_adjoinOne_self, ha, rfl⟩)
  have hnot : a.order ∉ V := by
    intro hmem
    obtain ⟨d, hd, f, hf, hf0, hdf⟩ := exists_mul_eq_order_of_mem_span hmem
    have hu : absVal (f⁻¹ * a ^ (d : ℤ)) = 1 := by
      have h0 : f⁻¹ * a ^ (d : ℤ) ≠ 0 := mul_ne_zero (inv_ne_zero hf0) (zpow_ne_zero _ ha)
      rw [absVal_of_ne_zero h0, HahnSeries.order_mul (inv_ne_zero hf0) (zpow_ne_zero _ ha),
        order_zpow ha]
      have hinv : f⁻¹.order = -f.order := by
        have := HahnSeries.order_mul (inv_ne_zero hf0) hf0
        rw [inv_mul_cancel₀ hf0, HahnSeries.order_one] at this
        linarith
      rw [hinv, Int.cast_natCast, hdf]
      simp
    exact hd.ne' (by exact_mod_cast h1 _ (inv_mem hf) _ hu)
  have hinf : V ⊓ ℚ ∙ a.order = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · exact (hnot (by simpa [smul_smul, hq] using V.smul_mem q⁻¹ (Submodule.mem_inf.1 hx).1)).elim
  have ha0 : a.order ≠ 0 := fun h => hnot (h ▸ V.zero_mem)
  have hr : Module.rank ℚ (ℚ ∙ a.order) = 1 := by
    rw [← Module.finrank_eq_rank, finrank_span_singleton ha0, Nat.cast_one]
  have h := Submodule.rank_sup_add_rank_inf_eq V (ℚ ∙ a.order)
  rw [hinf, rank_bot, add_zero, hr] at h
  rw [ratRank, hW, h]
  rfl

/-- Proposition 13.2.4 of Volume 10, Step 1, Case 2: if `g₀ a^N` has absolute value `1` with `g₀ ∈ F` and `N > 0`, then `rr(F(a)) = rr(F)`. -/
theorem ratRank_adjoinOne_of_isGaussTuple_of_absVal_eq_one {g₀ : HahnSeries ℝ κ} (hg₀ : g₀ ∈ F)
    {N : ℕ} (hN : 0 < N) (hζ : absVal (g₀ * a ^ N) = 1) :
    ratRank (adjoinOne F a) = ratRank F := by
  set V := Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}
  have hg₀0 : g₀ ≠ 0 := fun h => by simp [h] at hζ
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmem : a.order ∈ V := by
    have h0 := order_eq_zero_of_absVal_eq_one hζ
    rw [HahnSeries.order_mul hg₀0 (pow_ne_zero _ ha), HahnSeries.order_pow, nsmul_eq_mul] at h0
    have : a.order = (-(N : ℚ)⁻¹) • g₀.order := by
      rw [Rat.smul_def]
      push_cast
      field_simp
      linarith
    rw [this]
    exact V.smul_mem _ (Submodule.subset_span ⟨g₀, hg₀, hg₀0, rfl⟩)
  have hW : Submodule.span ℚ {x : ℝ | ∃ f ∈ adjoinOne F a, f ≠ 0 ∧ f.order = x} = V := by
    refine le_antisymm ((span_order_adjoinOne_le hG ha).trans
      (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 hmem))) (Submodule.span_mono ?_)
    rintro _ ⟨f, hf, hf0, rfl⟩
    exact ⟨f, le_adjoinOne F a hf, hf0, rfl⟩
  rw [ratRank, hW]
  rfl

end RatRank

section Cases

/-- Proposition 13.2.4 of Volume 10, Step 2, the two cases: for `a ≠ 0`, either (Case 1) no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`, or (Case 2) there are `g₀ ∈ F` and `N > 0` with `|g₀ a^N| = 1` such that `N` divides every `n` with `|g a^n| = 1` for some `g ∈ F`. The integers `n` with `|a|^n ∈ |F^×|` form a subgroup of `ℤ`, and `N` is its positive generator. -/
theorem case_one_or_case_two (ha : a ≠ 0) :
    (∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) ∨
      ∃ g₀ ∈ F, ∃ N : ℕ, 0 < N ∧ absVal (g₀ * a ^ N) = 1 ∧
        ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → (N : ℤ) ∣ n := by
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ g ∈ F, absVal (g * a ^ n) = 1}
      zero_mem' := ⟨1, one_mem F, by simp⟩
      add_mem' := by
        rintro m n ⟨g, hg, hgm⟩ ⟨h, hh, hhn⟩
        refine ⟨g * h, mul_mem hg hh, ?_⟩
        rw [zpow_add₀ ha, show g * h * (a ^ m * a ^ n) = (g * a ^ m) * (h * a ^ n) by ring,
          map_mul, hgm, hhn, one_mul]
      neg_mem' := by
        rintro n ⟨g, hg, hgn⟩
        refine ⟨g⁻¹, inv_mem hg, ?_⟩
        rw [zpow_neg, ← mul_inv, map_inv₀, hgn, inv_one] }
  have hH : ∀ n, n ∈ H ↔ ∃ g ∈ F, absVal (g * a ^ n) = 1 := fun n => Iff.rfl
  obtain ⟨⟨m, hmH⟩, hgen⟩ := (Int.subgroup_cyclic H).exists_generator
  have hdvd : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → m ∣ n := by
    intro g hg n hn
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨n, (hH n).2 ⟨g, hg, hn⟩⟩)
    have h := congrArg Subtype.val hj
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at h
    exact ⟨j, by rw [mul_comm]; exact h.symm⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl fun g hg n hn => zero_dvd_iff.1 (hdvd g hg n hn)
  · have hN : (m.natAbs : ℤ) ∈ H := by
      rw [Int.natCast_natAbs]
      rcases abs_choice m with h | h <;> rw [h]
      · exact hmH
      · exact neg_mem hmH
    obtain ⟨g₀, hg₀, hζ⟩ := (hH _).1 hN
    rw [zpow_natCast] at hζ
    exact Or.inr ⟨g₀, hg₀, m.natAbs, Int.natAbs_pos.2 hm0, hζ,
      fun g hg n hn => Int.natAbs_dvd.2 (hdvd g hg n hn)⟩

end Cases

end Singularity.Monomialization
