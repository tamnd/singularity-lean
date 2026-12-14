/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Singularity.Monomialization.Induction.NewtonPolygon

/-!
# Continuity of roots

Theorem 5.3.5 of Volume 10 of the handbook, for a field `K` with a valuation `v` to `ℝ≥0`, written multiplicatively as an absolute value. The norm `‖P‖` of a polynomial is the Gauss norm `‖P‖_1`, the largest absolute value of a coefficient.

## Main definitions

* `valuationClosure v S`: the closure of a set `S ⊆ K` for the absolute value.
* `valuationClosureSubfield v F`: the closure of a subfield `F`, as a subfield.

## Main results

* `rel_roots_of_gaussNorm_sub_le`: Theorem 5.3.5(a). Let `f, g` be monic of degree `n`, split over `K`, with coefficients in `D(0, 1)`, and `‖f - g‖ ≤ δ^n`. Then the roots of `f` and of `g`, repeated according to multiplicity, can be numbered `α_1, …, α_n` and `β_1, …, β_n` with `|α_i - β_i| ≤ δ`.
* `exists_isRoot_mem_valuationClosure`: Theorem 5.3.5(b). If `K` is complete and `F` is an algebraically closed subfield, then every monic polynomial of positive degree with coefficients in the closure of `F` has a root in the closure of `F`.
* `isAlgClosed_valuationClosureSubfield`: Theorem 5.3.5(b). If `K` is complete and `F` is an algebraically closed subfield, then the closure of `F` is an algebraically closed subfield.

## Choices

The book takes `f` and `g` over `Ω̂` and states (a) with `ε = ‖f - g‖` and `δ = ε^{1/n}`. Here `f` and `g` are assumed to split over `K`, which holds for every polynomial when `K` is algebraically closed (`IsAlgClosed.splits`), and the bound is `‖f - g‖ ≤ δ^n`, which avoids the `n`-th root. A numbering of the roots is `Multiset.Rel`: the two multisets of roots are matched element by element.

In (b) the completeness of `K` is the hypothesis that every Cauchy sequence has a limit, in the form of `Singularity.Charts.exists_limit_absVal`, which is Theorem 5.1.5(b) for `Ω̂`. The subfield that the book calls `C` is `F` here, since `C` denotes constant polynomials. The end of the book's proof, the existence of a root in the closure for every monic polynomial of positive degree over the closure, is `exists_isRoot_mem_valuationClosure`. The closure is a subfield, since sums, products and inverses of limits of elements of `F` are limits of elements of `F`, and this root property makes it algebraically closed.

## The proof

The proof is the book's.

(a) The roots of `f` and `g` lie in `D(0, 1)` by Theorem 5.3.3(b), as `I_1(f) = n` (`valuation_le_one_of_mem_roots`). Fix a root `a` of `f`, and suppose that fewer than `n` roots of `f` lie in `D(a, δ)`. Put `F = f(Y + a)` and `G = g(Y + a)`. Then `‖F - G‖_δ ≤ ‖f - g‖ ≤ δ^n < ‖F‖_δ`, so `I_δ(G) = I_δ(F)` (`gaussNorm_sub_of_lt`), and `f` and `g` have the same number of roots in `D(a, δ)` by Theorem 5.3.3(b). If `n` roots of `f` lie in `D(a, δ)`, the same argument with `f` and `g` exchanged shows that `n` roots of `g` do too. The discs `D(a, δ)` are the classes of an equivalence relation, and two multisets with the same number of elements in every class can be matched inside each class (`rel_of_card_filter_eq`).

(b) If some coefficient of `h` has `|h_i| > 1`, an element `c ∈ F` close to `h_i` has `|c| > 1`, and for `λ = c^{-k}` with `k` large the polynomial `λ^n h(Y / λ)` has coefficients in `D(0, 1)`. So assume that the coefficients of `h` lie in `D(0, 1)`. Approximate `h` by monic `g_m ∈ F[Y]` with `‖h - g_m‖ ≤ ρ^{nm}`, `ρ = 1/2`. By (a) there are roots `β_m ∈ F` of `g_m` with `|β_m - β_{m+1}| ≤ ρ^m`. They form a Cauchy sequence, whose limit `β` lies in the closure of `F` and has `h(β) = 0`, since `|h(β)| ≤ max(|β - β_m|, ρ^{nm})`.
-/

open Polynomial NNReal

namespace Singularity.Monomialization

/-- Step 2 of the proof of Theorem 5.3.5, the numbering. Let `R` be an equivalence relation, and let `s` and `t` be multisets of the same size such that the class of every element of `s` has as many elements in `s` as in `t`. Then `s` and `t` can be numbered so that corresponding elements are related. -/
theorem rel_of_card_filter_eq {α : Type*} {R : α → α → Prop} [DecidableRel R]
    (hrefl : ∀ x, R x x) (hsymm : ∀ {x y}, R x y → R y x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z) {s t : Multiset α}
    (hcard : Multiset.card s = Multiset.card t)
    (hcount : ∀ x ∈ s, Multiset.card (s.filter fun y => R y x) =
      Multiset.card (t.filter fun y => R y x)) :
    Multiset.Rel R s t := by
  classical
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    rw [Multiset.card_zero, eq_comm, Multiset.card_eq_zero] at hcard
    rw [hcard]
    exact Multiset.Rel.zero
  | cons a s ih =>
    have ha := hcount a (Multiset.mem_cons_self a s)
    simp only [Multiset.filter_cons, hrefl a, ↓reduceIte, Multiset.card_add,
      Multiset.card_singleton] at ha
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1
      (show 0 < Multiset.card (t.filter fun y => R y a) by omega)
    rw [Multiset.mem_filter] at hb
    have hiff : ∀ x, R a x ↔ R b x :=
      fun x => ⟨fun h => htrans hb.2 h, fun h => htrans (hsymm hb.2) h⟩
    rw [← Multiset.cons_erase hb.1]
    refine Multiset.Rel.cons (hsymm hb.2) (ih (t := t.erase b) ?_ fun x hx => ?_)
    · have := Multiset.card_erase_add_one hb.1
      rw [Multiset.card_cons] at hcard
      omega
    · have h := hcount x (Multiset.mem_cons_of_mem hx)
      rw [← Multiset.cons_erase hb.1] at h
      by_cases hax : R a x
      · simp only [Multiset.filter_cons, hax, (hiff x).1 hax, ↓reduceIte, Multiset.card_add,
          Multiset.card_singleton] at h
        omega
      · simpa [Multiset.filter_cons, hax, mt (hiff x).2 hax] using h

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0}

/-- A natural number has absolute value at most `1`. -/
private theorem valuation_natCast_le_one (m : ℕ) : v (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (Valuation.map_add v _ _).trans (max_le ih (by simp))

/-- Step 3 of the proof of Theorem 5.3.5: for `|a| ≤ 1`, the shift `P(Y + a)` has `‖P(Y + a)‖ ≤ ‖P‖`. -/
theorem gaussNorm_taylor_le {a : K} (ha : v a ≤ 1) (P : K[X]) :
    gaussNorm v 1 (taylor a P) ≤ gaussNorm v 1 P := by
  refine gaussNorm_le fun j => ?_
  rw [one_pow, mul_one, taylor_coeff]
  refine (valuation_eval_le_gaussNorm _ ha).trans (gaussNorm_le fun n => ?_)
  rw [hasseDeriv_coeff, map_mul, one_pow, mul_one]
  calc v (((n + j).choose j : ℕ) : K) * v (P.coeff (n + j)) ≤ 1 * v (P.coeff (n + j)) :=
        mul_le_mul' (valuation_natCast_le_one _) le_rfl
    _ ≤ gaussNorm v 1 P := by simpa using le_gaussNorm (v := v) (r := 1) P (n + j)

/-- Step 1 of the proof of Theorem 5.3.5: the roots of a monic polynomial that splits over `K` and has coefficients in `D(0, 1)` lie in `D(0, 1)`. -/
theorem valuation_le_one_of_mem_roots {f : K[X]} (hf : f.Monic) (hf1 : ∀ i, v (f.coeff i) ≤ 1)
    (hs : f.Splits) {α : K} (hα : α ∈ f.roots) : v α ≤ 1 := by
  have hnorm : gaussNorm v 1 f = 1 :=
    gaussNorm_eq_of (a := f.natDegree) (fun j => by rw [one_pow, mul_one]; exact hf1 j)
      (by rw [one_pow, mul_one, hf.coeff_natDegree, map_one])
  have hidx : gaussIndex v 1 f = f.natDegree :=
    gaussIndex_eq_of one_pos hf.ne_zero (by rw [hnorm, one_pow, mul_one, hf.coeff_natDegree,
      map_one]) fun j hj => by
        rw [coeff_eq_zero_of_natDegree_lt hj, map_zero, zero_mul, hnorm]
        exact one_pos
  have hcard := card_roots_filter_le (v := v) hf.ne_zero hs one_pos
  rw [hidx, hs.natDegree_eq_card_roots] at hcard
  exact Multiset.filter_eq_self.1
    (Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard.ge) α hα

/-- The shift `P(Y + a)` of `c ∏ (Y - τ_i)` is `c ∏ (Y - (τ_i - a))`. -/
private theorem taylor_C_mul_prod (a c : K) (s : Multiset K) :
    taylor a (C c * (s.map fun τ => X - C τ).prod) =
      C c * ((s.map fun τ => τ - a).map fun τ => X - C τ).prod := by
  simp only [taylor_apply, mul_comp, C_comp, multiset_prod_comp, Multiset.map_map,
    Function.comp_def, sub_comp, X_comp, C_sub]
  congr 2
  exact Multiset.map_congr rfl fun τ _ => by ring

/-- Step 3 of the proof of Theorem 5.3.5, the count. Let `f, g` be monic of degree `n`, split over `K`, with `‖f - g‖ ≤ δ^n` for `0 < δ ≤ 1`, and let `|a| ≤ 1`. If fewer than `n` roots of `f` lie in `D(a, δ)`, then `g` has as many roots in `D(a, δ)` as `f`. -/
private theorem card_roots_filter_eq_of_lt {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hfs : f.Splits) (hgs : g.Splits) {δ : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hfg : gaussNorm v 1 (f - g) ≤ δ ^ f.natDegree) {a : K}
    (ha : v a ≤ 1)
    (hlt : Multiset.card (f.roots.filter fun τ => v (τ - a) ≤ δ) < f.natDegree) :
    Multiset.card (g.roots.filter fun τ => v (τ - a) ≤ δ) =
      Multiset.card (f.roots.filter fun τ => v (τ - a) ≤ δ) := by
  have hshift : ∀ {P : K[X]}, P.Monic → P.Splits → taylor a P =
      C 1 * ((P.roots.map fun τ => τ - a).map fun τ => X - C τ).prod := fun hP hPs => by
    conv_lhs => rw [hPs.eq_prod_roots]
    rw [hP.leadingCoeff, taylor_C_mul_prod]
  have hidx : ∀ {P : K[X]}, P.Monic → P.Splits → gaussIndex v δ (taylor a P) =
      Multiset.card (P.roots.filter fun τ => v (τ - a) ≤ δ) := fun hP hPs => by
    rw [hshift hP hPs, gaussIndex_C_mul_prod hδ one_ne_zero, Multiset.filter_map,
      Multiset.card_map]
    rfl
  have hc : (taylor a f).coeff f.natDegree = 1 := by
    rw [← natDegree_taylor f a, coeff_natDegree, leadingCoeff_taylor, hf.leadingCoeff]
  have hF0 : taylor a f ≠ 0 := fun h0 => by simp [h0] at hc
  have hFn : δ ^ f.natDegree < gaussNorm v δ (taylor a f) := by
    have := (gaussIndex_spec (v := v) hδ hF0).2 f.natDegree (by rw [hidx hf hfs]; exact hlt)
    rwa [hc, map_one, one_mul] at this
  have hFG : gaussNorm v δ (taylor a f - taylor a g) < gaussNorm v δ (taylor a f) := by
    rw [← map_sub (taylor a) f g]
    exact ((gaussNorm_mono hδ1 _).trans ((gaussNorm_taylor_le ha _).trans hfg)).trans_lt hFn
  have := (gaussNorm_sub_of_lt hδ hFG).2
  rwa [sub_sub_cancel, hidx hf hfs, hidx hg hgs] at this

/-- **Theorem 5.3.5(a)**, continuity of roots. Let `f, g ∈ K[Y]` be monic of the same degree `n`, split over `K`, with coefficients in `D(0, 1)`, and `‖f - g‖ ≤ δ^n`. Then the roots of `f` and of `g`, repeated according to multiplicity, can be numbered `α_1, …, α_n` and `β_1, …, β_n` so that `|α_i - β_i| ≤ δ` for all `i`. -/
theorem rel_roots_of_gaussNorm_sub_le {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hdeg : f.natDegree = g.natDegree) (hf1 : ∀ i, v (f.coeff i) ≤ 1)
    (hg1 : ∀ i, v (g.coeff i) ≤ 1) (hfs : f.Splits) (hgs : g.Splits) {δ : ℝ≥0}
    (hfg : gaussNorm v 1 (f - g) ≤ δ ^ f.natDegree) :
    Multiset.Rel (fun α β => v (α - β) ≤ δ) f.roots g.roots := by
  have hcard : Multiset.card f.roots = Multiset.card g.roots := by
    rw [← hfs.natDegree_eq_card_roots, ← hgs.natDegree_eq_card_roots, hdeg]
  have hrefl : ∀ x, v (x - x) ≤ δ := fun x => by simp
  have hsymm : ∀ {x y : K}, v (x - y) ≤ δ → v (y - x) ≤ δ := by
    intro x y h
    rwa [Valuation.map_sub_swap]
  have htrans : ∀ {x y z : K}, v (x - y) ≤ δ → v (y - z) ≤ δ → v (x - z) ≤ δ := by
    intro x y z h1 h2
    rw [← sub_add_sub_cancel x y z]
    exact (Valuation.map_add v _ _).trans (max_le h1 h2)
  rcases eq_or_ne δ 0 with rfl | hδ0
  · have hfg' : f = g := by
      rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
      · rw [eq_one_of_monic_natDegree_zero hf h0,
          eq_one_of_monic_natDegree_zero hg (by rw [← hdeg]; exact h0)]
      · by_contra hne
        rw [zero_pow h0.ne'] at hfg
        exact (gaussNorm_pos (v := v) one_pos (sub_ne_zero.2 hne)).ne' (le_antisymm hfg zero_le)
    subst hfg'
    exact rel_of_card_filter_eq (R := fun α β => v (α - β) ≤ 0) hrefl hsymm htrans rfl
      fun _ _ => rfl
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact Multiset.rel_of_forall (fun α β hα hβ => ((Valuation.map_sub v α β).trans
      (max_le (valuation_le_one_of_mem_roots hf hf1 hfs hα)
        (valuation_le_one_of_mem_roots hg hg1 hgs hβ))).trans hδ1) hcard
  have hδ : 0 < δ := pos_iff_ne_zero.2 hδ0
  have hgf : gaussNorm v 1 (g - f) ≤ δ ^ g.natDegree := by
    rwa [← neg_sub, gaussNorm_neg, ← hdeg]
  refine rel_of_card_filter_eq (R := fun α β => v (α - β) ≤ δ) hrefl hsymm htrans hcard
    fun x hx => ?_
  have hx1 := valuation_le_one_of_mem_roots hf hf1 hfs hx
  have hlef : Multiset.card (f.roots.filter fun y => v (y - x) ≤ δ) ≤ f.natDegree :=
    by rw [hfs.natDegree_eq_card_roots]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hleg : Multiset.card (g.roots.filter fun y => v (y - x) ≤ δ) ≤ g.natDegree :=
    by rw [hgs.natDegree_eq_card_roots]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  by_cases h1 : Multiset.card (f.roots.filter fun y => v (y - x) ≤ δ) < f.natDegree
  · exact (card_roots_filter_eq_of_lt hf hg hfs hgs hδ hδ1.le hfg hx1 h1).symm
  by_cases h2 : Multiset.card (g.roots.filter fun y => v (y - x) ≤ δ) < g.natDegree
  · exact card_roots_filter_eq_of_lt hg hf hgs hfs hδ hδ1.le hgf hx1 h2
  omega


variable (v) in
/-- The closure of a set `S ⊆ K` for the absolute value `v`: the elements `x` such that for every `ε > 0` some `c ∈ S` has `|x - c| < ε`. -/
def valuationClosure (S : Set K) : Set K :=
  {x | ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ S, v (x - c) < ε}

/-- The closure of a subfield `F` is stable under multiplication by elements of `F`. -/
private theorem mul_mem_valuationClosure {F : Subfield K} {x c : K}
    (hx : x ∈ valuationClosure v F) (hc : c ∈ F) : x * c ∈ valuationClosure v F := by
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨0, F.zero_mem, by simpa using hε⟩
  have hvc : 0 < v c := zero_lt_iff.2 ((map_ne_zero v).2 hc0)
  obtain ⟨d, hd, hlt⟩ := hx (ε / v c) (div_pos hε hvc)
  refine ⟨d * c, F.mul_mem hd hc, ?_⟩
  rw [← sub_mul, map_mul]
  calc v (x - d) * v c < ε / v c * v c := mul_lt_mul_of_pos_right hlt hvc
    _ = ε := div_mul_cancel₀ ε hvc.ne'

/-- A polynomial over `K` with coefficients in an algebraically closed subfield `F` splits over `K`, and its roots lie in `F`. -/
private theorem splits_and_roots_mem {F : Subfield K} [IsAlgClosed F] {g : K[X]}
    (hg : ∀ i, g.coeff i ∈ F) : g.Splits ∧ ∀ β ∈ g.roots, β ∈ F := by
  obtain ⟨q, rfl⟩ := (mem_lifts g).1
    ((lifts_iff_coeff_lifts g).2 fun n => ⟨⟨_, hg n⟩, rfl⟩ : g ∈ lifts F.subtype)
  have hq : q.Splits := IsAlgClosed.splits q
  refine ⟨hq.map F.subtype, fun β hβ => ?_⟩
  rw [hq.roots_map] at hβ
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hβ
  exact c.2

/-- For `P` with coefficients in `D(0, 1)` and `x, y ∈ D(0, 1)`, `|P(x) - P(y)| ≤ |x - y|`. -/
private theorem valuation_eval_sub_eval_le {P : K[X]} (hP : ∀ j, v (P.coeff j) ≤ 1) {x y : K}
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (P.eval x - P.eval y) ≤ v (x - y) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [← mul_sub, map_mul, ← geom_sum₂_mul, map_mul]
  have hgeom : v (∑ i ∈ Finset.range j, x ^ i * y ^ (j - 1 - i)) ≤ 1 :=
    Valuation.map_sum_le _ fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one₀ zero_le hx) (pow_le_one₀ zero_le hy)
  calc v (P.coeff j) * (v (∑ i ∈ Finset.range j, x ^ i * y ^ (j - 1 - i)) * v (x - y)) ≤
        1 * (1 * v (x - y)) := mul_le_mul' (hP j) (mul_le_mul' hgeom le_rfl)
    _ = v (x - y) := by rw [one_mul, one_mul]

/-- The proof of Theorem 5.3.5(b) for a monic polynomial with coefficients in `D(0, 1)`: if `K` is complete and `F` is an algebraically closed subfield, then `h` has a root in the closure of `F`. -/
private theorem exists_isRoot_of_le_one
    (hcomp : ∀ a : ℕ → K, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      v (a i - a j) < ε) → ∃ x : K, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        v (a i - x) < ε)
    {F : Subfield K} [IsAlgClosed F] {h : K[X]} (hh : h.Monic) (hn : 0 < h.natDegree)
    (h1 : ∀ i, v (h.coeff i) ≤ 1) (hcl : ∀ i, h.coeff i ∈ valuationClosure v F) :
    ∃ β ∈ valuationClosure v F, h.IsRoot β := by
  have hρ0 : (0 : ℝ≥0) < 2⁻¹ := inv_pos.2 two_pos
  have hρ1 : (2⁻¹ : ℝ≥0) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  have hρle : ∀ k, (2⁻¹ : ℝ≥0) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le hρ1.le
  have hρanti : ∀ {i j : ℕ}, i ≤ j → (2⁻¹ : ℝ≥0) ^ j ≤ 2⁻¹ ^ i :=
    fun hij => pow_le_pow_right_of_le_one' hρ1.le hij
  -- The approximations `g_m = h - E_m ∈ F[Y]` with `‖E_m‖ ≤ ρ^{nm}`.
  choose c hcF hcv using fun (m i : ℕ) => hcl i ((2⁻¹ : ℝ≥0) ^ (h.natDegree * m)) (pow_pos hρ0 _)
  obtain ⟨E, hE⟩ : ∃ E : ℕ → K[X], ∀ m, E m =
      ∑ i ∈ Finset.range h.natDegree, C (h.coeff i - c m i) * X ^ i := ⟨_, fun _ => rfl⟩
  have hEcoeff : ∀ m j, (E m).coeff j =
      if j < h.natDegree then h.coeff j - c m j else 0 := fun m j => by
    simp only [hE, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
  have hEle : ∀ m j, v ((E m).coeff j) ≤ 2⁻¹ ^ (h.natDegree * m) := fun m j => by
    rw [hEcoeff]
    split_ifs
    · exact (hcv m j).le
    · simp
  have hEdeg : ∀ m, (E m).degree < h.degree := fun m => by
    rw [degree_eq_natDegree hh.ne_zero, degree_lt_iff_coeff_zero]
    intro j hj
    simp [hEcoeff, not_lt.2 hj]
  have hgm : ∀ m, (h - E m).Monic := fun m => hh.sub_of_left (hEdeg m)
  have hgdeg : ∀ m, (h - E m).natDegree = h.natDegree := fun m =>
    natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (hEdeg m))
  have hgF : ∀ m j, (h - E m).coeff j ∈ F := fun m j => by
    rw [coeff_sub, hEcoeff]
    split_ifs with hj
    · rw [sub_sub_cancel]
      exact hcF m j
    · rw [sub_zero]
      rcases (not_lt.1 hj).eq_or_lt with hj' | hj'
      · rw [← hj', hh.coeff_natDegree]
        exact F.one_mem
      · rw [coeff_eq_zero_of_natDegree_lt hj']
        exact F.zero_mem
  have hg1 : ∀ m j, v ((h - E m).coeff j) ≤ 1 := fun m j => by
    rw [coeff_sub]
    exact (Valuation.map_sub v _ _).trans (max_le (h1 j) ((hEle m j).trans (hρle _)))
  have hgs : ∀ m, (h - E m).Splits ∧ ∀ β ∈ (h - E m).roots, β ∈ F :=
    fun m => splits_and_roots_mem (hgF m)
  -- Step (a) numbers the roots of `g_m` and `g_{m+1}`.
  have hrel : ∀ m, Multiset.Rel (fun α β => v (α - β) ≤ 2⁻¹ ^ m) (h - E m).roots
      (h - E (m + 1)).roots := fun m => by
    refine rel_roots_of_gaussNorm_sub_le (hgm m) (hgm (m + 1)) (by rw [hgdeg, hgdeg]) (hg1 m)
      (hg1 (m + 1)) (hgs m).1 (hgs (m + 1)).1 ?_
    rw [sub_sub_sub_cancel_left, hgdeg, ← pow_mul, Nat.mul_comm m]
    refine gaussNorm_le fun j => ?_
    rw [one_pow, mul_one, coeff_sub]
    exact (Valuation.map_sub v _ _).trans (max_le ((hEle _ j).trans
      (hρanti (Nat.mul_le_mul_left _ (Nat.le_succ m)))) (hEle m j))
  choose! nxt hnxt using fun m (α : K) (hα : α ∈ (h - E m).roots) =>
    Multiset.exists_mem_of_rel_of_mem (hrel m) hα
  obtain ⟨β0, hβ0⟩ := Multiset.exists_mem_of_ne_zero
    ((hgs 0).1.roots_ne_zero (by rw [hgdeg]; exact hn.ne'))
  obtain ⟨β, hβ0', hβs⟩ : ∃ β : ℕ → K, β 0 = β0 ∧ ∀ m, β (m + 1) = nxt m (β m) :=
    ⟨fun m => Nat.rec (motive := fun _ => K) β0 (fun k b => nxt k b) m, rfl, fun _ => rfl⟩
  have hβmem : ∀ m, β m ∈ (h - E m).roots := by
    intro m
    induction m with
    | zero => rw [hβ0']; exact hβ0
    | succ m ih => rw [hβs]; exact (hnxt m _ ih).1
  have hβF : ∀ m, β m ∈ F := fun m => (hgs m).2 _ (hβmem m)
  have hβ1 : ∀ m, v (β m) ≤ 1 := fun m =>
    valuation_le_one_of_mem_roots (hgm m) (hg1 m) (hgs m).1 (hβmem m)
  -- The roots `β_m` form a Cauchy sequence.
  have htel : ∀ i k, v (β i - β (i + k)) ≤ 2⁻¹ ^ i := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← sub_add_sub_cancel (β i) (β (i + k))]
      refine (Valuation.map_add v _ _).trans (max_le ih ?_)
      have hstep := (hnxt (i + k) _ (hβmem (i + k))).2
      rw [← hβs] at hstep
      exact hstep.trans (hρanti (Nat.le_add_right i k))
  have hdist : ∀ N i j, N ≤ i → N ≤ j → v (β i - β j) ≤ 2⁻¹ ^ N := by
    intro N i j hi hj
    rcases le_total i j with hij | hij
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact (htel i k).trans (hρanti hi)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Valuation.map_sub_swap]
      exact (htel j k).trans (hρanti hj)
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, (2⁻¹ : ℝ≥0) ^ N < ε :=
    fun ε hε => NNReal.exists_pow_lt_of_lt_one hε hρ1
  obtain ⟨x, hx⟩ := hcomp β fun ε hε => by
    obtain ⟨N, hN⟩ := hsmall ε hε
    exact ⟨N, fun i j hi hj => (hdist N i j hi hj).trans_lt hN⟩
  -- The limit `x` lies in the closure of `F` and is a root of `h`.
  have hxF : x ∈ valuationClosure v F := fun ε hε => by
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨β N, hβF N, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  have hx1 : v x ≤ 1 := by
    obtain ⟨N, hN⟩ := hx 1 one_pos
    rw [← sub_sub_cancel (β N) x]
    exact (Valuation.map_sub v _ _).trans (max_le (hβ1 N) (hN N le_rfl).le)
  have hev : ∀ ε : ℝ≥0, 0 < ε → v (h.eval x) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hsmall ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    obtain ⟨m, hMm, hNm⟩ : ∃ m, M ≤ m ∧ N ≤ m := ⟨max M N, le_max_left _ _, le_max_right _ _⟩
    have hroot : (h - E m).eval (β m) = 0 := (mem_roots (hgm m).ne_zero).1 (hβmem m)
    rw [eval_sub, sub_eq_zero] at hroot
    have heq : h.eval x = (h.eval x - h.eval (β m)) + (E m).eval (β m) := by
      rw [← hroot, sub_add_cancel]
    rw [heq]
    refine (Valuation.map_add v _ _).trans_lt (max_lt ?_ ?_)
    · refine (valuation_eval_sub_eval_le h1 hx1 (hβ1 m)).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hN m hNm
    · refine ((valuation_eval_le_gaussNorm (E m) (hβ1 m)).trans
        (gaussNorm_le fun j => ?_)).trans_lt
          ((hρanti (hMm.trans (Nat.le_mul_of_pos_left m hn))).trans_lt hM)
      rw [one_pow, mul_one]
      exact hEle m j
  have h0 : v (h.eval x) = 0 := by
    by_contra hne
    exact lt_irrefl _ (hev _ (pos_iff_ne_zero.2 hne))
  exact ⟨x, hxF, (Valuation.zero_iff v).1 h0⟩

/-- **Theorem 5.3.5(b)**. Let `K` be complete, that is, every Cauchy sequence has a limit, and let `F` be an algebraically closed subfield. Then every monic polynomial `h ∈ K[Y]` of positive degree with coefficients in the closure of `F` has a root in the closure of `F`, so the closure of `F` is algebraically closed. -/
theorem exists_isRoot_mem_valuationClosure
    (hcomp : ∀ a : ℕ → K, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      v (a i - a j) < ε) → ∃ x : K, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        v (a i - x) < ε)
    {F : Subfield K} [IsAlgClosed F] {h : K[X]} (hh : h.Monic) (hn : 0 < h.natDegree)
    (hcl : ∀ i, h.coeff i ∈ valuationClosure v F) :
    ∃ β ∈ valuationClosure v F, h.IsRoot β := by
  by_cases h1 : ∀ i, v (h.coeff i) ≤ 1
  · exact exists_isRoot_of_le_one hcomp hh hn h1 hcl
  push Not at h1
  obtain ⟨i, hi⟩ := h1
  -- An element `c ∈ F` close to `h_i` has `|c| > 1`, and `λ = c^{-k}` rescales `h`.
  obtain ⟨c, hcF, hc⟩ := hcl i 1 one_pos
  have hc1 : 1 < v c := by
    have hle := Valuation.map_add v (h.coeff i - c) c
    rw [sub_add_cancel] at hle
    rcases le_max_iff.1 hle with h2 | h2
    · exact absurd (hi.trans_le h2) (not_lt.2 hc.le)
    · exact hi.trans_le h2
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc1
  have hnorm : 1 < gaussNorm v 1 h :=
    hi.trans_le (by simpa using le_gaussNorm (v := v) (r := 1) h i)
  have hcinv : v c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hc1
  obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans hnorm)) hcinv
  obtain ⟨L, hLF, hL0, hL1, hLn⟩ : ∃ L ∈ F, L ≠ 0 ∧ v L ≤ 1 ∧ v L * gaussNorm v 1 h ≤ 1 := by
    refine ⟨c⁻¹ ^ k, F.pow_mem (F.inv_mem hcF) k, pow_ne_zero _ (inv_ne_zero hc0), ?_, ?_⟩
    · rw [map_pow]
      exact pow_le_one₀ zero_le hcinv.le
    · rw [map_pow]
      exact (mul_le_mul' hk.le le_rfl).trans_eq (inv_mul_cancel₀ (one_pos.trans hnorm).ne')
  have hh' : (h.scaleRoots L).Monic := (monic_scaleRoots_iff L).2 hh
  have hn' : 0 < (h.scaleRoots L).natDegree := by rwa [natDegree_scaleRoots]
  have h1' : ∀ j, v ((h.scaleRoots L).coeff j) ≤ 1 := fun j => by
    rw [coeff_scaleRoots, map_mul, map_pow]
    rcases lt_or_ge j h.natDegree with hj | hj
    · calc v (h.coeff j) * v L ^ (h.natDegree - j) ≤ gaussNorm v 1 h * v L :=
            mul_le_mul' (by simpa using le_gaussNorm (v := v) (r := 1) h j)
              (pow_le_of_le_one zero_le hL1 (by omega))
        _ ≤ 1 := by rw [mul_comm]; exact hLn
    · rw [Nat.sub_eq_zero_of_le hj, pow_zero, mul_one]
      rcases hj.eq_or_lt with hj' | hj'
      · rw [← hj', hh.coeff_natDegree, map_one]
      · rw [coeff_eq_zero_of_natDegree_lt hj', map_zero]
        exact zero_le
  have hcl' : ∀ j, (h.scaleRoots L).coeff j ∈ valuationClosure v F := fun j => by
    rw [coeff_scaleRoots]
    exact mul_mem_valuationClosure (hcl j) (F.pow_mem hLF _)
  obtain ⟨β, hβ, hroot⟩ := exists_isRoot_of_le_one hcomp hh' hn' h1' hcl'
  refine ⟨β * L⁻¹, mul_mem_valuationClosure hβ (F.inv_mem hLF), ?_⟩
  have hβL : L * (β * L⁻¹) = β := by rw [mul_left_comm, mul_inv_cancel₀ hL0, mul_one]
  have heval := scaleRoots_eval_mul h (β * L⁻¹) L
  rw [hβL, hroot.eq_zero] at heval
  exact (mul_eq_zero.1 heval.symm).resolve_left (pow_ne_zero _ hL0)

/-- The closure of a subfield `F` is stable under inversion: if `c ∈ F` is close to `x ≠ 0`, then `|x^{-1} - c^{-1}| = |x - c| / |x|^2`. -/
private theorem inv_mem_valuationClosure {F : Subfield K} {x : K}
    (hx : x ∈ valuationClosure v F) : x⁻¹ ∈ valuationClosure v F := by
  intro ε hε
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, F.zero_mem, by simpa using hε⟩
  have hvx : 0 < v x := zero_lt_iff.2 ((map_ne_zero v).2 hx0)
  obtain ⟨c, hc, hxc⟩ := hx (min (v x) (ε * (v x * v x))) (lt_min hvx (by positivity))
  have hcx : v c = v x := v.map_eq_of_sub_lt (by
    rw [Valuation.map_sub_swap]
    exact hxc.trans_le (min_le_left _ _))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hcx
    exact hvx.ne hcx
  refine ⟨c⁻¹, F.inv_mem hc, ?_⟩
  rw [inv_sub_inv hx0 hc0, map_div₀, map_mul, hcx, Valuation.map_sub_swap,
    div_lt_iff₀ (mul_pos hvx hvx)]
  exact hxc.trans_le (min_le_right _ _)

variable (v) in
/-- **Theorem 5.3.5(b)**, first part. The closure of a subfield `F` for the absolute value is a subfield. -/
def valuationClosureSubfield (F : Subfield K) : Subfield K where
  carrier := valuationClosure v F
  zero_mem' ε hε := ⟨0, F.zero_mem, by simpa using hε⟩
  one_mem' ε hε := ⟨1, F.one_mem, by simpa using hε⟩
  add_mem' {x y} hx hy ε hε := by
    obtain ⟨c, hc, hxc⟩ := hx ε hε
    obtain ⟨d, hd, hyd⟩ := hy ε hε
    refine ⟨c + d, F.add_mem hc hd, ?_⟩
    rw [add_sub_add_comm]
    exact (Valuation.map_add v _ _).trans_lt (max_lt hxc hyd)
  neg_mem' {x} hx ε hε := by
    obtain ⟨c, hc, hxc⟩ := hx ε hε
    refine ⟨-c, F.neg_mem hc, ?_⟩
    rwa [neg_sub_neg, Valuation.map_sub_swap]
  mul_mem' {x y} hx hy ε hε := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, F.zero_mem, by simpa using hε⟩
    have hvx : 0 < v x := zero_lt_iff.2 ((map_ne_zero v).2 hx0)
    obtain ⟨d, hd, hyd⟩ := hy (ε / v x) (div_pos hε hvx)
    obtain ⟨e, he, hxde⟩ := mul_mem_valuationClosure hx hd ε hε
    refine ⟨e, he, ?_⟩
    rw [← sub_add_sub_cancel (x * y) (x * d), ← mul_sub]
    refine (Valuation.map_add v _ _).trans_lt (max_lt ?_ hxde)
    rw [map_mul]
    calc v x * v (y - d) < v x * (ε / v x) := mul_lt_mul_of_pos_left hyd hvx
      _ = ε := mul_div_cancel₀ ε hvx.ne'
  inv_mem' _ hx := inv_mem_valuationClosure hx

/-- **Theorem 5.3.5(b)**. Let `K` be complete, that is, every Cauchy sequence has a limit, and let `F` be an algebraically closed subfield. Then the closure of `F` is an algebraically closed subfield. -/
theorem isAlgClosed_valuationClosureSubfield
    (hcomp : ∀ a : ℕ → K, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      v (a i - a j) < ε) → ∃ x : K, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        v (a i - x) < ε)
    (F : Subfield K) [IsAlgClosed F] : IsAlgClosed (valuationClosureSubfield v F) := by
  set S := valuationClosureSubfield v F
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  obtain ⟨β, hβ, hroot⟩ := exists_isRoot_mem_valuationClosure hcomp (hmon.map S.subtype)
    (by rw [natDegree_map]; exact hirr.natDegree_pos) fun i => by
      rw [coeff_map]
      exact (p.coeff i).2
  have h : S.subtype (p.eval ⟨β, hβ⟩) = 0 := by
    rw [← eval₂_at_apply, ← eval_map]
    exact hroot
  exact ⟨⟨β, hβ⟩, S.subtype.injective (h.trans (map_zero _).symm)⟩

end Singularity.Monomialization
