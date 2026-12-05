/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FrameClassification
import Singularity.Valuation.T5RegimeANonempty
import Singularity.Valuation.T5HenselInClosure

/-!
# Setting H: the parity split and the odd weight lower bound

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4. It models Setting H of Section 3.60 of the handbook in the Hahn field `HahnSeries ℝ k`, and it proves the two named propositions `ParitySplit` and `OddWeightLowerBound` of `Singularity.T5FrameClassification` in this setting. With them, Theorems 9.35.20 and 9.35.21 of Section 9.35 hold without these two inputs.

## Main results

* **The Frobenius map on Hahn series.** `coeff_pow_char`: in characteristic `p`, the coefficient of `x ^ p` at `g` is the `p`-th power of the coefficient of `x` at `g / p`. So `support_pow_char_subset`: if the support of `x` lies in `Γ`, then the support of `x ^ p` lies in `pΓ` (`pG p Γ`).
* **The even and the odd part.** `restr A x` is the part of `x` with exponents in `A`. `evenPart p Γ x` and `oddPart p Γ x` are the parts with exponents in `pΓ` and outside `pΓ`, with `evenPart_add_oddPart`. `evenPart_mul_pow` is Lemma 9.35.19, part 5: `(c t ^ p)_ev = c_ev t ^ p` for `t` with its support in `Γ`.
* **Setting H.** `SettingH k Γ Ω ν` is an embedding `emb` of the Hahn field into `Ω` with `ν ∘ emb = orderTop`. The fields `H`, `K₀` and `h(K₀)` are `S.H`, `S.K0` and `S.hK0`.
* **The parity split.** `paritySplit`: for each subfield `N ≤ H` and each `u`, `ParitySplit ν p N (u_ev) (u_od)` holds. This closes the named proposition `ParitySplit` in Setting H.
* **Lemma 9.35.19.** Part 1, in part: `support_subset_of_isInClosure` and `hK0_le_H` (`h(K₀) ≤ H` from Lemma 3.57.1, part 1). Part 2: `not_attained_of_isLUB` (a finite `D_N(w)` is not attained), `exists_le_orderTop_sub_pow` and `exists_le_val_sub_pow` (`D_{K₀}(w) ≥ r` if the support of `w` is finite below `r`, so `D_{K₀}(w) ≥ acc(w)`), and `le_val_add_sub_pow` (`D_N(w₁ + w₂) ≥ min`). Part 3: `nsmul_dist_eq_min_settingH` and `not_attained_iff_settingH`. Part 4, the core: `exists_le_orderTop_sub_iff` (for a field `C` between `K₀` and the closure of `K₀`, `dist(t, C) ≥ r` exactly when the support of `t` is finite below `r`). Part 5: `evenPart_mul_pow` and `exists_le_orderTop_evenPart` (`D_{K₀}(c_ev) = ∞` for `c` in the closure of `K₀`).
* **The odd weight lower bound.** `oddWeightLowerBound_of_approx` reduces the bound to approximations of the even part. `oddWeightLowerBound_settingH`: in Setting H, for `K₀ ≤ N ≤ H`, `t ∈ N`, coefficients `h, a, e` in a field `C` inside the closure of `K₀`, and `lam = dist(t, C)`, the bound `OddWeightLowerBound ν p N η (ν(a) + lam)` holds for `η ^ p = h + a t + e t ^ p`. This closes the named proposition `OddWeightLowerBound` in Setting H.
* **Theorem 9.35.20 in Setting H.** `nsmul_dist_eq_settingH`, and `nsmul_dist_eq_hK0` for `C = h(K₀)`.
* **Theorem 9.35.21 in Setting H.** `not_double_unattained_settingH`, and `not_double_unattained_hK0` for `C = h(K₀)`.

## The choices

* The exponents are real numbers, and `Γ` is an additive subgroup of `ℝ`. The Hahn field `H = k((x^Γ))` is the subfield `HD k Γ` of `HahnSeries ℝ k`, and `K₀ = k(x^g : g ∈ Γ)` is `KD k Γ`, as in `Singularity.T5TestTwoHahn`. The field `k` is algebraically closed of characteristic `p`. The handbook only needs `k` perfect.
* Setting H is modelled by the embedding `emb` into the algebraically closed field `Ω` of Section 9.35, with `ν(emb y) = orderTop(y)`. The fields `N₁`, `B₂` and `N₂` are abstract subfields of `Ω` with `K₀ ≤ N₁, B₂ ≤ H`.
* The coefficients lie in a subfield `C` of the Hahn field with each element in the closure of `K₀`. For `C = h(K₀)` this is Lemma 9.35.19, part 1, the inclusion `h(K₀) ⊆ K̂₀`. In Lean it comes from Lemma 3.57.1, part 1 (`Singularity.T5HenselInClosure.henselizationInClosure`).
* The distance `lam₁ = dist(t₁, h(K₀))` enters as the hypothesis `hlam`. In the handbook it is Lemma 9.28.39, part 2 (`dist(t₁, B₂) = dist(t₁, h(K₀))`), for `t₂` it is the condition (H) of Definition 9.28.38, and these are not in Lean.
* The accumulation point `acc(y)` of Definition 3.54.9 is not defined. The statements use its meaning: `r ≤ acc(y)` means that the support of `y` below `r` is finite.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* Lemma 9.35.19, part 1, is proved only in part. The claims that each `y ∈ H` algebraic over `K₀` lies in `h(K₀)` and that `N₁ ∩ B₂ = h(K₀)` need the algebraic maximality of `h(K₀)` (Section 3.55), and these are not formalized. The inclusion `h(K₀) ⊆ K̂₀` is proved (`hK0_le_H` uses it).
* Lemma 9.35.19, part 4, is proved only in the form `exists_le_orderTop_sub_iff`. The equalities `λ₁ = acc(t₁)` and `λ₂ = acc(t₂)` also need Lemma 9.28.39 and the condition (H), which are not in Lean.
* Lemma 9.35.19, part 6 (the nine term family is the set of the elements of degree at most `p` in both frames) is not formalized. It needs the linear disjointness of `N₁` and `B₂` over `h(K₀)` (Lang, Algebra, Chapter VIII, Theorem 4.12).
* Theorems 9.35.17 and 9.35.18: the attained case needs Lemma 9.35.6 and the ramification of a class, and Theorem 9.35.18 needs Theorem 9.35.4 and Theorem 9.28.27. They are not formalized.

## References

* The handbook, Volume 9, Section 9.35 (Lemma 9.35.19, Theorems 9.35.20 and 9.35.21), Section 9.28 (Lemma 9.28.39, Definition 9.28.38), Section 3.60 (Setting H), Section 3.57 (Lemma 3.57.1) and Section 3.54 (Definition 3.54.9, Lemma 3.54.10).
* The seventh research note on the dominant index question and its referee report.
* The plan of Target T5 (issue #678).
-/

namespace Singularity

namespace T5SettingH

open Set HahnSeries Pointwise
open T5TestTwoHahn T5RegimeANonempty T5FrameSuprema T5FrameClassification T5DominantCounterexample

/-! ### Sums of sets below and above a bound -/

section SumPow

theorem sumPow_subset_Iio {S : Set ℝ} {s : ℝ} (hS : S ⊆ Iio s) :
    ∀ n : ℕ, 0 < n → sumPow S n ⊆ Iio (n * s)
  | 0, h => absurd h (lt_irrefl 0)
  | n + 1, _ => by
    intro g hg
    have hg' : g ∈ sumPow S n + S := hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg'
    have hb' : b < s := hS hb
    rw [mem_Iio]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha0 : a = 0 := ha
      subst ha0
      simpa using hb'
    · have ha' : a < n * s := sumPow_subset_Iio hS n hn ha
      push_cast
      rw [add_mul, one_mul]
      linarith

theorem sumPow_subset_Ioi {S : Set ℝ} {s : ℝ} (hS : S ⊆ Ioi s) :
    ∀ n : ℕ, 0 < n → sumPow S n ⊆ Ioi (n * s)
  | 0, h => absurd h (lt_irrefl 0)
  | n + 1, _ => by
    intro g hg
    have hg' : g ∈ sumPow S n + S := hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg'
    have hb' : s < b := hS hb
    rw [mem_Ioi]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha0 : a = 0 := ha
      subst ha0
      simpa using hb'
    · have ha' : n * s < a := sumPow_subset_Ioi hS n hn ha
      push_cast
      rw [add_mul, one_mul]
      linarith

end SumPow

/-! ### The part of a Hahn series with exponents in a set -/

section Restrict

variable {k : Type*} [Field k]

/-- The part `x_A` of `x` with exponents in `A`. -/
noncomputable def restr (A : Set ℝ) (x : HahnSeries ℝ k) : HahnSeries ℝ k where
  coeff := A.indicator x.coeff
  isPWO_support' := x.isPWO_support.mono fun g hg => by
    rw [Function.mem_support] at hg
    rw [mem_support]
    intro h0
    apply hg
    simp [h0]

theorem coeff_restr_of_mem {A : Set ℝ} (x : HahnSeries ℝ k) {g : ℝ} (hg : g ∈ A) :
    (restr A x).coeff g = x.coeff g :=
  Set.indicator_of_mem hg _

theorem coeff_restr_of_notMem {A : Set ℝ} (x : HahnSeries ℝ k) {g : ℝ} (hg : g ∉ A) :
    (restr A x).coeff g = 0 :=
  Set.indicator_of_notMem hg _

theorem support_restr_subset (A : Set ℝ) (x : HahnSeries ℝ k) :
    (restr A x).support ⊆ A ∩ x.support := by
  intro g hg
  rw [mem_support] at hg
  by_cases hA : g ∈ A
  · rw [coeff_restr_of_mem x hA] at hg
    exact ⟨hA, (mem_support _ _).2 hg⟩
  · exact absurd (coeff_restr_of_notMem x hA) hg

theorem restr_add (A : Set ℝ) (x y : HahnSeries ℝ k) :
    restr A (x + y) = restr A x + restr A y := by
  ext g
  by_cases hg : g ∈ A
  · simp only [coeff_add, coeff_restr_of_mem _ hg]
  · simp only [coeff_add, coeff_restr_of_notMem _ hg, add_zero]

theorem restr_add_restr_compl (A : Set ℝ) (x : HahnSeries ℝ k) : restr A x + restr Aᶜ x = x := by
  ext g
  by_cases hg : g ∈ A
  · rw [coeff_add, coeff_restr_of_mem _ hg, coeff_restr_of_notMem _ (Set.notMem_compl_iff.2 hg),
      add_zero]
  · rw [coeff_add, coeff_restr_of_notMem _ hg, coeff_restr_of_mem _ (Set.mem_compl hg), zero_add]

theorem restr_eq_self {A : Set ℝ} {x : HahnSeries ℝ k} (h : x.support ⊆ A) : restr A x = x := by
  ext g
  by_cases hg : g ∈ A
  · exact coeff_restr_of_mem x hg
  · rw [coeff_restr_of_notMem x hg]
    by_contra hne
    exact hg (h ((mem_support _ _).2 (Ne.symm hne)))

theorem restr_eq_zero {A : Set ℝ} {x : HahnSeries ℝ k} (h : ∀ g ∈ x.support, g ∉ A) :
    restr A x = 0 := by
  ext g
  rw [coeff_zero]
  by_cases hg : g ∈ A
  · rw [coeff_restr_of_mem x hg]
    by_contra hne
    exact h g ((mem_support _ _).2 hne) hg
  · exact coeff_restr_of_notMem x hg

theorem orderTop_le_orderTop_restr (A : Set ℝ) (x : HahnSeries ℝ k) :
    x.orderTop ≤ (restr A x).orderTop := by
  rw [le_orderTop_iff_forall]
  intro j hj
  by_cases hA : j ∈ A
  · rw [coeff_restr_of_mem x hA]
    exact coeff_eq_zero_of_lt_orderTop hj
  · exact coeff_restr_of_notMem x hA

/-! ### Orders -/

theorem lt_orderTop_of_coeff {x : HahnSeries ℝ k} {m : ℝ} (h : ∀ g ≤ m, x.coeff g = 0) :
    (m : WithTop ℝ) < x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, orderTop_zero]
    exact WithTop.coe_lt_top m
  · rw [← order_eq_orderTop_of_ne_zero hx, WithTop.coe_lt_coe]
    by_contra hle
    rw [not_lt] at hle
    exact (mem_support _ _).1 (order_mem_support hx) (h _ hle)

theorem le_orderTop_add {x y : HahnSeries ℝ k} {r : WithTop ℝ} (hx : r ≤ x.orderTop)
    (hy : r ≤ y.orderTop) : r ≤ (x + y).orderTop :=
  (le_min hx hy).trans min_orderTop_le_orderTop_add

theorem orderTop_add_le_left {x y : HahnSeries ℝ k} (h : ∀ g ∈ x.support, g ∉ y.support) :
    (x + y).orderTop ≤ x.orderTop := by
  by_cases h0 : x = 0
  · rw [h0, orderTop_zero]
    exact le_top
  have hm := order_mem_support h0
  have hc : (x + y).coeff x.order ≠ 0 := by
    have hy : y.coeff x.order = 0 := by
      by_contra hne
      exact h _ hm ((mem_support _ _).2 hne)
    rw [coeff_add, hy, add_zero]
    exact (mem_support _ _).1 hm
  rw [← order_eq_orderTop_of_ne_zero h0]
  exact orderTop_le_of_coeff_ne_zero hc

/-- If the supports of `x` and `y` are disjoint, then `ν(x + y) = min(ν(x), ν(y))`. -/
theorem orderTop_add_of_disjoint {x y : HahnSeries ℝ k} {A : Set ℝ} (hx : x.support ⊆ A)
    (hy : ∀ g ∈ y.support, g ∉ A) : (x + y).orderTop = min x.orderTop y.orderTop := by
  refine le_antisymm (le_min ?_ ?_) min_orderTop_le_orderTop_add
  · exact orderTop_add_le_left fun g hg hg' => hy g hg' (hx hg)
  · rw [add_comm]
    exact orderTop_add_le_left fun g hg hg' => hy g hg (hx hg')

/-- The finite part of `w` below `r` is a sum of monomials, and the rest has the value at least `r`. -/
theorem le_orderTop_sub_sum {w : HahnSeries ℝ k} {r : ℝ} (hfin : (w.support ∩ Iio r).Finite) :
    (r : WithTop ℝ) ≤ (w - ∑ g ∈ hfin.toFinset, single g (w.coeff g)).orderTop := by
  rw [le_orderTop_iff_forall]
  intro j hj
  have hjr : j < r := WithTop.coe_lt_coe.1 hj
  rw [coeff_sub, coeff_sum]
  by_cases hjF : j ∈ hfin.toFinset
  · rw [Finset.sum_eq_single j (fun b _ hb => coeff_single_of_ne (Ne.symm hb))
      (fun h => absurd hjF h), coeff_single_same, sub_self]
  · rw [Finset.sum_eq_zero fun b hb => coeff_single_of_ne fun hjb : j = b => hjF (hjb ▸ hb),
      sub_zero]
    by_contra hne
    exact hjF (hfin.mem_toFinset.2 ⟨(mem_support _ _).2 hne, hjr⟩)

end Restrict

/-! ### The Frobenius map on Hahn series -/

section Frobenius

variable {k : Type*} [Field k] {p : ℕ} [CharP k p]

instance charP_hahnSeries : CharP (HahnSeries ℝ k) p :=
  charP_of_injective_ringHom (f := (C : k →+* HahnSeries ℝ k)) C_injective p

variable [hp : Fact p.Prime]

theorem natCast_mul_div (g : ℝ) : (p : ℝ) * (g / p) = g := by
  rw [mul_div_assoc']
  exact mul_div_cancel_left₀ g (Nat.cast_ne_zero.2 hp.out.ne_zero)

/-- **The Frobenius map on Hahn series.** In characteristic `p`, the coefficient of `x ^ p` at `g` is the `p`-th power of the coefficient of `x` at `g / p`. -/
theorem coeff_pow_char (x : HahnSeries ℝ k) (g : ℝ) : (x ^ p).coeff g = x.coeff (g / p) ^ p := by
  set s := g / (p : ℝ) with hs
  have hgs : (p : ℝ) * s = g := natCast_mul_div g
  have hx : x = restr (Iio s) x + single s (x.coeff s) + restr (Ioi s) x := by
    ext h
    rw [coeff_add, coeff_add]
    rcases lt_trichotomy h s with h1 | h1 | h1
    · rw [coeff_restr_of_mem x (show h ∈ Iio s from h1), coeff_single_of_ne h1.ne,
        coeff_restr_of_notMem x (show h ∉ Ioi s from not_lt.2 h1.le), add_zero, add_zero]
    · rw [h1, coeff_restr_of_notMem x (show s ∉ Iio s from lt_irrefl s), coeff_single_same,
        coeff_restr_of_notMem x (show s ∉ Ioi s from lt_irrefl s), zero_add, add_zero]
    · rw [coeff_restr_of_notMem x (show h ∉ Iio s from not_lt.2 h1.le), coeff_single_of_ne h1.ne',
        coeff_restr_of_mem x (show h ∈ Ioi s from h1), zero_add, zero_add]
  have h1 : ((restr (Iio s) x) ^ p).coeff g = 0 := by
    by_contra hne
    have hm := support_pow_subset (restr (Iio s) x) p ((mem_support _ _).2 hne)
    have := sumPow_subset_Iio (fun h hh => (support_restr_subset _ _ hh).1) p hp.out.pos hm
    rw [mem_Iio, hgs] at this
    exact lt_irrefl _ this
  have h3 : ((restr (Ioi s) x) ^ p).coeff g = 0 := by
    by_contra hne
    have hm := support_pow_subset (restr (Ioi s) x) p ((mem_support _ _).2 hne)
    have := sumPow_subset_Ioi (fun h hh => (support_restr_subset _ _ hh).1) p hp.out.pos hm
    rw [mem_Ioi, hgs] at this
    exact lt_irrefl _ this
  conv_lhs => rw [hx]
  rw [add_pow_char, add_pow_char, coeff_add, coeff_add, h1, h3, single_pow, nsmul_eq_mul, hgs,
    coeff_single_same, zero_add, add_zero]

/-- The set `pΓ`, as the set of the reals `g` with `g / p ∈ Γ`. -/
def pG (p : ℕ) (Γ : AddSubgroup ℝ) : Set ℝ := {g | g / (p : ℝ) ∈ Γ}

variable {Γ : AddSubgroup ℝ}

omit hp in
theorem add_mem_pG {g h : ℝ} (hg : g ∈ pG p Γ) (hh : h ∈ pG p Γ) : g + h ∈ pG p Γ := by
  show (g + h) / (p : ℝ) ∈ Γ
  rw [add_div]
  exact Γ.add_mem hg hh

omit hp in
theorem add_notMem_pG {g h : ℝ} (hg : g ∉ pG p Γ) (hh : h ∈ pG p Γ) : g + h ∉ pG p Γ := by
  intro hgh
  apply hg
  show g / (p : ℝ) ∈ Γ
  have := Γ.sub_mem hgh hh
  rwa [← sub_div, add_sub_cancel_right] at this

/-- If the support of `x` lies in `Γ`, then the support of `x ^ p` lies in `pΓ`. -/
theorem support_pow_char_subset {x : HahnSeries ℝ k} (hx : x.support ⊆ Γ) :
    (x ^ p).support ⊆ pG p Γ := by
  intro g hg
  rw [mem_support, coeff_pow_char] at hg
  exact hx ((mem_support _ _).2 fun h => hg (by rw [h, zero_pow hp.out.ne_zero]))

variable (p Γ) in
/-- The even part `x_ev` of `x`: the terms with exponents in `pΓ`. -/
noncomputable def evenPart (x : HahnSeries ℝ k) : HahnSeries ℝ k := restr (pG p Γ) x

variable (p Γ) in
/-- The odd part `x_od` of `x`: the terms with exponents outside `pΓ`. -/
noncomputable def oddPart (x : HahnSeries ℝ k) : HahnSeries ℝ k := restr (pG p Γ)ᶜ x

omit [CharP k p] hp in
theorem evenPart_add_oddPart (x : HahnSeries ℝ k) : evenPart p Γ x + oddPart p Γ x = x :=
  restr_add_restr_compl _ x

omit [CharP k p] hp in
theorem evenPart_add (x y : HahnSeries ℝ k) :
    evenPart p Γ (x + y) = evenPart p Γ x + evenPart p Γ y :=
  restr_add _ x y

omit [CharP k p] hp in
theorem support_evenPart_subset (x : HahnSeries ℝ k) : (evenPart p Γ x).support ⊆ pG p Γ :=
  fun _ hg => (support_restr_subset _ _ hg).1

omit [CharP k p] hp in
theorem support_evenPart_subset_support (x : HahnSeries ℝ k) :
    (evenPart p Γ x).support ⊆ x.support :=
  fun _ hg => (support_restr_subset _ _ hg).2

omit [CharP k p] hp in
theorem notMem_pG_of_mem_support_oddPart {x : HahnSeries ℝ k} {g : ℝ}
    (hg : g ∈ (oddPart p Γ x).support) : g ∉ pG p Γ :=
  (support_restr_subset _ _ hg).1

omit [CharP k p] hp in
theorem orderTop_le_orderTop_evenPart (x : HahnSeries ℝ k) :
    x.orderTop ≤ (evenPart p Γ x).orderTop :=
  orderTop_le_orderTop_restr _ x

/-- **Lemma 9.35.19, part 5, the product.** For `t` with its support in `Γ`, `(c t ^ p)_ev = c_ev t ^ p`. -/
theorem evenPart_mul_pow (c : HahnSeries ℝ k) {t : HahnSeries ℝ k} (ht : t.support ⊆ Γ) :
    evenPart p Γ (c * t ^ p) = evenPart p Γ c * t ^ p := by
  have htp := support_pow_char_subset (p := p) ht
  have h1 : (evenPart p Γ c * t ^ p).support ⊆ pG p Γ := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hg
    exact add_mem_pG (support_evenPart_subset c ha) (htp hb)
  have h2 : ∀ g ∈ (oddPart p Γ c * t ^ p).support, g ∉ pG p Γ := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hg
    exact add_notMem_pG (notMem_pG_of_mem_support_oddPart ha) (htp hb)
  conv_lhs => rw [← evenPart_add_oddPart (p := p) (Γ := Γ) c]
  rw [add_mul, evenPart_add]
  show restr (pG p Γ) (evenPart p Γ c * t ^ p) + restr (pG p Γ) (oddPart p Γ c * t ^ p) =
    evenPart p Γ c * t ^ p
  rw [restr_eq_self h1, restr_eq_zero h2, add_zero]

/-- **Lemma 9.35.19, part 2, the approximation.** Let `w` have its support in `pΓ`, and let the support of `w` below `r` be finite. Then some `c ∈ K₀` has `ν(w - c ^ p) ≥ r`. So `D_{K₀}(w) ≥ acc(w)`. -/
theorem exists_le_orderTop_sub_pow [IsAlgClosed k] {w : HahnSeries ℝ k} (hw : w.support ⊆ pG p Γ)
    {r : ℝ} (hfin : (w.support ∩ Iio r).Finite) :
    ∃ c ∈ KD k Γ, (r : WithTop ℝ) ≤ (w - c ^ p).orderTop := by
  have hroot : ∀ g : ℝ, ∃ β : k, β ^ p = w.coeff g :=
    fun g => IsAlgClosed.exists_pow_nat_eq _ hp.out.pos
  choose β hβ using hroot
  refine ⟨∑ g ∈ hfin.toFinset, single (g / p) (β g), sum_mem fun g hg => single_mem_KD ?_ _, ?_⟩
  · exact hw (hfin.mem_toFinset.1 hg).1
  · have hs : ∀ g, single (g / (p : ℝ)) (β g) ^ p = single g (w.coeff g) := fun g => by
      rw [single_pow, nsmul_eq_mul, natCast_mul_div, hβ]
    rw [sum_pow_char, Finset.sum_congr rfl fun g _ => hs g]
    exact le_orderTop_sub_sum hfin

/-- **Lemma 9.35.19, part 2, the first claim, in `H`.** If `w` has its support in `pΓ`, `c ∈ H` and `w ≠ c ^ p`, then some `m ∈ K₀` has `ν(w - (c + m) ^ p) > ν(w - c ^ p)`. -/
theorem exists_lt_orderTop_sub_pow [IsAlgClosed k] {w c : HahnSeries ℝ k}
    (hw : w.support ⊆ pG p Γ) (hc : c ∈ HD k Γ) (hne : w - c ^ p ≠ 0) :
    ∃ m ∈ KD k Γ, (w - c ^ p).orderTop < (w - (c + m) ^ p).orderTop := by
  set d := w - c ^ p with hd
  have hdG : d.support ⊆ pG p Γ := fun g hg =>
    (support_sub_subset _ _ hg).elim (fun h => hw h) (fun h => support_pow_char_subset hc h)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (d.coeff d.order) hp.out.pos
  refine ⟨single (d.order / p) β, single_mem_KD (hdG (order_mem_support hne)) β, ?_⟩
  have heq : w - (c + single (d.order / p) β) ^ p = d - single d.order (d.coeff d.order) := by
    rw [add_pow_char, single_pow, nsmul_eq_mul, natCast_mul_div, hβ, hd]
    ring
  rw [heq, ← order_eq_orderTop_of_ne_zero hne]
  refine lt_orderTop_of_coeff fun g hg => ?_
  rw [coeff_sub]
  rcases hg.lt_or_eq with hlt | rfl
  · rw [coeff_eq_zero_of_lt_order_of_ne hne hlt, coeff_single_of_ne hlt.ne, sub_zero]
  · rw [coeff_single_same, sub_self]

end Frobenius

/-! ### Setting H -/

/-- **Setting H** of Section 3.60 of the handbook: the Hahn field `HahnSeries ℝ k` embeds into `Ω`, and the embedding carries `orderTop` to `ν`. The Hahn field `H = k((x^Γ))` of the setting is `SettingH.H`, and `K₀ = k(x^g : g ∈ Γ)` is `SettingH.K0`. -/
structure SettingH (k : Type*) [Field k] (Γ : AddSubgroup ℝ) (Ω : Type*) [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) where
  /-- The embedding of the Hahn field. -/
  emb : HahnSeries ℝ k →+* Ω
  /-- The embedding carries the valuation `orderTop` to `ν`. -/
  val_emb : ∀ y, ν (emb y) = y.orderTop

namespace SettingH

variable {k : Type*} [Field k] {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω]
  {ν : AddValuation Ω (WithTop ℝ)} (S : SettingH k Γ Ω ν)

/-- The Hahn field `H = k((x^Γ))` inside `Ω`. -/
noncomputable def H : Subfield Ω := (HD k Γ).map S.emb

/-- The field `K₀ = k(x^g : g ∈ Γ)` inside `Ω`. -/
noncomputable def K0 : Subfield Ω := (KD k Γ).map S.emb

/-- The henselization `h(K₀)`, taken inside `H`, as a subfield of `Ω`. -/
noncomputable def hK0 : Subfield Ω := (T5RegimeANonempty.henselization (KD k Γ)).map S.emb

theorem K0_le_H : S.K0 ≤ S.H := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hz
  exact Subfield.mem_map.2 ⟨y, KD_le_HD Γ hy, rfl⟩

theorem K0_le_hK0 : S.K0 ≤ S.hK0 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hz
  exact Subfield.mem_map.2 ⟨y, T5RegimeANonempty.le_henselization _ hy, rfl⟩

theorem val_emb_sub_pow {p : ℕ} (x y : HahnSeries ℝ k) :
    ν (S.emb x - S.emb y ^ p) = (x - y ^ p).orderTop := by
  rw [← map_pow, ← map_sub, S.val_emb]

end SettingH

/-! ### Lemma 9.35.19 and the parity split in Setting H -/

section Tools

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] {Γ : AddSubgroup ℝ}
  {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)}

/-- **Lemma 9.35.19, part 1, in part.** Each element of the closure of `K₀` has its support in `Γ`. -/
theorem support_subset_of_isInClosure {y : HahnSeries ℝ k} (hy : IsInClosure (KD k Γ) y) :
    y.support ⊆ Γ :=
  (isSupportClass_subset Γ).of_isInClosure (KD_le_HD Γ) hy

/-- **Lemma 9.35.19, part 1, in part.** Each element of `h(K₀)` lies in the closure of `K₀` (Lemma 3.57.1, part 1). -/
theorem isInClosure_of_mem_henselization {y : HahnSeries ℝ k}
    (hy : y ∈ T5RegimeANonempty.henselization (KD k Γ)) : IsInClosure (KD k Γ) y :=
  T5HenselInClosure.henselizationInClosure k _ y hy

/-- **Lemma 9.35.19, part 1, in part.** From Lemma 3.57.1, part 1, `h(K₀) ≤ H`. -/
theorem hK0_le_H (S : SettingH k Γ Ω ν) : S.hK0 ≤ S.H := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hz
  exact Subfield.mem_map.2
    ⟨y, support_subset_of_isInClosure (isInClosure_of_mem_henselization hy), rfl⟩

/-- **The parity split in Setting H.** For each subfield `N ≤ H` and each `u` of the Hahn field, `ν(u_ev + u_od - c ^ p) = min(ν(u_ev - c ^ p), ν(u_od))` for `c ∈ N`. This is the named proposition `ParitySplit` of `Singularity.T5FrameClassification`. -/
theorem paritySplit (S : SettingH k Γ Ω ν) {N : Subfield Ω} (hN : N ≤ S.H)
    (u : HahnSeries ℝ k) :
    ParitySplit ν p N (S.emb (evenPart p Γ u)) (S.emb (oddPart p Γ u)) := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := Subfield.mem_map.1 (hN hc)
  have e1 : S.emb (evenPart p Γ u) + S.emb (oddPart p Γ u) - S.emb c' ^ p =
      S.emb (evenPart p Γ u - c' ^ p + oddPart p Γ u) := by
    simp only [map_add, map_sub, map_pow]
    ring
  rw [e1, S.val_emb_sub_pow, S.val_emb, S.val_emb]
  refine orderTop_add_of_disjoint (A := pG p Γ) (fun g hg => ?_)
    fun g hg => notMem_pG_of_mem_support_oddPart hg
  rcases support_sub_subset _ _ hg with h | h
  · exact support_evenPart_subset u h
  · exact support_pow_char_subset (mem_HD.1 hc') h

/-- **Lemma 9.35.19, part 2, the last claim.** `D_N(w₁ + w₂) ≥ min(D_N(w₁), D_N(w₂))`, in the form of the approximations. -/
theorem le_val_add_sub_pow [CharP Ω p] {w₁ w₂ c₁ c₂ : Ω} {r : WithTop ℝ}
    (h₁ : r ≤ ν (w₁ - c₁ ^ p)) (h₂ : r ≤ ν (w₂ - c₂ ^ p)) :
    r ≤ ν (w₁ + w₂ - (c₁ + c₂) ^ p) := by
  rw [add_pow_char, show w₁ + w₂ - (c₁ ^ p + c₂ ^ p) = (w₁ - c₁ ^ p) + (w₂ - c₂ ^ p) by ring]
  exact (le_min h₁ h₂).trans (ν.map_add _ _)

variable [IsAlgClosed k]

/-- **Lemma 9.35.19, part 2, the approximation in `Ω`.** If `w` has its support in `pΓ` and the support of `w` below `r` is finite, then some `c ∈ K₀` has `ν(w - c ^ p) ≥ r`. -/
theorem exists_le_val_sub_pow (S : SettingH k Γ Ω ν) {w : HahnSeries ℝ k}
    (hw : w.support ⊆ pG p Γ) {r : ℝ} (hfin : (w.support ∩ Iio r).Finite) :
    ∃ c ∈ S.K0, (r : WithTop ℝ) ≤ ν (S.emb w - c ^ p) := by
  obtain ⟨c, hc, hr⟩ := exists_le_orderTop_sub_pow hw hfin
  exact ⟨S.emb c, Subfield.mem_map.2 ⟨c, hc, rfl⟩, by rwa [S.val_emb_sub_pow]⟩

/-- **Lemma 9.35.19, part 2, the first claim.** Let `K₀ ≤ N ≤ H`, and let `w` have its support in `pΓ`. If `D = D_N(w)` is finite, then it is not attained. -/
theorem not_attained_of_isLUB (S : SettingH k Γ Ω ν) {N : Subfield Ω} (hK : S.K0 ≤ N)
    (hN : N ≤ S.H) {w : HahnSeries ℝ k} (hw : w.support ⊆ pG p Γ) {D : ℝ}
    (hD : IsLUB (powDistSet ν p N (S.emb w)) (D : WithTop ℝ)) :
    ∀ c ∈ N, ν (S.emb w - c ^ p) ≠ D := by
  intro c hc hcD
  obtain ⟨c', hc', rfl⟩ := Subfield.mem_map.1 (hN hc)
  rw [S.val_emb_sub_pow] at hcD
  have hne : w - c' ^ p ≠ 0 := by
    intro h0
    rw [h0, orderTop_zero] at hcD
    exact WithTop.top_ne_coe hcD
  obtain ⟨m, hm, hlt⟩ := exists_lt_orderTop_sub_pow hw hc' hne
  have hmem : S.emb (c' + m) ∈ N := by
    rw [map_add]
    exact N.add_mem hc (hK (Subfield.mem_map.2 ⟨m, hm, rfl⟩))
  have := hD.1 ⟨S.emb (c' + m), hmem, rfl⟩
  rw [S.val_emb_sub_pow, ← hcD] at this
  exact absurd hlt (not_lt.2 this)

/-- **Lemma 9.35.19, part 5, the second claim.** For `c` in the closure of `K₀` and each real `r`, some `d ∈ K₀` has `ν(c_ev - d ^ p) ≥ r`. So `D_{K₀}(c_ev) = ∞`. -/
theorem exists_le_orderTop_evenPart {c : HahnSeries ℝ k} (hc : IsInClosure (KD k Γ) c) (r : ℝ) :
    ∃ d ∈ KD k Γ, (r : WithTop ℝ) ≤ (evenPart p Γ c - d ^ p).orderTop :=
  exists_le_orderTop_sub_pow (support_evenPart_subset c)
    ((isLocFin_support_of_isInClosure_KD hc r).subset
      (inter_subset_inter_left _ (support_evenPart_subset_support c)))

end Tools

/-! ### Lemma 9.35.19, parts 3 and 4 -/

section Parts

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] [IsAlgClosed k]
  {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω] [CharP Ω p] {ν : AddValuation Ω (WithTop ℝ)}

omit [IsAlgClosed k] in
/-- **Lemma 9.35.19, part 3, the value.** Let `K₀ ≤ N ≤ H`, `η ^ p = u`, `δ = dist(η, N)` and `D = D_N(u_ev)`. Then `p δ = min(D, ν(u_od))`. -/
theorem nsmul_dist_eq_min_settingH (S : SettingH k Γ Ω ν) {N : Subfield Ω} (hN : N ≤ S.H)
    {u : HahnSeries ℝ k} {η : Ω} (hη : η ^ p = S.emb u) {δ D : WithTop ℝ}
    (hδ : IsLUB (valSet ν N η) δ) (hD : IsLUB (powDistSet ν p N (S.emb (evenPart p Γ u))) D) :
    p • δ = min D (ν (S.emb (oddPart p Γ u))) :=
  nsmul_dist_eq_min (by rw [hη, ← map_add, evenPart_add_oddPart]) (paritySplit S hN u) hδ hD

/-- **Lemma 9.35.19, part 3, the attainment.** In the setting of `nsmul_dist_eq_min_settingH`, `δ` is finite and not attained if and only if `D ≤ ν(u_od)` and `D` is finite. -/
theorem not_attained_iff_settingH (S : SettingH k Γ Ω ν) {N : Subfield Ω} (hK : S.K0 ≤ N)
    (hN : N ≤ S.H) {u : HahnSeries ℝ k} {η : Ω} (hη : η ^ p = S.emb u) {δ D : WithTop ℝ}
    (hδ : IsLUB (valSet ν N η) δ) (hD : IsLUB (powDistSet ν p N (S.emb (evenPart p Γ u))) D) :
    (δ ≠ ⊤ ∧ ∀ c ∈ N, ν (η - c) ≠ δ) ↔ (D ≤ ν (S.emb (oddPart p Γ u)) ∧ D ≠ ⊤) := by
  have hη' : η ^ p = S.emb (evenPart p Γ u) + S.emb (oddPart p Γ u) := by
    rw [hη, ← map_add, evenPart_add_oddPart]
  have hs := paritySplit (p := p) S hN u
  constructor
  · rintro ⟨hδt, hna⟩
    obtain ⟨hDo, -, heq⟩ := nsmul_dist_eq_of_not_attained hη' hs hδ hD hna
    refine ⟨hDo, ?_⟩
    obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.1 hδt
    rw [← heq, ← coe_mul_eq_nsmul]
    exact WithTop.coe_ne_top
  · rintro ⟨hDo, hDt⟩
    have heq := nsmul_dist_eq_min hη' hs hδ hD
    rw [min_eq_left hDo] at heq
    refine ⟨fun hδt => hDt (by rw [← heq, hδt, nsmul_top_eq hp.out.ne_zero]), fun c hc h => ?_⟩
    have hatt := (dist_attained_iff hη' hs hδ hD).1 ⟨c, hc, h⟩
    obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.1 hDt
    rcases hatt with hlt | ⟨c', hc', hc'D⟩
    · exact absurd hDo (not_le.2 hlt)
    · exact not_attained_of_isLUB S hK hN (support_evenPart_subset u) hD c' hc' hc'D

omit [IsAlgClosed k] in
/-- **Lemma 9.35.19, part 4, the core.** Let `C` be a field between `K₀` and the closure of `K₀` in the Hahn field, and let `τ` have its support in `Γ`. Then some `c ∈ C` has `ν(τ - c) ≥ r` if and only if the support of `τ` below `r` is finite. With Lemma 9.28.39, this gives `λ = acc(t)`. -/
theorem exists_le_orderTop_sub_iff {C : Subfield (HahnSeries ℝ k)} (hKC : KD k Γ ≤ C)
    (hC : ∀ y ∈ C, IsInClosure (KD k Γ) y) {τ : HahnSeries ℝ k} (hτ : τ.support ⊆ Γ) (r : ℝ) :
    (∃ c ∈ C, (r : WithTop ℝ) ≤ (τ - c).orderTop) ↔ (τ.support ∩ Iio r).Finite := by
  constructor
  · rintro ⟨c, hc, hr⟩
    refine (isLocFin_support_of_isInClosure_KD (hC c hc) r).subset fun g ⟨hg, hgr⟩ => ⟨?_, hgr⟩
    have h0 := coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hgr).trans_le hr)
    rw [coeff_sub, sub_eq_zero] at h0
    rw [mem_support] at hg ⊢
    rwa [← h0]
  · intro hfin
    refine ⟨_, hKC (sum_mem fun g hg => single_mem_KD ?_ _), le_orderTop_sub_sum hfin⟩
    exact hτ (hfin.mem_toFinset.1 hg).1

end Parts

/-! ### The odd weight lower bound -/

section LowerBound

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p]

/-- **The odd weight lower bound from approximations.** Let `η ^ p = w + o` with the parity split for `N`. If for each real `r < κ` some `c ∈ N` has `ν(w - c ^ p) ≥ r`, then `OddWeightLowerBound ν p N η κ` holds. -/
theorem oddWeightLowerBound_of_approx {N : Subfield Ω} {η w o : Ω} (hη : η ^ p = w + o)
    (hs : ParitySplit ν p N w o) {κ : WithTop ℝ}
    (happ : ∀ r : ℝ, (r : WithTop ℝ) < κ → ∃ c ∈ N, (r : WithTop ℝ) ≤ ν (w - c ^ p)) :
    OddWeightLowerBound ν p N η κ := by
  intro δ hδ hna
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r', hr1, hr2⟩ := exists_between hlt
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hr2)
  obtain ⟨c, hc, hrc⟩ := happ r hr2
  have hP := isLUB_powDistSet_pow (p := p) hδ
  rw [hη] at hP
  have hwc : p • (δ : WithTop ℝ) < ν (w - c ^ p) := hr1.trans_le hrc
  have hub : ν (w + o - c ^ p) ≤ p • (δ : WithTop ℝ) := hP.1 ⟨c, hc, rfl⟩
  rw [hs c hc] at hub
  have hB : ν o ≤ p • (δ : WithTop ℝ) := by
    rcases min_le_iff.1 hub with h | h
    · exact absurd h (not_le.2 hwc)
    · exact h
  have hupper : p • (δ : WithTop ℝ) ≤ ν o := by
    refine hP.2 ?_
    rintro x ⟨c', hc', rfl⟩
    rw [hs c' hc']
    exact min_le_right _ _
  have hval : ν (η ^ p - c ^ p) = p • (δ : WithTop ℝ) := by
    rw [hη, hs c hc, min_eq_right (hB.trans hwc.le)]
    exact le_antisymm hB hupper
  obtain ⟨c₀, hc₀, he⟩ := (exists_val_sub_eq_iff (p := p)).2 ⟨c, hc, hval⟩
  exact hna c₀ hc₀ he

variable {k : Type*} [Field k] [CharP k p] [IsAlgClosed k] {Γ : AddSubgroup ℝ}

/-- **The odd weight lower bound in Setting H (the lower bound of Theorem 9.35.20).** Let `K₀ ≤ N ≤ H`, `t ∈ N`, and let `C` be a subfield of the Hahn field inside the closure of `K₀` with `lam = dist(t, C)`. For `η ^ p = h + a t + e t ^ p` with `h, a, e ∈ C`, `OddWeightLowerBound ν p N η (ν(a) + lam)` holds. -/
theorem oddWeightLowerBound_settingH (S : SettingH k Γ Ω ν) {N : Subfield Ω} (hK : S.K0 ≤ N)
    (hN : N ≤ S.H) {C : Subfield (HahnSeries ℝ k)} (hC : ∀ y ∈ C, IsInClosure (KD k Γ) y)
    {t : Ω} (ht : t ∈ N) {lam : ℝ} (hlam : IsLUB (valSet ν (C.map S.emb) t) (lam : WithTop ℝ))
    {h a e η : Ω} (hh : h ∈ C.map S.emb) (ha : a ∈ C.map S.emb) (he : e ∈ C.map S.emb)
    (hη : η ^ p = h + a * t + e * t ^ p) :
    OddWeightLowerBound ν p N η (ν a + lam) := by
  obtain ⟨h', hh', rfl⟩ := Subfield.mem_map.1 hh
  obtain ⟨a', ha', rfl⟩ := Subfield.mem_map.1 ha
  obtain ⟨e', he', rfl⟩ := Subfield.mem_map.1 he
  obtain ⟨τ, hτ, rfl⟩ := Subfield.mem_map.1 (hN ht)
  have hτΓ : τ.support ⊆ Γ := mem_HD.1 hτ
  have hηu : η ^ p = S.emb (h' + a' * τ + e' * τ ^ p) := by
    rw [hη]
    simp only [map_add, map_mul, map_pow]
  refine oddWeightLowerBound_of_approx (w := S.emb (evenPart p Γ (h' + a' * τ + e' * τ ^ p)))
    (o := S.emb (oddPart p Γ (h' + a' * τ + e' * τ ^ p)))
    (by rw [hηu, ← map_add, evenPart_add_oddPart]) (paritySplit S hN _) ?_
  intro r hr
  -- the approximation of `τ` in `C`
  obtain ⟨b', hb'C, hb'⟩ : ∃ b' ∈ C, (r : WithTop ℝ) ≤ (a' * (τ - b')).orderTop := by
    by_cases ha0 : a' = 0
    · exact ⟨0, C.zero_mem, by rw [ha0, zero_mul, orderTop_zero]; exact le_top⟩
    obtain ⟨va, hva⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 ha0)
    rw [S.val_emb, ← hva, ← WithTop.coe_add, WithTop.coe_lt_coe] at hr
    have hr' : ((r - va : ℝ) : WithTop ℝ) < lam := WithTop.coe_lt_coe.2 (by linarith)
    obtain ⟨x, ⟨b, hb, rfl⟩, hx⟩ := (lt_isLUB_iff hlam).1 hr'
    obtain ⟨b', hb'C, rfl⟩ := Subfield.mem_map.1 hb
    refine ⟨b', hb'C, ?_⟩
    rw [← map_sub, S.val_emb] at hx
    rw [orderTop_mul, ← hva]
    calc (r : WithTop ℝ) = (va : WithTop ℝ) + ((r - va : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add]
          congr 1
          ring
      _ ≤ (va : WithTop ℝ) + (τ - b').orderTop := add_le_add le_rfl hx.le
  -- the approximations of the even parts
  obtain ⟨d₁, hd₁, hd₁r⟩ := exists_le_orderTop_evenPart (p := p)
    (hC _ (C.add_mem hh' (C.mul_mem ha' hb'C))) r
  obtain ⟨d₃, hd₃, hd₃r⟩ : ∃ d₃ ∈ KD k Γ,
      (r : WithTop ℝ) ≤ ((evenPart p Γ e' - d₃ ^ p) * τ ^ p).orderTop := by
    by_cases hτ0 : τ = 0
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hτ0, zero_pow hp.out.ne_zero, mul_zero, orderTop_zero]
      exact le_top
    obtain ⟨vt, hvt⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hτ0)
    obtain ⟨d₃, hd₃, hd₃r⟩ := exists_le_orderTop_evenPart (p := p) (hC _ he') (r - p * vt)
    refine ⟨d₃, hd₃, ?_⟩
    have hval := S.val_emb ((evenPart p Γ e' - d₃ ^ p) * τ ^ p)
    rw [map_mul, map_pow, AddValuation.map_mul, AddValuation.map_pow, S.val_emb, S.val_emb,
      ← hvt, ← coe_mul_eq_nsmul] at hval
    rw [← hval]
    calc (r : WithTop ℝ) = ((r - p * vt : ℝ) : WithTop ℝ) + ((p * vt : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add]
          congr 1
          ring
      _ ≤ _ := add_le_add hd₃r le_rfl
  -- the element `c = d₁ + d₃ τ` of `N`
  refine ⟨S.emb (d₁ + d₃ * τ), ?_, ?_⟩
  · rw [map_add, map_mul]
    exact N.add_mem (hK (Subfield.mem_map.2 ⟨d₁, hd₁, rfl⟩))
      (N.mul_mem (hK (Subfield.mem_map.2 ⟨d₃, hd₃, rfl⟩)) ht)
  rw [S.val_emb_sub_pow]
  have e1 : evenPart p Γ (h' + a' * τ + e' * τ ^ p) = evenPart p Γ (h' + a' * b') +
      evenPart p Γ (a' * (τ - b')) + evenPart p Γ e' * τ ^ p := by
    rw [← evenPart_mul_pow e' hτΓ, ← evenPart_add, ← evenPart_add]
    congr 1
    ring
  have key : evenPart p Γ (h' + a' * τ + e' * τ ^ p) - (d₁ + d₃ * τ) ^ p =
      (evenPart p Γ (h' + a' * b') - d₁ ^ p) + evenPart p Γ (a' * (τ - b')) +
        (evenPart p Γ e' - d₃ ^ p) * τ ^ p := by
    rw [e1, add_pow_char, mul_pow]
    ring
  rw [key]
  exact le_orderTop_add (le_orderTop_add hd₁r (hb'.trans (orderTop_le_orderTop_evenPart _))) hd₃r

end LowerBound

/-! ### Theorems 9.35.20 and 9.35.21 in Setting H -/

section Theorems

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] [IsAlgClosed k]
  {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  {ν : AddValuation Ω (WithTop ℝ)} {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω} {lam₁ lam₂ : ℝ}

/-- **Theorem 9.35.20 in Setting H.** In the frame `F₁ = (B₂, N₂, t₁)`, let `K₀ ≤ N₁ ≤ H`, `N₁ ≤ N₂`, `t₁ ∈ N₁`, and let the coefficients `h, a, e` lie in a field `C ≤ B₂` inside the closure of `K₀` with `lam₁ = dist(t₁, C)`. Let `η ^ p = h + a t₁ + e t₁ ^ p`, and let `δ₂ = dist(η, N₁)` be finite and not attained. Then `a ≠ 0`, `p δ₂ = ν(a) + lam₁`, and `dist(η, N₂) = δ₂`. -/
theorem nsmul_dist_eq_settingH (S : SettingH k Γ Ω ν) (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁)
    (hN : N₁ ≤ N₂) (hK : S.K0 ≤ N₁) (hNH : N₁ ≤ S.H) (ht₁ : t₁ ∈ N₁)
    {C : Subfield (HahnSeries ℝ k)} (hC : ∀ y ∈ C, IsInClosure (KD k Γ) y)
    (hCB : C.map S.emb ≤ B₂) (hlam : IsLUB (valSet ν (C.map S.emb) t₁) (lam₁ : WithTop ℝ))
    {h a e η : Ω} (hh : h ∈ C.map S.emb) (ha : a ∈ C.map S.emb) (he : e ∈ C.map S.emb)
    (hη : η ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η) (δ₂ : WithTop ℝ)) (hna : ∀ c ∈ N₁, ν (η - c) ≠ δ₂) :
    a ≠ 0 ∧ p • (δ₂ : WithTop ℝ) = ν a + lam₁ ∧ IsLUB (valSet ν N₂ η) (δ₂ : WithTop ℝ) :=
  nsmul_dist_eq hF₁ hN (hCB hh) (hCB ha) (hCB he) hη hδ₂ hna
    (oddWeightLowerBound_settingH S hK hNH hC ht₁ hlam hh ha he hη)

/-- **Theorem 9.35.20 in Setting H, with the coefficients in `h(K₀)`.** This is `nsmul_dist_eq_settingH` for `C = h(K₀)`. Lemma 3.57.1, part 1, puts `h(K₀)` inside the closure of `K₀`. -/
theorem nsmul_dist_eq_hK0 (S : SettingH k Γ Ω ν)
    (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hN : N₁ ≤ N₂) (hK : S.K0 ≤ N₁) (hNH : N₁ ≤ S.H)
    (ht₁ : t₁ ∈ N₁) (hCB : S.hK0 ≤ B₂) (hlam : IsLUB (valSet ν S.hK0 t₁) (lam₁ : WithTop ℝ))
    {h a e η : Ω} (hh : h ∈ S.hK0) (ha : a ∈ S.hK0) (he : e ∈ S.hK0)
    (hη : η ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η) (δ₂ : WithTop ℝ)) (hna : ∀ c ∈ N₁, ν (η - c) ≠ δ₂) :
    a ≠ 0 ∧ p • (δ₂ : WithTop ℝ) = ν a + lam₁ ∧ IsLUB (valSet ν N₂ η) (δ₂ : WithTop ℝ) :=
  nsmul_dist_eq_settingH S hF₁ hN hK hNH ht₁ (fun _ hy => isInClosure_of_mem_henselization hy) hCB hlam hh ha he hη hδ₂ hna

/-- **Theorem 9.35.21 in Setting H.** Let `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)` be frames with `N₁, B₂ ≤ N₂`, `K₀ ≤ N₁, B₂ ≤ H`, `t₁ ∈ N₁` and `t₂ ∈ B₂`. Let `C ≤ N₁ ⊓ B₂` be a field inside the closure of `K₀` with `lam₁ = dist(t₁, C)` and `lam₂ = dist(t₂, C)`, and take the data of `not_double_unattained` with `h, e, a, h', e', b ∈ C`. If `δ₂ = dist(η₂, N₁)` and `δ₁ = dist(η₁, B₂)` are finite and not attained, then `ξ₂ ≥ χ₂` and `ξ₁ ≥ χ₁` do not both hold. -/
theorem not_double_unattained_settingH (S : SettingH k Γ Ω ν) (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁)
    (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN₁ : N₁ ≤ N₂) (hB₂ : B₂ ≤ N₂) (hK₁ : S.K0 ≤ N₁)
    (hK₂ : S.K0 ≤ B₂) (hN₁H : N₁ ≤ S.H) (hB₂H : B₂ ≤ S.H) (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂)
    {C : Subfield (HahnSeries ℝ k)} (hC : ∀ y ∈ C, IsInClosure (KD k Γ) y)
    (hCN : C.map S.emb ≤ N₁) (hCB : C.map S.emb ≤ B₂)
    (hlam₁ : IsLUB (valSet ν (C.map S.emb) t₁) (lam₁ : WithTop ℝ))
    (hlam₂ : IsLUB (valSet ν (C.map S.emb) t₂) (lam₂ : WithTop ℝ))
    {a b : Ω} (ha : a ∈ C.map S.emb) (hb : b ∈ C.map S.emb)
    {h e r c η₂ : Ω} (hh : h ∈ C.map S.emb) (he : e ∈ C.map S.emb) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p)
    {h' e' r' c' η₁ : Ω} (hh' : h' ∈ C.map S.emb) (he' : e' ∈ C.map S.emb) (hr' : r' ∈ N₁)
    (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hna₂ : ∀ c ∈ N₁, ν (η₂ - c) ≠ δ₂)
    (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ)) (hna₁ : ∀ c ∈ B₂, ν (η₁ - c) ≠ δ₁)
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) :
    False :=
  not_double_unattained hF₁ hF₂ hN₁ hB₂ (hCB ha) (hCB hb) (hCN ha) (hCN hb) (hCB hh) (hCB he) hr
    hc hη₂ (hCN hh') (hCN he') hr' hc' hη₁ hδ₂ hna₂
    (oddWeightLowerBound_settingH S hK₁ hN₁H hC ht₁ hlam₁ hh ha he hη₂) hδ₁ hna₁
    (oddWeightLowerBound_settingH S hK₂ hB₂H hC ht₂ hlam₂ hh' hb he' hη₁) hξ₂ hξ₁

/-- **Theorem 9.35.21 in Setting H, with the coefficients in `h(K₀)`.** This is `not_double_unattained_settingH` for `C = h(K₀)`. Lemma 3.57.1, part 1, puts `h(K₀)` inside the closure of `K₀`. -/
theorem not_double_unattained_hK0 (S : SettingH k Γ Ω ν)
    (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN₁ : N₁ ≤ N₂)
    (hB₂ : B₂ ≤ N₂) (hK₁ : S.K0 ≤ N₁) (hK₂ : S.K0 ≤ B₂) (hN₁H : N₁ ≤ S.H) (hB₂H : B₂ ≤ S.H)
    (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂)
    (hlam₁ : IsLUB (valSet ν S.hK0 t₁) (lam₁ : WithTop ℝ))
    (hlam₂ : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    {a b : Ω} (ha : a ∈ S.hK0) (hb : b ∈ S.hK0)
    {h e r c η₂ : Ω} (hh : h ∈ S.hK0) (he : e ∈ S.hK0) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p)
    {h' e' r' c' η₁ : Ω} (hh' : h' ∈ S.hK0) (he' : e' ∈ S.hK0) (hr' : r' ∈ N₁)
    (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hna₂ : ∀ c ∈ N₁, ν (η₂ - c) ≠ δ₂)
    (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ)) (hna₁ : ∀ c ∈ B₂, ν (η₁ - c) ≠ δ₁)
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) :
    False :=
  not_double_unattained_settingH S hF₁ hF₂ hN₁ hB₂ hK₁ hK₂ hN₁H hB₂H ht₁ ht₂ (fun _ hy => isInClosure_of_mem_henselization hy) hCN hCB
    hlam₁ hlam₂ ha hb hh he hr hc hη₂ hh' he' hr' hc' hη₁ hδ₂ hna₂ hδ₁ hna₁ hξ₂ hξ₁

end Theorems

end T5SettingH

end Singularity
