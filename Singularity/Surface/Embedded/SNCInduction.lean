/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.ContactDrop
import Singularity.Surface.Blowup.ExceptionalPoints
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Module.SpanRank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Tactic.LinearCombination

/-!
# The induction of Steps 3 and 4 of the embedded resolution of a curve

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves the induction of Volume 4, Theorem 3.1.8, Steps 3 and 4 of the handbook, on local rings. A curve germ on a regular surface germ is a regular local ring `R` of dimension `2` and a finite list of components `a₁, ..., a_r` with multiplicities `e₁, ..., e_r`. Each component has order `1`, that is, `aᵢ ∈ 𝔪 \ 𝔪²`, and two components have finite contact `ℓ(R/(aᵢ, aⱼ))`. The total transform of the curve is `∏ aᵢ^eᵢ`. The germ has simple normal crossings when it has at most one component, or two components `a, b` with `𝔪 = (a, b)`.

Let `𝔪 = (x, y)`, let `B = R[𝔪/x]` be the chart of the blowup, and let `Q` be a maximal ideal of `B` with `x ∈ Q`, that is, a closed point of the exceptional curve `E` in the chart of `x`. The points of `E` in the chart of `y` are the same construction with `x` and `y` exchanged. The blowup germ at `Q` is the local ring `C = B_Q` with the components `x` (the exceptional curve, with multiplicity `∑ eᵢ`) and the strict transforms `aᵢ/x` that lie in `Q` (with multiplicity `eᵢ`). The strict transforms that do not lie in `Q` are units of `C`.

The invariant is `μ = 0` when the germ has simple normal crossings and `μ = τ + 1` otherwise, with `τ = ∑_{i<j} (ℓ(R/(aᵢ, aⱼ)) - 1)`. Two strict transforms through `Q` have contact one less than before (B5.2a), and `x` meets each strict transform through `Q` with contact `1`. So if at least two strict transforms pass through `Q`, then `τ` goes down by at least `1`. If at most one passes through `Q`, then the new germ has simple normal crossings. In both cases `μ` goes down strictly.

## Main results

* `Singularity.Algebra.maximalIdeal_eq_span_pair_of_chartDiv_mem`: if `a ∈ 𝔪 \ 𝔪²` and `a/x ∈ Q`, then `𝔪 = (x, a)`.
* `Singularity.Algebra.ringKrullDim_atPrime_blowupChart` and `Singularity.Algebra.isRegularLocalRing_atPrime_blowupChart`: the local ring `B_Q` at a closed point of `E` is a regular local ring of dimension `2`.
* `Singularity.Algebra.exists_eq_span_pair_of_isMaximal`: each maximal ideal `Q` of `B` with `x ∈ Q` is `(x, g)` for some `g`.
* `Singularity.Algebra.contactLength_atPrime_left`: the exceptional curve and a strict transform through `Q` have contact `1`.
* `Singularity.Algebra.contactExcess_blowupComps_lt`: if at least two strict transforms pass through `Q`, then `τ` goes down strictly.
* `Singularity.Algebra.isSNCList_blowupComps_of_length_le_one`: if at most one strict transform passes through `Q`, then the new germ has simple normal crossings.
* `Singularity.Algebra.exists_isUnit_algebraMap_compsProd_eq`: the image of the total transform `∏ aᵢ^eᵢ` in `B_Q` is a unit times the total transform of the new germ.
* `Singularity.Algebra.SurfaceGerm.measure_blowup_lt`: the invariant `μ` goes down strictly under the blowup at each closed point of `E`, when the germ does not have simple normal crossings.
* `Singularity.Algebra.SurfaceGerm.wellFounded_isBlowupOf`: the relation "`G'` is the blowup of `G` at a closed point of `E` and `G` does not have simple normal crossings" is well founded.
* `Singularity.Algebra.SurfaceGerm.sncWithin_measure`: by well-founded induction, every sequence of blowups of closed points reaches a germ with simple normal crossings after at most `μ` steps.
* `Singularity.Algebra.SurfaceGerm.exists_isSNC_of_chain` and `Singularity.Algebra.SurfaceGerm.exists_ringHom_total_of_chain`: along a chain `R₀ → R₁ → ⋯` of blowups, some `Rᵢ` with `i ≤ μ(R₀)` has simple normal crossings, and the image of the total transform in `Rᵢ` is a unit times the total transform of `Rᵢ`.
* `Singularity.Algebra.compsProd_eq_of_isSNCList`: a germ with simple normal crossings has total transform `1`, `a^e` with `a ∈ 𝔪 \ 𝔪²`, or `a^e b^f` with `𝔪 = (a, b)`.

## What is not proved

The statements are on local rings. The identification of `B_Q` with the stalk of the blowup scheme at the image of `Q`, the passage from the local statements to a finite sequence of blowups of a whole surface, and the conclusion of Theorem 3.1.8 on schemes are not proved here. Steps 1 and 2 of the proof of Theorem 3.1.8 (the reduction to a curve with smooth components, by Theorem 3.1.6) are not formalized here: the germs of this file have components of order `1` from the start.

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Annals of Mathematics 107 (1978), 151 to 207.
* [Kol07] J. Kollár, *Lectures on Resolution of Singularities*, Annals of Mathematics Studies 166, Princeton University Press, 2007, Chapter 1.
* [Cut04] S. D. Cutkosky, *Resolution of Singularities*, Graduate Studies in Mathematics 63, American Mathematical Society, 2004, Chapter 3.
-/

universe u

open IsLocalRing Ideal

namespace Singularity.Algebra

/-! ### Sums over pairs of a list -/

section PairSum

variable {α : Type*}

/-- The sum of `w a b` over the pairs `a, b` of a list, with `a` before `b`. -/
def pairSum (w : α → α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => (l.map (w a)).sum + pairSum w l

theorem pairSum_cons (w : α → α → ℕ) (a : α) (l : List α) :
    pairSum w (a :: l) = (l.map (w a)).sum + pairSum w l := rfl

/-- If `f ≤ g` on a list, then the sum of `f` is at most the sum of `g`. -/
theorem sum_map_le_sum_map {f g : α → ℕ} {l : List α} (h : ∀ b ∈ l, f b ≤ g b) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have h1 := h a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
    omega

/-- If `f = 0` on a list, then the sum of `f` is `0`. -/
theorem sum_map_eq_zero_of_forall {f : α → ℕ} {l : List α} (h : ∀ b ∈ l, f b = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      ih fun b hb => h b (List.mem_cons.mpr (Or.inr hb))]

/-- The sum of `f` over a filtered list is at most the sum over the list. -/
theorem sum_map_filter_le (f : α → ℕ) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons]
      omega
    · rw [List.filter_cons_of_neg ha, List.map_cons, List.sum_cons]
      omega

/-- The sum over the pairs of a filtered list is at most the sum over the pairs of the list. -/
theorem pairSum_filter_le (w : α → α → ℕ) (p : α → Bool) (l : List α) :
    pairSum w (l.filter p) ≤ pairSum w l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, pairSum_cons, pairSum_cons]
      have := sum_map_filter_le (w a) p l
      omega
    · rw [List.filter_cons_of_neg ha, pairSum_cons]
      omega

theorem pairSum_map {β : Type*} (w : β → β → ℕ) (f : α → β) (l : List α) :
    pairSum w (l.map f) = pairSum (fun a b => w (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, pairSum_cons, pairSum_cons, ih, List.map_map]
    rfl

/-- If `v ≤ w` on all pairs of a list, then the sum of `v` over the pairs is at most the sum of `w`. -/
theorem pairSum_le_pairSum {v w : α → α → ℕ} {l : List α}
    (h : l.Pairwise fun a b => v a b ≤ w a b) : pairSum v l ≤ pairSum w l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rw [pairSum_cons, pairSum_cons]
    have h3 := sum_map_le_sum_map (f := v a) (g := w a) (l := l) fun b hb => h1 b hb
    have h4 := ih h2
    omega

/-- If `v < w` on all pairs of a list with at least two elements, then the sum of `v` over the pairs is less than the sum of `w`. -/
theorem pairSum_lt_pairSum {v w : α → α → ℕ} {l : List α}
    (h : l.Pairwise fun a b => v a b < w a b) (hl : 2 ≤ l.length) :
    pairSum v l < pairSum w l := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp only [List.length_nil] at hl
    omega
  · simp only [List.length_cons, List.length_nil] at hl
    omega
  · obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have h3 := pairSum_le_pairSum (v := v) (w := w) (h2.imp fun hab => le_of_lt hab)
    have h4 : v a b < w a b := h1 b (List.mem_cons.mpr (Or.inl rfl))
    have h5 := sum_map_le_sum_map (f := v a) (g := w a) (l := t)
      fun c hc => le_of_lt (h1 c (List.mem_cons.mpr (Or.inr hc)))
    have e1 := pairSum_cons v a (b :: t)
    have e2 := pairSum_cons w a (b :: t)
    simp only [List.map_cons, List.sum_cons] at e1 e2
    omega

end PairSum

/-! ### Components, contact and simple normal crossings -/

section Lists

variable {A : Type*} [CommRing A]

/-- The contact `ℓ(A/(a, b))` of two elements `a, b` of a ring `A`. -/
noncomputable def contactLength (a b : A) : ℕ∞ :=
  Module.length A (A ⧸ (span {a} ⊔ span {b}))

/-- The weight `ℓ(A/(a, b)) - 1` of a pair of components. It is `0` for two transversal components. -/
noncomputable def contactWeight (p q : A × ℕ) : ℕ :=
  (contactLength p.1 q.1).toNat - 1

/-- The invariant `τ = ∑_{i<j} (ℓ(A/(aᵢ, aⱼ)) - 1)` of a list of components (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
noncomputable def contactExcess (l : List (A × ℕ)) : ℕ :=
  pairSum contactWeight l

/-- The total transform `∏ aᵢ^eᵢ` of a list of components `aᵢ` with multiplicities `eᵢ`. -/
def compsProd (l : List (A × ℕ)) : A :=
  (l.map fun p => p.1 ^ p.2).prod

theorem compsProd_cons (p : A × ℕ) (l : List (A × ℕ)) :
    compsProd (p :: l) = p.1 ^ p.2 * compsProd l := by
  simp only [compsProd, List.map_cons, List.prod_cons]

/-- A list of components has simple normal crossings if it has at most one component, or two components `a, b` with `𝔪 = (a, b)`. -/
def IsSNCList [IsLocalRing A] (l : List (A × ℕ)) : Prop :=
  l.length ≤ 1 ∨ ∃ p q : A × ℕ, l = [p, q] ∧ maximalIdeal A = span {p.1, q.1}

/-- Two elements of the maximal ideal have contact at least `1`. -/
theorem contactLength_ne_zero [IsLocalRing A] {a b : A} (ha : a ∈ maximalIdeal A)
    (hb : b ∈ maximalIdeal A) : contactLength a b ≠ 0 := by
  have hI : span {a} ⊔ span {b} ≠ (⊤ : Ideal A) := by
    intro htop
    have hle : span {a} ⊔ span {b} ≤ maximalIdeal A :=
      sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))
    rw [htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
  have : Nontrivial (A ⧸ (span {a} ⊔ span {b})) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact (Module.length_pos (R := A) (M := A ⧸ (span {a} ⊔ span {b}))).ne'

/-- **The total transform of a germ with simple normal crossings** (Volume 4, Theorem 3.1.8 of the handbook). If a list of components of order `1` has simple normal crossings, then its total transform is `1`, or `a^e` with `a ∈ 𝔪 \ 𝔪²`, or `a^e b^f` with `𝔪 = (a, b)`. -/
theorem compsProd_eq_of_isSNCList [IsLocalRing A] {l : List (A × ℕ)} (h : IsSNCList l)
    (hm : ∀ p ∈ l, p.1 ∈ maximalIdeal A) (hsq : ∀ p ∈ l, p.1 ∉ maximalIdeal A ^ 2) :
    compsProd l = 1 ∨
      (∃ (a : A) (e : ℕ), a ∈ maximalIdeal A ∧ a ∉ maximalIdeal A ^ 2 ∧ compsProd l = a ^ e) ∨
      ∃ (a b : A) (e f : ℕ), maximalIdeal A = span {a, b} ∧ compsProd l = a ^ e * b ^ f := by
  rcases h with h | ⟨p, q, rfl, hpq⟩
  · rcases l with _ | ⟨p, _ | ⟨q, t⟩⟩
    · left
      simp only [compsProd, List.map_nil, List.prod_nil]
    · have hp : p ∈ [p] := List.mem_cons.mpr (Or.inl rfl)
      exact Or.inr (Or.inl ⟨p.1, p.2, hm p hp, hsq p hp, by
        simp only [compsProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one]⟩)
    · simp only [List.length_cons] at h
      omega
  · exact Or.inr (Or.inr ⟨p.1, q.1, p.2, q.2, hpq, by
      simp only [compsProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]⟩)

/-- If `c + 1 = d` with `d` finite and `c ≠ 0`, then `c - 1 < d - 1` as natural numbers. -/
theorem toNat_sub_one_lt_of_add_one_eq {c d : ℕ∞} (h : c + 1 = d) (hd : d ≠ ⊤) (hc : c ≠ 0) :
    c.toNat - 1 < d.toNat - 1 := by
  subst h
  have hc' : c ≠ ⊤ := fun h' => hd (by rw [h', top_add])
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hc'
  have hn : n ≠ 0 := fun h0 => hc (by rw [h0, Nat.cast_zero])
  rw [← Nat.cast_succ, ENat.toNat_natCast, ENat.toNat_natCast]
  omega

end Lists

/-! ### Local rings of the blowup at a closed point -/

section LocalAtPrime

variable {B : Type*} [CommRing B]

/-- An element of `Q` maps into the maximal ideal of `B_Q`. -/
theorem algebraMap_mem_maximalIdeal_atPrime (Q : Ideal B) [Q.IsPrime] {b : B} (hb : b ∈ Q) :
    algebraMap B (Localization.AtPrime Q) b ∈ maximalIdeal (Localization.AtPrime Q) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
  exact Ideal.mem_map_of_mem _ hb

/-- If `Q = (u, v)`, then the maximal ideal of `B_Q` is generated by the images of `u` and `v`. -/
theorem maximalIdeal_atPrime_eq_span_pair (Q : Ideal B) [Q.IsPrime] {u v : B}
    (h : Q = span {u, v}) :
    maximalIdeal (Localization.AtPrime Q) =
      span {algebraMap B (Localization.AtPrime Q) u, algebraMap B (Localization.AtPrime Q) v} := by
  have h' : Ideal.map (algebraMap B (Localization.AtPrime Q)) Q =
      Ideal.map (algebraMap B (Localization.AtPrime Q)) (span {u, v}) :=
    congrArg (Ideal.map (algebraMap B (Localization.AtPrime Q))) h
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q), h',
    Ideal.map_span, Set.image_pair]

end LocalAtPrime

variable {R : Type u} [CommRing R]

/-! ### Strict transforms in the chart -/

section Chart

variable [IsLocalRing R]

theorem mem_maximalIdeal_of_span_pair_left {x y : R} (hg : maximalIdeal R = span {x, y}) :
    x ∈ maximalIdeal R := by
  rw [hg]
  exact Ideal.subset_span (Set.mem_insert x _)

open Classical in
/-- The strict transform `a/x` in the chart `R[𝔪/x]`, for `a ∈ 𝔪`. It is `0` for `a ∉ 𝔪`. -/
noncomputable def chartDiv (x a : R) : blowupChart R x :=
  if h : a ∈ maximalIdeal R then ⟨_, div_mem_blowupChart h⟩ else 0

theorem chartDiv_of_mem {x a : R} (h : a ∈ maximalIdeal R) :
    chartDiv x a = ⟨_, div_mem_blowupChart h⟩ := by
  unfold chartDiv
  simp only [h, ↓reduceDIte]

/-- In the chart `R[𝔪/x]`, each `a ∈ 𝔪` is `x` times its strict transform `a/x`. -/
theorem algebraMap_eq_mul_chartDiv {x a : R} (h : a ∈ maximalIdeal R) :
    algebraMap R (blowupChart R x) a = algebraMap R (blowupChart R x) x * chartDiv x a := by
  rw [chartDiv_of_mem h]
  exact algebraMap_eq_mul_div h

/-- Let `𝔪 = (x, y)` and let `a ∈ 𝔪 \ 𝔪²`. If the strict transform `a/x` lies in a proper ideal `Q` of the chart `R[𝔪/x]` with `x ∈ Q`, then `𝔪 = (x, a)`. In other words, a regular curve whose strict transform meets `E` at `Q` is transversal to `V(x)`. -/
theorem maximalIdeal_eq_span_pair_of_chartDiv_mem {x y : R} (hg : maximalIdeal R = span {x, y})
    {a : R} (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2)
    (Q : Ideal (blowupChart R x)) (hQ : Q ≠ ⊤) (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
    (haQ : (⟨_, div_mem_blowupChart ha⟩ : blowupChart R x) ∈ Q) :
    maximalIdeal R = span {x, a} := by
  have hx := mem_maximalIdeal_of_span_pair_left hg
  have hy : y ∈ maximalIdeal R := by
    rw [hg]
    exact Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have ha' := ha
  rw [hg, Ideal.mem_span_pair] at ha'
  obtain ⟨c, d, hcd⟩ := ha'
  by_cases hdm : d ∈ maximalIdeal R
  · exfalso
    apply ha2
    have h1 : (⟨_, div_mem_blowupChart ha⟩ : blowupChart R x) =
        algebraMap R (blowupChart R x) c +
          algebraMap R (blowupChart R x) d * ⟨_, div_mem_blowupChart hy⟩ := by
      apply Subtype.ext
      change algebraMap R (Localization.Away x) a * IsLocalization.Away.invSelf x =
        algebraMap R (Localization.Away x) c + algebraMap R (Localization.Away x) d *
          (algebraMap R (Localization.Away x) y * IsLocalization.Away.invSelf x)
      rw [← hcd, map_add, map_mul, map_mul]
      linear_combination algebraMap R (Localization.Away x) c *
        IsLocalization.Away.mul_invSelf (S := Localization.Away x) x
    have hdQ : algebraMap R (blowupChart R x) d ∈ Q := by
      rw [algebraMap_eq_mul_div hdm]
      exact Q.mul_mem_right _ hxQ
    have hcQ : algebraMap R (blowupChart R x) c ∈ Q := by
      rw [eq_sub_of_add_eq h1.symm]
      exact Q.sub_mem haQ (Q.mul_mem_right _ hdQ)
    have hcm : c ∈ maximalIdeal R := by
      by_contra hc
      exact hQ (Ideal.eq_top_of_isUnit_mem Q hcQ
        ((IsLocalRing.notMem_maximalIdeal.mp hc).map (algebraMap R (blowupChart R x))))
    rw [← hcd, pow_two]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hcm hx) (Ideal.mul_mem_mul hdm hy)
  · obtain ⟨w, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hdm
    refine le_antisymm ?_ ?_
    · rw [hg, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.subset_span (Set.mem_insert x _), ?_⟩
      rw [SetLike.mem_coe, Ideal.mem_span_pair]
      refine ⟨-(↑w⁻¹ * c), ↑w⁻¹, ?_⟩
      rw [← hcd]
      linear_combination y * w.inv_mul
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hx, ha⟩

open Classical in
/-- The components of a list whose strict transform `a/x` lies in `Q`, that is, the components whose strict transform passes through the point `Q` of `E`. -/
noncomputable def strictPart (x : R) (Q : Ideal (blowupChart R x)) (l : List (R × ℕ)) :
    List (R × ℕ) :=
  l.filter fun p => decide (chartDiv x p.1 ∈ Q)

open Classical in
theorem mem_strictPart {x : R} {Q : Ideal (blowupChart R x)} {l : List (R × ℕ)} {p : R × ℕ} :
    p ∈ strictPart x Q l ↔ p ∈ l ∧ chartDiv x p.1 ∈ Q := by
  unfold strictPart
  rw [List.mem_filter, decide_eq_true_eq]

open Classical in
theorem strictPart_cons_of_mem {x : R} {Q : Ideal (blowupChart R x)} {p : R × ℕ}
    {l : List (R × ℕ)} (h : chartDiv x p.1 ∈ Q) :
    strictPart x Q (p :: l) = p :: strictPart x Q l := by
  unfold strictPart
  exact List.filter_cons_of_pos (decide_eq_true h)

open Classical in
theorem strictPart_cons_of_notMem {x : R} {Q : Ideal (blowupChart R x)} {p : R × ℕ}
    {l : List (R × ℕ)} (h : chartDiv x p.1 ∉ Q) :
    strictPart x Q (p :: l) = strictPart x Q l := by
  unfold strictPart
  exact List.filter_cons_of_neg fun h' => h (of_decide_eq_true h')

theorem pairSum_strictPart_le (w : R × ℕ → R × ℕ → ℕ) (x : R) (Q : Ideal (blowupChart R x))
    (l : List (R × ℕ)) : pairSum w (strictPart x Q l) ≤ pairSum w l := by
  unfold strictPart
  exact pairSum_filter_le w _ l

theorem pairwise_strictPart {r : R × ℕ → R × ℕ → Prop} {x : R} {Q : Ideal (blowupChart R x)}
    {l : List (R × ℕ)} (h : l.Pairwise r) : (strictPart x Q l).Pairwise r := by
  unfold strictPart
  exact h.filter _

/-- The strict transform `(a/x, e)` of a component `(a, e)` in the local ring `B_Q`. -/
noncomputable def strictComp (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime] (p : R × ℕ) :
    Localization.AtPrime Q × ℕ :=
  (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1), p.2)

theorem strictComp_fst (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime] (p : R × ℕ) :
    (strictComp x Q p).1 = algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1) :=
  rfl

theorem strictComp_snd (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime] (p : R × ℕ) :
    (strictComp x Q p).2 = p.2 :=
  rfl

/-- The exceptional component `(x, ∑ eᵢ)` in the local ring `B_Q`. -/
noncomputable def exceptionalComp (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (l : List (R × ℕ)) : Localization.AtPrime Q × ℕ :=
  (algebraMap (blowupChart R x) (Localization.AtPrime Q) (algebraMap R (blowupChart R x) x),
    (l.map Prod.snd).sum)

theorem exceptionalComp_fst (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (l : List (R × ℕ)) :
    (exceptionalComp x Q l).1 =
      algebraMap (blowupChart R x) (Localization.AtPrime Q) (algebraMap R (blowupChart R x) x) :=
  rfl

/-- The components of the blowup germ at `Q`: the exceptional curve `x` with multiplicity `∑ eᵢ`, and the strict transforms `aᵢ/x` that pass through `Q`. -/
noncomputable def blowupComps (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (l : List (R × ℕ)) : List (Localization.AtPrime Q × ℕ) :=
  exceptionalComp x Q l :: (strictPart x Q l).map (strictComp x Q)

theorem compsProd_blowupComps (x : R) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (l : List (R × ℕ)) :
    compsProd (blowupComps x Q l) =
      algebraMap (blowupChart R x) (Localization.AtPrime Q) (algebraMap R (blowupChart R x) x) ^
        (l.map Prod.snd).sum * compsProd ((strictPart x Q l).map (strictComp x Q)) :=
  compsProd_cons _ _

/-- **The total transform** (Volume 4, Theorem 3.1.8 of the handbook). Let `l` be a list of components `aᵢ ∈ 𝔪` with multiplicities `eᵢ`. Then the image of `∏ aᵢ^eᵢ` in `B_Q` is a unit times `x^(∑ eᵢ) ∏ (aᵢ/x)^eᵢ`, where the last product is over the strict transforms through `Q`. -/
theorem exists_isUnit_algebraMap_compsProd_eq {x : R} (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (l : List (R × ℕ)) (hl : ∀ p ∈ l, p.1 ∈ maximalIdeal R) :
    ∃ u : Localization.AtPrime Q, IsUnit u ∧
      algebraMap R (Localization.AtPrime Q) (compsProd l) = u * compsProd (blowupComps x Q l) := by
  induction l with
  | nil =>
    refine ⟨1, isUnit_one, ?_⟩
    rw [compsProd_blowupComps]
    simp only [compsProd, strictPart, List.map_nil, List.filter_nil, List.prod_nil, List.sum_nil,
      pow_zero, map_one, mul_one]
  | cons p l ih =>
    obtain ⟨u, hu, hul⟩ := ih fun q hq => hl q (List.mem_cons.mpr (Or.inr hq))
    have hp := hl p (List.mem_cons.mpr (Or.inl rfl))
    rw [compsProd_blowupComps] at hul
    have hpx : algebraMap R (Localization.AtPrime Q) p.1 =
        algebraMap (blowupChart R x) (Localization.AtPrime Q) (algebraMap R (blowupChart R x) x) *
          algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1) := by
      rw [IsScalarTower.algebraMap_apply R (blowupChart R x) (Localization.AtPrime Q),
        algebraMap_eq_mul_chartDiv hp, map_mul]
    have key : algebraMap R (Localization.AtPrime Q) (compsProd (p :: l)) =
        (algebraMap (blowupChart R x) (Localization.AtPrime Q) (algebraMap R (blowupChart R x) x) *
          algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1)) ^ p.2 *
        (u * (algebraMap (blowupChart R x) (Localization.AtPrime Q)
          (algebraMap R (blowupChart R x) x) ^ (l.map Prod.snd).sum *
            compsProd ((strictPart x Q l).map (strictComp x Q)))) := by
      rw [compsProd_cons, map_mul, map_pow, hul, hpx]
    have hsum : ((p :: l).map Prod.snd).sum = p.2 + (l.map Prod.snd).sum := rfl
    by_cases hq : chartDiv x p.1 ∈ Q
    · refine ⟨u, hu, ?_⟩
      rw [key, compsProd_blowupComps, hsum, strictPart_cons_of_mem hq, List.map_cons,
        compsProd_cons, strictComp_fst, strictComp_snd]
      ring
    · have hunit : IsUnit (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1)) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q _).mpr
          (Ideal.mem_primeCompl_iff.mpr hq)
      refine ⟨algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1) ^ p.2 * u,
        (hunit.pow p.2).mul hu, ?_⟩
      rw [key, compsProd_blowupComps, hsum, strictPart_cons_of_notMem hq]
      ring

end Chart

/-! ### A regular local ring of dimension 2 -/

section Regular

variable [IsRegularLocalRing R]

/-- Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`. Then `x ∉ 𝔪²`. -/
theorem notMem_maximalIdeal_sq_of_span_pair_left (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) : x ∉ maximalIdeal R ^ 2 :=
  notMem_maximalIdeal_sq_of_span_pair_right hd (x := y) (by rw [hg, Set.pair_comm])

/-- The local ring `B_Q` of the chart `B = R[𝔪/x]` at a prime `Q` is a regular local ring. -/
theorem isRegularLocalRing_atPrime_blowupChart (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) (Q : Ideal (blowupChart R x)) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have := isRegularRing_blowupChart (mem_maximalIdeal_of_span_pair_left hg)
    (notMem_maximalIdeal_sq_of_span_pair_left hd hg)
  infer_instance

/-- Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`. Each maximal ideal `Q` of the chart `B = R[𝔪/x]` with `x ∈ Q` is `(x, g)` for some `g ∈ B`. The reason is that `B/(x) ≅ κ[T]` is a principal ideal domain. -/
theorem exists_eq_span_pair_of_isMaximal (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) (Q : Ideal (blowupChart R x)) [Q.IsMaximal]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q) :
    ∃ g : blowupChart R x, Q = span {algebraMap R (blowupChart R x) x, g} := by
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hd]
    norm_num
  have hg' := maximalIdeal_eq_span_range_cons hg
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) (ResidueField R)) :=
    IsPrincipalIdealRing.of_surjective
      (MvPolynomial.uniqueAlgEquiv (ResidueField R) (Fin 1)).symm.toRingHom
      (MvPolynomial.uniqueAlgEquiv (ResidueField R) (Fin 1)).symm.surjective
  have : IsPrincipalIdealRing (blowupChart R x ⧸ span {algebraMap R (blowupChart R x) x}) :=
    IsPrincipalIdealRing.of_surjective (blowupChartQuotientEquiv hd' hg').symm.toRingHom
      (blowupChartQuotientEquiv hd' hg').symm.surjective
  obtain ⟨p, hp⟩ : ∃ p, Ideal.span {p} =
      Q.map (Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x})) :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator _⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective p
  refine ⟨g, le_antisymm (fun q hq => ?_) ?_⟩
  · have h1 : Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x}) q ∈
        Ideal.span {Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x}) g} := by
      rw [hp]
      exact Ideal.mem_map_of_mem _ hq
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    have h2 : q - c' * g ∈ span {algebraMap R (blowupChart R x) x} := by
      rw [← Ideal.Quotient.eq, map_mul]
      exact hc.symm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h2
    rw [Ideal.mem_span_pair]
    exact ⟨r, c', by rw [hr]; ring⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hxQ, ?_⟩
    have h1 : Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x}) g ∈
        Q.map (Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x})) := by
      rw [← hp]
      exact Ideal.mem_span_singleton_self _
    have h2 : g ∈ Ideal.comap (Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x}))
        (Q.map (Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x}))) := h1
    have hle : span {algebraMap R (blowupChart R x) x} ≤ Q := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxQ
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle] at h2

/-- **The local ring at a closed point of `E` has dimension `2`.** Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`, and let `Q` be a maximal ideal of the chart `B = R[𝔪/x]` with `x ∈ Q`. Then `dim B_Q = 2`. The chain `0 ⊂ (x) ⊂ Q` gives `≥`, and `Q = (x, g)` with Krull's height theorem gives `≤`. -/
theorem ringKrullDim_atPrime_blowupChart (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) (Q : Ideal (blowupChart R x)) [Q.IsMaximal]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q) :
    ringKrullDim (Localization.AtPrime Q) = 2 := by
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hd]
    norm_num
  have hg' := maximalIdeal_eq_span_range_cons hg
  have hx2 := notMem_maximalIdeal_sq_of_span_pair_left hd hg
  have := isDomain_of_isRegularLocalRing R
  have hx0 : x ≠ 0 := fun h => hx2 (by rw [h]; exact Ideal.zero_mem _)
  have := isRegularRing_blowupChart (mem_maximalIdeal_of_span_pair_left hg) hx2
  have := isDomain_blowupChart hx0
  obtain ⟨g, hQg⟩ := exists_eq_span_pair_of_isMaximal hd hg Q hxQ
  have hxB0 : algebraMap R (blowupChart R x) x ≠ 0 := by
    intro h
    have h' : algebraMap R (Localization.Away x) x = algebraMap R (Localization.Away x) 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h
    exact hx0 (algebraMap_away_injective hx0 h')
  have hprime : (span {algebraMap R (blowupChart R x) x} : Ideal (blowupChart R x)).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact (blowupChartQuotientEquiv hd' hg').toMulEquiv.isDomain _
  have hlt1 : (⊥ : Ideal (blowupChart R x)) < span {algebraMap R (blowupChart R x) x} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hxB0
  have hle2 : span {algebraMap R (blowupChart R x) x} ≤ Q := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hxQ
  have hne2 : span {algebraMap R (blowupChart R x) x} ≠ Q := by
    intro heq
    have hfield : IsField (blowupChart R x ⧸ span {algebraMap R (blowupChart R x) x}) := by
      rw [heq]
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mp inferInstance
    have hK : IsField (Polynomial (ResidueField R)) :=
      MulEquiv.isField hfield ((blowupChartQuotientEquiv hd' hg').trans
        (MvPolynomial.uniqueAlgEquiv (ResidueField R) (Fin 1)).toRingEquiv).symm.toMulEquiv
    obtain ⟨b, hb⟩ := hK.mul_inv_cancel (Polynomial.X_ne_zero (R := ResidueField R))
    exact Polynomial.not_isUnit_X (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt1
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle2 hne2)
  rw [Ideal.height_bot, zero_add] at h1
  have hlow : 2 ≤ Q.height :=
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (span {algebraMap R (blowupChart R x) x}).height + 1 := add_le_add h1 le_rfl
      _ ≤ Q.height := h2
  have hup : Q.height ≤ 2 := by
    have h3 := Ideal.height_le_spanFinrank Q (Ideal.IsMaximal.ne_top inferInstance)
    have h4 : Q.spanFinrank ≤ 2 := by
      have h5 : (Submodule.span (blowupChart R x)
          {algebraMap R (blowupChart R x) x, g}).spanFinrank ≤
          ({algebraMap R (blowupChart R x) x, g} : Set (blowupChart R x)).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
      have h6 := Set.ncard_insert_le (algebraMap R (blowupChart R x) x)
        ({g} : Set (blowupChart R x))
      rw [Set.ncard_singleton] at h6
      rw [hQg]
      exact le_trans h5 (by omega)
    calc Q.height ≤ Q.spanFinrank := h3
      _ ≤ 2 := by exact_mod_cast h4
  have hQ2 : Q.height = 2 := le_antisymm hup hlow
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q), hQ2]
  rfl

/-- Let `𝔪 = (x, y)`, let `a ∈ 𝔪 \ 𝔪²`, and let `Q` be a maximal ideal of `B = R[𝔪/x]` with `x ∈ Q` and `a/x ∈ Q`. Then `Q = (x, a/x)`. -/
theorem eq_span_pair_chartDiv_of_mem (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) {a : R} (ha : a ∈ maximalIdeal R)
    (ha2 : a ∉ maximalIdeal R ^ 2) (Q : Ideal (blowupChart R x)) [Q.IsMaximal]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q) (haQ : chartDiv x a ∈ Q) :
    Q = span {algebraMap R (blowupChart R x) x, chartDiv x a} := by
  rw [chartDiv_of_mem ha] at haQ
  rw [chartDiv_of_mem ha]
  have hxa := maximalIdeal_eq_span_pair_of_chartDiv_mem hg ha ha2 Q
    (Ideal.IsMaximal.ne_top inferInstance) hxQ haQ
  have hmax : (span {algebraMap R (blowupChart R x) x,
      (⟨_, div_mem_blowupChart ha⟩ : blowupChart R x)} : Ideal (blowupChart R x)).IsMaximal :=
    isMaximal_span_idealChartDiv hd hxa ha (c := 0) (d := 1) (q := 0) (Ideal.zero_mem _)
      isUnit_one (by ring)
  refine (hmax.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxQ, haQ⟩

/-- **The exceptional curve meets a strict transform transversally** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). If the strict transform `a/x` of a component `a ∈ 𝔪 \ 𝔪²` passes through the closed point `Q` of `E`, then `ℓ(B_Q/(x, a/x)) = 1`. -/
theorem contactLength_atPrime_left (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) {a : R} (ha : a ∈ maximalIdeal R)
    (ha2 : a ∉ maximalIdeal R ^ 2) (Q : Ideal (blowupChart R x)) [Q.IsMaximal]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q) (haQ : chartDiv x a ∈ Q) :
    contactLength
      (algebraMap (blowupChart R x) (Localization.AtPrime Q) (algebraMap R (blowupChart R x) x))
      (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x a)) = 1 := by
  unfold contactLength
  rw [length_quotient_eq_one_iff_eq_maximalIdeal, ← Ideal.span_insert]
  exact (maximalIdeal_atPrime_eq_span_pair Q
    (eq_span_pair_chartDiv_of_mem hd hg ha ha2 Q hxQ haQ)).symm

/-- **The contact goes down by `1`** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). If `a ∈ 𝔪 \ 𝔪²` and `a/x ∈ Q`, then for each `b ∈ 𝔪`, `ℓ(B_Q/(a/x, b/x)) + 1 = ℓ(R/(a, b))`. -/
theorem contactLength_atPrime_chartDiv_add_one (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) {a b : R} (ha : a ∈ maximalIdeal R)
    (ha2 : a ∉ maximalIdeal R ^ 2) (hb : b ∈ maximalIdeal R) (Q : Ideal (blowupChart R x))
    [Q.IsPrime] (hxQ : algebraMap R (blowupChart R x) x ∈ Q) (haQ : chartDiv x a ∈ Q) :
    contactLength (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x a))
      (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x b)) + 1 =
      contactLength a b := by
  rw [chartDiv_of_mem ha] at haQ
  rw [chartDiv_of_mem ha, chartDiv_of_mem hb]
  have hxa := maximalIdeal_eq_span_pair_of_chartDiv_mem hg ha ha2 Q
    (Ideal.IsPrime.ne_top inferInstance) hxQ haQ
  exact blowupChart_atPrime_contact_add_one hd hxa ha Q (Localization.AtPrime Q) hxQ haQ hb

variable (hd : ringKrullDim R = 2) {x y : R} (hg : maximalIdeal R = span {x, y})
  (Q : Ideal (blowupChart R x)) [Q.IsMaximal] (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
  {l : List (R × ℕ)} (hl : ∀ p ∈ l, p.1 ∈ maximalIdeal R)
  (hl2 : ∀ p ∈ l, p.1 ∉ maximalIdeal R ^ 2)

include hxQ in
/-- The components of the blowup germ lie in the maximal ideal of `B_Q`. -/
theorem mem_maximalIdeal_of_mem_blowupComps :
    ∀ p ∈ blowupComps x Q l, p.1 ∈ maximalIdeal (Localization.AtPrime Q) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact algebraMap_mem_maximalIdeal_atPrime Q hxQ
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact algebraMap_mem_maximalIdeal_atPrime Q (mem_strictPart.mp hq).2

include hd hg hxQ hl hl2 in
/-- The components of the blowup germ have order `1` in `B_Q`. -/
theorem notMem_maximalIdeal_sq_of_mem_blowupComps :
    ∀ p ∈ blowupComps x Q l, p.1 ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  have := isRegularLocalRing_atPrime_blowupChart hd hg Q
  have hdC := ringKrullDim_atPrime_blowupChart hd hg Q hxQ
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨g, hQg⟩ := exists_eq_span_pair_of_isMaximal hd hg Q hxQ
    have hm := maximalIdeal_atPrime_eq_span_pair Q hQg
    rw [exceptionalComp_fst]
    exact notMem_maximalIdeal_sq_of_span_pair_left (R := Localization.AtPrime Q) hdC hm
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hql, hqQ⟩ := mem_strictPart.mp hq
    have hm := maximalIdeal_atPrime_eq_span_pair Q
      (eq_span_pair_chartDiv_of_mem hd hg (hl q hql) (hl2 q hql) Q hxQ hqQ)
    rw [strictComp_fst]
    exact notMem_maximalIdeal_sq_of_span_pair_right (R := Localization.AtPrime Q) hdC hm

include hd hg hxQ hl hl2 in
/-- Two components of the blowup germ have finite contact. -/
theorem pairwise_blowupComps (hpw : l.Pairwise fun p q => contactLength p.1 q.1 ≠ ⊤) :
    (blowupComps x Q l).Pairwise fun p q => contactLength p.1 q.1 ≠ ⊤ := by
  have hS := pairwise_strictPart (x := x) (Q := Q) hpw
  refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hpl, hpQ⟩ := mem_strictPart.mp hp
    intro htop
    exact ENat.one_ne_top
      ((contactLength_atPrime_left hd hg (hl p hpl) (hl2 p hpl) Q hxQ hpQ).symm.trans htop)
  · rw [List.pairwise_map]
    refine hS.imp_of_mem fun {p q} hp hq hpq => ?_
    obtain ⟨hpl, hpQ⟩ := mem_strictPart.mp hp
    obtain ⟨hql, -⟩ := mem_strictPart.mp hq
    have h := contactLength_atPrime_chartDiv_add_one hd hg (hl p hpl) (hl2 p hpl) (hl q hql) Q
      hxQ hpQ
    intro htop
    apply hpq
    have htop' : contactLength
        (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1))
        (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x q.1)) = ⊤ := htop
    rw [← h, htop', top_add]

include hd hg hxQ hl hl2 in
/-- **At most one strict transform through `Q`** (Volume 4, Theorem 3.1.8, Step 4 of the proof, in the handbook). If at most one strict transform passes through `Q`, then the blowup germ has simple normal crossings. -/
theorem isSNCList_blowupComps_of_length_le_one (h1 : (strictPart x Q l).length ≤ 1) :
    IsSNCList (blowupComps x Q l) := by
  unfold IsSNCList blowupComps
  rcases hS : strictPart x Q l with _ | ⟨p, _ | ⟨q, t⟩⟩
  · left
    simp only [List.map_nil, List.length_cons, List.length_nil, zero_add, le_refl]
  · right
    have hp : p ∈ strictPart x Q l := by
      rw [hS]
      exact List.mem_cons.mpr (Or.inl rfl)
    obtain ⟨hpl, hpQ⟩ := mem_strictPart.mp hp
    exact ⟨exceptionalComp x Q l, strictComp x Q p, rfl, maximalIdeal_atPrime_eq_span_pair Q
      (eq_span_pair_chartDiv_of_mem hd hg (hl p hpl) (hl2 p hpl) Q hxQ hpQ)⟩
  · rw [hS] at h1
    simp only [List.length_cons] at h1
    omega

include hd hg hxQ hl hl2 in
/-- **The invariant `τ` goes down** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). If at least two strict transforms pass through `Q`, then `τ` of the blowup germ is less than `τ` of the germ. The exceptional curve has contact `1` with each strict transform, and the contact of two strict transforms is one less than before. -/
theorem contactExcess_blowupComps_lt (hpw : l.Pairwise fun p q => contactLength p.1 q.1 ≠ ⊤)
    (h2 : 2 ≤ (strictPart x Q l).length) :
    contactExcess (blowupComps x Q l) < contactExcess l := by
  have hS := pairwise_strictPart (x := x) (Q := Q) hpw
  have hS' : (strictPart x Q l).Pairwise fun p q =>
      contactWeight (strictComp x Q p) (strictComp x Q q) < contactWeight p q := by
    refine hS.imp_of_mem fun {p q} hp hq hpq => ?_
    obtain ⟨hpl, hpQ⟩ := mem_strictPart.mp hp
    obtain ⟨hql, hqQ⟩ := mem_strictPart.mp hq
    have h := contactLength_atPrime_chartDiv_add_one hd hg (hl p hpl) (hl2 p hpl) (hl q hql) Q
      hxQ hpQ
    exact toNat_sub_one_lt_of_add_one_eq h hpq (contactLength_ne_zero
      (algebraMap_mem_maximalIdeal_atPrime Q hpQ) (algebraMap_mem_maximalIdeal_atPrime Q hqQ))
  have hlt := pairSum_lt_pairSum
    (v := fun p q => contactWeight (strictComp x Q p) (strictComp x Q q)) (w := contactWeight)
    hS' h2
  have hle := pairSum_strictPart_le contactWeight x Q l
  have h0 : ∀ z ∈ (strictPart x Q l).map (strictComp x Q),
      contactWeight (exceptionalComp x Q l) z = 0 := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hpl, hpQ⟩ := mem_strictPart.mp hp
    show (contactLength (algebraMap (blowupChart R x) (Localization.AtPrime Q)
      (algebraMap R (blowupChart R x) x))
        (algebraMap (blowupChart R x) (Localization.AtPrime Q) (chartDiv x p.1))).toNat - 1 = 0
    rw [contactLength_atPrime_left hd hg (hl p hpl) (hl2 p hpl) Q hxQ hpQ, ENat.toNat_one]
  have heq : contactExcess (blowupComps x Q l) =
      (((strictPart x Q l).map (strictComp x Q)).map (contactWeight (exceptionalComp x Q l))).sum +
        pairSum (fun p q => contactWeight (strictComp x Q p) (strictComp x Q q))
          (strictPart x Q l) := by
    unfold contactExcess blowupComps
    rw [pairSum_cons, pairSum_map]
  rw [heq, sum_map_eq_zero_of_forall h0, zero_add]
  exact lt_of_lt_of_le hlt hle

end Regular

/-! ### Curve germs on a regular surface germ and the induction -/

/-- A curve germ on a regular surface germ: a regular local ring of dimension `2` and a list of components of order `1` with multiplicities, any two with finite contact. The total transform of the curve is `∏ aᵢ^eᵢ` (Volume 4, Theorem 3.1.8 of the handbook). -/
structure SurfaceGerm : Type (u + 1) where
  /-- The local ring of the surface at the point. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [isRegularLocalRing : IsRegularLocalRing carrier]
  ringKrullDim_eq : ringKrullDim carrier = 2
  /-- The components `aᵢ` with their multiplicities `eᵢ`. -/
  comps : List (carrier × ℕ)
  mem_maximalIdeal : ∀ p ∈ comps, p.1 ∈ maximalIdeal carrier
  notMem_maximalIdeal_sq : ∀ p ∈ comps, p.1 ∉ maximalIdeal carrier ^ 2
  pairwise_ne_top : comps.Pairwise fun p q => contactLength p.1 q.1 ≠ ⊤

attribute [instance] SurfaceGerm.commRing SurfaceGerm.isRegularLocalRing

namespace SurfaceGerm

variable (G : SurfaceGerm.{u})

/-- The germ has simple normal crossings. -/
def IsSNC : Prop :=
  IsSNCList G.comps

/-- The invariant `τ` of the germ. -/
noncomputable def tau : ℕ :=
  contactExcess G.comps

open Classical in
/-- The invariant `μ` of the germ: `0` if the germ has simple normal crossings and `τ + 1` otherwise. -/
noncomputable def measure : ℕ :=
  if G.IsSNC then 0 else G.tau + 1

/-- The total transform `∏ aᵢ^eᵢ` of the germ. -/
def total : G.carrier :=
  compsProd G.comps

theorem measure_of_isSNC {G : SurfaceGerm.{u}} (h : G.IsSNC) : G.measure = 0 := by
  unfold measure
  simp only [h, ↓reduceIte]

theorem measure_of_not_isSNC {G : SurfaceGerm.{u}} (h : ¬G.IsSNC) : G.measure = G.tau + 1 := by
  unfold measure
  simp only [h, ↓reduceIte]

theorem measure_le_tau_add_one : G.measure ≤ G.tau + 1 := by
  by_cases h : G.IsSNC
  · rw [measure_of_isSNC h]
    omega
  · rw [measure_of_not_isSNC h]

/-- **The blowup germ** at a closed point `Q` of the exceptional curve `E` in the chart of `x`, for `𝔪 = (x, y)`. -/
noncomputable def blowup (x y : G.carrier) (hm : maximalIdeal G.carrier = span {x, y})
    (Q : Ideal (blowupChart G.carrier x)) [Q.IsMaximal]
    (hxQ : algebraMap G.carrier (blowupChart G.carrier x) x ∈ Q) : SurfaceGerm.{u} where
  carrier := Localization.AtPrime Q
  isRegularLocalRing := isRegularLocalRing_atPrime_blowupChart G.ringKrullDim_eq hm Q
  ringKrullDim_eq := ringKrullDim_atPrime_blowupChart G.ringKrullDim_eq hm Q hxQ
  comps := blowupComps x Q G.comps
  mem_maximalIdeal := mem_maximalIdeal_of_mem_blowupComps Q hxQ
  notMem_maximalIdeal_sq := notMem_maximalIdeal_sq_of_mem_blowupComps G.ringKrullDim_eq hm Q hxQ
    G.mem_maximalIdeal G.notMem_maximalIdeal_sq
  pairwise_ne_top := pairwise_blowupComps G.ringKrullDim_eq hm Q hxQ G.mem_maximalIdeal
    G.notMem_maximalIdeal_sq G.pairwise_ne_top

/-- `G'` is the blowup germ of `G` at a closed point of the exceptional curve. The point is in the chart of `x` for some regular system of parameters `x, y`, so both charts are covered. -/
def IsBlowupOf (G' G : SurfaceGerm.{u}) : Prop :=
  ∃ (x y : G.carrier) (hm : maximalIdeal G.carrier = span {x, y})
    (Q : Ideal (blowupChart G.carrier x)) (_ : Q.IsMaximal)
    (hxQ : algebraMap G.carrier (blowupChart G.carrier x) x ∈ Q), G' = G.blowup x y hm Q hxQ

/-- **The invariant goes down** (Volume 4, Theorem 3.1.8, Steps 3 and 4 of the proof, in the handbook). If the germ does not have simple normal crossings, then `μ` goes down strictly under the blowup at each closed point of `E`. -/
theorem measure_blowup_lt (hG : ¬G.IsSNC) (x y : G.carrier)
    (hm : maximalIdeal G.carrier = span {x, y}) (Q : Ideal (blowupChart G.carrier x))
    [Q.IsMaximal] (hxQ : algebraMap G.carrier (blowupChart G.carrier x) x ∈ Q) :
    (G.blowup x y hm Q hxQ).measure < G.measure := by
  rw [measure_of_not_isSNC hG]
  have htau : G.tau = contactExcess G.comps := rfl
  by_cases h2 : 2 ≤ (strictPart x Q G.comps).length
  · have h := contactExcess_blowupComps_lt G.ringKrullDim_eq hm Q hxQ G.mem_maximalIdeal
      G.notMem_maximalIdeal_sq G.pairwise_ne_top h2
    have h' := (G.blowup x y hm Q hxQ).measure_le_tau_add_one
    have htau' : (G.blowup x y hm Q hxQ).tau = contactExcess (blowupComps x Q G.comps) := rfl
    omega
  · have hsnc : (G.blowup x y hm Q hxQ).IsSNC :=
      isSNCList_blowupComps_of_length_le_one G.ringKrullDim_eq hm Q hxQ G.mem_maximalIdeal
        G.notMem_maximalIdeal_sq (by omega)
    rw [measure_of_isSNC hsnc]
    omega

theorem measure_lt_of_isBlowupOf {G' G : SurfaceGerm.{u}} (hG : ¬G.IsSNC) (h : IsBlowupOf G' G) :
    G'.measure < G.measure := by
  obtain ⟨x, y, hm, Q, hQ, hxQ, rfl⟩ := h
  exact G.measure_blowup_lt hG x y hm Q hxQ

/-- **The induction is well founded** (Volume 4, Theorem 3.1.8 of the handbook). The relation "`G'` is the blowup of `G` at a closed point of `E`, and `G` does not have simple normal crossings" is well founded. -/
theorem wellFounded_isBlowupOf :
    WellFounded fun G' G : SurfaceGerm.{u} => ¬G.IsSNC ∧ IsBlowupOf G' G :=
  Subrelation.wf (r := InvImage (· < ·) SurfaceGerm.measure)
    (fun h => measure_lt_of_isBlowupOf h.1 h.2) (InvImage.wf _ wellFounded_lt)

/-- `SNCWithin n G`: every sequence of at most `n` blowups of closed points reaches a germ with simple normal crossings. -/
def SNCWithin : ℕ → SurfaceGerm.{u} → Prop
  | 0, G => G.IsSNC
  | n + 1, G => G.IsSNC ∨ ∀ G', IsBlowupOf G' G → SNCWithin n G'

theorem SNCWithin.mono {m n : ℕ} (hmn : m ≤ n) {G : SurfaceGerm.{u}} (h : SNCWithin m G) :
    SNCWithin n G := by
  induction n generalizing m G with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    cases m with
    | zero => exact Or.inl h
    | succ m =>
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr fun G' hG' => ih (by omega) (h G' hG')

/-- **Simple normal crossings after finitely many blowups** (Volume 4, Theorem 3.1.8 of the handbook). By well-founded induction on `μ`, every sequence of blowups of closed points of the exceptional curves reaches a germ with simple normal crossings after at most `μ(G)` steps. -/
theorem sncWithin_measure (G : SurfaceGerm.{u}) : SNCWithin G.measure G := by
  refine wellFounded_isBlowupOf.induction (C := fun G => SNCWithin G.measure G) G
    fun G ih => ?_
  by_cases hG : G.IsSNC
  · rw [measure_of_isSNC hG]
    exact hG
  · rw [measure_of_not_isSNC hG]
    refine Or.inr fun G' hG' => ?_
    have h1 := measure_lt_of_isBlowupOf hG hG'
    rw [measure_of_not_isSNC hG] at h1
    exact SNCWithin.mono (by omega) (ih G' ⟨hG, hG'⟩)

/-- Along a chain `G₀, G₁, ...` of blowups of germs without simple normal crossings, the number of steps is at most `μ(G₀)`. -/
theorem le_measure_of_chain (c : ℕ → SurfaceGerm.{u}) {n : ℕ}
    (hc : ∀ i < n, ¬(c i).IsSNC ∧ IsBlowupOf (c (i + 1)) (c i)) : n ≤ (c 0).measure := by
  have key : ∀ i ≤ n, (c i).measure + i ≤ (c 0).measure := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨h2, h3⟩ := hc i (by omega)
      have h4 := measure_lt_of_isBlowupOf h2 h3
      omega
  have := key n le_rfl
  omega

/-- **Simple normal crossings along a chain** (Volume 4, Theorem 3.1.8 of the handbook). Along each chain `G₀, G₁, ...` of blowups of closed points of the exceptional curves, some `Gᵢ` with `i ≤ μ(G₀)` has simple normal crossings. -/
theorem exists_isSNC_of_chain (c : ℕ → SurfaceGerm.{u}) (hc : ∀ i, IsBlowupOf (c (i + 1)) (c i)) :
    ∃ i ≤ (c 0).measure, (c i).IsSNC := by
  by_contra h
  have h' : ∀ i < (c 0).measure + 1, ¬(c i).IsSNC ∧ IsBlowupOf (c (i + 1)) (c i) :=
    fun i hi => ⟨fun hs => h ⟨i, by omega, hs⟩, hc i⟩
  have := le_measure_of_chain c h'
  omega

/-- The total transform of `G` maps to a unit times the total transform of a blowup germ `G'`. -/
theorem exists_ringHom_total_of_isBlowupOf {G' G : SurfaceGerm.{u}} (h : IsBlowupOf G' G) :
    ∃ φ : G.carrier →+* G'.carrier, ∃ u : G'.carrier, IsUnit u ∧ φ G.total = u * G'.total := by
  obtain ⟨x, y, hm, Q, hQ, hxQ, rfl⟩ := h
  obtain ⟨u, hu, h⟩ := exists_isUnit_algebraMap_compsProd_eq Q G.comps G.mem_maximalIdeal
  exact ⟨algebraMap G.carrier (Localization.AtPrime Q), u, hu, h⟩

/-- **The total transform along a chain** (Volume 4, Theorem 3.1.8 of the handbook). Along a chain `G₀, ..., Gₙ` of blowups, the image of the total transform of `G₀` in `Gₙ` is a unit times the total transform of `Gₙ`. -/
theorem exists_ringHom_total_of_chain (c : ℕ → SurfaceGerm.{u}) (n : ℕ)
    (hc : ∀ i < n, IsBlowupOf (c (i + 1)) (c i)) :
    ∃ φ : (c 0).carrier →+* (c n).carrier, ∃ u : (c n).carrier,
      IsUnit u ∧ φ (c 0).total = u * (c n).total := by
  induction n with
  | zero => exact ⟨RingHom.id _, 1, isUnit_one, by rw [one_mul, RingHom.id_apply]⟩
  | succ n ih =>
    obtain ⟨φ, u, hu, h⟩ := ih fun i hi => hc i (by omega)
    obtain ⟨ψ, v, hv, h'⟩ := exists_ringHom_total_of_isBlowupOf (hc n (by omega))
    refine ⟨ψ.comp φ, ψ u * v, (hu.map ψ).mul hv, ?_⟩
    rw [RingHom.comp_apply, h, map_mul, h', mul_assoc]

/-- A germ with simple normal crossings has total transform `1`, `a^e` with `a ∈ 𝔪 \ 𝔪²`, or `a^e b^f` with `𝔪 = (a, b)`. -/
theorem total_eq_of_isSNC (h : G.IsSNC) :
    G.total = 1 ∨
      (∃ (a : G.carrier) (e : ℕ), a ∈ maximalIdeal G.carrier ∧
        a ∉ maximalIdeal G.carrier ^ 2 ∧ G.total = a ^ e) ∨
      ∃ (a b : G.carrier) (e f : ℕ), maximalIdeal G.carrier = span {a, b} ∧
        G.total = a ^ e * b ^ f :=
  compsProd_eq_of_isSNCList h G.mem_maximalIdeal G.notMem_maximalIdeal_sq

end SurfaceGerm

end Singularity.Algebra
