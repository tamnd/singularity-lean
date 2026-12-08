/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Group
import Singularity.Valuation.ConvexSubgroup

/-!
# Reduction to rank one: the group theory and the examples of handbook Section 12.53

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the
order-theoretic core and the explicit computations of handbook Section 12.53 (reduction of
punctual uniformization to rank one).

Value groups are written multiplicatively, as in Mathlib and in
`Singularity.Valuation.ConvexSubgroup`. So the additive condition `γ > δ` of the handbook for a
value `γ` is an inequality between elements of the group `G` here, and `0` is `1`.

**Coarsenings (Conventions, Lemma 12.53.1, part 1).** Let `Δ` be a convex subgroup of `G`. An
element outside `Δ` dominates every element of `Δ` in absolute value
(`mabs_lt_mabs_of_mem_of_not_mem`). The class of `γ` in `G/Δ` is positive, that is `γ > δ` for
every `δ ∈ Δ`, if and only if `γ > 1` and `γ ∉ Δ` (`forall_lt_iff`), and this condition depends
only on the coset `γ Δ` (`forall_lt_mul`). So a positive value of the coarsening is a positive
value of `v` (`one_lt_of_forall_lt`), which is Lemma 12.53.1, part 1, and the maximal ideal of
the coarsening lies in the maximal ideal of `v`.

**The coarsest nontrivial coarsening (Conventions, Lemma 12.53.2, parts 1 and 4).** If `G` is
nontrivial and has finitely many convex subgroups, then it has a largest proper convex subgroup
`H` (`exists_largest_proper`). The only convex subgroups that contain `H` are `H` and `G`
(`eq_or_eq_top_of_le`), so `v_1` has rank one, and `H ≠ 1` as soon as the rank is at least `2`
(`ne_bot_of_rank_ge_two`).

**Rational ranks (Lemma 12.53.2, parts 3 and 4).** For a subgroup `H` of an abelian group `Γ`,
`rank (Γ/H) + rank H = rank Γ` over `ℤ` (`rank_quotient_add_rank_int`), which is
`rr(v) = rr(v_1) + rr(v̄)`, and a nonzero subgroup of an ordered group has positive rank
(`rank_pos_of_ne_bot`). The inequality bookkeeping of parts 3 and 4 is
`abhyankar_bookkeeping` and `bookkeeping_d_one`.

**Lexicographic products (Examples 12.53.12, 12.53.13 and 12.55.12).** For two nontrivial
archimedean ordered groups `A` and `B`, the convex subgroups of `A ×ₗ B` are `1`, `0 × B` and the
whole group (`isConvexSubgroup_iff`). So `A ×ₗ B` has rank `2`, its largest proper convex subgroup
is `0 × B`, and the coarsening along it is the valuation with values in `A`. This covers
`ℤ ×ₗ ℝ` of Example 12.53.12, `ℝ ×ₗ ℤ` of Example 12.53.13 and `Γ_p ×ₗ ℤ` of
Example 12.55.12. An element whose first entry is positive is positive (`one_lt_of_fst_pos`).

**Example 12.53.12.** The values `μ(w) = p - 2/p > 0`, `v(x/u_1) = (1, -1/p) > 0` and the
positivity of `v(T) = (1, -μ(h))` (`ex53_12_values`), the identities of part 2
(`ex53_12_part2`) and part 3 (`ex53_12_part3`), and part 4: in the ring
`C = R + x^2 R[x]` of the polynomials with no term of degree one, `x^2 ∈ C`, so `x` is integral
over `C`, but `x q ≠ c` for `c, q ∈ C` with `q(0) ≠ 0` (`X_mul_ne_of_coeff_zero_ne_zero`), so
`x` is not in the localization `C_{p'}` and `C_{p'}` is not integrally closed.

## What is not here

Valuations of function fields, coarsenings of valuation rings, the rings `O(C, J, v)`, punctual
local rings, affine models and the statements `PLU`, together with all statements on schemes and
regular local rings of Section 12.53 (Lemmas 12.53.3 and 12.53.4, Theorem 12.53.5, Corollaries
12.53.7 and 12.53.8, Propositions 12.53.9 to 12.53.11), are not formalized here. The theorems
below are the group theory and the arithmetic that these proofs use. The coarsening of a
valuation ring along a convex subgroup is in `Singularity.Valuation.CompositeValuation`, and the
rank of a valuation ring as a count of convex subgroups is in
`Singularity.Valuation.RankDimension`.

## References

* The handbook, Section 12.53 (Conventions, Lemmas 12.53.1 and 12.53.2, Examples 12.53.12 and
  12.53.13), and Section 12.55, Example 12.55.12, part 7.
-/

namespace Singularity.T8RankReduction

/-! ### Coarsenings -/

section Coarsening

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

/-- **Convex subgroups.** An element outside a convex subgroup `Δ` is larger in absolute value than
every element of `Δ`. -/
theorem mabs_lt_mabs_of_mem_of_not_mem {Δ : Subgroup G} (hΔ : IsConvexSubgroup Δ) {δ γ : G}
    (hδ : δ ∈ Δ) (hγ : γ ∉ Δ) : mabs δ < mabs γ := by
  by_contra h
  rw [not_lt] at h
  exact hγ ((mabs_mem_iff Δ).mp (hΔ (one_le_mabs γ) h ((mabs_mem_iff Δ).mpr hδ)))

/-- **The order of `G/Δ` (Conventions of Section 12.53).** The class of `γ` in `G/Δ` is positive,
that is `δ < γ` for every `δ ∈ Δ`, if and only if `1 < γ` and `γ ∉ Δ`. -/
theorem forall_lt_iff {Δ : Subgroup G} (hΔ : IsConvexSubgroup Δ) (γ : G) :
    (∀ δ ∈ Δ, δ < γ) ↔ 1 < γ ∧ γ ∉ Δ := by
  constructor
  · intro h
    exact ⟨h 1 Δ.one_mem, fun hγ => lt_irrefl γ (h γ hγ)⟩
  · rintro ⟨h1, hγ⟩ δ hδ
    have := mabs_lt_mabs_of_mem_of_not_mem hΔ hδ hγ
    rw [mabs_of_one_le h1.le] at this
    exact lt_of_le_of_lt (le_mabs_self δ) this

/-- **Lemma 12.53.1, part 1.** If the class of `γ` in `G/Δ` is positive, then `γ` is positive.
With `γ = v(x) - v(y)` this is: `v'(x) > v'(y)` gives `v(x) > v(y)`. -/
theorem one_lt_of_forall_lt {Δ : Subgroup G} {γ : G} (h : ∀ δ ∈ Δ, δ < γ) : 1 < γ :=
  h 1 Δ.one_mem

/-- **The order of `G/Δ` is well defined.** If the class of `γ` is positive, then so is the class
of `γ h` for each `h ∈ Δ`. -/
theorem forall_lt_mul {Δ : Subgroup G} (hΔ : IsConvexSubgroup Δ) {γ : G}
    (h : ∀ δ ∈ Δ, δ < γ) {η : G} (hη : η ∈ Δ) : ∀ δ ∈ Δ, δ < γ * η := by
  intro δ hδ
  have := h (δ * η⁻¹) (Δ.mul_mem hδ (Δ.inv_mem hη))
  calc δ = δ * η⁻¹ * η := by group
    _ < γ * η := mul_lt_mul_left this η

/-- **Lemma 12.53.1, the inclusions of rings.** For `γ ≥ 1` (an element of `O_v`) there is an
element of `Δ` below `γ` (so the element is in `O_{v'}`), and for `γ` above `Δ` (an element of
`m_{v'}`) we have `γ > 1` (so the element is in `m_v`). -/
theorem coarsening_inclusions {Δ : Subgroup G} {γ : G} :
    (1 ≤ γ → ∃ δ ∈ Δ, δ ≤ γ) ∧ ((∀ δ ∈ Δ, δ < γ) → 1 < γ) :=
  ⟨fun h => ⟨1, Δ.one_mem, h⟩, one_lt_of_forall_lt⟩

/-- **The largest proper convex subgroup (Conventions of Section 12.53).** If `G` is nontrivial and
has only finitely many convex subgroups, then it has a largest proper convex subgroup `H`. The
coarsening along `H` is the coarsest nontrivial coarsening `v_1`. -/
theorem exists_largest_proper [Nontrivial G] (hfin : {H : Subgroup G | IsConvexSubgroup H}.Finite) :
    ∃ H : Subgroup G, IsConvexSubgroup H ∧ H ≠ ⊤ ∧
      ∀ H' : Subgroup G, IsConvexSubgroup H' → H' ≠ ⊤ → H' ≤ H := by
  set S := {H : Subgroup G | IsConvexSubgroup H ∧ H ≠ ⊤} with hS
  have hSfin : S.Finite := hfin.subset fun H hH => hH.1
  have hSne : S.Nonempty := ⟨⊥, isConvexSubgroup_bot, bot_ne_top⟩
  obtain ⟨H, hHmax⟩ := hSfin.exists_maximal hSne
  refine ⟨H, hHmax.prop.1, hHmax.prop.2, fun H' hH' hne => ?_⟩
  rcases hHmax.prop.1.le_or_le hH' with hle | hle
  · exact (hHmax.eq_of_le ⟨hH', hne⟩ hle) ▸ le_rfl
  · exact hle

/-- **`v_1` has rank one.** If `H` is the largest proper convex subgroup, then the only convex
subgroups that contain `H` are `H` and `G`. These correspond to the convex subgroups of `G/H`. -/
theorem eq_or_eq_top_of_le {H : Subgroup G}
    (hmax : ∀ H' : Subgroup G, IsConvexSubgroup H' → H' ≠ ⊤ → H' ≤ H) {H' : Subgroup G}
    (hH' : IsConvexSubgroup H') (hle : H ≤ H') : H' = H ∨ H' = ⊤ := by
  by_cases htop : H' = ⊤
  · exact Or.inr htop
  · exact Or.inl (le_antisymm (hmax H' hH' htop) hle)

/-- **Lemma 12.53.2, part 1, the group step.** If `G` has a convex subgroup `Δ` with
`1 ≠ Δ ≠ G` (rank at least `2`), then the largest proper convex subgroup `H` is not trivial. -/
theorem ne_bot_of_rank_ge_two {H : Subgroup G}
    (hmax : ∀ H' : Subgroup G, IsConvexSubgroup H' → H' ≠ ⊤ → H' ≤ H) {Δ : Subgroup G}
    (hΔ : IsConvexSubgroup Δ) (hbot : Δ ≠ ⊥) (htop : Δ ≠ ⊤) : H ≠ ⊥ := by
  intro hH
  exact hbot (le_bot_iff.mp (hH ▸ hmax Δ hΔ htop))

end Coarsening

/-! ### Rational ranks -/

section RationalRank

/-- **Lemma 12.53.2, part 3, the rational ranks.** For a subgroup `H` of an abelian group `Γ`,
`rank (Γ/H) + rank H = rank Γ` over `ℤ`. The rank over `ℤ` is the rational rank, so with
`Γ` the value group of `v` and `H` the value group of `v̄`, this is
`rr(v) = rr(v_1) + rr(v̄)`. -/
theorem rank_quotient_add_rank_int {Γ : Type*} [AddCommGroup Γ] (H : AddSubgroup Γ) :
    Module.rank ℤ (Γ ⧸ H.toIntSubmodule) + Module.rank ℤ H.toIntSubmodule = Module.rank ℤ Γ :=
  Submodule.rank_quotient_add_rank _

/-- **Lemma 12.53.2, part 4, the first step.** A nonzero subgroup `H` of an ordered abelian group
has rank at least `1` over `ℤ`, so `rr(v̄) ≥ 1`. -/
theorem rank_pos_of_ne_bot {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {H : AddSubgroup Γ} (hH : H ≠ ⊥) : 0 < Module.rank ℤ H.toIntSubmodule := by
  obtain ⟨x, hx0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hH
  rw [rank_pos_iff_exists_ne_zero]
  exact ⟨⟨x.1, x.2⟩, fun h => hx0 (Subtype.ext (congrArg Subtype.val h))⟩

/-- **Lemma 12.53.2, part 3, the bookkeeping.** Let `rr(v_1) + d_1 ≤ 4` and
`rr(v̄) + t ≤ d_1` be the Abhyankar inequalities for `v_1` and `v̄`, with `t = trdeg_k κ_v`, and
let `rr(v) = rr(v_1) + rr(v̄)`. Then `rr(v) + t ≤ 4`, with equality if and only if both
inequalities are equalities. -/
theorem abhyankar_bookkeeping (rr rr₁ rrb d₁ t : ℕ) (h₁ : rr₁ + d₁ ≤ 4) (hb : rrb + t ≤ d₁)
    (hrr : rr = rr₁ + rrb) :
    rr + t ≤ 4 ∧ (rr + t = 4 ↔ rr₁ + d₁ = 4 ∧ rrb + t = d₁) := by
  omega

/-- **Lemma 12.53.2, part 4, the bookkeeping.** If `d_1 = 1` and `rr(v̄) ≥ 1`, then
`rr(v̄) = 1` and `trdeg_k κ_v = 0`, and `v` is an Abhyankar valuation if and only if
`rr(v_1) = 3`. -/
theorem bookkeeping_d_one (rr rr₁ rrb d₁ t : ℕ) (h₁ : rr₁ + d₁ ≤ 4) (hb : rrb + t ≤ d₁)
    (hrr : rr = rr₁ + rrb) (hd : d₁ = 1) (hpos : 1 ≤ rrb) :
    rrb = 1 ∧ t = 0 ∧ rr₁ ≤ 3 ∧ (rr + t = 4 ↔ rr₁ = 3) := by
  omega

end RationalRank

/-! ### Lexicographic products of two archimedean groups -/

section Lex

variable {A B : Type*} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
  [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B]

/-- The group `A ×ₗ B`, written multiplicatively as in `Singularity.Valuation.ConvexSubgroup`. -/
abbrev LexProd (A B : Type*) [AddCommGroup A] [LinearOrder A] [AddCommGroup B] [LinearOrder B] :
    Type _ :=
  Multiplicative (A ×ₗ B)

namespace LexProd

/-- The first entry. -/
def fst (g : LexProd A B) : A := (ofLex (Multiplicative.toAdd g)).1

/-- The second entry. -/
def snd (g : LexProd A B) : B := (ofLex (Multiplicative.toAdd g)).2

/-- The element with entries `a` and `b`. -/
def mk (a : A) (b : B) : LexProd A B := Multiplicative.ofAdd (toLex (a, b))

@[simp] theorem fst_mk (a : A) (b : B) : fst (mk a b) = a := rfl

@[simp] theorem snd_mk (a : A) (b : B) : snd (mk a b) = b := rfl

@[simp] theorem fst_mul (g h : LexProd A B) : fst (g * h) = fst g + fst h := rfl

@[simp] theorem snd_mul (g h : LexProd A B) : snd (g * h) = snd g + snd h := rfl

@[simp] theorem fst_one : fst (1 : LexProd A B) = 0 := rfl

@[simp] theorem snd_one : snd (1 : LexProd A B) = 0 := rfl

@[simp] theorem fst_inv (g : LexProd A B) : fst g⁻¹ = -fst g := rfl

@[simp] theorem snd_inv (g : LexProd A B) : snd g⁻¹ = -snd g := rfl

@[simp] theorem fst_pow (g : LexProd A B) (n : ℕ) : fst (g ^ n) = n • fst g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, fst_mul, ih, succ_nsmul]

@[simp] theorem snd_pow (g : LexProd A B) (n : ℕ) : snd (g ^ n) = n • snd g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, snd_mul, ih, succ_nsmul]

theorem ext {g h : LexProd A B} (h1 : fst g = fst h) (h2 : snd g = snd h) : g = h := by
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem lt_iff {g h : LexProd A B} : g < h ↔ fst g < fst h ∨ fst g = fst h ∧ snd g < snd h :=
  Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd g)) (y := ofLex (Multiplicative.toAdd h))

theorem le_iff {g h : LexProd A B} : g ≤ h ↔ fst g < fst h ∨ fst g = fst h ∧ snd g ≤ snd h :=
  Prod.Lex.toLex_le_toLex (x := ofLex (Multiplicative.toAdd g)) (y := ofLex (Multiplicative.toAdd h))

/-- **Examples 12.53.12 and 12.55.12.** An element whose first entry is positive is positive. -/
theorem one_lt_of_fst_pos {g : LexProd A B} (h : 0 < fst g) : 1 < g :=
  lt_iff.mpr (Or.inl h)

theorem fst_nonneg_of_one_le {g : LexProd A B} (h : 1 ≤ g) : 0 ≤ fst g := by
  rcases le_iff.mp h with h | h
  · simpa using h.le
  · simpa using h.1.le

theorem fst_mabs (g : LexProd A B) : fst (mabs g) = |fst g| := by
  rcases le_total 1 g with h | h
  · rw [mabs_of_one_le h, abs_of_nonneg (fst_nonneg_of_one_le h)]
  · rw [mabs_of_le_one h, fst_inv]
    have : 0 ≤ fst g⁻¹ := fst_nonneg_of_one_le (one_le_inv'.mpr h)
    rw [fst_inv] at this
    rw [abs_of_nonpos (neg_nonneg.mp this)]

theorem snd_mabs_of_fst_eq_zero {g : LexProd A B} (h0 : fst g = 0) : snd (mabs g) = |snd g| := by
  rcases le_total 1 g with h | h
  · rw [mabs_of_one_le h]
    rcases le_iff.mp h with h' | h'
    · simp [h0] at h'
    · rw [abs_of_nonneg (by simpa using h'.2)]
  · rw [mabs_of_le_one h, snd_inv]
    rcases le_iff.mp h with h' | h'
    · simp [h0] at h'
    · rw [abs_of_nonpos (by simpa using h'.2)]

/-- The subgroup `0 × B` of the elements with first entry `0`. Its elements are the values of
the residue valuation `v̄`. -/
def fiber : Subgroup (LexProd A B) where
  carrier := {g | fst g = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [fst_mul, ha, hb, add_zero]
  one_mem' := fst_one
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [fst_inv, ha, neg_zero]

theorem mem_fiber {g : LexProd A B} : g ∈ fiber ↔ fst g = 0 := Iff.rfl

/-- The subgroup `0 × B` is convex. -/
theorem isConvexSubgroup_fiber : IsConvexSubgroup (fiber : Subgroup (LexProd A B)) := by
  intro a b ha hab hb
  rw [mem_fiber] at hb ⊢
  have h1 := fst_nonneg_of_one_le ha
  have h2 : fst a ≤ fst b := by
    rcases le_iff.mp hab with h | h
    · exact h.le
    · exact h.1.le
  rw [hb] at h2
  exact le_antisymm h2 h1

variable [Archimedean A] [Archimedean B]

/-- **A convex subgroup with an element of nonzero first entry is everything.** -/
theorem eq_top_of_fst_ne_zero {H : Subgroup (LexProd A B)} (hH : IsConvexSubgroup H)
    {g : LexProd A B} (hg : g ∈ H) (hg0 : fst g ≠ 0) : H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hpos : 0 < |fst g| := abs_pos.mpr hg0
  obtain ⟨n, hn⟩ := Archimedean.arch |fst x| hpos
  have hlt : mabs x < mabs g ^ (n + 1) := by
    refine lt_iff.mpr (Or.inl ?_)
    rw [fst_mabs, fst_pow, fst_mabs, succ_nsmul]
    exact lt_add_of_le_of_pos hn hpos
  have hmem : mabs g ^ (n + 1) ∈ H := H.pow_mem ((mabs_mem_iff H).mpr hg) _
  exact (mabs_mem_iff H).mp (hH (one_le_mabs x) hlt.le hmem)

/-- **A nontrivial convex subgroup inside `0 × B` is `0 × B`.** -/
theorem eq_fiber_of_le {H : Subgroup (LexProd A B)} (hH : IsConvexSubgroup H)
    (hle : H ≤ fiber) {g : LexProd A B} (hg : g ∈ H) (hg1 : g ≠ 1) : H = fiber := by
  refine le_antisymm hle fun x hx => ?_
  have hg0 : fst g = 0 := hle hg
  have hsnd : snd g ≠ 0 := fun h => hg1 (ext (by simpa using hg0) (by simpa using h))
  have hpos : 0 < |snd g| := abs_pos.mpr hsnd
  obtain ⟨n, hn⟩ := Archimedean.arch |snd x| hpos
  have hx0 : fst x = 0 := hx
  have hle' : mabs x ≤ mabs g ^ n := by
    refine le_iff.mpr (Or.inr ⟨?_, ?_⟩)
    · rw [fst_mabs, fst_pow, fst_mabs, hx0, hg0, abs_zero, smul_zero]
    · rw [snd_mabs_of_fst_eq_zero hx0, snd_pow, snd_mabs_of_fst_eq_zero hg0]
      exact hn
  have hmem : mabs g ^ n ∈ H := H.pow_mem ((mabs_mem_iff H).mpr hg) _
  exact (mabs_mem_iff H).mp (hH (one_le_mabs x) hle' hmem)

/-- **The convex subgroups of `A ×ₗ B` (Examples 12.53.12, 12.53.13 and 12.55.12).** For two
archimedean ordered groups `A` and `B`, a subgroup of `A ×ₗ B` is convex if and only if it is
`1`, `0 × B` or the whole group. So the largest proper convex subgroup is `0 × B`, and the
coarsest nontrivial coarsening of a valuation with values in `A ×ₗ B` takes its values in `A`. -/
theorem isConvexSubgroup_iff (H : Subgroup (LexProd A B)) :
    IsConvexSubgroup H ↔ H = ⊥ ∨ H = fiber ∨ H = ⊤ := by
  constructor
  · intro hH
    by_cases hle : H ≤ fiber
    · by_cases hbot : H = ⊥
      · exact Or.inl hbot
      · obtain ⟨g, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
        exact Or.inr (Or.inl (eq_fiber_of_le hH hle g.2 (fun h => hg1 (Subtype.ext h))))
    · obtain ⟨g, hg, hgf⟩ := Set.not_subset.mp hle
      exact Or.inr (Or.inr (eq_top_of_fst_ne_zero hH hg hgf))
  · rintro (rfl | rfl | rfl)
    · exact isConvexSubgroup_bot
    · exact isConvexSubgroup_fiber
    · exact isConvexSubgroup_top

/-- **Rank two.** If `A` and `B` are nontrivial, then `0 × B` is the largest proper convex
subgroup of `A ×ₗ B`, and it is not trivial. -/
theorem fiber_largest [Nontrivial A] [Nontrivial B] :
    fiber ≠ (⊥ : Subgroup (LexProd A B)) ∧ fiber ≠ (⊤ : Subgroup (LexProd A B)) ∧
      ∀ H : Subgroup (LexProd A B), IsConvexSubgroup H → H ≠ ⊤ → H ≤ fiber := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  refine ⟨fun h => ?_, fun h => ?_, fun H hH htop => ?_⟩
  · have : mk (0 : A) b ∈ (fiber : Subgroup (LexProd A B)) := fst_mk _ _
    rw [h, Subgroup.mem_bot] at this
    exact hb (by simpa using congrArg snd this)
  · have : mk a (0 : B) ∈ (fiber : Subgroup (LexProd A B)) := h ▸ Subgroup.mem_top _
    exact ha this
  · rcases (isConvexSubgroup_iff H).mp hH with rfl | rfl | rfl
    · exact bot_le
    · exact le_rfl
    · exact absurd rfl htop

end LexProd

end Lex

/-! ### Example 12.53.12 -/

section Example12

/-- **Example 12.53.12, the values.** With `μ(u_1) = 1/p` and `μ(u_2) = p - 1/p`, the element
`w = u_2/u_1` has `μ(w) = p - 2/p > 0`. In `ℤ ×ₗ ℝ` the elements `v(x/u_1) = (1, -1/p)`,
`v(x u_i) = (1, μ(u_i))` and `v(T) = (1, -μ(h))` are positive. -/
theorem ex53_12_values (p : ℕ) (hp : 2 ≤ p) (m : ℝ) :
    (p - 1 / p : ℝ) - 1 / p = p - 2 / p ∧ (0 : ℝ) < p - 2 / p ∧
      1 < LexProd.mk (1 : ℤ) (-(1 / p : ℝ)) ∧ 1 < LexProd.mk (1 : ℤ) m := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by ring, ?_, LexProd.one_lt_of_fst_pos (by simp), LexProd.one_lt_of_fst_pos (by simp)⟩
  have : (2 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr hp'
  linarith

variable {K : Type*} [Field K]

/-- **Example 12.53.12, part 2.** With `T = x/h`, `H_0 = x^d h` and `h' = x H_0`:
`x = h T`, `1/x = H_0/h'`, `1/h = x^(d+1)/h'` and `T = x^(d+2)/h'`. So `u_i = (x u_i)/x`, `1/h` and
`T` lie in `D[1/h']`. -/
theorem ex53_12_part2 (x h : K) (hx : x ≠ 0) (hh : h ≠ 0) (d : ℕ) :
    x = h * (x / h) ∧ 1 / x = x ^ d * h / (x * (x ^ d * h)) ∧
      1 / h = x ^ (d + 1) / (x * (x ^ d * h)) ∧ x / h = x ^ (d + 2) / (x * (x ^ d * h)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Example 12.53.12, part 3.** With `h = x^2 u_1`: `1/x = x u_1/h`, `1/u_1 = x^2/h`,
`x/u_1 = x^3/h` and `x^3 = h (x/u_1)`, and `u_2 = u_1 w` with `w = u_2/u_1`. -/
theorem ex53_12_part3 (x u₁ u₂ : K) (hx : x ≠ 0) (hu : u₁ ≠ 0) :
    1 / x = x * u₁ / (x ^ 2 * u₁) ∧ 1 / u₁ = x ^ 2 / (x ^ 2 * u₁) ∧
      x / u₁ = x ^ 3 / (x ^ 2 * u₁) ∧ x ^ 3 = x ^ 2 * u₁ * (x / u₁) ∧ u₂ = u₁ * (u₂ / u₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

end Example12

section Example12Part4

open Polynomial

variable (R : Type*) [CommRing R]

/-- **Example 12.53.12, part 4.** The ring `C = R + x^2 R[x]` of the polynomials with no term of
degree one. For `R = k[u_1, u_2, u_3]` it is `k[x^2, x^3, u_1, u_2, u_3]`. -/
def noLinear : Subring R[X] where
  carrier := {f | f.coeff 1 = 0}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [hf, hg]
  one_mem' := by simp [coeff_one]
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [coeff_add, hf, hg, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [coeff_neg, hf, neg_zero]

variable {R}

theorem mem_noLinear {f : R[X]} : f ∈ noLinear R ↔ f.coeff 1 = 0 := Iff.rfl

/-- **Example 12.53.12, part 4, integrality.** `x^2 ∈ C` and `x^3 ∈ C`, so `x = x^3/x^2` is in the
fraction field of `C` and is a root of `T^2 - x^2`, a monic polynomial over `C`. -/
theorem X_pow_mem_noLinear : (X ^ 2 : R[X]) ∈ noLinear R ∧ (X ^ 3 : R[X]) ∈ noLinear R := by
  constructor <;> simp [mem_noLinear, coeff_X_pow]

/-- **Example 12.53.12, part 4, `x ∉ C_{p'}`.** Let `c, q ∈ C` with `q(0) ≠ 0`, that is,
`q ∉ p' = x^2 R[x]`. Then `x q ≠ c`: the coefficient of `x` in `x q` is `q(0)`, while the elements
of `C` have no term of degree one. So `x` is integral over `C_{p'}` and not in `C_{p'}`, and
`C_{p'}` is not integrally closed. -/
theorem X_mul_ne_of_coeff_zero_ne_zero {c q : R[X]} (hc : c ∈ noLinear R)
    (hq : q.coeff 0 ≠ 0) : X * q ≠ c := by
  intro h
  have h1 : (X * q).coeff 1 = q.coeff 0 := by rw [coeff_X_mul]
  rw [h, hc] at h1
  exact hq h1.symm

end Example12Part4

end Singularity.T8RankReduction
