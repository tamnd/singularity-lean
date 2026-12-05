/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoExponents
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Hahn series of the Test 2 base: supports, the cluster lemma and the removal lemma

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It continues `Singularity.Valuation.T5TestTwoExponents` with the next layer of Section 9.31 of Volume 9 of the handbook.

## Main results

* **Supports.** For a well-ordered set `X ⊆ ℝ`, `IsAccPt X α` is the accumulation point of the handbook (the limit of a strictly increasing sequence in `X`), and `IsLeftAcc X α` is the weaker form that each interval `(α - ε, α)` meets `X`. `IsGood Γ X` says that `X ⊆ Γ` and that each such point lies in `Γ`. `isGood_add` is the main step of the proof of Lemma 9.21.6: the sumset of two good well-ordered sets is good. `IsLocFin X` says that `X` has only finitely many points below each real bound.
* **Support classes.** `IsSupportClass P` collects the closure properties of a class `P` of sets that the proof of Lemma 9.21.6 uses. Each such class gives a subfield `IsSupportClass.subfield` of the Hahn field `HahnSeries ℝ k` (`support_inv_subset` is the support of an inverse, through the geometric series). `IsSupportClass.of_isInClosure`: an element of the closure of a subfield of this kind has a support in the class. The three instances are `isSupportClass_subset` (the Hahn field `H_Δ = k((u^Δ))`, `HD`), `isSupportClass_locFin` and `isSupportClass_good`.
* **The fields.** `KD Δ = k(u^g : g ∈ Δ)`, `Y = ∑_{n ≥ 1} u^{-λⁿ}` (`Y`, with `support_Y` and `orderTop_Y`: `ν(Y) = -λ`), `BD Δ = K_Δ(Y)`, `polyD Δ = K_Δ[Y]`, `valRing F = O_F` and `IsInClosure F e`. The valuation `ν` is `HahnSeries.orderTop`, which is Mathlib's `HahnSeries.addVal`.
* **Lemma 9.21.6.** `isGood_support_of_mem_BD` and `isAccPt_mem_of_isInClosure_BD`: each accumulation point of the support of an element of the closure of `B_Γ` lies in `Γ`.
* **Lemma 9.23.16.** Part 1: `KD_le_LF` and `isLocFin_support_of_mem_KD`. Part 2: `eqOn_lt_of_isInClosure_KD` and `isLocFin_support_of_isInClosure_KD`. Both hold for every subgroup `Δ`.
* **Lemma 9.22.10 (cluster lemma).** `cluster_core` is the norm argument in `ℤ√2`, and `cluster_lemma` is part 1 in the form of the handbook, with the bound `clusterBound s D C = log(s2^D(s2^D + C)) / log(1/λ)`. As the round 26 referee notes, the factor `d²` is not needed: the value `δ` lies in `ℤ√2`. Part 2: `cluster_block_sum` and `cluster_block_span`.
* **The Artin-Schreier map** `phi x = x² + x` of the handbook. `coeff_sq`: in characteristic `2`, the coefficient of `x²` at `g` is the square of the coefficient of `x` at `g/2`. `support_sq`, `support_phi_subset`, `phi_add`, `phi_sub` and `orderTop_phi_of_neg` (`ν(φ(x)) = 2ν(x)` if `ν(x) < 0`). `exists_phi_eq_of_orderTop_pos` is the fact at the start of the proof of Theorem 9.31.6: if `ν(o) > 0`, then `y = ∑_j o^{2^j}` lies in `H_Δ` and `φ(y) = o`. `exists_phi_eq_of_orderTop_nonneg` adds the constant term, for `k` algebraically closed.
* **Lemma 9.31.5 (density of the polynomials).** `exists_poly_approx`: for each `c ∈ B_Δ` and each real `R` there is `P ∈ K_Δ[Y]` with `ν(c - P) > R`. `sub_poly_eq` is the identity `c - P_N = c(-ρ)^N` of the proof.
* **Theorem 9.31.6 and Corollary 9.31.7 as statements.** `RemovalLemma k Δ` is the identity `φ(H_Δ) ∩ B_Δ = φ(B_Δ) + O_{B_Δ}`. `RemovalLemmaPoly k Δ` is Corollary 9.31.3. `removal_supset` proves the inclusion `⊇` without condition. `removalLemma_of_poly` proves Theorem 9.31.6 from Corollary 9.31.3, as in the handbook. `AlgMaxItemFive k` is item 5 of Theorem 9.21.16 (each element of `H` that is algebraic over `B` lies in the closure of `B`), and `RemovalLemmaAllOdd k` is the hypothesis of Proposition 9.22.7, part 6.

## What is not proved

* Target T5 is not proved, and no box of issue #678 is closed by this file.
* Corollary 9.31.3 (`RemovalLemmaPoly`) is not proved here. It needs Theorem 9.31.2, the reduction loop of Section 9.23 and the generic point lemma, on the expansions of polynomials in `Ψ_M`. So Theorem 9.31.6 (`RemovalLemma`) is proved here only from Corollary 9.31.3. `Singularity.Valuation.T5TestTwoReduction` proves Corollary 9.31.3 and Theorem 9.31.6 for each `Δ` of odd index.
* Corollary 9.31.7 (`AlgMaxItemFive`) is a statement only. Its proof needs henselizations inside `HahnSeries ℝ k`, Proposition 9.22.7 (the reduction of algebraic maximality to the removal lemma) and Theorem 9.21.16 (the equivalence of its items 1 to 7). None of them is in Lean. The statement uses item 5 of Theorem 9.21.16, because Mathlib has no notion of an algebraically maximal valued field.
* The field `L_Δ = h(B_Δ)` (the henselization) is not defined. Lemma 9.21.6 is proved for the closure of `B_Γ`. The handbook gets `L_Γ` from the inclusion of `L_Γ` in this closure (Lemma 3.57.1, part 1), which is not in Lean.
* The exponents are real numbers. The handbook works in `G = ℚΓ₀`, and `H_Δ = k((u^Δ))` is here the subfield `HD Δ` of `HahnSeries ℝ k` of the series with support in `Δ`. The handbook defines `B_Γ = K_Γ(w)` with `w = u₁Y`. Since `u₁ ∈ K_Γ`, this is `K_Γ(Y)`, which is `BD Γ`.

## References

* The handbook, Volume 9, Section 9.31 (Corollary 9.31.3, Lemma 9.31.5, Theorem 9.31.6, Corollary 9.31.7), Section 9.23 (the setting of Part B and Lemma 9.23.16), Section 9.22 (Proposition 9.22.7 and Lemma 9.22.10) and Section 9.21 (the setting, Lemma 9.21.6 and Theorem 9.21.16).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5TestTwoHahn

open Set Filter Topology Pointwise HahnSeries
open Singularity.T5TestTwoExponents

/-! ### Sets of exponents: sums, accumulation points and good sets -/

/-- The sumset `mS` of `m` copies of `S`, with `0S = {0}`. -/
def sumPow (S : Set ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | m + 1 => sumPow S m + S

/-- The union of the sumsets `mS` with `m < N`. -/
def sumPowLT (S : Set ℝ) : ℕ → Set ℝ
  | 0 => ∅
  | N + 1 => sumPowLT S N ∪ sumPow S N

theorem mem_sumPowLT {S : Set ℝ} {N : ℕ} {x : ℝ} :
    x ∈ sumPowLT S N ↔ ∃ m < N, x ∈ sumPow S m := by
  induction N with
  | zero => simp [sumPowLT]
  | succ N ih =>
    simp only [sumPowLT, Set.mem_union, ih]
    constructor
    · rintro (⟨m, hm, h⟩ | h)
      · exact ⟨m, by omega, h⟩
      · exact ⟨N, by omega, h⟩
    · rintro ⟨m, hm, h⟩
      rcases (by omega : m < N ∨ m = N) with h' | rfl
      · exact Or.inl ⟨m, h', h⟩
      · exact Or.inr h

theorem sumPow_mono {S S' : Set ℝ} (h : S ⊆ S') : ∀ m, sumPow S m ⊆ sumPow S' m
  | 0 => le_rfl
  | m + 1 => Set.add_subset_add (sumPow_mono h m) h

theorem isPWO_sumPow {S : Set ℝ} (hS : S.IsPWO) : ∀ m, (sumPow S m).IsPWO
  | 0 => isPWO_singleton 0
  | m + 1 => (isPWO_sumPow hS m).add hS

theorem sumPow_subset_closure (S : Set ℝ) :
    ∀ m, sumPow S m ⊆ (AddSubmonoid.closure S : Set ℝ)
  | 0 => by
    intro x hx
    rw [show x = 0 from hx]
    exact AddSubmonoid.zero_mem _
  | m + 1 => by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact AddSubmonoid.add_mem _ (sumPow_subset_closure S m hx) (AddSubmonoid.subset_closure hy)

theorem isPWO_iUnion_sumPow {S : Set ℝ} (hS : S.IsPWO) (h0 : S ⊆ Ioi 0) :
    (⋃ m, sumPow S m).IsPWO :=
  (hS.addSubmonoid_closure fun _ hx => le_of_lt (h0 hx)).mono
    (Set.iUnion_subset fun m => sumPow_subset_closure S m)

theorem sumPow_subset_Ici {S : Set ℝ} {δ : ℝ} (hS : S ⊆ Ici δ) :
    ∀ m : ℕ, sumPow S m ⊆ Ici (m * δ)
  | 0 => by
    intro x hx
    rw [show x = 0 from hx]
    simp
  | m + 1 => by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 := sumPow_subset_Ici hS m hx
    have h2 := hS hy
    simp only [mem_Ici] at h1 h2 ⊢
    push_cast
    linarith

/-- A partially well-ordered set of reals is bounded below. -/
theorem exists_lower_of_isPWO {X : Set ℝ} (hX : X.IsPWO) : ∃ a, ∀ x ∈ X, a ≤ x := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · exact ⟨hX.isWF.min hne, fun x hx => hX.isWF.min_le hne hx⟩

theorem exists_pos_lower {S : Set ℝ} (hS : S.IsPWO) (h0 : S ⊆ Ioi 0) :
    ∃ δ > 0, S ⊆ Ici δ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, Set.empty_subset _⟩
  · exact ⟨hS.isWF.min hne, h0 (hS.isWF.min_mem hne), fun x hx => hS.isWF.min_le hne hx⟩

/-- Below a bound, the union of all `mS` is a finite union, if `S` is well-ordered and positive.
This is the step of the proof of Lemma 9.21.6 on the inverse. -/
theorem iUnion_sumPow_inter_Iio_subset {S : Set ℝ} (hS : S.IsPWO) (h0 : S ⊆ Ioi 0) (R : ℝ) :
    ∃ N, (⋃ m, sumPow S m) ∩ Iio R ⊆ sumPowLT S N := by
  obtain ⟨δ, hδ, hSδ⟩ := exists_pos_lower hS h0
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  refine ⟨N, ?_⟩
  rintro x ⟨hx, hxR⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
  refine mem_sumPowLT.2 ⟨m, ?_, hm⟩
  by_contra h
  push_neg at h
  have h1 := sumPow_subset_Ici hSδ m hm
  simp only [mem_Ici, mem_Iio] at h1 hxR
  have h2 : (N : ℝ) ≤ m := by exact_mod_cast h
  rw [div_lt_iff₀ hδ] at hN
  nlinarith

/-- The accumulation points of the handbook (Lemma 9.21.6): `α` is the limit of a strictly
increasing sequence in `X`. -/
def IsAccPt (X : Set ℝ) (α : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, StrictMono f ∧ (∀ n, f n ∈ X) ∧ Tendsto f atTop (𝓝 α)

/-- `X` meets each interval `(α - ε, α)`. -/
def IsLeftAcc (X : Set ℝ) (α : ℝ) : Prop :=
  ∀ ε > 0, (X ∩ Ioo (α - ε) α).Nonempty

/-- `X` has only finitely many points below each real bound. -/
def IsLocFin (X : Set ℝ) : Prop :=
  ∀ R : ℝ, (X ∩ Iio R).Finite

/-- The good sets of the proof of Lemma 9.21.6: `X ⊆ Γ`, and each point that `X` approaches from
the left lies in `Γ`. -/
def IsGood (Γ : AddSubgroup ℝ) (X : Set ℝ) : Prop :=
  X ⊆ Γ ∧ ∀ α, IsLeftAcc X α → α ∈ Γ

theorem IsAccPt.isLeftAcc {X : Set ℝ} {α : ℝ} (h : IsAccPt X α) : IsLeftAcc X α := by
  obtain ⟨f, hf, hX, ht⟩ := h
  intro ε hε
  have hlt : ∀ n, f n < α := fun n =>
    lt_of_lt_of_le (hf (Nat.lt_succ_self n)) (hf.monotone.ge_of_tendsto ht (n + 1))
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (by linarith : α - ε < α))).exists
  exact ⟨f n, hX n, hn, hlt n⟩

theorem IsLeftAcc.mono {X Y : Set ℝ} {α : ℝ} (h : IsLeftAcc X α) (hXY : X ⊆ Y) :
    IsLeftAcc Y α := fun ε hε => (h ε hε).mono (Set.inter_subset_inter_left _ hXY)

theorem IsLeftAcc.of_inter_Iio {X : Set ℝ} {α R : ℝ} (h : IsLeftAcc X α) (hR : α < R) :
    IsLeftAcc (X ∩ Iio R) α := by
  intro ε hε
  obtain ⟨z, hz, hz1, hz2⟩ := h ε hε
  exact ⟨z, ⟨hz, lt_trans hz2 hR⟩, hz1, hz2⟩

theorem IsLeftAcc.union {X Y : Set ℝ} {α : ℝ} (h : IsLeftAcc (X ∪ Y) α) :
    IsLeftAcc X α ∨ IsLeftAcc Y α := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [IsLeftAcc, not_forall] at h1 h2
  obtain ⟨ε1, hε1, e1⟩ := h1
  obtain ⟨ε2, hε2, e2⟩ := h2
  obtain ⟨z, hz, hz1, hz2⟩ := h (min ε1 ε2) (lt_min hε1 hε2)
  rcases hz with hz | hz
  · exact e1 ⟨z, hz, by linarith [min_le_left ε1 ε2], hz2⟩
  · exact e2 ⟨z, hz, by linarith [min_le_right ε1 ε2], hz2⟩

theorem not_isLeftAcc_of_finite {X : Set ℝ} (hX : X.Finite) (α : ℝ) : ¬IsLeftAcc X α := by
  intro h
  by_cases hne : (X ∩ Iio α).Nonempty
  · obtain ⟨m, ⟨hmX, hm⟩, hmax⟩ :=
      Set.exists_max_image (X ∩ Iio α) id (hX.inter_of_left _) hne
    simp only [mem_Iio] at hm
    obtain ⟨z, hz, hz1, hz2⟩ := h (α - m) (by linarith)
    have := hmax z ⟨hz, hz2⟩
    simp only [id] at this
    linarith
  · obtain ⟨z, hz, _, hz2⟩ := h 1 one_pos
    exact hne ⟨z, hz, hz2⟩

/-- A monotone sequence in `X` with the limit `A`: then `A ∈ X`, or `X` approaches `A` from the
left. -/
theorem mem_or_isLeftAcc_of_monotone {X : Set ℝ} {f : ℕ → ℝ} (hf : Monotone f)
    (hX : ∀ n, f n ∈ X) {A : ℝ} (hA : Tendsto f atTop (𝓝 A)) : A ∈ X ∨ IsLeftAcc X A := by
  by_cases h : ∃ n, f n = A
  · obtain ⟨n, hn⟩ := h
    exact Or.inl (hn ▸ hX n)
  · push_neg at h
    refine Or.inr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hA.eventually (lt_mem_nhds (by linarith : A - ε < A))).exists
    exact ⟨f n, hX n, hn, lt_of_le_of_ne (hf.ge_of_tendsto hA n) (h n)⟩

theorem mem_of_good_of_monotone {Γ : AddSubgroup ℝ} {X : Set ℝ} (hg : IsGood Γ X)
    {f : ℕ → ℝ} (hf : Monotone f) (hX : ∀ n, f n ∈ X) {A : ℝ}
    (hA : Tendsto f atTop (𝓝 A)) : A ∈ Γ := by
  rcases mem_or_isLeftAcc_of_monotone hf hX hA with h | h
  · exact hg.1 h
  · exact hg.2 A h

/-- The main step of the proof of Lemma 9.21.6: the sumset of two good well-ordered sets is
good. -/
theorem isGood_add {Γ : AddSubgroup ℝ} {X Y : Set ℝ} (hX : X.IsPWO) (hY : Y.IsPWO)
    (hXg : IsGood Γ X) (hYg : IsGood Γ Y) : IsGood Γ (X + Y) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Γ.add_mem (hXg.1 hx) (hYg.1 hy)
  intro α hα
  obtain ⟨a, ha⟩ := exists_lower_of_isPWO hX
  obtain ⟨b, hb⟩ := exists_lower_of_isPWO hY
  have hseq : ∀ n : ℕ, ∃ p : ℝ × ℝ, p.1 ∈ X ∧ p.2 ∈ Y ∧
      α - 1 / ((n : ℝ) + 1) < p.1 + p.2 ∧ p.1 + p.2 < α := by
    intro n
    obtain ⟨z, ⟨x, hx, y, hy, rfl⟩, h1, h2⟩ := hα (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(x, y), hx, hy, h1, h2⟩
  choose p hpX hpY hp1 hp2 using hseq
  obtain ⟨g, hg⟩ := hX.exists_monotone_subseq (f := fun n => (p n).1) (fun n => hpX n)
  obtain ⟨h, hh⟩ := hY.exists_monotone_subseq (f := fun n => (p (g n)).2) (fun n => hpY _)
  set u : ℕ → ℝ := fun n => (p (g (h n))).1 with hu_def
  set v : ℕ → ℝ := fun n => (p (g (h n))).2 with hv_def
  have hum : Monotone u := fun m n hmn => hg (h.monotone hmn)
  have hvm : Monotone v := fun m n hmn => hh hmn
  have huX : ∀ n, u n ∈ X := fun n => hpX _
  have hvY : ∀ n, v n ∈ Y := fun n => hpY _
  have hub : BddAbove (range u) := ⟨α - b, by
    rintro _ ⟨n, rfl⟩
    have := hp2 (g (h n))
    have := hb _ (hvY n)
    simp only [hu_def, hv_def] at *
    linarith⟩
  have hvb : BddAbove (range v) := ⟨α - a, by
    rintro _ ⟨n, rfl⟩
    have := hp2 (g (h n))
    have := ha _ (huX n)
    simp only [hu_def, hv_def] at *
    linarith⟩
  have htu := tendsto_atTop_ciSup hum hub
  have htv := tendsto_atTop_ciSup hvm hvb
  have hidx : ∀ n, n ≤ g (h n) := fun n => (g.strictMono.comp h.strictMono).id_le n
  have htz : Tendsto (fun n => u n + v n) atTop (𝓝 α) := by
    have hlow : Tendsto (fun n : ℕ => α - 1 / ((n : ℝ) + 1)) atTop (𝓝 α) := by
      simpa using (tendsto_const_nhds (x := α)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro n
      have h1 := hp1 (g (h n))
      have h2 : 1 / ((g (h n) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (n : ℝ) ≤ g (h n) := by exact_mod_cast hidx n
        linarith
      simp only [hu_def, hv_def]
      linarith
    · intro n
      exact (hp2 (g (h n))).le
  have hsum := tendsto_nhds_unique (htu.add htv) htz
  rw [← hsum]
  exact Γ.add_mem (mem_of_good_of_monotone hXg hum huX htu)
    (mem_of_good_of_monotone hYg hvm hvY htv)

/-! ### Support classes -/

/-- The closure properties of a class of sets of exponents that the proof of Lemma 9.21.6 uses.
The last field says that the class is decided below each bound. -/
structure IsSupportClass (P : Set ℝ → Prop) : Prop where
  mono : ∀ {X Y : Set ℝ}, X ⊆ Y → P Y → P X
  zero : P {0}
  union : ∀ {X Y : Set ℝ}, P X → P Y → P (X ∪ Y)
  add : ∀ {X Y : Set ℝ}, X.IsPWO → Y.IsPWO → P X → P Y → P (X + Y)
  neg_single : ∀ {X : Set ℝ} {g : ℝ}, g ∈ X → P X → P {-g}
  of_inter_Iio : ∀ {X : Set ℝ}, (∀ R : ℝ, ∃ Z, P Z ∧ X ∩ Iio R ⊆ Z) → P X

namespace IsSupportClass

variable {P : Set ℝ → Prop}

theorem empty (hP : IsSupportClass P) : P ∅ := hP.mono (Set.empty_subset _) hP.zero

theorem sumPow_mem (hP : IsSupportClass P) {S : Set ℝ} (hS : S.IsPWO) (h : P S) :
    ∀ m, P (sumPow S m)
  | 0 => hP.zero
  | m + 1 => hP.add (isPWO_sumPow hS m) hS (hP.sumPow_mem hS h m) h

theorem sumPowLT_mem (hP : IsSupportClass P) {S : Set ℝ} (hS : S.IsPWO) (h : P S) :
    ∀ N, P (sumPowLT S N)
  | 0 => hP.empty
  | N + 1 => hP.union (hP.sumPowLT_mem hS h N) (hP.sumPow_mem hS h N)

theorem iUnion_sumPow (hP : IsSupportClass P) {S : Set ℝ} (hS : S.IsPWO) (h0 : S ⊆ Ioi 0)
    (h : P S) : P (⋃ m, sumPow S m) := by
  refine hP.of_inter_Iio fun R => ?_
  obtain ⟨N, hN⟩ := iUnion_sumPow_inter_Iio_subset hS h0 R
  exact ⟨_, hP.sumPowLT_mem hS h N, hN⟩

end IsSupportClass

/-- Sets inside a subgroup `Δ`. This class gives the Hahn field `k((u^Δ))`. -/
theorem isSupportClass_subset (Δ : AddSubgroup ℝ) :
    IsSupportClass fun X : Set ℝ => X ⊆ (Δ : Set ℝ) where
  mono hXY hY := hXY.trans hY
  zero := by
    intro x hx
    rw [show x = 0 from hx]
    exact Δ.zero_mem
  union hX hY := Set.union_subset hX hY
  add _ _ hX hY := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Δ.add_mem (hX hx) (hY hy)
  neg_single hg hX := by
    intro x hx
    rw [show x = _ from hx]
    exact Δ.neg_mem (hX hg)
  of_inter_Iio h := by
    intro x hx
    obtain ⟨Z, hZ, hXZ⟩ := h (x + 1)
    exact hZ (hXZ ⟨hx, by simp⟩)

theorem isLocFin_add {X Y : Set ℝ} (hX : X.IsPWO) (hY : Y.IsPWO) (hXf : IsLocFin X)
    (hYf : IsLocFin Y) : IsLocFin (X + Y) := by
  intro R
  obtain ⟨a, ha⟩ := exists_lower_of_isPWO hX
  obtain ⟨b, hb⟩ := exists_lower_of_isPWO hY
  refine ((hXf (R - b)).add (hYf (R - a))).subset ?_
  rintro _ ⟨⟨x, hx, y, hy, rfl⟩, hR⟩
  simp only [mem_Iio] at hR
  have := ha x hx
  have := hb y hy
  exact ⟨x, ⟨hx, by simp only [mem_Iio]; linarith⟩, y, ⟨hy, by simp only [mem_Iio]; linarith⟩, rfl⟩

/-- Sets with finitely many points below each bound (Lemma 9.23.16). -/
theorem isSupportClass_locFin : IsSupportClass IsLocFin where
  mono hXY hY R := (hY R).subset (Set.inter_subset_inter_left _ hXY)
  zero R := (Set.finite_singleton 0).inter_of_left _
  union hX hY R := by
    rw [Set.union_inter_distrib_right]
    exact (hX R).union (hY R)
  add hX hY hXf hYf := isLocFin_add hX hY hXf hYf
  neg_single _ _ R := (Set.finite_singleton _).inter_of_left _
  of_inter_Iio h R := by
    obtain ⟨Z, hZ, hXZ⟩ := h R
    exact (hZ R).subset fun x hx => ⟨hXZ hx, hx.2⟩

/-- The good sets of the proof of Lemma 9.21.6. -/
theorem isSupportClass_good (Γ : AddSubgroup ℝ) : IsSupportClass (IsGood Γ) where
  mono hXY hY := ⟨hXY.trans hY.1, fun α hα => hY.2 α (hα.mono hXY)⟩
  zero := ⟨(isSupportClass_subset Γ).zero, fun α hα =>
    absurd hα (not_isLeftAcc_of_finite (Set.finite_singleton 0) α)⟩
  union hX hY := ⟨Set.union_subset hX.1 hY.1, fun α hα => by
    rcases hα.union with h | h
    · exact hX.2 α h
    · exact hY.2 α h⟩
  add hX hY hXg hYg := isGood_add hX hY hXg hYg
  neg_single hg hX := ⟨(isSupportClass_subset Γ).neg_single hg hX.1, fun α hα =>
    absurd hα (not_isLeftAcc_of_finite (Set.finite_singleton _) α)⟩
  of_inter_Iio h := by
    refine ⟨(isSupportClass_subset Γ).of_inter_Iio fun R => ?_, fun α hα => ?_⟩
    · obtain ⟨Z, hZ, hXZ⟩ := h R
      exact ⟨Z, hZ.1, hXZ⟩
    · obtain ⟨Z, hZ, hXZ⟩ := h (α + 1)
      exact hZ.2 α ((hα.of_inter_Iio (by linarith)).mono hXZ)

/-! ### The cluster lemma (Lemma 9.22.10) -/

/-- The conjugate embedding `a + b√2 ↦ a - b√2` of `ℤ√2` into `ℝ`. -/
noncomputable def conjR : ℤ√2 →+* ℝ := toR.comp (starRingEnd (ℤ√2))

theorem conjR_apply (z : ℤ√2) : conjR z = toR (star z) := rfl

theorem two_ne_mul_self (n : ℤ) : (2 : ℤ) ≠ n * n := by
  intro hn
  rcases (by omega : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n) with h | h | h | h | h
  · nlinarith
  · subst h; norm_num at hn
  · subst h; norm_num at hn
  · subst h; norm_num at hn
  · nlinarith

/-- A nonzero element `z` of `ℤ√2` has `|z| |z'| ≥ 1`, since its norm is a nonzero integer. -/
theorem one_le_abs_toR_mul_abs_conjR {z : ℤ√2} (hz : z ≠ 0) : 1 ≤ |toR z| * |conjR z| := by
  have h : toR z * conjR z = (z.norm : ℝ) := by
    rw [conjR_apply, ← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]
  rw [← abs_mul, h]
  have hn : z.norm ≠ 0 := fun h0 => hz ((Zsqrtd.norm_eq_zero two_ne_mul_self z).1 h0)
  have : (1 : ℤ) ≤ |z.norm| := Int.one_le_abs hn
  exact_mod_cast this

theorem lam_inv_eq : lam⁻¹ = 1 + √2 := by
  rw [← toR_lamInvZ, lamInvZ, toR_mk]
  push_cast
  ring

theorem one_le_lam_inv : 1 ≤ lam⁻¹ := by
  rw [lam_inv_eq]
  have := Real.sqrt_nonneg 2
  linarith

theorem one_lt_lam_inv : 1 < lam⁻¹ := by
  rw [lam_inv_eq]
  have := one_lt_sqrt_two
  linarith

theorem conjR_lamZ : conjR lamZ = -lam⁻¹ := by
  rw [conjR_apply, lam_inv_eq, lamZ, Zsqrtd.star_mk, toR_mk]
  push_cast
  ring

theorem abs_conjR_lamZ_pow (n : ℕ) : |conjR (lamZ ^ n)| = lam⁻¹ ^ n := by
  rw [map_pow, conjR_lamZ, abs_pow, abs_neg, abs_of_pos (inv_pos.2 lam_pos)]

/-- The norm argument of the proof of Lemma 9.22.10, part 1, in a general form. The terms are split
into a low part with exponents at most `a` and a high part with exponents at least `b`. If the gap
`b - a` is large, the low part alone sums to `δ`. -/
theorem cluster_core {ι : Type*} (lo hi : Finset ι) (c : ι → ℤ) (x : ι → ℕ) (δ : ℤ√2)
    {a b : ℕ} {K C : ℝ} (hlo : ∀ t ∈ lo, x t ≤ a) (hhi : ∀ t ∈ hi, b ≤ x t) (hab : a ≤ b)
    (hKlo : ∑ t ∈ lo, |(c t : ℝ)| ≤ K) (hKhi : ∑ t ∈ hi, |(c t : ℝ)| ≤ K)
    (hC : |conjR δ| ≤ C) (hsmall : K * (K + C) * lam ^ (b - a) < 1)
    (hsum : ∑ t ∈ lo, (c t : ℤ√2) * lamZ ^ x t + ∑ t ∈ hi, (c t : ℤ√2) * lamZ ^ x t = δ) :
    ∑ t ∈ lo, (c t : ℤ√2) * lamZ ^ x t = δ := by
  by_contra hne
  set P := ∑ t ∈ lo, (c t : ℤ√2) * lamZ ^ x t - δ with hP
  have hP0 : P ≠ 0 := sub_ne_zero.2 hne
  have hPQ : P = -∑ t ∈ hi, (c t : ℤ√2) * lamZ ^ x t := by
    rw [hP, ← hsum]
    ring
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun t _ => abs_nonneg _) hKlo
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hC
  have h1 : |toR P| ≤ K * lam ^ b := by
    rw [hPQ, map_neg, abs_neg, map_sum]
    calc |∑ t ∈ hi, toR ((c t : ℤ√2) * lamZ ^ x t)|
        ≤ ∑ t ∈ hi, |toR ((c t : ℤ√2) * lamZ ^ x t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ hi, |(c t : ℝ)| * lam ^ b := by
          apply Finset.sum_le_sum
          intro t ht
          rw [map_mul, toR_lamZ_pow, map_intCast, abs_mul, abs_of_pos (lam_pow_pos _)]
          exact mul_le_mul_of_nonneg_left (lam_pow_le_lam_pow (hhi t ht)) (abs_nonneg _)
      _ = (∑ t ∈ hi, |(c t : ℝ)|) * lam ^ b := (Finset.sum_mul _ _ _).symm
      _ ≤ K * lam ^ b := mul_le_mul_of_nonneg_right hKhi (lam_pow_pos _).le
  have h2 : |conjR P| ≤ (K + C) * lam⁻¹ ^ a := by
    have hμ : 1 ≤ lam⁻¹ ^ a := one_le_pow₀ one_le_lam_inv
    rw [hP, map_sub, map_sum]
    calc |∑ t ∈ lo, conjR ((c t : ℤ√2) * lamZ ^ x t) - conjR δ|
        ≤ |∑ t ∈ lo, conjR ((c t : ℤ√2) * lamZ ^ x t)| + |conjR δ| := by
          have := abs_add_le (∑ t ∈ lo, conjR ((c t : ℤ√2) * lamZ ^ x t)) (-conjR δ)
          rwa [abs_neg, ← sub_eq_add_neg] at this
      _ ≤ ∑ t ∈ lo, |(c t : ℝ)| * lam⁻¹ ^ a + C := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          rw [map_mul, abs_mul, abs_conjR_lamZ_pow, map_intCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_lam_inv (hlo t ht))
            (abs_nonneg _)
      _ = (∑ t ∈ lo, |(c t : ℝ)|) * lam⁻¹ ^ a + C := by rw [Finset.sum_mul]
      _ ≤ K * lam⁻¹ ^ a + C * lam⁻¹ ^ a := by
          have := mul_le_mul_of_nonneg_right hKlo (le_trans zero_le_one hμ)
          nlinarith
      _ = (K + C) * lam⁻¹ ^ a := by ring
  have h3 := one_le_abs_toR_mul_abs_conjR hP0
  have hpow : lam ^ b * lam⁻¹ ^ a = lam ^ (b - a) := by
    have : lam ^ b = lam ^ (b - a) * lam ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ lam_pos.ne', one_pow, mul_one]
  have h4 : |toR P| * |conjR P| ≤ K * (K + C) * lam ^ (b - a) := by
    calc |toR P| * |conjR P| ≤ (K * lam ^ b) * ((K + C) * lam⁻¹ ^ a) :=
          mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg hK0 (lam_pow_pos _).le)
      _ = K * (K + C) * (lam ^ b * lam⁻¹ ^ a) := by ring
      _ = K * (K + C) * lam ^ (b - a) := by rw [hpow]
  linarith

/-- The bound `G₀ = log(s2^D(s2^D + C)) / log(1/λ)` of Lemma 9.22.10, without the factor `d²`. -/
noncomputable def clusterBound (s D : ℕ) (C : ℝ) : ℝ :=
  Real.log ((s : ℝ) * 2 ^ D * ((s : ℝ) * 2 ^ D + C)) / Real.log lam⁻¹

/-- **Lemma 9.22.10, part 1 (cluster lemma).** Let `x₀ ≤ ⋯ ≤ x_{s-1}` be natural numbers, let
`|cₜ| ≤ 2^D`, and let `∑ₜ cₜ λ^{xₜ} = δ ∈ ℤ√2` with `|δ'| ≤ C`. If the gap `x_{q+1} - x_q` exceeds
`G₀`, then the terms up to `q` sum to `δ` and the others sum to `0`. The indices run from `0` to
`s - 1`. -/
theorem cluster_lemma {s D : ℕ} {C : ℝ} (x : ℕ → ℕ) (c : ℕ → ℤ) (δ : ℤ√2)
    (hx : MonotoneOn x (Set.Iio s)) (hc : ∀ t < s, |c t| ≤ 2 ^ D) (hC : |conjR δ| ≤ C)
    (hsum : ∑ t ∈ Finset.range s, (c t : ℤ√2) * lamZ ^ x t = δ) {q : ℕ} (hq : q + 1 < s)
    (hgap : clusterBound s D C < (x (q + 1) : ℝ) - x q) :
    ∑ t ∈ Finset.range (q + 1), (c t : ℤ√2) * lamZ ^ x t = δ ∧
      ∑ t ∈ Finset.Ico (q + 1) s, (c t : ℤ√2) * lamZ ^ x t = 0 := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun t => (c t : ℤ√2) * lamZ ^ x t) hq.le
  have hab : x q ≤ x (q + 1) :=
    hx (show q ∈ Set.Iio s by simp only [mem_Iio]; omega)
      (show q + 1 ∈ Set.Iio s by simpa using hq) (Nat.le_succ q)
  set K : ℝ := (s : ℝ) * 2 ^ D with hK
  have hc' : ∀ t < s, |(c t : ℝ)| ≤ 2 ^ D := fun t ht => by exact_mod_cast hc t ht
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hC
  have hKlo : ∑ t ∈ Finset.range (q + 1), |(c t : ℝ)| ≤ K := by
    calc ∑ t ∈ Finset.range (q + 1), |(c t : ℝ)| ≤ ∑ t ∈ Finset.range (q + 1), (2 : ℝ) ^ D :=
          Finset.sum_le_sum fun t ht => hc' t (by simp only [Finset.mem_range] at ht; omega)
      _ = (q + 1 : ℕ) * 2 ^ D := by simp
      _ ≤ K := by
          rw [hK]
          gcongr
  have hKhi : ∑ t ∈ Finset.Ico (q + 1) s, |(c t : ℝ)| ≤ K := by
    calc ∑ t ∈ Finset.Ico (q + 1) s, |(c t : ℝ)| ≤ ∑ t ∈ Finset.Ico (q + 1) s, (2 : ℝ) ^ D :=
          Finset.sum_le_sum fun t ht => hc' t (Finset.mem_Ico.1 ht).2
      _ = (s - (q + 1) : ℕ) * 2 ^ D := by simp
      _ ≤ K := by
          rw [hK]
          gcongr
          exact_mod_cast Nat.sub_le _ _
  have hs1 : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
  have hK1 : 1 ≤ K := by
    rw [hK]
    have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
    nlinarith
  have hM : 0 < K * (K + C) := by positivity
  have hsmall : K * (K + C) * lam ^ (x (q + 1) - x q) < 1 := by
    have hl : 0 < Real.log lam⁻¹ := Real.log_pos one_lt_lam_inv
    have hg : clusterBound s D C < ((x (q + 1) - x q : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab]
      exact hgap
    rw [clusterBound, div_lt_iff₀ hl, ← Real.log_pow] at hg
    have h2 : K * (K + C) < lam⁻¹ ^ (x (q + 1) - x q) :=
      (Real.log_lt_log_iff hM (pow_pos (inv_pos.2 lam_pos) _)).1 hg
    have h3 : lam⁻¹ ^ (x (q + 1) - x q) * lam ^ (x (q + 1) - x q) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ lam_pos.ne', one_pow]
    have h4 := mul_lt_mul_of_pos_right h2 (lam_pow_pos (x (q + 1) - x q))
    linarith
  have hlow := cluster_core (Finset.range (q + 1)) (Finset.Ico (q + 1) s) c x δ
    (a := x q) (b := x (q + 1))
    (fun t ht => hx (show t ∈ Set.Iio s by simp only [Finset.mem_range] at ht; simp only [mem_Iio]; omega)
      (show q ∈ Set.Iio s by simp only [mem_Iio]; omega)
      (by simp only [Finset.mem_range] at ht; omega))
    (fun t ht => hx (show q + 1 ∈ Set.Iio s by simpa using hq)
      (show t ∈ Set.Iio s by simpa using (Finset.mem_Ico.1 ht).2) (Finset.mem_Ico.1 ht).1)
    hab hKlo hKhi hC hsmall (by rw [hsplit, hsum])
  refine ⟨hlow, ?_⟩
  have := hsplit
  rw [hlow, hsum] at this
  linear_combination this

/-- **Lemma 9.22.10, part 2, the sums over the blocks.** The terms strictly between two cuts sum
to `0`. With part 1, the lowest block sums to `δ` and the last block sums to `0`. -/
theorem cluster_block_sum {s D : ℕ} {C : ℝ} (x : ℕ → ℕ) (c : ℕ → ℤ) (δ : ℤ√2)
    (hx : MonotoneOn x (Set.Iio s)) (hc : ∀ t < s, |c t| ≤ 2 ^ D) (hC : |conjR δ| ≤ C)
    (hsum : ∑ t ∈ Finset.range s, (c t : ℤ√2) * lamZ ^ x t = δ) {q q' : ℕ} (hqq : q ≤ q')
    (hq' : q' + 1 < s) (hgap : clusterBound s D C < (x (q + 1) : ℝ) - x q)
    (hgap' : clusterBound s D C < (x (q' + 1) : ℝ) - x q') :
    ∑ t ∈ Finset.Ico (q + 1) (q' + 1), (c t : ℤ√2) * lamZ ^ x t = 0 := by
  have h1 := (cluster_lemma x c δ hx hc hC hsum (by omega) hgap).1
  have h2 := (cluster_lemma x c δ hx hc hC hsum hq' hgap').1
  have h3 := Finset.sum_range_add_sum_Ico (fun t => (c t : ℤ√2) * lamZ ^ x t)
    (by omega : q + 1 ≤ q' + 1)
  rw [h1, h2] at h3
  linear_combination h3

/-- **Lemma 9.22.10, part 2, the span of a block.** If no gap between the indices `i` and `j`
exceeds `G`, then `x_j - x_i ≤ (j - i)G`. -/
theorem cluster_block_span (x : ℕ → ℕ) (G : ℝ) {i j : ℕ} (hij : i ≤ j)
    (h : ∀ q, i ≤ q → q < j → (x (q + 1) : ℝ) - x q ≤ G) :
    (x j : ℝ) - x i ≤ ((j - i : ℕ) : ℝ) * G := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih fun q hq hqj => h q hq (by omega)
    have h2 := h j hij (by omega)
    rw [show j + 1 - i = (j - i) + 1 by omega]
    push_cast
    linarith

/-- **Lemma 9.22.10, part 2, the bound `(s - 1)G₀`.** A block inside the indices below `s` has span
at most `(s - 1)G`. -/
theorem cluster_block_span_le (x : ℕ → ℕ) {G : ℝ} (hG : 0 ≤ G) {s i j : ℕ} (hij : i ≤ j)
    (hj : j < s) (h : ∀ q, i ≤ q → q < j → (x (q + 1) : ℝ) - x q ≤ G) :
    (x j : ℝ) - x i ≤ ((s - 1 : ℕ) : ℝ) * G := by
  refine (cluster_block_span x G hij h).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - i ≤ s - 1)) hG

/-! ### Hahn series: support subfields -/

section Hahn

variable {k : Type*} [Field k]

theorem support_one_subset : (1 : HahnSeries ℝ k).support ⊆ {0} := by
  intro g hg
  by_contra h
  rw [Set.mem_singleton_iff] at h
  simp [h] at hg

theorem order_mem_support {x : HahnSeries ℝ k} (hx : x ≠ 0) : x.order ∈ x.support :=
  (mem_support _ _).2 fun h => hx (coeff_order_eq_zero.1 h)

theorem coeff_eq_zero_of_lt_order_of_ne {x : HahnSeries ℝ k} (hx : x ≠ 0) {g : ℝ}
    (hg : g < x.order) : x.coeff g = 0 :=
  coeff_eq_zero_of_lt_orderTop (by rw [← order_eq_orderTop_of_ne_zero hx]; exact_mod_cast hg)

theorem support_pow_subset (z : HahnSeries ℝ k) : ∀ n, (z ^ n).support ⊆ sumPow z.support n
  | 0 => by
    rw [pow_zero]
    exact support_one_subset
  | n + 1 => by
    rw [pow_succ]
    exact support_mul_subset.trans (Set.add_subset_add (support_pow_subset z n) le_rfl)

theorem pos_of_mem_support {z : HahnSeries ℝ k} (hz : 0 < z.orderTop) {g : ℝ}
    (hg : g ∈ z.support) : 0 < g := by
  have := orderTop_le_of_coeff_ne_zero ((mem_support _ _).1 hg)
  exact_mod_cast hz.trans_le this

/-- The support of an inverse, through the geometric series (proof of Lemma 9.21.6). -/
theorem support_inv_subset {x : HahnSeries ℝ k} (hx : x ≠ 0) :
    x⁻¹.support ⊆ {-x.order} + ⋃ m, sumPow (({-x.order} + x.support) ∩ Ioi 0) m := by
  have hpos : 0 < (1 - single (-x.order) (x.leadingCoeff)⁻¹ * x).orderTop :=
    unit_aux x (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hx)) _ (neg_add_cancel x.order)
  have h := SummableFamily.one_sub_self_mul_hsum_powers hpos
  rw [sub_sub_cancel] at h
  have hinv : x⁻¹ = single (-x.order) (x.leadingCoeff)⁻¹ *
      (SummableFamily.powers (1 - single (-x.order) (x.leadingCoeff)⁻¹ * x)).hsum := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, mul_comm x, h]
  have hzs : (1 - single (-x.order) (x.leadingCoeff)⁻¹ * x).support ⊆
      ({-x.order} + x.support) ∩ Ioi 0 := by
    intro g hg
    refine ⟨?_, pos_of_mem_support hpos hg⟩
    rcases support_sub_subset _ _ hg with h1 | h1
    · have h2 := pos_of_mem_support hpos hg
      rw [show g = 0 from support_one_subset h1] at h2
      exact absurd h2 (lt_irrefl 0)
    · exact Set.add_subset_add support_single_subset le_rfl (support_mul_subset h1)
  rw [hinv]
  refine support_mul_subset.trans (Set.add_subset_add support_single_subset ?_)
  refine SummableFamily.support_hsum_subset.trans (Set.iUnion_mono fun n => ?_)
  rw [SummableFamily.powers_of_orderTop_pos hpos]
  exact (support_pow_subset _ n).trans (sumPow_mono hzs n)

namespace IsSupportClass

variable {P : Set ℝ → Prop}

theorem inv (hP : IsSupportClass P) {x : HahnSeries ℝ k} (hx : P x.support) :
    P x⁻¹.support := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, support_zero]
    exact hP.empty
  have hg := hP.neg_single (order_mem_support h0) hx
  have h1 : P ({-x.order} + x.support) := hP.add (isPWO_singleton _) x.isPWO_support hg hx
  have hS : (({-x.order} + x.support) ∩ Ioi 0).IsPWO :=
    ((isPWO_singleton _).add x.isPWO_support).mono Set.inter_subset_left
  have h2 := hP.iUnion_sumPow hS Set.inter_subset_right (hP.mono Set.inter_subset_left h1)
  exact hP.mono (support_inv_subset h0)
    (hP.add (isPWO_singleton _) (isPWO_iUnion_sumPow hS Set.inter_subset_right) hg h2)

/-- The subfield of the Hahn series whose support lies in the class `P`. -/
def subfield (hP : IsSupportClass P) (k : Type*) [Field k] : Subfield (HahnSeries ℝ k) where
  carrier := {x | P x.support}
  mul_mem' {x y} hx hy :=
    hP.mono support_mul_subset (hP.add x.isPWO_support y.isPWO_support hx hy)
  one_mem' := hP.mono support_one_subset hP.zero
  add_mem' {x y} hx hy := hP.mono (support_add_subset x y) (hP.union hx hy)
  zero_mem' := by
    show P (0 : HahnSeries ℝ k).support
    rw [support_zero]
    exact hP.empty
  neg_mem' {x} hx := by
    show P (-x).support
    rw [support_neg]
    exact hx
  inv_mem' x hx := hP.inv hx

theorem mem_subfield (hP : IsSupportClass P) {x : HahnSeries ℝ k} :
    x ∈ hP.subfield k ↔ P x.support := Iff.rfl

end IsSupportClass

/-- `e` lies in the closure of `F`: for each real `R` some `b ∈ F` has `ν(e - b) > R`. -/
def IsInClosure (F : Subfield (HahnSeries ℝ k)) (e : HahnSeries ℝ k) : Prop :=
  ∀ R : ℝ, ∃ b ∈ F, (R : WithTop ℝ) < (e - b).orderTop

theorem isInClosure_of_mem {F : Subfield (HahnSeries ℝ k)} {e : HahnSeries ℝ k} (he : e ∈ F) :
    IsInClosure F e := fun R => ⟨e, he, by simp⟩

theorem coeff_eq_of_lt_orderTop_sub {e b : HahnSeries ℝ k} {R : ℝ}
    (h : (R : WithTop ℝ) < (e - b).orderTop) {g : ℝ} (hg : g < R) : e.coeff g = b.coeff g := by
  have := coeff_eq_zero_of_lt_orderTop (lt_trans (WithTop.coe_lt_coe.2 hg) h)
  rw [coeff_sub] at this
  exact sub_eq_zero.1 this

/-- An element of the closure of a subfield of supports in the class `P` has its support in `P`.
This is the last step of the proof of Lemma 9.21.6, and Lemma 9.23.16, part 2. -/
theorem IsSupportClass.of_isInClosure {P : Set ℝ → Prop} (hP : IsSupportClass P)
    {F : Subfield (HahnSeries ℝ k)} (hF : F ≤ hP.subfield k) {e : HahnSeries ℝ k}
    (he : IsInClosure F e) : P e.support := by
  refine hP.of_inter_Iio fun R => ?_
  obtain ⟨b, hb, hR⟩ := he R
  refine ⟨b.support, hF hb, ?_⟩
  rintro g ⟨hg, hgR⟩
  rw [mem_support] at hg ⊢
  rwa [← coeff_eq_of_lt_orderTop_sub hR hgR]

/-! ### The fields `H_Δ`, `K_Δ`, `B_Δ` and the element `Y` -/

variable (k) in
/-- The Hahn field `H_Δ = k((u^Δ))`: the series with support in `Δ`. -/
noncomputable def HD (Δ : AddSubgroup ℝ) : Subfield (HahnSeries ℝ k) :=
  (isSupportClass_subset Δ).subfield k

variable (k) in
/-- The series with only finitely many support points below each bound. -/
noncomputable def LF : Subfield (HahnSeries ℝ k) := isSupportClass_locFin.subfield k

variable (k) in
/-- The series with a good support (proof of Lemma 9.21.6). -/
noncomputable def goodSub (Γ : AddSubgroup ℝ) : Subfield (HahnSeries ℝ k) :=
  (isSupportClass_good Γ).subfield k

theorem mem_HD {Δ : AddSubgroup ℝ} {x : HahnSeries ℝ k} : x ∈ HD k Δ ↔ x.support ⊆ Δ := Iff.rfl

variable (k) in
/-- The field `K_Δ = k(u^g : g ∈ Δ)`. -/
noncomputable def KD (Δ : AddSubgroup ℝ) : Subfield (HahnSeries ℝ k) :=
  Subfield.closure (Set.range (C : k →+* HahnSeries ℝ k) ∪
    (fun g => single g (1 : k)) '' (Δ : Set ℝ))

theorem C_mem_KD {Δ : AddSubgroup ℝ} (a : k) : C a ∈ KD k Δ :=
  Subfield.subset_closure (Or.inl ⟨a, rfl⟩)

theorem single_one_mem_KD {Δ : AddSubgroup ℝ} {g : ℝ} (hg : g ∈ Δ) : single g (1 : k) ∈ KD k Δ :=
  Subfield.subset_closure (Or.inr ⟨g, hg, rfl⟩)

theorem single_mem_KD {Δ : AddSubgroup ℝ} {g : ℝ} (hg : g ∈ Δ) (a : k) : single g a ∈ KD k Δ := by
  have : single g a = C a * single g (1 : k) := by
    rw [C_apply, single_mul_single, zero_add, mul_one]
  rw [this]
  exact mul_mem (C_mem_KD a) (single_one_mem_KD hg)

theorem KD_le_subfield {P : Set ℝ → Prop} (hP : IsSupportClass P) (Δ : AddSubgroup ℝ)
    (hΔ : ∀ g ∈ Δ, P {g}) : KD k Δ ≤ hP.subfield k := by
  rw [KD, Subfield.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact hP.mono (by rw [C_apply]; exact support_single_subset) hP.zero
  · exact hP.mono support_single_subset (hΔ g hg)

theorem KD_le_HD (Δ : AddSubgroup ℝ) : KD k Δ ≤ HD k Δ :=
  KD_le_subfield _ Δ fun _ hg => Set.singleton_subset_iff.2 hg

/-- **Lemma 9.23.16, part 1.** Each element of `K_Δ` has only finitely many support points below
each real bound. This holds for every subgroup `Δ`. -/
theorem KD_le_LF (Δ : AddSubgroup ℝ) : KD k Δ ≤ LF k :=
  KD_le_subfield _ Δ fun g _ _ => (Set.finite_singleton g).inter_of_left _

theorem isLocFin_support_of_mem_KD {Δ : AddSubgroup ℝ} {x : HahnSeries ℝ k} (hx : x ∈ KD k Δ) :
    IsLocFin x.support :=
  KD_le_LF Δ hx

/-- **Lemma 9.23.16, part 2, the first claim.** An element of the closure of `K_Δ` agrees below
each real bound with an element of `K_Δ`. -/
theorem eqOn_lt_of_isInClosure_KD {Δ : AddSubgroup ℝ} {e : HahnSeries ℝ k}
    (he : IsInClosure (KD k Δ) e) (R : ℝ) :
    ∃ b ∈ KD k Δ, ∀ g < R, e.coeff g = b.coeff g := by
  obtain ⟨b, hb, hR⟩ := he R
  exact ⟨b, hb, fun g hg => coeff_eq_of_lt_orderTop_sub hR hg⟩

/-- **Lemma 9.23.16, part 2, the second claim.** An element of the closure of `K_Δ` has only
finitely many support points below each bound. -/
theorem isLocFin_support_of_isInClosure_KD {Δ : AddSubgroup ℝ} {e : HahnSeries ℝ k}
    (he : IsInClosure (KD k Δ) e) : IsLocFin e.support :=
  isSupportClass_locFin.of_isInClosure (KD_le_LF Δ) he

theorem KD_le_goodSub (Γ : AddSubgroup ℝ) : KD k Γ ≤ goodSub k Γ :=
  KD_le_subfield _ Γ fun g hg => ⟨Set.singleton_subset_iff.2 hg, fun α hα =>
    absurd hα (not_isLeftAcc_of_finite (Set.finite_singleton g) α)⟩

/-- The support `{-λⁿ : n ≥ 1}` of `Y`. -/
def ySupp : Set ℝ := Set.range fun n : ℕ => -lam ^ (n + 1)

theorem ySupp_monotone : Monotone fun n : ℕ => -lam ^ (n + 1) :=
  fun _ _ h => neg_le_neg (lam_pow_le_lam_pow (by omega))

theorem isPWO_ySupp : ySupp.IsPWO := by
  rw [ySupp, ← Set.image_univ]
  exact (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone ySupp_monotone

variable (k) in
/-- The element `Y = u₁⁻¹w = ∑_{n ≥ 1} u^{-λⁿ}` of Sections 9.22 and 9.23. -/
noncomputable def Y : HahnSeries ℝ k where
  coeff := ySupp.indicator fun _ => (1 : k)
  isPWO_support' := isPWO_ySupp.mono Set.support_indicator_subset

theorem coeff_Y (g : ℝ) : (Y k).coeff g = ySupp.indicator (fun _ => (1 : k)) g := rfl

theorem support_Y : (Y k).support = ySupp := by
  ext g
  rw [mem_support, coeff_Y]
  by_cases h : g ∈ ySupp <;> simp [h]

/-- `ν(Y) = -λ`. -/
theorem orderTop_Y : (Y k).orderTop = ((-lam : ℝ) : WithTop ℝ) := by
  apply orderTop_eq_of_le
  · rw [support_Y]
    exact ⟨0, by simp⟩
  · rw [support_Y]
    rintro _ ⟨n, rfl⟩
    exact neg_le_neg (by simpa using lam_pow_le_lam_pow (Nat.succ_pos n))

theorem ySupp_subset_gamma0 : ySupp ⊆ (Gamma0 : Set ℝ) := by
  rintro _ ⟨n, rfl⟩
  exact Gamma0.neg_mem (lam_pow_mem_gamma0 _)

theorem ySupp_inter_Iio_finite {α : ℝ} (hα : α < 0) : (ySupp ∩ Iio α).Finite := by
  obtain ⟨K, hK⟩ := exists_lam_pow_lt (show 0 < -α by linarith)
  refine ((Set.finite_lt_nat K).image fun n : ℕ => -lam ^ (n + 1)).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  by_contra h
  simp only [Set.mem_ofPred_eq, not_lt] at h
  have := hK (n + 1) (by omega)
  simp only [mem_Iio] at hn
  linarith

/-- The support of `Y` has the single accumulation point `0`. -/
theorem isGood_ySupp {Γ : AddSubgroup ℝ} (hΓ : Gamma0 ≤ Γ) : IsGood Γ ySupp := by
  refine ⟨ySupp_subset_gamma0.trans hΓ, fun α hα => ?_⟩
  rcases lt_trichotomy α 0 with h | rfl | h
  · exact absurd (fun ε hε => by
      obtain ⟨z, hz, h1, h2⟩ := hα ε hε
      exact ⟨z, ⟨hz, h2⟩, h1, h2⟩ : IsLeftAcc (ySupp ∩ Iio α) α)
      (not_isLeftAcc_of_finite (ySupp_inter_Iio_finite h) α)
  · exact Γ.zero_mem
  · obtain ⟨z, ⟨n, rfl⟩, h1, _⟩ := hα α h
    have := lam_pow_pos (n + 1)
    linarith

variable (k) in
/-- The field `B_Δ = K_Δ(Y)`. -/
noncomputable def BD (Δ : AddSubgroup ℝ) : Subfield (HahnSeries ℝ k) :=
  Subfield.closure (insert (Y k) (KD k Δ : Set (HahnSeries ℝ k)))

variable (k) in
/-- The ring `K_Δ[Y]`. -/
noncomputable def polyD (Δ : AddSubgroup ℝ) : Subring (HahnSeries ℝ k) :=
  Subring.closure (insert (Y k) (KD k Δ : Set (HahnSeries ℝ k)))

theorem Y_mem_BD (Δ : AddSubgroup ℝ) : Y k ∈ BD k Δ :=
  Subfield.subset_closure (Set.mem_insert _ _)

theorem KD_le_BD (Δ : AddSubgroup ℝ) : KD k Δ ≤ BD k Δ :=
  fun _ hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)

theorem Y_mem_polyD (Δ : AddSubgroup ℝ) : Y k ∈ polyD k Δ :=
  Subring.subset_closure (Set.mem_insert _ _)

theorem mem_polyD_of_mem_KD {Δ : AddSubgroup ℝ} {x : HahnSeries ℝ k} (hx : x ∈ KD k Δ) :
    x ∈ polyD k Δ :=
  Subring.subset_closure (Set.mem_insert_of_mem _ hx)

theorem mem_BD_of_mem_polyD {Δ : AddSubgroup ℝ} {x : HahnSeries ℝ k} (hx : x ∈ polyD k Δ) :
    x ∈ BD k Δ :=
  Subfield.subring_closure_le _ hx

theorem BD_le_subfield {P : Set ℝ → Prop} (hP : IsSupportClass P) {Δ : AddSubgroup ℝ}
    (hK : KD k Δ ≤ hP.subfield k) (hY : P (Y k).support) : BD k Δ ≤ hP.subfield k := by
  rw [BD, Subfield.closure_le]
  exact Set.insert_subset hY hK

theorem BD_le_HD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : BD k Δ ≤ HD k Δ :=
  BD_le_subfield _ (KD_le_HD Δ) (by
    show (Y k).support ⊆ Δ
    rw [support_Y]
    exact ySupp_subset_gamma0.trans hΔ)

theorem BD_le_goodSub {Γ : AddSubgroup ℝ} (hΓ : Gamma0 ≤ Γ) : BD k Γ ≤ goodSub k Γ :=
  BD_le_subfield _ (KD_le_goodSub Γ) (by
    show IsGood Γ (Y k).support
    rw [support_Y]
    exact isGood_ySupp hΓ)

/-- **Lemma 9.21.6, for `B_Γ`.** Each element of `B_Γ` has a good support. -/
theorem isGood_support_of_mem_BD {Γ : AddSubgroup ℝ} (hΓ : Gamma0 ≤ Γ) {b : HahnSeries ℝ k}
    (hb : b ∈ BD k Γ) : IsGood Γ b.support :=
  BD_le_goodSub hΓ hb

/-- **Lemma 9.21.6, for the closure of `B_Γ`.** Each element of the closure of `B_Γ` has a good
support. -/
theorem isGood_support_of_isInClosure_BD {Γ : AddSubgroup ℝ} (hΓ : Gamma0 ≤ Γ)
    {e : HahnSeries ℝ k} (he : IsInClosure (BD k Γ) e) : IsGood Γ e.support :=
  (isSupportClass_good Γ).of_isInClosure (BD_le_goodSub hΓ) he

/-- **Lemma 9.21.6.** Each accumulation point of the support of an element of the closure of
`B_Γ` lies in `Γ`. -/
theorem isAccPt_mem_of_isInClosure_BD {Γ : AddSubgroup ℝ} (hΓ : Gamma0 ≤ Γ)
    {e : HahnSeries ℝ k} (he : IsInClosure (BD k Γ) e) {α : ℝ} (hα : IsAccPt e.support α) :
    α ∈ Γ :=
  (isGood_support_of_isInClosure_BD hΓ he).2 α hα.isLeftAcc

/-! ### The Artin-Schreier map `φ(x) = x² + x` -/

/-- The Artin-Schreier map `φ(x) = x² + x` of the handbook. -/
noncomputable def phi (x : HahnSeries ℝ k) : HahnSeries ℝ k := x ^ 2 + x

theorem phi_mem {F : Subfield (HahnSeries ℝ k)} {x : HahnSeries ℝ k} (hx : x ∈ F) : phi x ∈ F :=
  add_mem (pow_mem hx 2) hx


theorem two_eq_zero_hahn [CharP k 2] : (2 : HahnSeries ℝ k) = 0 := by
  have h : (2 : HahnSeries ℝ k) = C (2 : k) := by rw [map_ofNat]
  rw [h, CharTwo.two_eq_zero (R := k), map_zero]

theorem phi_add [CharP k 2] (x y : HahnSeries ℝ k) : phi (x + y) = phi x + phi y := by
  unfold phi
  linear_combination (x * y) * two_eq_zero_hahn (k := k)

theorem phi_sub [CharP k 2] (x y : HahnSeries ℝ k) : phi (x - y) = phi x - phi y := by
  unfold phi
  linear_combination (y ^ 2 - x * y) * two_eq_zero_hahn (k := k)

/-- In characteristic `2`, the coefficient of `x²` at `g` is the square of the coefficient of `x`
at `g/2`. -/
theorem coeff_sq [CharP k 2] (x : HahnSeries ℝ k) (g : ℝ) : (x ^ 2).coeff g = x.coeff (g / 2) ^ 2 := by
  rw [sq, sq, coeff_mul,
    ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℝ × ℝ => p.1 = p.2)]
  have h1 : ∑ p ∈ (Finset.antidiagonal x.isPWO_support x.isPWO_support g).filter
      (fun p : ℝ × ℝ => ¬p.1 = p.2), x.coeff p.1 * x.coeff p.2 = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (x.coeff p.2), ← two_mul, CharTwo.two_eq_zero (R := k), zero_mul]
    · intro p hp _ h
      rw [Finset.mem_filter] at hp
      have := congrArg Prod.fst h
      simp only [Prod.fst_swap] at this
      exact hp.2 this.symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, by rw [add_comm]; exact hp.1.2.2⟩, fun h => hp.2 h.symm⟩
    · intro p _
      exact Prod.swap_swap p
  have h2 : ∑ p ∈ (Finset.antidiagonal x.isPWO_support x.isPWO_support g).filter
      (fun p : ℝ × ℝ => p.1 = p.2), x.coeff p.1 * x.coeff p.2 =
      x.coeff (g / 2) * x.coeff (g / 2) := by
    rw [Finset.sum_eq_single (g / 2, g / 2)]
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      obtain ⟨⟨_, _, h⟩, he⟩ := hp
      exact absurd (Prod.ext (show p.1 = g / 2 by linarith) (show p.2 = g / 2 by linarith)) hne
    · intro hn
      by_contra hc
      apply hn
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, mem_support]
      exact ⟨⟨left_ne_zero_of_mul hc, left_ne_zero_of_mul hc, by ring⟩, trivial⟩
  rw [h1, h2, add_zero]

theorem mem_support_sq [CharP k 2] {x : HahnSeries ℝ k} {g : ℝ} :
    g ∈ (x ^ 2).support ↔ g / 2 ∈ x.support := by
  rw [mem_support, mem_support, coeff_sq]
  exact pow_ne_zero_iff two_ne_zero

theorem support_sq [CharP k 2] (x : HahnSeries ℝ k) : (x ^ 2).support = (fun g => 2 * g) '' x.support := by
  ext g
  rw [mem_support_sq]
  constructor
  · intro h
    exact ⟨g / 2, h, by ring⟩
  · rintro ⟨h, hh, rfl⟩
    rwa [show 2 * h / 2 = h by ring]

/-- The support of `φ(x)` lies in `2 supp(x) ∪ supp(x)`. -/
theorem support_phi_subset [CharP k 2] (x : HahnSeries ℝ k) :
    (phi x).support ⊆ (fun g => 2 * g) '' x.support ∪ x.support := by
  rw [← support_sq]
  exact support_add_subset _ _

theorem coeff_phi [CharP k 2] (x : HahnSeries ℝ k) (g : ℝ) :
    (phi x).coeff g = x.coeff (g / 2) ^ 2 + x.coeff g := by
  rw [phi, coeff_add, coeff_sq]

/-- If `ν(x) < 0`, then `ν(φ(x)) = 2ν(x)`. -/
theorem orderTop_phi_of_neg [CharP k 2] {x : HahnSeries ℝ k} (hx : x ≠ 0) (h : x.order < 0) :
    (phi x).orderTop = ((2 * x.order : ℝ) : WithTop ℝ) := by
  apply orderTop_eq_of_le
  · rw [mem_support, coeff_phi, show 2 * x.order / 2 = x.order by ring,
      coeff_eq_zero_of_lt_order_of_ne hx (by linarith : 2 * x.order < x.order), add_zero]
    exact pow_ne_zero 2 fun h0 => hx (coeff_order_eq_zero.1 h0)
  · intro g' hg'
    by_contra hlt
    push_neg at hlt
    rw [mem_support, coeff_phi, coeff_eq_zero_of_lt_order_of_ne hx (by linarith : g' / 2 < x.order),
      coeff_eq_zero_of_lt_order_of_ne hx (by linarith : g' < x.order)] at hg'
    simp at hg'

/-- The summable family `(o^{2^j})_{j ≥ 0}` for `ν(o) > 0`. -/
noncomputable def twoPowFamily (o : HahnSeries ℝ k) (ho : 0 < o.orderTop) :
    SummableFamily ℝ k ℕ where
  toFun j := o ^ (2 ^ j)
  isPWO_iUnion_support' :=
    (SummableFamily.isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp ho.le)).mono
      (Set.iUnion_subset fun j => Set.subset_iUnion (fun n => (o ^ n).support) (2 ^ j))
  finite_co_support' g :=
    ((SummableFamily.pow_finite_co_support ho g).preimage
      (Nat.pow_right_injective le_rfl).injOn).subset fun _ hj => hj

theorem twoPowFamily_apply (o : HahnSeries ℝ k) (ho : 0 < o.orderTop) (j : ℕ) :
    twoPowFamily o ho j = o ^ (2 ^ j) := rfl

/-- `y = ∑_j o^{2^j}` solves `φ(y) = o` (proof of Theorem 9.31.6). -/
theorem phi_hsum_twoPowFamily [CharP k 2] (o : HahnSeries ℝ k) (ho : 0 < o.orderTop) :
    phi (twoPowFamily o ho).hsum = o := by
  ext g
  have hA := (twoPowFamily o ho).finite_co_support g
  have hB := (twoPowFamily o ho).finite_co_support (g / 2)
  obtain ⟨N, hN⟩ := (hA.union hB).bddAbove
  have e1 : (twoPowFamily o ho).hsum.coeff g =
      ∑ j ∈ Finset.range (N + 1 + 1), (twoPowFamily o ho j).coeff g := by
    refine SummableFamily.coeff_hsum_eq_sum_of_subset fun j hj => ?_
    have := hN (Or.inl hj)
    simp only [Finset.coe_range, mem_Iio]
    omega
  have e2 : (twoPowFamily o ho).hsum.coeff (g / 2) =
      ∑ j ∈ Finset.range (N + 1), (twoPowFamily o ho j).coeff (g / 2) := by
    refine SummableFamily.coeff_hsum_eq_sum_of_subset fun j hj => ?_
    have := hN (Or.inr hj)
    simp only [Finset.coe_range, mem_Iio]
    omega
  have e3 : ∀ j, (twoPowFamily o ho j).coeff (g / 2) ^ 2 = (twoPowFamily o ho (j + 1)).coeff g := by
    intro j
    rw [twoPowFamily_apply, twoPowFamily_apply, ← coeff_sq, ← pow_mul, pow_succ]
  rw [coeff_phi, e2, sum_pow_char, e1, Finset.sum_range_succ' _ (N + 1)]
  simp_rw [e3]
  rw [← add_assoc, ← two_mul, CharTwo.two_eq_zero (R := k), zero_mul, zero_add,
    twoPowFamily_apply, pow_zero, pow_one]

/-- **The fact at the start of the proof of Theorem 9.31.6.** If `o ∈ H_Δ` and `ν(o) > 0`, then
`o ∈ φ(H_Δ)`. -/
theorem exists_phi_eq_of_orderTop_pos [CharP k 2] {Δ : AddSubgroup ℝ} {o : HahnSeries ℝ k}
    (hoΔ : o ∈ HD k Δ) (ho : 0 < o.orderTop) : ∃ y ∈ HD k Δ, phi y = o := by
  refine ⟨(twoPowFamily o ho).hsum, ?_, phi_hsum_twoPowFamily o ho⟩
  rw [mem_HD]
  refine SummableFamily.support_hsum_subset.trans (Set.iUnion_subset fun j => ?_)
  rw [twoPowFamily_apply, ← mem_HD]
  exact pow_mem hoΔ _

theorem orderTop_sub_C_pos {o : HahnSeries ℝ k} (ho : 0 ≤ o.orderTop) :
    0 < (o - C (o.coeff 0)).orderTop := by
  have hc : ∀ g : ℝ, g ≤ 0 → (o - C (o.coeff 0)).coeff g = 0 := by
    intro g hg
    rw [coeff_sub, C_apply, coeff_single]
    rcases hg.lt_or_eq with hlt | rfl
    · simp only [hlt.ne, ↓reduceIte, sub_zero]
      exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hlt) ho)
    · simp
  by_contra hle
  push_neg at hle
  have hz : o - C (o.coeff 0) ≠ 0 := by
    intro h
    rw [h, orderTop_zero] at hle
    simp at hle
  rw [← order_eq_orderTop_of_ne_zero hz] at hle
  exact hz (coeff_order_eq_zero.1 (hc _ (by exact_mod_cast hle)))

/-- **The inclusion `O_{B_Δ} ⊆ φ(H_Δ)` of the proof of Theorem 9.31.6.** For `k` algebraically
closed, each `o ∈ H_Δ` with `ν(o) ≥ 0` lies in `φ(H_Δ)`. -/
theorem exists_phi_eq_of_orderTop_nonneg [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    {o : HahnSeries ℝ k} (hoΔ : o ∈ HD k Δ) (ho : 0 ≤ o.orderTop) :
    ∃ y ∈ HD k Δ, phi y = o := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (o.coeff 0) : Polynomial k).degree =
      2 := by
    compute_degree!
  obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (o.coeff 0) : Polynomial k)
    (by rw [hdeg]; exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0))
  have hx0' : x0 ^ 2 + x0 = o.coeff 0 := by
    have := hx0.eq_zero
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  have hC : ∀ a : k, C a ∈ HD k Δ := fun a => KD_le_HD Δ (C_mem_KD a)
  obtain ⟨y, hy, hphi⟩ :=
    exists_phi_eq_of_orderTop_pos (sub_mem hoΔ (hC _)) (orderTop_sub_C_pos ho)
  refine ⟨C x0 + y, add_mem (hC x0) hy, ?_⟩
  rw [phi_add, hphi, phi, ← map_pow, ← map_add, hx0']
  ring

/-! ### Lemma 9.31.5: the polynomials are dense in `B_Δ` -/

/-- The identity `c - P_N = c(-ρ)^N` of the proof of Lemma 9.31.5, with `c = f/g`,
`ρ = a⁻¹g - 1` and `P_N = f a⁻¹ ∑_{j < N} (-ρ)^j`. -/
theorem sub_poly_eq {f g ainv ρ : HahnSeries ℝ k} (hg : g ≠ 0) (hρ : ρ = ainv * g - 1) (N : ℕ) :
    f / g - f * ainv * ∑ j ∈ Finset.range N, (-ρ) ^ j = f / g * (-ρ) ^ N := by
  have e1 : f * ainv = f / g * (ρ + 1) := by
    rw [hρ, sub_add_cancel, div_eq_mul_inv, mul_comm ainv g, ← mul_assoc, mul_assoc f,
      inv_mul_cancel₀ hg, mul_one]
  have hS := geom_sum_mul (-ρ) N
  linear_combination (-(∑ j ∈ Finset.range N, (-ρ) ^ j)) * e1 + (f / g) * hS

theorem exists_lt_orderTop_mul_pow (c : HahnSeries ℝ k) {z : HahnSeries ℝ k}
    (hz : 0 < z.orderTop) (R : ℝ) : ∃ N : ℕ, (R : WithTop ℝ) < (c * z ^ N).orderTop := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  by_cases hz0 : z = 0
  · exact ⟨1, by simp [hz0]⟩
  have hzo : 0 < z.order := by
    rw [← order_eq_orderTop_of_ne_zero hz0] at hz
    exact_mod_cast hz
  obtain ⟨N, hN⟩ := exists_lt_nsmul hzo (R - c.order)
  refine ⟨N, ?_⟩
  have hne : c * z ^ N ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hz0)
  rw [← order_eq_orderTop_of_ne_zero hne, order_mul hc (pow_ne_zero _ hz0), order_pow]
  exact_mod_cast (by linarith : R < c.order + N • z.order)

/-- **Lemma 9.31.5 (the polynomials are dense in `B_Δ`).** For `Γ₀ ⊆ Δ`, each `c ∈ B_Δ` and each
real `R`, there is `P ∈ K_Δ[Y]` with `ν(c - P) > R`. -/
theorem exists_poly_approx {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {c : HahnSeries ℝ k}
    (hc : c ∈ BD k Δ) (R : ℝ) : ∃ P ∈ polyD k Δ, (R : WithTop ℝ) < (c - P).orderTop := by
  obtain ⟨f, hf, g, hg, rfl⟩ := Subfield.mem_closure_iff.1 hc
  have hf' : f ∈ polyD k Δ := hf
  have hg' : g ∈ polyD k Δ := hg
  by_cases hg0 : g = 0
  · exact ⟨0, zero_mem _, by simp [hg0]⟩
  have hgo : g.order ∈ Δ := BD_le_HD hΔ (mem_BD_of_mem_polyD hg') (order_mem_support hg0)
  have hpos : 0 < (1 - single (-g.order) (g.leadingCoeff)⁻¹ * g).orderTop :=
    unit_aux g (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0)) _ (neg_add_cancel g.order)
  have hρ : 0 < (-(single (-g.order) (g.leadingCoeff)⁻¹ * g - 1)).orderTop := by
    rwa [neg_sub]
  have ha : single (-g.order) (g.leadingCoeff)⁻¹ ∈ polyD k Δ :=
    mem_polyD_of_mem_KD (single_mem_KD (Δ.neg_mem hgo) _)
  obtain ⟨N, hN⟩ := exists_lt_orderTop_mul_pow (f / g) hρ R
  refine ⟨f * single (-g.order) (g.leadingCoeff)⁻¹ *
    ∑ j ∈ Finset.range N, (-(single (-g.order) (g.leadingCoeff)⁻¹ * g - 1)) ^ j, ?_, ?_⟩
  · exact mul_mem (mul_mem hf' ha) (sum_mem fun j _ =>
      pow_mem (neg_mem (sub_mem (mul_mem ha hg') (one_mem _))) _)
  · rwa [sub_poly_eq hg0 rfl N]

/-! ### Theorem 9.31.6 and Corollary 9.31.7 as statements -/

/-- The valuation ring `O_F = {x ∈ F : ν(x) ≥ 0}` of a subfield `F`. -/
def valRing (F : Subfield (HahnSeries ℝ k)) : Set (HahnSeries ℝ k) :=
  {x | x ∈ F ∧ 0 ≤ x.orderTop}

variable (k) in
/-- **Theorem 9.31.6, the statement for one `Δ` (the removal lemma on `B_Δ`).**
`φ(H_Δ) ∩ B_Δ = φ(B_Δ) + O_{B_Δ}`. -/
def RemovalLemma (Δ : AddSubgroup ℝ) : Prop :=
  phi '' (HD k Δ : Set (HahnSeries ℝ k)) ∩ (BD k Δ : Set (HahnSeries ℝ k)) =
    phi '' (BD k Δ : Set (HahnSeries ℝ k)) + valRing (BD k Δ)

variable (k) in
/-- **Corollary 9.31.3, the statement for one `Δ` (the removal lemma in every degree).** If
`c ∈ K_Δ[Y]` lies in `φ(H_Δ)`, then `c ∈ φ(B_Δ) + O_{B_Δ}`. This is not proved here.
`Singularity.T5TestTwoReduction.removalLemmaPoly` proves it for `Δ` of odd index. -/
def RemovalLemmaPoly (Δ : AddSubgroup ℝ) : Prop :=
  ∀ c ∈ polyD k Δ, c ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k)) →
    c ∈ phi '' (BD k Δ : Set (HahnSeries ℝ k)) + valRing (BD k Δ)

/-- The inclusion `⊇` of Theorem 9.31.6, for `k` algebraically closed and `Γ₀ ⊆ Δ`. -/
theorem removal_supset [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) :
    phi '' (BD k Δ : Set (HahnSeries ℝ k)) + valRing (BD k Δ) ⊆
      phi '' (HD k Δ : Set (HahnSeries ℝ k)) ∩ (BD k Δ : Set (HahnSeries ℝ k)) := by
  rintro _ ⟨_, ⟨b, hb, rfl⟩, o, ⟨ho, ho0⟩, rfl⟩
  obtain ⟨y, hy, hyo⟩ := exists_phi_eq_of_orderTop_nonneg (BD_le_HD hΔ ho) ho0
  refine ⟨⟨b + y, add_mem (BD_le_HD hΔ hb) hy, by rw [phi_add, hyo]⟩, add_mem (phi_mem hb) ho⟩

/-- **Theorem 9.31.6 from Corollary 9.31.3.** The proof of the handbook: by Lemma 9.31.5 with
`R = 0`, `c = P + o` with `P ∈ K_Δ[Y]` and `ν(o) > 0`. -/
theorem removalLemma_of_poly [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ)
    (h : RemovalLemmaPoly k Δ) : RemovalLemma k Δ := by
  refine Set.Subset.antisymm ?_ (removal_supset hΔ)
  rintro _ ⟨⟨x, hx, rfl⟩, hc⟩
  obtain ⟨P, hP, hR⟩ := exists_poly_approx hΔ hc 0
  have hdB : phi x - P ∈ BD k Δ := sub_mem hc (mem_BD_of_mem_polyD hP)
  have hd0 : 0 < (phi x - P).orderTop := by exact_mod_cast hR
  obtain ⟨y, hy, hyd⟩ := exists_phi_eq_of_orderTop_pos (BD_le_HD hΔ hdB) hd0
  have hPphi : P ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k)) :=
    ⟨x - y, sub_mem hx hy, by rw [phi_sub, hyd]; ring⟩
  obtain ⟨_, ⟨b, hb, rfl⟩, o, ⟨ho, ho0⟩, hbo⟩ := h P hP hPphi
  refine ⟨phi b, ⟨b, hb, rfl⟩, o + (phi x - P), ⟨add_mem ho hdB, ?_⟩, ?_⟩
  · exact (le_min ho0 hd0.le).trans min_orderTop_le_orderTop_add
  · have hbo' : phi b + o = P := hbo
    show phi b + (o + (phi x - P)) = phi x
    rw [← add_assoc, hbo']
    ring

variable (k) in
/-- **The hypothesis of Proposition 9.22.7, part 6.** Theorem 9.31.6 for every `Δ` of odd index. -/
def RemovalLemmaAllOdd : Prop := ∀ Δ : AddSubgroup ℝ, IsOddIndex Δ → RemovalLemma k Δ

/-- Theorem 9.31.6 for every `Δ` of odd index, from Corollary 9.31.3 for every such `Δ`. -/
theorem removalLemmaAllOdd_of_poly [CharP k 2] [IsAlgClosed k]
    (h : ∀ Δ : AddSubgroup ℝ, IsOddIndex Δ → RemovalLemmaPoly k Δ) : RemovalLemmaAllOdd k :=
  fun Δ hΔ => removalLemma_of_poly hΔ.1 (h Δ hΔ)

variable (k) in
/-- **Item 5 of Theorem 9.21.16.** Each element of `H = k((u^{Γ₀}))` that is algebraic over
`B = B_{Γ₀}` lies in the closure of `B`. -/
def AlgMaxItemFive : Prop :=
  ∀ b ∈ HD k Gamma0, IsAlgebraic (BD k Gamma0) b → IsInClosure (BD k Gamma0) b

end Hahn

/-- **Theorem 9.31.6 (the removal lemma on `B_Δ`), the full statement.** For each algebraically
closed field `k` of characteristic `2` and each `Δ` of odd index,
`φ(H_Δ) ∩ B_Δ = φ(B_Δ) + O_{B_Δ}`. This is not proved here.
`Singularity.T5TestTwoReduction.removalLemmaStatement` proves it. -/
def RemovalLemmaStatement : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k], RemovalLemmaAllOdd k

/-- **Corollary 9.31.7 (`L` is algebraically maximal), in the form of item 5 of Theorem 9.21.16.**
For each algebraically closed field `k` of characteristic `2`, each element of `H` that is
algebraic over `B` lies in the closure of `B`. This is not proved here.
`Singularity.T5OddDegreeExtension.algMaxStatement` proves it. -/
def AlgMaxStatement : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k], AlgMaxItemFive k

end Singularity.T5TestTwoHahn
