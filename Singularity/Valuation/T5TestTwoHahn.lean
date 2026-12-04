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
* **Lemma 9.23.16.** Part 1: `KD_le_locFin` and `isLocFin_support_of_mem_KD`. Part 2: `eqOn_lt_of_isInClosure_KD` and `isLocFin_support_of_isInClosure_KD`. Both hold for every subgroup `Δ`.
* **Lemma 9.22.10 (cluster lemma).** `cluster_core` is the norm argument in `ℤ√2`, and `cluster_lemma` is part 1 in the form of the handbook, with the bound `clusterBound s D C = log(s2^D(s2^D + C)) / log(1/λ)`. As the round 26 referee notes, the factor `d²` is not needed: the value `δ` lies in `ℤ√2`. Part 2: `cluster_block_sum` and `cluster_block_span`.
* **The Artin-Schreier map** `phi x = x² + x` of the handbook. `coeff_sq`: in characteristic `2`, the coefficient of `x²` at `g` is the square of the coefficient of `x` at `g/2`. `support_sq`, `support_phi_subset`, `phi_add`, `phi_sub` and `orderTop_phi_of_neg` (`ν(φ(x)) = 2ν(x)` if `ν(x) < 0`). `exists_phi_eq_of_orderTop_pos` is the fact at the start of the proof of Theorem 9.31.6: if `ν(o) > 0`, then `y = ∑_j o^{2^j}` lies in `H_Δ` and `φ(y) = o`. `exists_phi_eq_of_orderTop_nonneg` adds the constant term, for `k` algebraically closed.
* **Lemma 9.31.5 (density of the polynomials).** `exists_poly_approx`: for each `c ∈ B_Δ` and each real `R` there is `P ∈ K_Δ[Y]` with `ν(c - P) > R`. `sub_poly_eq` is the identity `c - P_N = c(-ρ)^N` of the proof.
* **Theorem 9.31.6 and Corollary 9.31.7 as statements.** `RemovalLemma k Δ` is the identity `φ(H_Δ) ∩ B_Δ = φ(B_Δ) + O_{B_Δ}`. `RemovalLemmaPoly k Δ` is Corollary 9.31.3. `removal_supset` proves the inclusion `⊇` without condition. `removalLemma_of_poly` proves Theorem 9.31.6 from Corollary 9.31.3, as in the handbook. `AlgMaxItemFive k` is item 5 of Theorem 9.21.16 (each element of `H` that is algebraic over `B` lies in the closure of `B`), and `RemovalLemmaAllOdd k` is the hypothesis of Proposition 9.22.7, part 6.

## What is not proved

* Target T5 is not proved, and no box of issue #678 is closed by this file.
* Corollary 9.31.3 (`RemovalLemmaPoly`) is not proved. It needs Theorem 9.31.2, the reduction loop of Section 9.23 and the generic point lemma, on the expansions of polynomials in `Ψ_M`. So Theorem 9.31.6 (`RemovalLemma`) is proved here only from Corollary 9.31.3.
* Corollary 9.31.7 (`AlgMaxItemFive`) is a statement only. Its proof needs henselizations inside `HahnSeries ℝ k`, Proposition 9.22.7 (the reduction of algebraic maximality to the removal lemma) and Theorem 9.21.16 (the equivalence of its items 1 to 7). None of them is in Lean. The statement uses item 5 of Theorem 9.21.16, because Mathlib has no notion of an algebraically maximal valued field.
* The field `L_Δ = h(B_Δ)` (the henselization) is not defined. Lemma 9.21.6 is proved for the closure of `B_Γ`. The handbook gets `L_Γ` from the inclusion of `L_Γ` in this closure (Lemma 3.57.1, part 1), which is not in Lean.
* The exponents are real numbers. The handbook works in `G = ℚΓ₀`, and `H_Δ = k((u^Δ))` is here the subfield `HD Δ` of `HahnSeries ℝ k` of the series with support in `Δ`. The handbook defines `B_Γ = K_Γ(w)` with `w = u₁Y`. Since `u₁ ∈ K_Γ`, this is `K_Γ(Y)`, which is `BD Γ`.

## References

* The handbook, Volume 9, Section 9.31 (Corollary 9.31.3, Lemma 9.31.5, Theorem 9.31.6, Corollary 9.31.7), Section 9.23 (the setting of Part B and Lemma 9.23.16), Section 9.22 (Proposition 9.22.7 and Lemma 9.22.10) and Section 9.21 (the setting, Lemma 9.21.6 and Theorem 9.21.16).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5TestTwoHahn

open Set Filter Topology Pointwise HahnSeries Finset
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
  (hS.addSubmonoid_closure fun x hx => le_of_lt (h0 hx)).mono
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
  · exact e2 ⟨z, hz, by linarith [min_le_right ε2 ε1, min_comm ε1 ε2], hz2⟩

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
  have hum : Monotone u := fun m n hmn => hg _ _ (h.monotone hmn)
  have hvm : Monotone v := fun m n hmn => hh _ _ hmn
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
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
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
          exact_mod_cast hq.le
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
      (Real.log_lt_log_iff hM (by positivity)).1 hg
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
  gcongr
  omega

end Singularity.T5TestTwoHahn
