/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.RingTheory.HahnSeries.HahnEmbedding

/-!
# Lexicographic weights of an ordered group with finitely many layers

Target T8, milestone S16, issue #686. This file proves the order-theoretic core of Lemma 3.1, part 3 (the structure lemma), of the research note "LU^reg for Abhyankar valuations of rank 3 and rank 4" (`plans/research-lureg-rank34.md`). The result goes into Section 12.18 of the handbook (Volume 9). The numbers here are the numbers of the note.

## The setting

Let `ν` be an Abhyankar valuation of rank `h` with value group `Γ`. The convex subgroups of `Γ` form a chain `Γ = Γ_0 ⊋ Γ_1 ⊋ ... ⊋ Γ_h = 0`, and each layer `Γ_{j-1} / Γ_j` is archimedean. Lemma 3.1, part 3, gives real linear forms `λ_1, ..., λ_h` on `Γ` with `ker(λ_1, ..., λ_j) = Γ_j` for each `j`, such that `λ = (λ_1, ..., λ_h) : Γ → ℝ^h` is injective and preserves the order, with `ℝ^h` ordered lexicographically.

Here `Γ` is a linearly ordered abelian group, and the chain is a family `Γs : ℕ → AddSubgroup Γ` (`IsLexChain`). The archimedean condition on the layer `Γ_j / Γ_{j+1}` is stated inside `Γ`: for `x, y ∈ Γ_j` with `0 < x` and `x ∉ Γ_{j+1}` there is `n` with `y ≤ n x`. The forms are indexed by `Fin h`, starting at `0`: the form `lam i` is the form `λ_{i+1}` of the note, and it belongs to the layer `Γ_i / Γ_{i+1}`.

## Main definitions

* `Singularity.LexWeights.IsLexChain h Γs`: `Γs` is a chain of `h + 1` convex subgroups from `Γ` down to `0` with archimedean layers.
* `Singularity.LexWeights.IsLexWeights Γs lam`: the forms `lam i` vanish on `Γ_{i+1}`, and on the layer `Γ_i ∖ Γ_{i+1}` the form `lam i` is not zero and has the sign of the element.

## Main results

* `Singularity.LexWeights.exists_isLexWeights`: lexicographic weights exist for each chain with archimedean layers.
* `Singularity.LexWeights.IsLexWeights.mem_iff`: `ker(λ_1, ..., λ_j) = Γ_j`.
* `Singularity.LexWeights.IsLexWeights.pos_iff_toLex`: `γ > 0` if and only if `λ(γ) > 0` lexicographically.
* `Singularity.LexWeights.IsLexWeights.strictMono` and `Singularity.LexWeights.IsLexWeights.injective`: `λ` preserves the order and is injective.
* `Singularity.LexWeights.IsLexWeights.pos_and_not_mem_iff`: the image of `γ` in `Γ / Γ_j` is positive if and only if `(λ_1, ..., λ_j)(γ) > 0` lexicographically. For `γ = ν(f)` with `f ∈ O_ν` this is the claim `ν_j(f) > 0` of the note.
* `Singularity.LexWeights.exists_lexWeights`: Lemma 3.1, part 3, in one statement.

## The check of the note

The statement of Lemma 3.1, part 3, is correct. The proof here differs from the proof of the note. The note embeds each layer in `ℝ` by Hölder's theorem and extends the embedding to `Γ` through a splitting `Γ = Γ_{j-1} ⊕ C_j`, which uses that `Γ / Γ_{j-1}` is free. Here the forms come from the Hahn embedding theorem of Mathlib (`hahnEmbedding_isOrderedAddMonoid`): `λ_j` is the coefficient of the Hahn series at the archimedean class of the layer `j`. So the freeness of `Γ` is not needed, and the layers need not be nonzero: a zero layer gets the zero form. The forms are additive maps `Γ → ℝ`; for `Γ ≅ ℤ^r` these are the real linear forms of the note. The referee report on the note asks to drop the splitting and to extend `φ_j ∘ (quotient)` from `Γ_{j-1}` to `Γ` by any `ℤ`-linear extension to `ℝ`, which exists because `ℝ` is divisible, for a finitely generated torsion-free group (with the lattice tools of `Singularity.Valuation.LatticeLemmaOrdered`). The proof here also avoids the splitting, and it needs no extension step at all, since the Hahn coefficient is already defined on all of `Γ`. The result holds for each linearly ordered abelian group with such a chain, so it contains the finitely generated torsion-free case of the referee report.

## References

* The research note `plans/research-lureg-rank34.md`, Lemma 3.1 and Section 5.2, and the referee report on it, Section 6.
* The handbook, Volume 9, Section 12.18.
-/

namespace Singularity.LexWeights

open ArchimedeanClass HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **The chain of convex subgroups** (Section 3.1 of the note). The family `Γs` has `Γs 0 = Γ` and `Γs h = 0`, it decreases, each `Γs j` is convex, and each layer `Γs j / Γs (j + 1)` with `j < h` is archimedean. The archimedean condition is stated inside `Γ`. -/
structure IsLexChain (h : ℕ) (Γs : ℕ → AddSubgroup Γ) : Prop where
  antitone : Antitone Γs
  zero_eq_top : Γs 0 = ⊤
  last_eq_bot : Γs h = ⊥
  convex : ∀ j x y, x ∈ Γs j → 0 ≤ y → y ≤ x → y ∈ Γs j
  archimedean : ∀ j < h, ∀ x ∈ Γs j, ∀ y ∈ Γs j, 0 < x → x ∉ Γs (j + 1) → ∃ n : ℕ, y ≤ n • x

/-- **Lexicographic weights** for the chain `Γs` (Lemma 3.1, part 3, of the note). The form `lam i` vanishes on `Γs (i + 1)`. On the layer `Γs i ∖ Γs (i + 1)` it is not zero and has the sign of the element. -/
structure IsLexWeights {h : ℕ} (Γs : ℕ → AddSubgroup Γ) (lam : Fin h → Γ →+ ℝ) : Prop where
  eq_zero : ∀ (i : Fin h) (γ : Γ), γ ∈ Γs ((i : ℕ) + 1) → lam i γ = 0
  ne_zero : ∀ (i : Fin h) (γ : Γ), γ ∈ Γs (i : ℕ) → γ ∉ Γs ((i : ℕ) + 1) → lam i γ ≠ 0
  pos_iff : ∀ (i : Fin h) (γ : Γ), γ ∈ Γs (i : ℕ) → γ ∉ Γs ((i : ℕ) + 1) →
    (0 < γ ↔ 0 < lam i γ)

/-! ### The lexicographic order on `Fin n → ℝ` -/

/-- **The lexicographic order on `ℝ^n`.** -/
theorem toLex_lt_toLex_iff {n : ℕ} (u v : Fin n → ℝ) :
    toLex u < toLex v ↔ ∃ i, (∀ j < i, u j = v j) ∧ u i < v i :=
  Iff.rfl

/-- **The positive vectors of `ℝ^n` in the lexicographic order.** -/
theorem toLex_pos_iff {n : ℕ} (v : Fin n → ℝ) :
    0 < toLex v ↔ ∃ i, (∀ j < i, v j = 0) ∧ 0 < v i := by
  change toLex (0 : Fin n → ℝ) < toLex v ↔ _
  rw [toLex_lt_toLex_iff]
  simp only [Pi.zero_apply]
  exact exists_congr fun i => and_congr_left' (forall₂_congr fun j _ => eq_comm)

/-! ### The layers of the chain -/

section Chain

variable {h : ℕ} {Γs : ℕ → AddSubgroup Γ}

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem not_mem_of_not_mem_of_le {i j : ℕ} {γ : Γ} (hc : Antitone Γs) (hij : i ≤ j)
    (hγ : γ ∉ Γs i) : γ ∉ Γs j :=
  fun h => hγ (hc hij h)

omit [IsOrderedAddMonoid Γ] in
theorem abs_mem_iff (H : AddSubgroup Γ) (γ : Γ) : |γ| ∈ H ↔ γ ∈ H := by
  rcases abs_choice γ with hγ | hγ <;> rw [hγ]
  exact neg_mem_iff

omit [IsOrderedAddMonoid Γ] in
/-- **Each element that is not zero lies in one layer.** -/
theorem IsLexChain.exists_layer (hc : IsLexChain h Γs) {γ : Γ} (hγ : γ ≠ 0) :
    ∃ i < h, γ ∈ Γs i ∧ γ ∉ Γs (i + 1) := by
  classical
  have hex : ∃ m, γ ∉ Γs m := ⟨h, by rw [hc.last_eq_bot]; simpa using hγ⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, hc.zero_eq_top] at this
    exact this (AddSubgroup.mem_top γ)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨i, ?_, ?_, ?_⟩
  · have := Nat.find_min' hex (show γ ∉ Γs h by rw [hc.last_eq_bot]; simpa using hγ)
    omega
  · have := Nat.find_min hex (show i < Nat.find hex by omega)
    simpa using this
  · have := Nat.find_spec hex
    rwa [hi] at this

/-- **A layer is bigger than the next subgroup**: for `x` in the layer `k` and `γ ∈ Γs (k + 1)`, the archimedean class of `x` is smaller than that of `γ`. This uses the convexity of `Γs (k + 1)`. -/
theorem IsLexChain.mk_lt_mk (hc : IsLexChain h Γs) {k : ℕ} {x γ : Γ}
    (hx : x ∉ Γs (k + 1)) (hγ : γ ∈ Γs (k + 1)) : ArchimedeanClass.mk x < ArchimedeanClass.mk γ := by
  rw [ArchimedeanClass.mk_lt_mk]
  intro n
  by_contra hn
  rw [not_lt] at hn
  have hmem : n • |γ| ∈ Γs (k + 1) :=
    AddSubgroup.nsmul_mem _ ((abs_mem_iff _ γ).2 hγ) n
  have := hc.convex (k + 1) _ _ hmem (abs_nonneg x) hn
  exact hx ((abs_mem_iff _ x).1 this)

/-- **A layer is one archimedean class.** This uses the archimedean condition on the layer. -/
theorem IsLexChain.mk_eq_mk (hc : IsLexChain h Γs) {i : ℕ} (hi : i < h) {x y : Γ}
    (hx : x ∈ Γs i) (hx' : x ∉ Γs (i + 1)) (hy : y ∈ Γs i) (hy' : y ∉ Γs (i + 1)) :
    ArchimedeanClass.mk x = ArchimedeanClass.mk y := by
  have hx0 : x ≠ 0 := fun h => hx' (h ▸ zero_mem _)
  have hy0 : y ≠ 0 := fun h => hy' (h ▸ zero_mem _)
  rw [ArchimedeanClass.mk_eq_mk]
  constructor
  · exact hc.archimedean i hi |x| ((abs_mem_iff _ x).2 hx) |y| ((abs_mem_iff _ y).2 hy)
      (abs_pos.2 hx0) (by rwa [abs_mem_iff])
  · exact hc.archimedean i hi |y| ((abs_mem_iff _ y).2 hy) |x| ((abs_mem_iff _ x).2 hx)
      (abs_pos.2 hy0) (by rwa [abs_mem_iff])

end Chain

/-! ### The existence of the weights -/

/-- **Lexicographic weights exist** (Lemma 3.1, part 3, of the note). The form for the layer `i` is the coefficient of the Hahn embedding at the archimedean class of the layer. -/
theorem exists_isLexWeights {h : ℕ} {Γs : ℕ → AddSubgroup Γ} (hc : IsLexChain h Γs) :
    ∃ lam : Fin h → Γ →+ ℝ, IsLexWeights Γs lam := by
  classical
  obtain ⟨f, hf, hmk⟩ := hahnEmbedding_isOrderedAddMonoid Γ
  have hfs : StrictMono f := (OrderHomClass.monotone f).strictMono_of_injective hf
  -- The archimedean classes and the order of the Hahn series.
  have hlt : ∀ a b : Γ, ArchimedeanClass.mk a < ArchimedeanClass.mk b →
      (ofLex (f a)).orderTop < (ofLex (f b)).orderTop := by
    intro a b hab
    rwa [hmk a, hmk b, OrderIso.lt_iff_lt] at hab
  have heq : ∀ a b : Γ, ArchimedeanClass.mk a = ArchimedeanClass.mk b →
      (ofLex (f a)).orderTop = (ofLex (f b)).orderTop := by
    intro a b hab
    rw [hmk a, hmk b] at hab
    exact (FiniteArchimedeanClass.withTopOrderIso Γ).injective hab
  have hne : ∀ a : Γ, a ≠ 0 → ofLex (f a) ≠ 0 := by
    intro a ha h0
    apply ha
    apply hf
    rw [map_zero]
    exact h0
  have key : ∀ i : Fin h, ∃ l : Γ →+ ℝ, (∀ γ, γ ∈ Γs ((i : ℕ) + 1) → l γ = 0) ∧
      (∀ γ, γ ∈ Γs (i : ℕ) → γ ∉ Γs ((i : ℕ) + 1) → l γ ≠ 0 ∧ (0 < γ ↔ 0 < l γ)) := by
    intro i
    by_cases hlay : ∃ x, x ∈ Γs (i : ℕ) ∧ x ∉ Γs ((i : ℕ) + 1)
    · obtain ⟨x, hx, hx'⟩ := hlay
      have hx0 : x ≠ 0 := fun h => hx' (h ▸ zero_mem _)
      have htop : (ofLex (f x)).orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.2 (hne x hx0)
      set c := (ofLex (f x)).orderTop.untop htop with hcdef
      have hc' : (ofLex (f x)).orderTop = (c : WithTop (FiniteArchimedeanClass Γ)) :=
        (WithTop.coe_untop _ htop).symm
      let l : Γ →+ ℝ :=
        { toFun := fun γ => (ofLex (f γ)).coeff c
          map_zero' := by simp
          map_add' := fun a b => by simp [HahnSeries.coeff_add] }
      refine ⟨l, ?_, ?_⟩
      · intro γ hγ
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        rw [← hc']
        exact hlt x γ (hc.mk_lt_mk hx' hγ)
      · intro γ hγ hγ'
        have hγ0 : γ ≠ 0 := fun h => hγ' (h ▸ zero_mem _)
        have hord : (ofLex (f γ)).orderTop = c := by
          rw [← hc']
          exact heq γ x (hc.mk_eq_mk i.2 hγ hγ' hx hx')
        have hlead : l γ = (ofLex (f γ)).leadingCoeff := by
          change (ofLex (f γ)).coeff c = _
          simp [HahnSeries.leadingCoeff, hord]
        refine ⟨?_, ?_⟩
        · rw [hlead]
          exact HahnSeries.leadingCoeff_ne_zero.2 (hne γ hγ0)
        · rw [hlead, HahnSeries.leadingCoeff_pos_iff]
          constructor
          · intro hpos
            simpa using hfs hpos
          · intro hpos
            have : f 0 < f γ := by simpa using hpos
            exact hfs.lt_iff_lt.1 this
    · simp only [not_exists, not_and, not_not] at hlay
      refine ⟨0, fun _ _ => rfl, fun γ hγ hγ' => absurd (hlay γ hγ) hγ'⟩
  choose lam hlam1 hlam2 using key
  exact ⟨lam, ⟨hlam1, fun i γ hγ hγ' => (hlam2 i γ hγ hγ').1,
    fun i γ hγ hγ' => (hlam2 i γ hγ hγ').2⟩⟩

/-! ### The properties of the weights -/

namespace IsLexWeights

variable {h : ℕ} {Γs : ℕ → AddSubgroup Γ} {lam : Fin h → Γ →+ ℝ}

omit [IsOrderedAddMonoid Γ] in
/-- **The profile of an element that is not zero.** It lies in a layer `i`. The forms before `i` vanish at it, and the form `i` is not zero at it and has its sign. -/
theorem exists_profile (hc : IsLexChain h Γs) (hw : IsLexWeights Γs lam) {γ : Γ} (hγ : γ ≠ 0) :
    ∃ i : Fin h, (∀ j < i, lam j γ = 0) ∧ lam i γ ≠ 0 ∧ (0 < γ ↔ 0 < lam i γ) ∧
      γ ∈ Γs (i : ℕ) ∧ γ ∉ Γs ((i : ℕ) + 1) := by
  obtain ⟨i, hi, hγi, hγi'⟩ := hc.exists_layer hγ
  refine ⟨⟨i, hi⟩, ?_, hw.ne_zero ⟨i, hi⟩ γ hγi hγi', hw.pos_iff ⟨i, hi⟩ γ hγi hγi', hγi, hγi'⟩
  intro j hj
  apply hw.eq_zero
  exact hc.antitone (show (j : ℕ) + 1 ≤ i from hj) hγi

omit [IsOrderedAddMonoid Γ] in
/-- **`ker(λ_1, ..., λ_j) = Γ_j`** (Lemma 3.1, part 3, of the note). -/
theorem mem_iff (hc : IsLexChain h Γs) (hw : IsLexWeights Γs lam) (j : ℕ) (γ : Γ) :
    γ ∈ Γs j ↔ ∀ i : Fin h, (i : ℕ) < j → lam i γ = 0 := by
  constructor
  · intro hγ i hi
    exact hw.eq_zero i γ (hc.antitone (show (i : ℕ) + 1 ≤ j from hi) hγ)
  · intro hzero
    by_contra hγ
    have hγ0 : γ ≠ 0 := fun h => hγ (h ▸ zero_mem _)
    obtain ⟨i, -, hne, -, hγi, -⟩ := hw.exists_profile hc hγ0
    by_cases hij : (i : ℕ) < j
    · exact hne (hzero i hij)
    · exact hγ (hc.antitone (not_lt.1 hij) hγi)

omit [IsOrderedAddMonoid Γ] in
/-- **`γ > 0` if and only if `λ(γ) > 0` lexicographically** (Lemma 3.1, part 3, of the note). -/
theorem pos_iff_toLex (hc : IsLexChain h Γs) (hw : IsLexWeights Γs lam) (γ : Γ) :
    0 < γ ↔ 0 < toLex (fun i => lam i γ) := by
  rw [toLex_pos_iff]
  constructor
  · intro hpos
    obtain ⟨i, hbefore, -, hsign, -, -⟩ := hw.exists_profile hc hpos.ne'
    exact ⟨i, hbefore, hsign.1 hpos⟩
  · rintro ⟨i, hbefore, hpos⟩
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      simp at hpos
    obtain ⟨i', hbefore', hne', hsign', -, -⟩ := hw.exists_profile hc hγ0
    rcases lt_trichotomy i' i with hlt | rfl | hlt
    · exact absurd (hbefore i' hlt) hne'
    · exact hsign'.2 hpos
    · exact absurd (hbefore' i hlt) hpos.ne'

/-- **`λ` preserves the order** (Lemma 3.1, part 3, of the note). -/
theorem strictMono (hc : IsLexChain h Γs) (hw : IsLexWeights Γs lam) :
    StrictMono fun γ => toLex (fun i => lam i γ) := by
  intro a b hab
  have := (hw.pos_iff_toLex hc (b - a)).1 (sub_pos.2 hab)
  rw [toLex_pos_iff] at this
  obtain ⟨i, hbefore, hpos⟩ := this
  refine (toLex_lt_toLex_iff _ _).2 ⟨i, fun j hj => ?_, ?_⟩
  · have := hbefore j hj
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · rw [map_sub, sub_pos] at hpos
    exact hpos

/-- **`λ` is injective** (Lemma 3.1, part 3, of the note). -/
theorem injective (hc : IsLexChain h Γs) (hw : IsLexWeights Γs lam) :
    Function.Injective fun γ => toLex (fun i => lam i γ) :=
  (hw.strictMono hc).injective

omit [IsOrderedAddMonoid Γ] in
/-- **The positive elements of `Γ / Γ_j`** (Lemma 3.1, part 3, of the note). For `j ≤ h`, the element `γ` is positive and not in `Γ_j` if and only if `(λ_1, ..., λ_j)(γ) > 0` lexicographically. Since `Γ_j` is convex, the first condition says that the image of `γ` in `Γ / Γ_j` is positive. For `γ = ν(f)` this is `ν_j(f) > 0`. -/
theorem pos_and_not_mem_iff (hc : IsLexChain h Γs) (hw : IsLexWeights Γs lam) {j : ℕ}
    (hj : j ≤ h) (γ : Γ) :
    (0 < γ ∧ γ ∉ Γs j) ↔ 0 < toLex (fun i : Fin j => lam (Fin.castLE hj i) γ) := by
  rw [toLex_pos_iff]
  constructor
  · rintro ⟨hpos, hγ⟩
    obtain ⟨i, hbefore, -, hsign, hγi, -⟩ := hw.exists_profile hc hpos.ne'
    have hij : (i : ℕ) < j := by
      by_contra hij
      exact hγ (hc.antitone (not_lt.1 hij) hγi)
    refine ⟨⟨i, hij⟩, fun k hk => hbefore _ hk, hsign.1 hpos⟩
  · rintro ⟨k, hbefore, hpos⟩
    have hfull : 0 < γ := by
      rw [hw.pos_iff_toLex hc, toLex_pos_iff]
      refine ⟨Fin.castLE hj k, fun m hm => ?_, hpos⟩
      have hmj : (m : ℕ) < j := lt_trans hm k.2
      exact hbefore ⟨m, hmj⟩ hm
    refine ⟨hfull, fun hγ => ?_⟩
    have := (hw.mem_iff hc j γ).1 hγ (Fin.castLE hj k) k.2
    exact hpos.ne' this

end IsLexWeights

/-- **Lemma 3.1, part 3, of the note.** For a chain of convex subgroups `Γ = Γ_0 ⊇ ... ⊇ Γ_h = 0` with archimedean layers, there are additive maps `λ_1, ..., λ_h : Γ → ℝ` with `ker(λ_1, ..., λ_j) = Γ_j` for each `j`, such that `γ ↦ λ(γ)` preserves the order and is injective for the lexicographic order on `ℝ^h`, and such that the image of `γ` in `Γ / Γ_j` is positive exactly when `(λ_1, ..., λ_j)(γ) > 0` lexicographically. -/
theorem exists_lexWeights {h : ℕ} {Γs : ℕ → AddSubgroup Γ} (hc : IsLexChain h Γs) :
    ∃ lam : Fin h → Γ →+ ℝ,
      (∀ (j : ℕ) (γ : Γ), γ ∈ Γs j ↔ ∀ i : Fin h, (i : ℕ) < j → lam i γ = 0) ∧
      (∀ γ : Γ, 0 < γ ↔ 0 < toLex (fun i => lam i γ)) ∧
      StrictMono (fun γ => toLex (fun i => lam i γ)) ∧
      (∀ (j : ℕ) (hj : j ≤ h) (γ : Γ),
        (0 < γ ∧ γ ∉ Γs j) ↔ 0 < toLex (fun i : Fin j => lam (Fin.castLE hj i) γ)) := by
  obtain ⟨lam, hw⟩ := exists_isLexWeights hc
  exact ⟨lam, hw.mem_iff hc, hw.pos_iff_toLex hc, hw.strictMono hc,
    fun _ hj => hw.pos_and_not_mem_iff hc hj⟩

end Singularity.LexWeights
