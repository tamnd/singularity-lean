/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TameBaseChange

/-!
# The tame descent of a topological generator

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K2. It proves Theorem 7.4.41 of Volume 9 of the handbook (the tame descent of a topological generator) in the setting `T3TameBaseChange.TameBaseChange` of Lemma 7.4.39.

## Main results

* `Singularity.T3TameDescent.tameGeneratorDescent_of_isSplitOver`: Theorem 7.4.41, part 1. Let `Ml` be one-dimensional of type 4 over `l` and split over `l`, and let `Ml` lie in the closure of `l(Y)` for some `Y ∈ Ml`. Then there are a character `χ` of `G` and `ϖ ∈ l` with `σ(ϖ) = χ(σ) ϖ`, such that the component `Y_χ` is a split coordinate of `Ml` over `l` at the distance of `Y`, and `T = ϖ⁻¹ Y_χ` lies in `M` and `M` is the closure of `κ(T)`. Also `T` is split over `l` at the distance `v ϖ⁻¹ D`, which is `δ - ν(ϖ_χ)` in additive notation.
* `Singularity.T3TameDescent.tameGeneratorDescent_of_perfect`: the same with the hypotheses of Lemma 7.4.38 in place of `IsSplitOver`: `l` is perfect and closed, `Ml` is closed, the valuation is not trivial on `l`, and `l` is algebraically closed in `Ml`. The field `l` is then split by `T3SplitCriterion.isSplitOver_iff`, which rests on [Tem13, Proposition 3.1.7].

## The proof

Step 0. `Y` is split at a distance `D` (Lemma 7.4.38, part 2, `T3SplitCoordinate.exists_isSplitAt`).

Step 1. For each `σ ∈ G`, `σ(Y)` is a coordinate of `Ml` over `l`, split at the same distance `D` (Lemma 7.4.39, part 3). Proposition 7.4.40, part 5 (`T3SplitCoordinate.exists_affine_of_mem_closure`), gives `a_σ, b_σ ∈ l` with `v a_σ = 1` and `v (σ(Y) - a_σ Y - b_σ) < D`. For `σ = 1` take `a_1 = 1` and `b_1 = 0`.

Step 2. Put `A_χ = n⁻¹ Σ_σ χ(σ)⁻¹ a_σ` and `B_χ = n⁻¹ Σ_σ χ(σ)⁻¹ b_σ`. The sum of the `A_χ` is `a_1 = 1`, and `v A_χ ≤ 1`, so some `χ` has `v A_χ = 1`. Then `v (Y_χ - A_χ Y - B_χ) < D`.

Step 3. `W = A_χ Y + B_χ` is a split coordinate at the distance `D`, and Lemma 7.4.16 (`T3MoveCoordinate.closure_adjoin_eq`) shows that `Y_χ` is a coordinate.

Step 4. Take `ϖ` from Lemma 7.4.39, part 4, and put `T = ϖ⁻¹ Y_χ`. Then `T ∈ M` by Lemma 7.4.39, part 5. The handbook shows that `M` is the closure of `κ(T)` by a count of degrees. Here we use the average `e(z) = n⁻¹ Σ_σ σ(z)` instead. Let `m ∈ M` and `ε > 0`. The element `T` is a split coordinate of `Ml` over `l`, so Proposition 7.4.40, part 3, gives `f ∈ l[X]` with `v (m - f(T)) < ε`. The average `e` fixes `m` and `T`, it does not increase the values, and it maps each coefficient of `f` into `l ∩ M = κ`. So `e(f(T))` is a polynomial in `T` with coefficients in `κ`, and `v (m - e(f(T))) < ε`.

## The scope

* The theorem uses Lemma 7.4.39, parts 1, 2 and the first claim of part 3, as hypotheses: the structure `TameBaseChange`, and `IsOneDimTypeFour` and `IsSplitOver` (or the hypotheses of Lemma 7.4.38) for `l ≤ Ml`. The group `G` is commutative. This is the quoted first claim of Lemma 7.4.39, part 4. `T3TameBaseChange.algEquiv_mul_comm_of_kummer` proves it in the Kummer case. In the Kummer case `T3TameKummer.exists_generator_of_kummer` proves all these hypotheses, and it also proves the claim `dist(T, κ) = dist(T, κ^a)`.
* The proof of Step 4 does not use the degree `[Ml : M] = n` or the fact (F1).
* The claim `dist(T, κ) = dist(T, κ^a)` of part 1 and part 2 of the theorem (a base that is not perfect) are not in this file. The claim is in `T3TameKummer.exists_generator_of_kummer`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.16, Lemma 7.4.38, Lemma 7.4.39, Proposition 7.4.40 and Theorem 7.4.41.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), 65-119, Section 3.1, Proposition 3.1.7, and Section 3.2, Theorem 3.2.3.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Finset

namespace Singularity

namespace T3TameDescent

open T3SplitCoordinate T3TameBaseChange T3QuotedInputs

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  {κ M l Ml : Subfield Ω} {G : Type*} [CommGroup G] [Fintype G]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- An element of `l` lies in `l(W)`. -/
theorem mem_adjoin_of_mem {c : Ω} (hc : c ∈ l) (W : Ω) : c ∈ l⟮W⟯ :=
  l⟮W⟯.algebraMap_mem ⟨c, hc⟩

omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The averages of polynomials in a fixed element.** If `G` fixes `T ∈ Ml`, then the average of `f(T)` with `f ∈ l[X]` lies in `κ(T)`. -/
theorem avg_aeval_mem (B : TameBaseChange κ M l Ml G) {T : Ω} (hTM : T ∈ M) (f : l[X])
    (hf : aeval T f ∈ Ml) : (B.avg ⟨aeval T f, hf⟩ : Ω) ∈ κ⟮T⟯ := by
  set t : Ml := ⟨T, B.M_le hTM⟩
  have ht : ∀ σ : G, B.act σ t = t := fun σ => B.fix σ t hTM
  have hsum : (⟨aeval T f, hf⟩ : Ml) =
      ∑ i ∈ range (f.natDegree + 1), (⟨(f.coeff i : Ω), B.l_le (f.coeff i).2⟩ : Ml) * t ^ i := by
    apply Subtype.ext
    change aeval T f = Ml.subtype _
    rw [map_sum, aeval_def, eval₂_eq_sum_range]
    simp only [map_mul, map_pow]
    rfl
  have hfix : ∀ (x : Ml) (i : ℕ), B.avg (x * t ^ i) = B.avg x * t ^ i := fun x i =>
    B.avg_mul_of_fix x _ fun σ => by rw [map_pow, ht]
  have hκT : ∀ x ∈ κ, x ∈ κ⟮T⟯ := fun x hx => κ⟮T⟯.algebraMap_mem ⟨x, hx⟩
  rw [hsum, B.avg_sum]
  simp only [hfix]
  change Ml.subtype _ ∈ _
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_mem (hκT _ (B.avg_mem_κ (f.coeff i).2)) (pow_mem (mem_adjoin_simple_self κ T) i)

/-- **The tame descent of a topological generator** (Theorem 7.4.41, part 1, of the handbook). Let `B` be the setting of Lemma 7.4.39, with `p` prime to the order `n` of `G`. Let `Ml` be one-dimensional of type 4 over `l` and split over `l` (Lemma 7.4.39, part 2, and Lemma 7.4.38, part 1), and let `Ml` lie in the closure of `l(Y)` for some `Y ∈ Ml`. Then `Y` is split at a distance `D`, and there are a character `χ` of `G` and `ϖ ∈ l`, `ϖ ≠ 0`, with `σ(ϖ) = χ(σ) ϖ` for each `σ ∈ G`, such that:

* the component `Y_χ = n⁻¹ Σ_σ χ(σ)⁻¹ σ(Y)` is a coordinate of `Ml` over `l`, split at the distance `D`;
* `T = ϖ⁻¹ Y_χ` lies in `M`, and `M` is the closure of `κ(T)`;
* `T` is split over `l` at the distance `v(ϖ)⁻¹ D`. In additive notation this is `dist(T, l) = dist(T, l^a) = δ - ν(ϖ_χ)`. -/
theorem tameGeneratorDescent_of_isSplitOver (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (B : TameBaseChange κ M l Ml G) (hp : ¬ p ∣ Fintype.card G)
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l Ml)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring l Ml) (Y : Ml)
    (hY : (Ml : Set Ω) ⊆ closure (l⟮(Y : Ω)⟯ : Set Ω)) :
    ∃ D : ℝ≥0, IsSplitAt l Y D ∧ ∃ (χ : MulChar G Ω) (w : Ml), w ≠ 0 ∧ (w : Ω) ∈ l ∧
      (∀ σ : G, B.act σ w = B.chi χ σ * w) ∧
      (Ml : Set Ω) ⊆ closure (l⟮(B.comp χ Y : Ω)⟯ : Set Ω) ∧ IsSplitAt l (B.comp χ Y) D ∧
      (w : Ω)⁻¹ * B.comp χ Y ∈ M ∧
      closure (κ⟮(w : Ω)⁻¹ * B.comp χ Y⟯ : Set Ω) = M ∧
      IsSplitAt l ((w : Ω)⁻¹ * B.comp χ Y) ((Valued.v (w : Ω))⁻¹ * D) := by
  classical
  have : Fintype (MulChar G Ω) := Fintype.ofFinite _
  have : HasEnoughRootsOfUnity Ω (Monoid.exponent Gˣ) := hasEnoughRootsOfUnity p hp
  have hn1 : Valued.v (Fintype.card G : Ω) = 1 := T3TameBaseChange.valuation_natCast_eq_one p hp
  have hn0 : (Fintype.card G : Ω) ≠ 0 := T3TameBaseChange.natCast_ne_zero p hp
  -- Step 0: the coordinate is split.
  obtain ⟨D, hYD⟩ := exists_isSplitAt hT hs Y.2 hY
  refine ⟨D, hYD, ?_⟩
  -- Step 1: the conjugates.
  have hstep1 : ∀ σ : G, ∃ a ∈ l, ∃ b ∈ l, (σ = 1 → a = 1 ∧ b = 0) ∧ Valued.v a = 1 ∧
      Valued.v ((B.act σ Y : Ω) - (a * Y + b)) < D := by
    intro σ
    by_cases h1 : σ = 1
    · subst h1
      refine ⟨1, one_mem _, 0, zero_mem _, fun _ => ⟨rfl, rfl⟩, map_one _, ?_⟩
      rw [B.act_one, one_mul, add_zero, sub_self, map_zero]
      exact hYD.pos
    · have hcoord := B.subset_closure_act σ Y hY
      obtain ⟨D', hD'⟩ := exists_isSplitAt hT hs (B.act σ Y).2 hcoord
      have hDD : D = D' := B.isSplitAt_act σ Y hYD hD'
      subst hDD
      obtain ⟨a, ha, b, hb, hva, hab⟩ :=
        exists_affine_of_mem_closure hYD hD' (hY (B.act σ Y).2) (hcoord Y.2)
      exact ⟨a, ha, b, hb, fun h => absurd h h1, hva, hab⟩
  choose a ha b hb h1 hva hab using hstep1
  -- Step 2: averaging.
  obtain ⟨A, hA⟩ : ∃ A : MulChar G Ω → Ω,
      ∀ χ, A χ = (Fintype.card G : Ω)⁻¹ * ∑ σ : G, (χ σ)⁻¹ * a σ := ⟨_, fun _ => rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : MulChar G Ω → Ω,
      ∀ χ, Bc χ = (Fintype.card G : Ω)⁻¹ * ∑ σ : G, (χ σ)⁻¹ * b σ := ⟨_, fun _ => rfl⟩
  have hsumA : ∑ χ, A χ = 1 := by
    simp_rw [hA]
    exact (sum_average hn0 a).trans (h1 1 rfl).1
  have hAle : ∀ χ, Valued.v (A χ) ≤ 1 := fun χ => by
    rw [hA χ, map_mul, map_inv₀, hn1, inv_one, one_mul]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    rw [map_mul, map_inv₀, MulChar.valuation_apply, inv_one, one_mul, hva σ]
  obtain ⟨χ, hχ⟩ : ∃ χ, Valued.v (A χ) = 1 := by
    by_contra hne
    push Not at hne
    have hlt : Valued.v (∑ χ, A χ) < 1 :=
      Valuation.map_sum_lt _ one_ne_zero fun χ _ => lt_of_le_of_ne (hAle χ) (hne χ)
    rw [hsumA, map_one] at hlt
    exact lt_irrefl _ hlt
  have hAl : A χ ∈ l := (hA χ).symm ▸ mul_mem (inv_mem (natCast_mem l _)) (sum_mem fun σ _ =>
    mul_mem (inv_mem (B.κ_le_l (B.chi_mem_κ χ σ))) (ha σ))
  have hBl : Bc χ ∈ l := (hBc χ).symm ▸ mul_mem (inv_mem (natCast_mem l _)) (sum_mem fun σ _ =>
    mul_mem (inv_mem (B.κ_le_l (B.chi_mem_κ χ σ))) (hb σ))
  have hA0 : A χ ≠ 0 := fun h => by rw [h, map_zero] at hχ; exact zero_ne_one hχ
  have hclose : Valued.v ((B.comp χ Y : Ω) - (A χ * Y + Bc χ)) < D := by
    have e1 : ∑ σ : G, (χ σ)⁻¹ * ((B.act σ Y : Ω) - (a σ * Y + b σ)) =
        ∑ σ : G, (χ σ)⁻¹ * (B.act σ Y : Ω) - (∑ σ : G, (χ σ)⁻¹ * a σ) * Y -
          ∑ σ : G, (χ σ)⁻¹ * b σ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have e2 : (B.comp χ Y : Ω) - (A χ * Y + Bc χ) =
        (Fintype.card G : Ω)⁻¹ * ∑ σ : G, (χ σ)⁻¹ * ((B.act σ Y : Ω) - (a σ * Y + b σ)) := by
      rw [e1, B.coe_comp, hA χ, hBc χ]
      ring
    rw [e2, map_mul, map_inv₀, hn1, inv_one, one_mul]
    refine Valuation.map_sum_lt' _ hYD.pos fun σ _ => ?_
    rw [map_mul, map_inv₀, MulChar.valuation_apply, inv_one, one_mul]
    exact hab σ
  -- Step 3: the component is a coordinate.
  have hW : IsSplitAt l (A χ * Y + Bc χ) D := by
    have := hYD.mul_add hAl hA0 hBl
    rwa [hχ, one_mul] at this
  have hYW : (Y : Ω) ∈ l⟮A χ * Y + Bc χ⟯ := by
    have h : (A χ)⁻¹ * ((A χ * Y + Bc χ) - Bc χ) ∈ l⟮A χ * Y + Bc χ⟯ :=
      mul_mem (mem_adjoin_of_mem (inv_mem hAl) _)
        (sub_mem (mem_adjoin_simple_self l _) (mem_adjoin_of_mem hBl _))
    rwa [add_sub_cancel_right, inv_mul_cancel_left₀ hA0] at h
  have hsubW : closure (l⟮(Y : Ω)⟯ : Set Ω) ⊆ closure (l⟮A χ * Y + Bc χ⟯ : Set Ω) :=
    closure_mono fun x hx => adjoin_simple_le_iff.2 hYW hx
  have hcl := T3MoveCoordinate.closure_adjoin_eq (fun c hc => (hW.far c hc).le) hclose
    (hsubW (hY (B.comp χ Y).2))
  have hYcoord : (Ml : Set Ω) ⊆ closure (l⟮(B.comp χ Y : Ω)⟯ : Set Ω) := by
    rw [hcl]
    exact hY.trans hsubW
  have hYsplit : IsSplitAt l (B.comp χ Y) D :=
    hW.of_close (by rw [Valuation.map_sub_swap]; exact hclose)
  -- Step 4: the descent.
  obtain ⟨w, hw0, hwl, hw⟩ := B.exists_varpi hn0 χ
  have hw0' : (w : Ω) ≠ 0 := fun h => hw0 (Subtype.ext h)
  set T : Ω := (w : Ω)⁻¹ * B.comp χ Y with hTdef
  have hTM : T ∈ M := B.inv_mul_comp_mem χ hw Y
  have hTsplit : IsSplitAt l T ((Valued.v (w : Ω))⁻¹ * D) := by
    have := hYsplit.mul_add (inv_mem hwl) (inv_ne_zero hw0') (zero_mem l)
    rwa [add_zero, map_inv₀] at this
  have hTcoord : (Ml : Set Ω) ⊆ closure (l⟮T⟯ : Set Ω) := by
    have hYT : (B.comp χ Y : Ω) ∈ l⟮T⟯ := by
      have e : (B.comp χ Y : Ω) = (w : Ω) * T := by rw [hTdef, mul_inv_cancel_left₀ hw0']
      rw [e]
      exact mul_mem (mem_adjoin_of_mem hwl _) (mem_adjoin_simple_self l T)
    exact hYcoord.trans (closure_mono fun x hx => adjoin_simple_le_iff.2 hYT hx)
  have hMsub : (M : Set Ω) ⊆ closure (κ⟮T⟯ : Set Ω) := by
    intro m hm
    rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
    intro ε hε
    obtain ⟨f, hf⟩ := hTsplit.exists_aeval_lt_of_mem_closure (hTcoord (B.M_le hm)) hε
    have hfMl : aeval T f ∈ Ml := by
      rw [aeval_def, eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (B.l_le (f.coeff i).2) (pow_mem (B.M_le hTM) i)
    refine ⟨B.avg ⟨aeval T f, hfMl⟩, avg_aeval_mem B hTM f hfMl, ?_⟩
    calc Valued.v (m - B.avg ⟨aeval T f, hfMl⟩)
        = Valued.v ((B.avg ⟨m, B.M_le hm⟩ : Ω) - B.avg ⟨aeval T f, hfMl⟩) := by
          rw [B.avg_of_mem (x := ⟨m, B.M_le hm⟩) hn0 hm]
      _ = Valued.v (B.avg (⟨m, B.M_le hm⟩ - ⟨aeval T f, hfMl⟩) : Ω) := by rw [B.avg_sub]; rfl
      _ ≤ Valued.v (((⟨m, B.M_le hm⟩ : Ml) - ⟨aeval T f, hfMl⟩ : Ml) : Ω) :=
          B.valuation_avg_le hn1 _
      _ < ε := hf
  have hκM : ∀ x : κ, algebraMap κ Ω x ∈ M := fun x => B.κ_le_M x.2
  have hTM' : κ⟮T⟯ ≤ M.toIntermediateField hκM := adjoin_simple_le_iff.2 hTM
  refine ⟨χ, w, hw0, hwl, hw, hYcoord, hYsplit, hTM, subset_antisymm
    (closure_minimal (fun x hx => hTM' hx) B.isClosed_M) hMsub, hTsplit⟩

/-- **The tame descent over a perfect base** (Theorem 7.4.41, part 1, of the handbook, with Lemma 7.4.38). The same as `tameGeneratorDescent_of_isSplitOver`, with the hypotheses of Lemma 7.4.38 for `l ≤ Ml` in place of `IsSplitOver`: `l` is perfect and closed, `Ml` is closed, the valuation is not trivial on `l`, and `l` is algebraically closed in `Ml`. Lemma 7.4.38, part 1 (`T3SplitCriterion.isSplitOver_iff`), rests on [Tem13, Proposition 3.1.7], which is proved in `T3SplitCriterion`. -/
theorem tameGeneratorDescent_of_perfect [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    [PerfectField l] (B : TameBaseChange κ M l Ml G) (hp : ¬ p ∣ Fintype.card G)
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l Ml)
    (hl : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring l)
    (hMl : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring Ml)
    (hlv : ∃ x ∈ l, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hcl : ∀ x ∈ Ml, IsAlgebraic l x → x ∈ l) (Y : Ml)
    (hY : (Ml : Set Ω) ⊆ closure (l⟮(Y : Ω)⟯ : Set Ω)) :
    ∃ D : ℝ≥0, IsSplitAt l Y D ∧ ∃ (χ : MulChar G Ω) (w : Ml), w ≠ 0 ∧ (w : Ω) ∈ l ∧
      (∀ σ : G, B.act σ w = B.chi χ σ * w) ∧
      (Ml : Set Ω) ⊆ closure (l⟮(B.comp χ Y : Ω)⟯ : Set Ω) ∧ IsSplitAt l (B.comp χ Y) D ∧
      (w : Ω)⁻¹ * B.comp χ Y ∈ M ∧
      closure (κ⟮(w : Ω)⁻¹ * B.comp χ Y⟯ : Set Ω) = M ∧
      IsSplitAt l ((w : Ω)⁻¹ * B.comp χ Y) ((Valued.v (w : Ω))⁻¹ * D) :=
  tameGeneratorDescent_of_isSplitOver p B hp hT
    ((T3SplitCriterion.isSplitOver_iff p hT.le hl hMl hlv).2 hcl) Y hY

end T3TameDescent

end Singularity
