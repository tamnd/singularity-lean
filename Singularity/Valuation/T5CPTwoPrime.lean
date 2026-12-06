/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KrasnerChartParts
import Singularity.Valuation.T5KrasnerClass
import Singularity.Valuation.T5LemmaQF
import Singularity.Valuation.T5FrobeniusLadder

/-!
# Krasner towers, Theorems A and B, and CP2', for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It formalizes the structure of Section 9.100 of the handbook (Volume 9, "Property M on the Krasner class for every m"): Krasner towers (Definition 9.100.1), Theorem A (Theorem 9.100.10), Theorem B (Theorem 9.100.12), the forward direction of Proposition 9.100.14, and Corollary 9.100.17 (M on the Krasner class, CP2', (N1-K) and (N2-K) for every `m ≥ 2`).

The chart part of the choices of Section 4 of the note "tstar" is proved from Lemma QF (Lemma 9.100.5, Step 7). The radical condition of `T5KrasnerChartParts.KrasnerChoices`, that `(u, η)` is a system of parameters in `C₁`, follows from the data of Steps 1 to 6 (`radical_of_chartStepSeven`).

## Main definitions

* `IsKrasnerTower`: **Definition 9.100.1**, a Krasner tower for `t` over `U`, with no rationality condition.
* `ChartStepSeven`: the data of Lemma 9.100.5 that Step 7 uses.
* The named statements, which are not axioms:
  * `FactBKrasnerStep`: **the step of the proof of Theorem 9.100.12** that uses Fact B of Section 9.16 and Krasner's lemma.
  * `LemmaQFChoices`: **Lemma 9.100.5, Steps 1 to 6, with Construction 9.96.9 and Theorem 9.85.14**, the choices of Section 4 with the data of Step 7 in place of the radical condition.
  * `TowerChoices`: **Theorem 9.100.10, items (a) to (f)**: a Krasner tower gives the choices of Lemma QF.
  * `TowerOfApproximable`: **Theorem 9.100.12 with Lemma 9.98.4** on one field of the data of Target T5.
* `krasnerClassGeTwo`: **the class of Corollary 9.100.15**, the data with `m ≥ 2` and CKA(`E₂`, `t₁`) or CKA(`E₁`, `t₂`).

## Main results

* `isKrasnerApproximable_of_isKrasnerTower`: **Proposition 9.100.14, the direction "only if"**, over each field `L ⊇ U`. It does not use (R2).
* `isKrasnerApproximant_of_close`: **the ultrametric step of Theorem 9.100.12**: `κ_L(b) = κ_L(s) < ν(t - b)`.
* `exists_isKrasnerTower`: **Theorem 9.100.12 (Theorem B)** from `FactBKrasnerStep`.
* `radical_of_chartStepSeven`, `krasnerChoices_of_lemmaQFChoices`: **Lemma 9.100.5, Step 7**, gives the chart part of `KrasnerChoices`.
* `hasPropertyM_of_isKrasnerTower`: **Theorem 9.100.10 (Theorem A)**.
* `propertyMKrasner_of_inputs`, `cpTwoPrime_of_inputs`, `krasnerN_of_inputs`: **Corollary 9.100.17**.

## What is open

The statements `FactBKrasnerStep`, `LemmaQFChoices`, `TowerChoices`, `TowerOfApproximable` and `T5RationalKrasnerTower.IsolationCriterion` are not proved in Lean. `T5IsolationCriterion.isolationCriterion_of_completionFlatness` proves `IsolationCriterion` from the smaller named statement `T5IsolationCriterion.CompletionFlatness`, the completion step of the proof of Theorem 9.87.5. Lean has no closure `L` of `U`. So Corollary 9.100.17 takes Theorem B on each field as the named statement `TowerOfApproximable`, and `exists_isKrasnerTower` proves it from `FactBKrasnerStep` for each field `L ⊇ U` on which the automorphisms keep the valuation.

## References

* The handbook, Volume 9, Section 9.100: Definition 9.100.1, Lemmas 9.100.2 to 9.100.5, Theorems 9.100.10 and 9.100.12, Proposition 9.100.14, Corollaries 9.100.15 and 9.100.17.
* The research note "cp2m3" of Target T5 and its referee reports "cp2m3-qf", "cp2m3-ab" and "s9100".
* [EP] A. J. Engler, A. Prestel, *Valued fields*, Springer (2005), Theorem 3.2.15.
-/

open Polynomial IsLocalRing IntermediateField Classical

universe u

namespace Singularity

namespace T5CPTwoPrime

open T5DescentStates T5RationalKrasnerTower T5KrasnerChartParts T5LemmaQF T5FrobeniusLadder
  T5KrasnerClass

/-! ### Part A and Part D: Krasner towers -/

section Tower

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)
  (U : Type*) [Field U] [Algebra U Ω]

/-- **A Krasner tower** (Volume 9, Definition 9.100.1, of the handbook). The sequence `b` is a Krasner tower for `t` over `U` with values in `H` (the henselization `F^h`):

* each `b n` lies in `H` and is separable over `U`;
* (R2): each automorphism of `Ω` over `U` keeps `w` on `V_n = U(b n)`. By the conjugation theorem [EP, Theorem 3.2.15] this says that `ν|_U` has exactly one extension to `V_n`;
* (R3): `ν(t - b n) > κ_n`, that is, `b n` is a Krasner approximant of `t` over `U`;
* (R4): the values `ν(t - b n)` are unbounded. A subsequence then tends to `∞`.

The conditions (R0) and (R1) are not asked. -/
def IsKrasnerTower (H : Set Ω) (t : Ω) (b : ℕ → Ω) : Prop :=
  (∀ n, b n ∈ H) ∧ (∀ n, IsSeparable U (b n)) ∧
    (∀ n, ∀ σ : Ω ≃ₐ[U] Ω, ∀ x ∈ adjoin U {b n}, w (σ x) = w x) ∧
    (∀ n, IsKrasnerApproximant w U t (b n)) ∧ ∀ γ : Γ₀, γ ≠ 0 → ∃ n, w (t - b n) < γ

variable {w U}

/-- **Proposition 9.100.14, the direction "only if"** (Volume 9 of the handbook). If `t` has a Krasner tower over `U`, then `t` is Krasner approximable over each field `L ⊇ U`. The `L`-conjugates of `b n` are `U`-conjugates, so `κ_L(b n) ≤ κ_n < ν(t - b n)`. This direction does not use (R2). -/
theorem isKrasnerApproximable_of_isKrasnerTower (L : Type*) [Field L] [Algebra U L]
    [Algebra L Ω] [IsScalarTower U L Ω] {H : Set Ω} {t : Ω} {b : ℕ → Ω}
    (h : IsKrasnerTower w U H t b) : IsKrasnerApproximable w L t := by
  obtain ⟨-, hsep, -, hR3, hR4⟩ := h
  intro γ hγ
  obtain ⟨n, hn⟩ := hR4 γ hγ
  exact ⟨b n, (hsep n).tower_top L, hn, fun σ hσ => hR3 n (σ.restrictScalars U) hσ⟩

variable {L : Type*} [Field L] [Algebra L Ω]

/-- **The ultrametric step of Theorem 9.100.12** (Volume 9 of the handbook). Let the automorphisms of `Ω` over `L` keep `w`. Let `s` be a Krasner approximant of `t` over `L`, let `ν(s - b) > κ_L(s)`, and let each `L`-automorphism that moves `b` move `s` (this holds when `L(b) = L(s)`). Then `ν(b - σ b) = ν(s - σ s)` for each `σ` that moves `s`, and `b` is a Krasner approximant of `t` over `L`. -/
theorem isKrasnerApproximant_of_close (hinv : ∀ σ : Ω ≃ₐ[L] Ω, ∀ x, w (σ x) = w x)
    {t s b : Ω} (hs : IsKrasnerApproximant w L t s)
    (hclose : ∀ σ : Ω ≃ₐ[L] Ω, σ s ≠ s → w (s - b) < w (σ s - s))
    (hmove : ∀ σ : Ω ≃ₐ[L] Ω, σ b ≠ b → σ s ≠ s) :
    (∀ σ : Ω ≃ₐ[L] Ω, σ s ≠ s → w (σ b - b) = w (σ s - s)) ∧ IsKrasnerApproximant w L t b := by
  have hval : ∀ σ : Ω ≃ₐ[L] Ω, σ s ≠ s → w (σ b - b) = w (σ s - s) := by
    intro σ hσ
    refine w.map_eq_of_sub_lt ?_
    have h1 : σ b - b - (σ s - s) = σ (b - s) + (s - b) := by rw [map_sub]; ring
    rw [h1]
    refine w.map_add_lt ?_ (hclose σ hσ)
    rw [hinv, ← Valuation.map_neg, neg_sub]
    exact hclose σ hσ
  refine ⟨hval, fun σ hσ => ?_⟩
  have hσs := hmove σ hσ
  rw [hval σ hσs, show t - b = (t - s) + (s - b) by ring]
  exact w.map_add_lt (hs σ hσs) (hclose σ hσs)

variable (w U L) in
/-- **The step of the proof of Theorem 9.100.12 with Fact B and Krasner's lemma** (Volume 9 of the handbook). For each separable Krasner approximant `s` of `t` over `L` and each `γ ≠ 0` there is `b ∈ H` with these properties.

* `b` is separable over `U`, and (R2) holds for `U(b)`: `Φ = g` stays irreducible over `L`, so over `N(U)` (Lemma 9.100.2, part 2).
* `ν(s - b) > max(κ_L(s), -log γ)`: Fact B of Section 9.16, from the density of `U` in `L`.
* `L(b) = L(s)`, by Krasner's lemma (Theorem 4.2.9) over `L(b)`: an `L`-automorphism that moves `b` moves `s`.
* The `U`-conjugates of `b` are `L`-conjugates, because `g` is irreducible over `L`.
* `b ∈ F^h`, by Krasner's lemma over `F^h`.

This is a named statement, not an axiom. -/
def FactBKrasnerStep (H : Set Ω) (t : Ω) : Prop :=
  ∀ s : Ω, IsSeparable L s → IsKrasnerApproximant w L t s → ∀ γ : Γ₀, γ ≠ 0 →
    ∃ b ∈ H, IsSeparable U b ∧ (∀ σ : Ω ≃ₐ[U] Ω, ∀ x ∈ adjoin U {b}, w (σ x) = w x) ∧
      w (s - b) < γ ∧ (∀ σ : Ω ≃ₐ[L] Ω, σ s ≠ s → w (s - b) < w (σ s - s)) ∧
      (∀ σ : Ω ≃ₐ[L] Ω, σ b ≠ b → σ s ≠ s) ∧ ∀ σ : Ω ≃ₐ[U] Ω, ∃ τ : Ω ≃ₐ[L] Ω, τ b = σ b

/-- **Theorem 9.100.12 (Theorem B)** (Volume 9 of the handbook). Let the value group have a sequence `g n ≠ 0` that is cofinal towards `0` (this holds in rank one). Let the automorphisms of `Ω` over `L` keep `w` (this holds when `L` is henselian and `Ω` is algebraic over `L`). If `t` is Krasner approximable over `L`, then the step `FactBKrasnerStep` gives a Krasner tower for `t` over `U`. The proof is the ultrametric step `isKrasnerApproximant_of_close`, applied to `s = s_n` and `γ = g n`. -/
theorem exists_isKrasnerTower {H : Set Ω} {t : Ω}
    (hseq : ∃ g : ℕ → Γ₀, (∀ n, g n ≠ 0) ∧ ∀ γ : Γ₀, γ ≠ 0 → ∃ n, g n ≤ γ)
    (hinv : ∀ σ : Ω ≃ₐ[L] Ω, ∀ x, w (σ x) = w x) (happ : IsKrasnerApproximable w L t)
    (hB : FactBKrasnerStep w U L H t) : ∃ b, IsKrasnerTower w U H t b := by
  obtain ⟨g, hg0, hg⟩ := hseq
  have key : ∀ n, ∃ b, b ∈ H ∧ IsSeparable U b ∧
      (∀ σ : Ω ≃ₐ[U] Ω, ∀ x ∈ adjoin U {b}, w (σ x) = w x) ∧
      IsKrasnerApproximant w U t b ∧ w (t - b) < g n := by
    intro n
    obtain ⟨s, hsep, hts, hsK⟩ := happ (g n) (hg0 n)
    obtain ⟨b, hbH, hbsep, hR2, hsb, hclose, hmove, hconj⟩ := hB s hsep hsK (g n) (hg0 n)
    obtain ⟨-, hbK⟩ := isKrasnerApproximant_of_close hinv hsK hclose hmove
    refine ⟨b, hbH, hbsep, hR2, fun σ hσ => ?_, ?_⟩
    · obtain ⟨τ, hτ⟩ := hconj σ
      rw [← hτ] at hσ ⊢
      exact hbK τ hσ
    · rw [show t - b = (t - s) + (s - b) by ring]
      exact w.map_add_lt hts hsb
  choose b hbH hbsep hR2 hR3 hlt using key
  refine ⟨b, hbH, hbsep, hR2, hR3, fun γ hγ => ?_⟩
  obtain ⟨n, hn⟩ := hg γ hγ
  exact ⟨n, lt_of_lt_of_le (hlt n) hn⟩

end Tower

/-! ### Part B: the chart part of the choices, from Lemma QF -/

section Choices

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- **The data of Lemma 9.100.5 that Step 7 uses** (Volume 9 of the handbook). The monomial parameters `u` and the coordinate `w` generate the maximal ideal of `R_V`, and the `u` come from `C₁`. The polynomial `ψ = Σ_j ζ̄_j Y^j` over `k` is nonconstant (Step 6: `ζ̄_{j₀} = 1` with `j₀ ≥ 1`). The element `η₀ ∈ C₁` is `ψ(c₀ + w)` modulo `(u)` (Step 7, by `T5LemmaQF.sub_mem_of_congr` and `T5LemmaQF.sum_sub_aeval_mem`). -/
def ChartStepSeven (RV : Type*) [CommRing RV] [IsLocalRing RV] [Algebra k RV] {C₁ : Type*}
    [CommRing C₁] (κ : C₁ →+* RV) : Prop :=
  ∃ (u : Finset RV) (wV : RV) (ψ : k[X]) (c₀ : k) (η₀ : C₁),
    Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV ∧ (∀ y ∈ u, ∃ c : C₁, κ c = y) ∧
      0 < ψ.natDegree ∧ κ η₀ - aeval (algebraMap k RV c₀ + wV) ψ ∈ Ideal.span (u : Set RV)

variable {G : IntermediateField F Ω}

/-- **Lemma 9.100.5, Step 7, gives the chart part of the choices** (Volume 9 of the handbook). Let `C₁ ⊆ F` map into `R_V` by `κ`, compatibly with the inclusions. If the data of Step 7 hold, then the maximal ideal of `R_V` lies in the radical of `(m_{R_V} ∩ C₁) R_V`. So `(u, η)` with `η = η₀ - ψ(c₀)` is a system of parameters in `C₁`. -/
theorem radical_of_chartStepSeven {V : IntermediateField k G} {RV : Subalgebra k V}
    [IsLocalRing RV] {C₁ : Subalgebra k F} {κ : C₁ →+* RV}
    (hκ : ∀ c : C₁, (((κ c : RV) : V) : G) = algebraMap F G c) (h : ChartStepSeven (k := k) RV κ) :
    maximalIdeal RV ≤ (((maximalIdeal RV).comap κ).map κ).radical := by
  obtain ⟨u, wV, ψ, c₀, η₀, hm, hu, hψ, hη⟩ := h
  have hkC : ∀ c : k, κ (algebraMap k C₁ c) = algebraMap k RV c := fun c => by
    apply Subtype.val_injective
    apply Subtype.val_injective
    rw [hκ]
    exact (IsScalarTower.algebraMap_apply k F G c).symm
  obtain ⟨-, hrad⟩ := step7_le_radical hm hψ c₀ hη
  obtain ⟨hηm, -⟩ := step7_le_radical hm hψ c₀ hη
  refine hrad.trans (Ideal.radical_mono ?_)
  have humem : ∀ y ∈ u, y ∈ maximalIdeal RV := fun y hy =>
    hm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ hy)
  rw [Ideal.span_le]
  rintro x (rfl | hx)
  · have hc : κ (η₀ - algebraMap k C₁ (ψ.eval c₀)) =
        κ η₀ - algebraMap k RV (ψ.eval c₀) := by rw [map_sub, hkC]
    rw [← hc]
    refine Ideal.mem_map_of_mem κ ?_
    rw [Ideal.mem_comap, hc]
    exact hηm
  · obtain ⟨c, rfl⟩ := hu x hx
    exact Ideal.mem_map_of_mem κ (humem _ hx)

variable (k F) in
/-- **Lemma 9.100.5, Steps 1 to 6, with Construction 9.96.9 and Theorem 9.85.14** (Volume 9 of the handbook). The choices of Section 4 of the note "tstar" as in `T5KrasnerChartParts.KrasnerChoices`, with the data of Step 7 of Lemma QF (`ChartStepSeven`) in place of the radical condition. The chart state `R_V` is the state of Lemma 9.100.5: its monomial parameters are Laurent monomials in `x`, and it has a system of parameters `(u, η)` with `η ∈ U`. Its proof uses Lemma 9.100.3 (the étale lift with the primitive element `t₂`) and Lemma 9.100.4 (the rational chart of `K₀(V₀)`), whose estimates are in `T5LemmaQF`. This is a named statement, not an axiom. -/
def LemmaQFChoices (W : ValuationSubring Ω) : Prop :=
  ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
    ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) →
      ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V)
        (_ : IsLocalRing RV) (DV : Finset RV) (ξV : RV) (YV : Finset RV) (C₁ : Subalgebra k F)
        (_ : Algebra.FiniteType k C₁) (κ : C₁ →+* RV) (Φ : F[X]) (roots : Finset Ω) (b : G)
        (t₁ π ϖ : F) (ω : G),
        Φ.Monic ∧ Irreducible Φ ∧ Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β) ∧
        (b : Ω) ∈ roots ∧ π ≠ 0 ∧ ϖ ≠ 0 ∧
        algebraMap F G t₁ = b + algebraMap F G π * ω ∧
        Transcendental V ω ∧ (∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q) ∧
        (W.comap (algebraMap G Ω)).valuation ω < 1 ∧
        (∀ y : V, ∃ H : F[X], (y : G) = aeval b H) ∧
        IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV ∧
        (∀ x : RV, ∃ c : k, x - algebraMap k RV c ∈ maximalIdeal RV) ∧
        IsRegularSystemOfParameters (insert ξV YV) ∧ ξV ∉ YV ∧ DV ⊆ YV ∧
        (∀ y ∈ YV, ∃ f : F, algebraMap F G f = ((y : V) : G)) ∧
        (∀ c : C₁, (((κ c : RV) : V) : G) = algebraMap F G c) ∧
        ChartStepSeven (k := k) RV κ ∧
        psiPoly roots (algebraMap F Ω π) ∈ lifts (algebraMap C₁ Ω) ∧
        chiPoly roots (algebraMap F Ω ϖ) ∈ lifts (algebraMap C₁ Ω) ∧
        chiInvPoly roots (algebraMap F Ω ϖ) ∈ lifts (algebraMap C₁ Ω) ∧
        ChartSolves W D₀ P V RV DV ω

variable {W : ValuationSubring Ω}

/-- **The chart part of `KrasnerChoices`** (Volume 9, Lemma 9.100.5, Step 7, of the handbook). The choices of Lemma QF give the choices of Section 4 of the note "tstar". The radical condition comes from Step 7 (`radical_of_chartStepSeven`). -/
theorem krasnerChoices_of_lemmaQFChoices (h : LemmaQFChoices k F W) : KrasnerChoices k F W := by
  intro A₀ D₀ hA₀ P hP
  obtain ⟨G, hG, V, RV, hlocV, DV, ξV, YV, C₁, hC₁, κ, Φ, roots, b, t₁, π, ϖ, ω, hmonic, hirr,
    hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV, hrsop, hξY, hDY, hYF, hκ, h7,
    hΨ, hχ, hχi, hsolve⟩ := h A₀ D₀ hA₀ P hP
  exact ⟨G, hG, V, RV, hlocV, DV, ξV, YV, C₁, hC₁, κ, Φ, roots, b, t₁, π, ϖ, ω, hmonic, hirr,
    hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV, hrsop, hξY, hDY, hYF, hκ,
    radical_of_chartStepSeven hκ h7, hΨ, hχ, hχi, hsolve⟩

/-! ### Part C: Theorem A -/

variable (k F W) in
/-- **Theorem 9.100.10, items (a) to (f)** (Volume 9 of the handbook). A Krasner tower `b` for `t` over `U` with values in `H` gives the choices of Lemma QF. The level `V_n = U(b_n)` is chosen by Construction 9.96.9, Steps 1 to 6, with Lemma 9.100.2 in place of the lemmas of Part A of Section 9.96, and its state is the state of Lemma 9.100.5. Conditions (R0) and (R1) are not used. This is a named statement, not an axiom. -/
def TowerChoices (U : Type*) [Field U] [Algebra U Ω] (H : Set Ω) (t : Ω) : Prop :=
  ∀ b : ℕ → Ω, IsKrasnerTower W.valuation U H t b → LemmaQFChoices k F W

/-- **Theorem 9.100.10 (Theorem A: T* without (R0) and (R1))** (Volume 9 of the handbook). Let `F` have a state, let the isolation criterion (Theorem 9.87.5) hold, and let `t` have a Krasner tower over `U`. If the tower gives the choices of Lemma QF (`TowerChoices`), then M(`F`) holds. The chart part comes from Lemma 9.100.5, Step 7 (`krasnerChoices_of_lemmaQFChoices`), and the rest from Theorem 7.1 of the note "tstar" (`hasPropertyM_of_krasnerChoices`). -/
theorem hasPropertyM_of_isKrasnerTower {U : Type*} [Field U] [Algebra U Ω] {H : Set Ω} {t : Ω}
    {b : ℕ → Ω}
    (hstate : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D)
    (hiso : IsolationCriterion k F W) (hKT : IsKrasnerTower W.valuation U H t b)
    (hT : TowerChoices k F W U H t) : HasPropertyM k (W.comap (algebraMap F Ω)) :=
  hasPropertyM_of_krasnerChoices hstate hiso (krasnerChoices_of_lemmaQFChoices (hT b hKT))

end Choices

/-! ### Part E: M on the Krasner class -/

section Corollary

/-- **The class of Corollary 9.100.15** (Volume 9 of the handbook). The data with `m ≥ 2` such that CKA(`E₂`, `t₁`) or CKA(`E₁`, `t₂`) holds, with `E_j = k(x, t_j)` seen in `Ω`. By Lemma 9.98.4 this says that `t₁` is Krasner approximable over `L_{t₂}` or `t₂` is Krasner approximable over `L_{t₁}`. It contains the Krasner class `𝒦_i` and its mirror. -/
def krasnerClassGeTwo : DataClass.{u} :=
  fun k F Ω _ _ _ _ _ _ _ W m x t₁ t₂ => 2 ≤ m ∧
    (IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x)))
        (algebraMap F Ω t₁) ∨
      IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x)))
        (algebraMap F Ω t₂))

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **Theorem 9.100.12 with Lemma 9.98.4, on one field** (Volume 9 of the handbook). If `t₁` is Krasner approximable over `E₂ = k(x, t₂)` in the sense of CKA, then `t₁` has a Krasner tower over `U = E₂` with values in `F^h`. The same holds with `t₁` and `t₂` exchanged. Lean has no closure `L_{t₂}`; `exists_isKrasnerTower` proves the conclusion from `FactBKrasnerStep` for each field `L ⊇ U` on which the automorphisms keep the valuation. This is a named statement, not an axiom. -/
def TowerOfApproximable (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  (IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x)))
      (algebraMap F Ω t₁) →
    ∃ b, IsKrasnerTower W.valuation (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x)))
      (henselizationOver (F := F) W : Set Ω) (algebraMap F Ω t₁) b) ∧
  (IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x)))
      (algebraMap F Ω t₂) →
    ∃ b, IsKrasnerTower W.valuation (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x)))
      (henselizationOver (F := F) W : Set Ω) (algebraMap F Ω t₂) b)

variable (k F) in
/-- **The inputs of Theorem A on one field** (Volume 9, proof of Corollary 9.100.15, of the handbook): `F` has a state, the isolation criterion holds, Theorem B holds (`TowerOfApproximable`), and the towers in both orders give the choices of Lemma QF (`TowerChoices`). -/
def TheoremAInputs (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  (∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D) ∧
    IsolationCriterion k F W ∧ TowerOfApproximable k W x t₁ t₂ ∧
    TowerChoices k F W (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x)))
      (henselizationOver (F := F) W : Set Ω) (algebraMap F Ω t₁) ∧
    TowerChoices k F W (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x)))
      (henselizationOver (F := F) W : Set Ω) (algebraMap F Ω t₂)

/-- **Corollary 9.100.15 on one field** (Volume 9 of the handbook). Let `F` be in the class `krasnerClassGeTwo`, and let the inputs of Theorem A hold. Then M(`F`) holds. In the first order Theorem B gives a Krasner tower for `t₁` over `k(x, t₂)`, and in the mirror order for `t₂` over `k(x, t₁)`; then Theorem A gives M. -/
theorem hasPropertyM_of_theoremAInputs {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hK : krasnerClassGeTwo k F Ω (W.comap (algebraMap F Ω)) W m x t₁ t₂)
    (hin : TheoremAInputs k F W x t₁ t₂) : HasPropertyM k (W.comap (algebraMap F Ω)) := by
  obtain ⟨hst, hiso, ⟨hB₁, hB₂⟩, hT₁, hT₂⟩ := hin
  rcases hK.2 with h | h
  · obtain ⟨b, hb⟩ := hB₁ h
    exact hasPropertyM_of_isKrasnerTower hst hiso hb hT₁
  · obtain ⟨b, hb⟩ := hB₂ h
    exact hasPropertyM_of_isKrasnerTower hst hiso hb hT₂

/-- **The inputs of Corollary 9.100.17** (Volume 9 of the handbook). The inputs of Theorem A hold on each field of the data of T5-R in the class `krasnerClassGeTwo`. -/
def CorollaryInputs (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        krasnerClassGeTwo k F Ω V W m x t₁ t₂ → TheoremAInputs k F W x t₁ t₂

variable {p : ℕ}

/-- **Corollary 9.100.17, part 1** (Volume 9 of the handbook). M holds on each field of the data of T5-R in the class `krasnerClassGeTwo`, so on `𝒦_i` and its mirror for every `m ≥ 2`, from the inputs of Theorem A. -/
theorem propertyMKrasner_of_inputs (h : CorollaryInputs.{u} p) :
    PropertyMKrasner.{u} p krasnerClassGeTwo := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
  subst hW
  exact hasPropertyM_of_theoremAInputs hK (h hp k F Ω _ W rfl hk hV m x t₁ t₂ hd hK)

/-- **Corollary 9.100.17, part 2: CP2'** (Volume 9 of the handbook). CP2' holds for the class `krasnerClassGeTwo`, from the inputs of Theorem A (Proposition 9.69.2, part 1). -/
theorem cpTwoPrime_of_inputs (h : CorollaryInputs.{u} p) :
    CPTwoPrime.{u} p krasnerClassGeTwo :=
  cpTwoPrime_iff_propertyMKrasner.mpr (propertyMKrasner_of_inputs h)

/-- **Corollary 9.100.17, parts 3 and 4: (N1-K) and (N2-K)** (Volume 9 of the handbook). (N1-K) and (N2-K) hold for the class `krasnerClassGeTwo`, from the inputs of Theorem A (Proposition 9.69.2, part 2). -/
theorem krasnerN_of_inputs (h : CorollaryInputs.{u} p) :
    KrasnerNOne.{u} p krasnerClassGeTwo ∧ KrasnerNTwo.{u} p krasnerClassGeTwo :=
  cpTwoPrime_iff.mp (cpTwoPrime_of_inputs h)

end Corollary

end T5CPTwoPrime

end Singularity
