/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ConstructionQF
import Singularity.Valuation.T5ChartSolves

/-!
# The common core of `QFChartInput` and `ChartData`, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It unifies the two open named statements of Lemma 9.100.5 (Lemma QF) of the handbook: `T5ConstructionQF.QFChartInput` and `T5ChartSolves.ChartData`. Both hold the data of Construction 9.96.9 and of Lemma 9.100.5 for one problem. `QFChartInput` holds the consequence `ChartSolves` of these data (Theorem 9.85.14, Step 4), and `ChartData` holds the chart expansions and the monomials (Theorem 9.85.14, Steps 1 to 3). The file states one smaller named statement `QFChartCore` and proves both from it.

`QFChartCore` is `QFChartInput` with two changes.

* It does not mention the problem `(A₀, D₀, P)`. It asks for the data for each finite set `Σ' ⊆ F^×`. Step 1 of the proof of Theorem 9.85.14 makes this set from the problem (`exists_problemSet_forall`), and the set does not depend on the field `G`.
* In place of `ChartSolves` it holds the choices of Construction 9.96.9, Step 3 (the hypotheses of Lemma 9.85.12 for `b` and `π`, `T5DenseTower.IsApprox`) and Step 6 (the set `Σ_V` of the elements `s_V`, the coefficients `c_{P,i}` and `1` is monomial and totally ordered by divisibility in `R_V`). These are the data of Theorem 9.85.14, Steps 2 and 3. `T5ChartSolves.chartData_of_approx` gives `ChartData` from them (Lemma 9.85.12 and rule (C)), and `T5ChartSolves.chartSolves_of_chartData` gives `ChartSolves` (Step 4).

So `QFChartCore` holds only choices of elements and rings with prescribed values and prescribed memberships. Each statement in it that is a consequence of other statements in it is now proved.

## Main definitions

* The named statement, which is not an axiom:
  * `QFChartCore`: the choices of Construction 9.96.9 and of Lemma 9.100.5, Steps 1 to 6, for a finite set `Σ' ⊆ F^×`.

## Main results

* `exists_problemSet_forall`: **Theorem 9.85.14, Step 1**, with one set `Σ'` for all fields `G`.
* `exists_chartData_of_qfChartCore`: `ChartData` for each problem from `QFChartCore`.
* `qfChartInput_of_qfChartCore`: `QFChartInput` from `QFChartCore`.
* `qfStepFourData_of_qfChartCore`: `T5LemmaQFSteps.QFStepFourData` from `QFChartCore`.
* `lemmaQFChoices_of_qfChartCore`: `T5CPTwoPrime.LemmaQFChoices` from `QFChartCore`.

## What is open

The statement `QFChartCore` is not proved in Lean. It asks for these choices, each with prescribed values.

* Construction 9.96.9, Steps 2 and 3: a level `b` of the Krasner tower with `V = U(b)`, a monomial `π` with `t₁ = b + π ω` and `w(ω) < 1`, and the bounds `ν(c_{P,i}) ≥ 0` of Lemma 9.85.12 for the polynomials of Step 1.
* Construction 9.96.9, Step 5: the coefficients `Ξ` of `Ψ`, `χ_v` and `χ_{1/v}`.
* Lemma 9.100.5, Step 1: the coordinate `V₀` of Theorem 4.6.15, part 1. Step 3: the elements `d` and `a` of Lemma 9.100.3 with the bound (3b).
* Lemma 9.100.4: the Taylor point `c` of Lemma 4.6.12, the monomial `ℓ`, the residue `c₀` and the chart `u` of Lemma 4.6.10 that puts `Σ₊` in `R₀ = k[u]_{(u)}`.
* Lemma 9.100.5, Steps 5 and 6: the rings `R₁` and `R_V` of the étale lifts of Lemmas 9.100.3 and 4.6.14, with the regular system of parameters `(u, w)`.

These need the henselization inside a given field, the distance of Kaplansky and the regular local rings of the étale lift. Mathlib does not have them in the needed form.

## References

* The handbook, Volume 9, Section 9.96: Construction 9.96.9. Section 9.100: Lemmas 9.100.3, 9.100.4 and 9.100.5. Section 9.85: Lemma 9.85.12 and Theorem 9.85.14. Section 4.6: Lemmas 4.6.10, 4.6.12 and 4.6.14 and Theorem 4.6.15.
* The research note "cp2m3" of Target T5 and its referee reports "cp2m3-qf" and "s9100".
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5QFChartCore

open T9Rules T5ValueAscent T2MonomialTransform T5DescentStates T5PolynomialChart T5KrasnerChartParts
  T5DenseTower T5LemmaQF T5CPTwoPrime T5LemmaQFSteps T5ConstructionQF T5ChartSolves

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-! ### Step 1 for all fields `G` -/

section StepOne

variable (W : ValuationSubring Ω)

/-- **Theorem 9.85.14, Step 1, for all fields `G`** (Volume 9 of the handbook). Let `(A₀, D₀)` be a state of `F` and `P ⊆ F` finite. There is a finite set `Σ' ⊆ F` with `1 ∈ Σ'`, `D₀ ⊆ Σ'` and `P ⊆ Σ'`, whose elements are not zero if those of `P` are not zero, such that for each field `G` between `F` and `Ω`, `A₀` lies in the localization at the elements of value 1 of each ring `R ⊆ G` that contains the elements of `Σ'` of value at most 1. This is `T5ChartSolves.exists_problemSet` with the field `G` chosen after the set `Σ'`. -/
theorem exists_problemSet_forall {A₀ : Subalgebra k F} {D₀ : Finset A₀}
    (hA₀ : IsState (W.comap (algebraMap F Ω)) A₀ D₀) (P : Finset F) :
    ∃ S : Finset F, 1 ∈ S ∧ (∀ x ∈ D₀, (x : F) ∈ S) ∧ P ⊆ S ∧
      ((∀ s ∈ P, s ≠ 0) → ∀ s ∈ S, s ≠ 0) ∧
      ∀ (G : IntermediateField F Ω) (R : Subalgebra k G),
        (∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ R) →
        ∀ a ∈ A₀, algebraMap F G a ∈ locSubalgebra (W.comap (algebraMap G Ω)) R := by
  have hess : Algebra.EssFiniteType k A₀ := by obtain ⟨_, h, -⟩ := hA₀; exact h
  obtain ⟨σ, hσ⟩ := exists_map_mem_locSubalgebra (V := W.comap (algebraMap F Ω)) A₀
    (AlgHom.id k F) (fun a ha => hA₀.valuation_eq_one_of_isUnit ha)
  refine ⟨insert 1 ((σ.image fun a : A₀ => (a : F)).filter (· ≠ 0) ∪
    D₀.image (fun x : A₀ => (x : F)) ∪ P), Finset.mem_insert_self _ _, fun x hx => ?_,
    fun s hs => ?_, fun hP s hs => ?_, fun G R hR a ha => ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hx)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact one_ne_zero
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · exact (Finset.mem_filter.mp hs).2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        exact hA₀.ne_zero hx
    · exact hP s hs
  · have hσR : ∀ a ∈ σ, AlgHom.id k F a ∈ R.comap (IsScalarTower.toAlgHom k F G) := by
      intro a haσ
      by_cases h0 : (a : F) = 0
      · rw [AlgHom.id_apply, h0]
        exact Subalgebra.zero_mem _
      exact (Subalgebra.mem_comap _ _ _).mpr (hR _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haσ, h0⟩)))) (hA₀.mem a.2))
    obtain ⟨x, hx, z, hz, hvz, hxz⟩ := hσ _ hσR ⟨a, ha⟩
    have hxa : a = x / z := hxz
    refine ⟨algebraMap F G x, hx, algebraMap F G z, hz, ?_, by rw [hxa, map_div₀]⟩
    exact (valuation_comap_eq_one_iff W (algebraMap G Ω) (algebraMap F G z)).mpr
      ((valuation_comap_eq_one_iff W (algebraMap F Ω) z).mp hvz)

end StepOne

/-! ### The named statement -/

section Core

variable (k F) in
/-- **The choices of Construction 9.96.9 and of Lemma 9.100.5, Steps 1 to 6, for a finite set `Σ'`** (Volume 9 of the handbook: Section 9.96, Construction 9.96.9; Section 9.100, Lemmas 9.100.3, 9.100.4 and 9.100.5; Section 9.85, Lemma 9.85.12 and Theorem 9.85.14, Steps 2 and 3; Section 4.6, Lemmas 4.6.10, 4.6.12 and 4.6.14 and Theorem 4.6.15, part 1). For each finite set `Σ' ⊆ F^×` there are these data.

* Construction 9.96.9, Steps 2 and 3: a field `G ∈ Ext(F)` and a subfield `V` of `G`, a monic irreducible `Φ` over `F` with the roots `roots` in `Ω`, a root `b ∈ V` such that each element of `V` is a polynomial in `b` over `F`, and `t₁, π ≠ 0 ∈ F` and `ω ∈ G` with `t₁ = b + π ω`, `ω` transcendental over `V`, `G = V(ω)` and `w(ω) < 1`. The element `π` lies in `V` (as `πV`).
* Construction 9.96.9, Step 3 (Theorem 9.85.14, Step 2): each `s ∈ Σ'` is `P_s(t₁)/Q_s(t₁)` with polynomials over `V` that satisfy the hypotheses of Lemma 9.85.12 for `b` and `π` (`IsApprox`).
* Lemma 9.100.5, parts 1 and 2: a state `(R_V, D_V)` of `V` with residue field `k`, a regular system of parameters `(ξ, Y)` with `D_V ⊆ Y ⊆ F`, the elements `u` of `Ξ` and `w` with `m_{R_V} = (u, w)`.
* Construction 9.96.9, Step 6 (Theorem 9.85.14, Step 3): the set `Σ_V` (`T5ChartSolves.sigmaV`) is monomial and totally ordered by divisibility in `R_V`.
* Lemma 9.100.5, Steps 1 to 3: `V₀ = c + ℓ (c₀ + w)` with `ℓ ≠ 0` and `c₀ ∈ k^×`, `t₂ = a + d Z₁` with `Z₁ ∈ R_V`, `a = P(V₀)/Q(V₀)` with `P`, `Q` and `c` over `K₀`, and the bound (3b) `ν(t₂ - a) > ν(d) > dist(t₂, K₀)`.
* Lemma 4.6.12: `c` is a Taylor point of `Q` for `V₀`.
* Lemma 4.6.10 and Lemma 9.100.4 (d): each element of `Σ₊` (`T5ConstructionQF.qfSigmaPlus`) of value at least `0` lies in `R₀ = k[u]_{(u)}`.
* Construction 9.96.9, Step 5: the coefficients of `Ψ`, `χ_v` and `χ_{1/v}` lie in `Ξ ⊆ R_V`, with `ϖ ≠ 0`.

This is a named statement, not an axiom. -/
def QFChartCore (W : ValuationSubring Ω) : Prop :=
  ∀ S : Finset F, (∀ s ∈ S, s ≠ 0) →
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V)
      (_ : IsLocalRing RV) (DV : Finset RV) (ξV : RV) (YV : Finset RV) (Ξ : Finset F)
      (Φ : F[X]) (roots : Finset Ω) (b : V) (t₁ π ϖ : F) (ω : G) (u : Finset RV) (wV : RV)
      (c₀ : k) (Pa Qa : F[X]) (t₂ c ℓ d : F) (a V₀ : Ω) (Z₁ : RV) (K₀ : Subfield F)
      (δ : W.ValueGroup) (πV : V) (num den : F → V[X]),
      Φ.Monic ∧ Irreducible Φ ∧ Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β) ∧
      ((b : G) : Ω) ∈ roots ∧ π ≠ 0 ∧ ϖ ≠ 0 ∧
      algebraMap F G t₁ = (b : G) + algebraMap F G π * ω ∧
      Transcendental V ω ∧ (∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q) ∧
      (W.comap (algebraMap G Ω)).valuation ω < 1 ∧
      (∀ y : V, ∃ H : F[X], (y : G) = aeval (b : G) H) ∧
      IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV ∧
      (∀ x : RV, ∃ c : k, x - algebraMap k RV c ∈ maximalIdeal RV) ∧
      IsRegularSystemOfParameters (insert ξV YV) ∧ ξV ∉ YV ∧ DV ⊆ YV ∧
      (∀ y ∈ YV, ∃ f : F, algebraMap F G f = ((y : V) : G)) ∧
      (∀ x ∈ Ξ, ∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV ∧
      (∀ y ∈ u, ∃ x ∈ Ξ, algebraMap F G x = ((y : V) : G)) ∧
      ℓ ≠ 0 ∧ c₀ ≠ 0 ∧
      algebraMap F Ω t₂ = a + algebraMap F Ω d * (((Z₁ : V) : G) : Ω) ∧
      V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * (((algebraMap k RV c₀ + wV : RV) : V) : G) ∧
      a * (Qa.map (algebraMap F Ω)).eval V₀ = (Pa.map (algebraMap F Ω)).eval V₀ ∧
      c ∈ K₀ ∧ (∀ n, Pa.coeff n ∈ K₀) ∧ (∀ n, Qa.coeff n ∈ K₀) ∧
      (∀ α ∈ K₀, δ ≤ W.valuation (algebraMap F Ω (t₂ - α))) ∧
      W.valuation (algebraMap F Ω t₂ - a) < W.valuation (algebraMap F Ω d) ∧
      W.valuation (algebraMap F Ω d) < δ ∧
      (∀ j, 1 ≤ j → W.valuation (algebraMap F Ω ((taylor c Qa).coeff j) *
        (V₀ - algebraMap F Ω c) ^ j) < W.valuation ((Qa.map (algebraMap F Ω)).eval V₀)) ∧
      (∀ x ∈ qfSigmaPlus Pa Qa c ℓ d, W.valuation (algebraMap F Ω x) ≤ 1 →
        ∃ r : RV, ((r : V) : G) = algebraMap F G x ∧ InChartRing k u r) ∧
      (∀ n, (psiPoly roots (algebraMap F Ω π)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
      (∀ n, (chiPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
      (∀ n, (chiInvPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
      (πV : G) = algebraMap F G π ∧
      (∀ s ∈ S, algebraMap F G s =
        aeval (algebraMap F G t₁) (num s) / aeval (algebraMap F G t₁) (den s)) ∧
      (∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (num s) b πV) ∧
      (∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (den s) b πV) ∧
      (∀ x ∈ sigmaV S num den b πV, IsMonomial RV DV x) ∧
      IsTotallyOrderedByDivisibility RV (sigmaV S num den b πV)

variable {W : ValuationSubring Ω}

/-- The element `t₁ = b + π ω` in the form of `T5ChartSolves.chartData_of_approx`, and `π ≠ 0` in `V`. -/
theorem approx_of_level {G : IntermediateField F Ω} {V : IntermediateField k G} {b πV : V}
    {t₁ π : F} {ω : G} (hπ : π ≠ 0) (hπV : (πV : G) = algebraMap F G π)
    (ht₁ : algebraMap F G t₁ = (b : G) + algebraMap F G π * ω) :
    πV ≠ 0 ∧ algebraMap F G t₁ = algebraMap V G b + algebraMap V G πV * ω := by
  refine ⟨fun h0 => hπ ?_, ?_⟩
  · have h1 : algebraMap F G π = 0 := by rw [← hπV, h0]; rfl
    exact (map_eq_zero_iff _ (algebraMap F G).injective).1 h1
  · rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, hπV]
    exact ht₁

/-- **Theorem 9.85.14, Steps 1 to 3, from `QFChartCore`** (Volume 9 of the handbook). For each problem `(A₀, D₀, P)` of `F` with `P ⊆ F^×`, `QFChartCore` gives a field `G ∈ Ext(F)`, a subfield `V`, a state `(R_V, D_V)` of `V` and an element `ω` transcendental over `V` with `ChartData`. Step 1 is `exists_problemSet_forall`, and Steps 2 and 3 are `T5ChartSolves.chartData_of_approx`. -/
theorem exists_chartData_of_qfChartCore (h : QFChartCore k F W) {A₀ : Subalgebra k F}
    {D₀ : Finset A₀} (hA₀ : IsState (W.comap (algebraMap F Ω)) A₀ D₀) {P : Finset F}
    (hP : ∀ s ∈ P, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V) (DV : Finset RV)
      (ω : G), IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV ∧
        Transcendental V ω ∧ ChartData W D₀ P V RV DV ω := by
  obtain ⟨S, hS1, hSD, hSP, hS0, hSA⟩ := exists_problemSet_forall W hA₀ P
  obtain ⟨G, hG, V, RV, -, DV, -, -, -, -, -, b, t₁, π, -, ω, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, πV, num, den, -, -, -, -, hπ, -, ht₁, htr, -, -, -, hstate, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hπV, hnd, hnum, hden, hmono, hord⟩ :=
    h S (hS0 hP)
  obtain ⟨hπV0, ht⟩ := approx_of_level hπ hπV ht₁
  exact ⟨G, hG, V, RV, DV, ω, hstate, htr, chartData_of_approx htr hπV0 ht hS1 hSD hSP (hSA G)
    num den hnd hnum hden hstate hmono hord⟩

/-- **Lemma 9.100.5, Steps 1 to 4, with Construction 9.96.9 and Theorem 9.85.14** (Volume 9 of the handbook). `QFChartCore` gives `QFChartInput`. The set `Σ'` of Step 1 comes from the problem (`exists_problemSet_forall`), `ChartData` comes from Steps 2 and 3 (`T5ChartSolves.chartData_of_approx`), and `ChartSolves` comes from Step 4 (`T5ChartSolves.chartSolves_of_chartData`). -/
theorem qfChartInput_of_qfChartCore (h : QFChartCore k F W) : QFChartInput k F W := by
  intro A₀ D₀ hA₀ P hP
  obtain ⟨S, hS1, hSD, hSP, hS0, hSA⟩ := exists_problemSet_forall W hA₀ P
  obtain ⟨G, hG, V, RV, hlocV, DV, ξV, YV, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa, t₂, c,
    ℓ, d, a, V₀, Z₁, K₀, δ, πV, num, den, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv,
    hbV, hstate, hresV, hrsop, hξY, hDY, hYF, hΞ, hspan, hu, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK,
    hQK, hδ, hta, hdδ, hT, hR₀, hΨ, hχ, hχi, hπV, hnd, hnum, hden, hmono, hord⟩ := h S (hS0 hP)
  obtain ⟨hπV0, ht⟩ := approx_of_level hπ hπV ht₁
  have hdata := chartData_of_approx htr hπV0 ht hS1 hSD hSP (hSA G) num den hnd hnum hden
    hstate hmono hord
  exact ⟨G, hG, V, RV, hlocV, DV, ξV, YV, Ξ, Φ, roots, (b : G), t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa,
    t₂, c, ℓ, d, a, V₀, Z₁, K₀, δ, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV,
    hstate, hresV, hrsop, hξY, hDY, hYF, hΞ, hspan, hu, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK, hQK, hδ,
    hta, hdδ, hT, hR₀, hΨ, hχ, hχi, chartSolves_of_chartData htr hdata⟩

/-- **Lemma 9.100.5, Steps 1 to 4** (Volume 9 of the handbook), from `QFChartCore`. -/
theorem qfStepFourData_of_qfChartCore (h : QFChartCore k F W) : QFStepFourData k F W :=
  qfStepFourData_of_qfChartInput (qfChartInput_of_qfChartCore h)

/-- **Lemma 9.100.5, Steps 1 to 7, with Construction 9.96.9 and Theorem 9.85.14** (Volume 9 of the handbook), from `QFChartCore`. -/
theorem lemmaQFChoices_of_qfChartCore (h : QFChartCore k F W) : LemmaQFChoices k F W :=
  lemmaQFChoices_of_qfChartInput (qfChartInput_of_qfChartCore h)

end Core

end T5QFChartCore

end Singularity
