/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CPTwoPrime

/-!
# Lemma QF: Steps 4 to 7 and the ring `C₁`, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It reduces the named statement `T5CPTwoPrime.LemmaQFChoices` (Lemma 9.100.5 of the handbook, Steps 1 to 6, with Construction 9.96.9 and Theorem 9.85.14) to the existence of concrete data, and it proves the steps of Lemma 9.100.5 that act on given data.

The statement `LemmaQFChoices` asks for a finitely generated `k`-subalgebra `C₁` of `F`, a ring map `κ : C₁ → R_V` that is compatible with the inclusions, the data of Step 7 (`ChartStepSeven`), and lifts of the polynomials `Ψ_π`, `χ_v` and `χ_{1/v}` to `C₁`. Here these are all made from one finite set `Ξ ⊆ F ∩ R_V`: the ring `C₁` is the `k`-algebra that `Ξ` generates, and `κ` is the inclusion. So the new statement `QFChoicesData` asks only for elements, not for rings or maps. The smaller statement `QFStepFourData` asks for the data up to Step 4 in place of `ψ` and `η₀`, and Steps 4 to 7 are proved from it.

The steps of the proof of Lemma 9.100.5 that act on given data are proved here:

* Step 4: the expansion of `η₀ = (t₂ - α₀) Q(c)² / ϖ₀` from `t₂ = a + d Z₁` and `a Q(V₀) = P(V₀)` (`step4_expansion`).
* Steps 5 to 7: the polynomial `ψ` and the congruence `η₀ ≡ ψ(c₀ + w)` modulo the monomial parameters, from the residues of the coefficients of the expansion (`stepSeven_of_residues`).
* Construction of `C₁` and `κ` (`exists_chartMap`, `lemmaQFChoices_of_qfChoicesData`).

## Main definitions

* `step4Poly`, `step4Ratio`, `step4Theta`: the polynomial `J = P Q(c) - P(c) Q` of Step 4, the coefficients of the expansion of `η₀`, and the element `θ`.
* The named statements, which are not axioms:
  * `QFChoicesData`: the data of Lemma QF as elements of `F` and `R_V`.
  * `QFStepFourData`: the data of Lemma QF up to Step 4.

## Main results

* `step4_expansion`: **Lemma 9.100.5, Step 4**, the expansion of `η₀`.
* `stepSeven_of_residues`: **Lemma 9.100.5, Steps 5 to 7**, the polynomial `ψ` and the congruence for `η₀`.
* `exists_chartMap`: the ring map `κ : C₁ → R_V` for a subalgebra `C₁ ⊆ F ∩ R_V`.
* `lemmaQFChoices_of_qfChoicesData`: **Lemma 9.100.5, Steps 1 to 6**, from `QFChoicesData`.
* `qfChoicesData_of_qfStepFourData`: **Lemma 9.100.5, Steps 4 to 7**: `J ≠ 0`, the least term, the claim `ν(θ) > 0`, and the polynomial `ψ`.
* `lemmaQFChoices_of_qfStepFourData`: `LemmaQFChoices` from `QFStepFourData`.

## What is open

The statements `QFStepFourData` and `QFChoicesData` are not proved in Lean. `QFStepFourData` holds the level and the chart of Construction 9.96.9 (Theorem 4.6.15 and Lemma 4.6.14 of the note "tstar"), the choices of Steps 1 to 3 of Lemma 9.100.5, Proposition 4.6.13 with Lemma 9.100.4 (d), and Theorem 9.85.14, Steps 1 to 4 (`T5KrasnerChartParts.ChartSolves`).

## References

* The handbook, Volume 9, Section 9.100: Lemmas 9.100.4 and 9.100.5. Section 9.96: Construction 9.96.9. Section 9.85: Theorem 9.85.14.
* The research note "cp2m3" of Target T5 and its referee reports "cp2m3-qf" and "s9100".
-/

open Polynomial IsLocalRing IntermediateField Classical

namespace Singularity

namespace T5LemmaQFSteps

open T5DescentStates T5KrasnerChartParts T5LemmaQF T5CPTwoPrime

/-! ### Lemma 9.100.5, Step 4: the expansion of `η₀` -/

section Step4

variable {F K : Type*} [Field F] [Field K]

/-- **The polynomial `J` of Lemma 9.100.5, Step 4** (Volume 9 of the handbook): `J = P Q(c) - P(c) Q`. It has the root `c`. -/
noncomputable def step4Poly (P Q : F[X]) (c : F) : F[X] :=
  P * C (Q.eval c) - C (P.eval c) * Q

theorem eval_step4Poly_self (P Q : F[X]) (c : F) : (step4Poly P Q c).eval c = 0 := by
  simp [step4Poly, mul_comm]

/-- **The coefficients of the expansion of `η₀`** (Volume 9, Lemma 9.100.5, Step 4, of the handbook): `J^{[j]}(c) ℓ^j / ϖ` with `ϖ = J^{[i]}(c) ℓ^i`. -/
noncomputable def step4Ratio (P Q : F[X]) (c ℓ : F) (i j : ℕ) : F :=
  (taylor c (step4Poly P Q c)).coeff j * ℓ ^ j / ((taylor c (step4Poly P Q c)).coeff i * ℓ ^ i)

/-- **The element `θ` of Lemma 9.100.5, Step 4** (Volume 9 of the handbook): `θ = d Q(c)² / ϖ` with `ϖ = J^{[i]}(c) ℓ^i`. -/
noncomputable def step4Theta (P Q : F[X]) (c ℓ d : F) (i : ℕ) : F :=
  d * Q.eval c ^ 2 / ((taylor c (step4Poly P Q c)).coeff i * ℓ ^ i)

/-- **Lemma 9.100.5, Step 4: the expansion of `η₀`** (Volume 9 of the handbook). Let `f : F → K` be a map of fields. Let `t = a + d Z` and `a Q(V₀) = P(V₀)` in `K`, with `V₀ = c + ℓ e`, and let `Q(V₀) = Q(c) ε` with `Q(c) ≠ 0` and `ε ≠ 0`. Then, with `α₀ = P(c)/Q(c)` and `J = P Q(c) - P(c) Q`,

`(t - α₀) Q(c)² / ϖ = ε⁻¹ Σ_j (J^{[j]}(c) ℓ^j / ϖ) e^j + (d Q(c)² / ϖ) Z`.

Here `J^{[j]}(c)` is the coefficient of `X^j` in the Taylor expansion of `J` at `c`. -/
theorem step4_expansion (f : F →+* K) (P Q : F[X]) {t c ℓ d ϖ : F} {a Z e ε : K}
    (ht : f t = a + f d * Z)
    (ha : a * (Q.map f).eval (f c + f ℓ * e) = (P.map f).eval (f c + f ℓ * e))
    (hε : (Q.map f).eval (f c + f ℓ * e) = f (Q.eval c) * ε) (hQ : Q.eval c ≠ 0) (hε0 : ε ≠ 0)
    (hϖ : ϖ ≠ 0) :
    f ((t - P.eval c / Q.eval c) * Q.eval c ^ 2 / ϖ) =
      ε⁻¹ * ∑ j ∈ Finset.range ((step4Poly P Q c).natDegree + 1),
          f ((taylor c (step4Poly P Q c)).coeff j * ℓ ^ j / ϖ) * e ^ j +
        f (d * Q.eval c ^ 2 / ϖ) * Z := by
  have hlt : ((taylor c (step4Poly P Q c)).map f).natDegree < (step4Poly P Q c).natDegree + 1 :=
    natDegree_map_le.trans_lt (by rw [natDegree_taylor]; omega)
  have h1 : ((step4Poly P Q c).map f).eval (f c + f ℓ * e) =
      ∑ j ∈ Finset.range ((step4Poly P Q c).natDegree + 1),
        f ((taylor c (step4Poly P Q c)).coeff j) * (f ℓ * e) ^ j := by
    rw [show f c + f ℓ * e = f ℓ * e + f c by ring, ← taylor_eval, ← map_taylor,
      eval_eq_sum_range' hlt]
    simp only [coeff_map]
  have h2 : ((step4Poly P Q c).map f).eval (f c + f ℓ * e) =
      f (Q.eval c) * ε * (a * f (Q.eval c) - f (P.eval c)) := by
    simp only [step4Poly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub,
      eval_mul, eval_C]
    rw [← ha, hε]
    ring
  have hQ' : f (Q.eval c) ≠ 0 := (map_ne_zero f).2 hQ
  have hϖ' : f ϖ ≠ 0 := (map_ne_zero f).2 hϖ
  have hS : ∑ j ∈ Finset.range ((step4Poly P Q c).natDegree + 1),
      f ((taylor c (step4Poly P Q c)).coeff j * ℓ ^ j / ϖ) * e ^ j =
        f (Q.eval c) * ε * (a * f (Q.eval c) - f (P.eval c)) / f ϖ := by
    rw [← h2, h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div₀, map_mul, map_pow, mul_pow]
    ring
  rw [hS]
  simp only [map_div₀, map_mul, map_sub, map_pow]
  rw [ht]
  field_simp
  ring

end Step4

/-! ### Lemma 9.100.5, Steps 5 to 7: the polynomial `ψ` -/

section Step7

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- **Lemma 9.100.5, Steps 5 to 7** (Volume 9 of the handbook). Let `ζ_j ≡ ζ̄_j` modulo an ideal `I` for `j ∈ s`, with `ζ̄_j ∈ k`, and let `ζ̄_{j₀} ≠ 0` for some `j₀ ≥ 1` in `s`. Let `ε ≡ 1` and `θ ≡ 0` modulo `I`. Then `ψ = Σ_j ζ̄_j Y^j` is nonconstant, and `ε Σ_j ζ_j y^j + θ z ≡ ψ(y)` modulo `I`. With `ε = ε_Q⁻¹`, `y = c₀ + w` and `I = (u)`, this is the congruence `η₀ ≡ ψ(c₀ + w)` of Step 7. -/
theorem stepSeven_of_residues {I : Ideal R} (s : Finset ℕ) (ζ : ℕ → R) (ζbar : ℕ → k) {j₀ : ℕ}
    (hj₀ : j₀ ∈ s) (h1 : 1 ≤ j₀) (hz : ζbar j₀ ≠ 0)
    (hζ : ∀ j ∈ s, ζ j - algebraMap k R (ζbar j) ∈ I) {ε θ y z : R} (hε : ε - 1 ∈ I)
    (hθ : θ ∈ I) :
    ∃ ψ : k[X], 0 < ψ.natDegree ∧ ε * ∑ j ∈ s, ζ j * y ^ j + θ * z - aeval y ψ ∈ I := by
  refine ⟨∑ j ∈ s, C (ζbar j) * X ^ j, ?_,
    sub_mem_of_congr z hε hθ (sum_sub_aeval_mem s ζ ζbar y hζ)⟩
  have hc : (∑ j ∈ s, C (ζbar j) * X ^ j).coeff j₀ = ζbar j₀ := by
    simp [hj₀]
  exact lt_of_lt_of_le h1 (le_natDegree_of_ne_zero (hc ▸ hz))

end Step7

/-! ### The ring `C₁` and the map `κ` -/

section Choices

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- **The map `κ : C₁ → R_V`** of Lemma 9.100.5 (Volume 9 of the handbook). Let `C₁ ⊆ F` be a `k`-subalgebra whose elements lie in `R_V` in `G`. Then there is a ring map `κ : C₁ → R_V` that is compatible with the inclusions. -/
theorem exists_chartMap {G : IntermediateField F Ω} {V : IntermediateField k G}
    {RV : Subalgebra k V} {C₁ : Subalgebra k F}
    (hC : ∀ c : C₁, ∃ r : RV, ((r : V) : G) = algebraMap F G c) :
    ∃ κ : C₁ →+* RV, ∀ c : C₁, (((κ c : RV) : V) : G) = algebraMap F G c := by
  let f : C₁ →ₐ[k] G := (IsScalarTower.toAlgHom k F G).comp C₁.val
  have hf : ∀ c, f c ∈ RV.map V.val := by
    intro c
    obtain ⟨r, hr⟩ := hC c
    exact ⟨r, r.2, hr⟩
  let e := RV.equivMapOfInjective V.val Subtype.val_injective
  refine ⟨(e.symm.toAlgHom.comp (f.codRestrict _ hf)).toRingHom, fun c => ?_⟩
  have h := Subalgebra.coe_equivMapOfInjective_apply RV V.val Subtype.val_injective
    (e.symm (f.codRestrict _ hf c))
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

variable (k F) in
/-- **The data of Lemma QF as elements** (Volume 9, Lemma 9.100.5, Steps 1 to 6, with Construction 9.96.9 and Theorem 9.85.14, of the handbook). This is `LemmaQFChoices` with the ring `C₁`, the map `κ` and the lifts to `C₁` replaced by one finite set `Ξ ⊆ F` whose elements lie in `R_V`:

* the coefficients of `Ψ_π`, `χ_v` and `χ_{1/v}` lie in `Ξ`;
* the monomial parameters `u` and the element `η₀` lie in `Ξ`;
* `(w, u)` generates the maximal ideal of `R_V`, `ψ` over `k` is nonconstant, and `η₀ ≡ ψ(c₀ + w)` modulo `(u)` in `R_V` (Step 7).

This is a named statement, not an axiom. -/
def QFChoicesData (W : ValuationSubring Ω) : Prop :=
  ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
    ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) →
      ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V)
        (_ : IsLocalRing RV) (DV : Finset RV) (ξV : RV) (YV : Finset RV) (Ξ : Finset F)
        (Φ : F[X]) (roots : Finset Ω) (b : G) (t₁ π ϖ : F) (ω : G) (u : Finset RV) (wV : RV)
        (ψ : k[X]) (c₀ : k) (η₀ : F),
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
        (∀ x ∈ Ξ, ∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
        Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV ∧
        (∀ y ∈ u, ∃ x ∈ Ξ, algebraMap F G x = ((y : V) : G)) ∧
        0 < ψ.natDegree ∧ η₀ ∈ Ξ ∧
        (∃ r : RV, ((r : V) : G) = algebraMap F G η₀ ∧
          r - aeval (algebraMap k RV c₀ + wV) ψ ∈ Ideal.span (u : Set RV)) ∧
        (∀ n, (psiPoly roots (algebraMap F Ω π)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        (∀ n, (chiPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        (∀ n, (chiInvPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        ChartSolves W D₀ P V RV DV ω

variable {W : ValuationSubring Ω}

omit [Algebra k Ω] [IsScalarTower k F Ω] in
/-- A polynomial over `Ω` whose coefficients come from a set `Ξ ⊆ F` lifts to the `k`-algebra that `Ξ` generates. -/
theorem mem_lifts_adjoin {Ξ : Set F} {p : Polynomial Ω} (hp : ∀ n, p.coeff n ∈ algebraMap F Ω '' Ξ) :
    p ∈ lifts (algebraMap (Algebra.adjoin k Ξ) Ω) := by
  rw [lifts_iff_coeff_lifts]
  intro n
  obtain ⟨x, hx, hxn⟩ := hp n
  exact ⟨⟨x, Algebra.subset_adjoin hx⟩, hxn⟩

/-- **Lemma 9.100.5, Steps 1 to 6, with Construction 9.96.9 and Theorem 9.85.14** (Volume 9 of the handbook), from the data as elements. The ring `C₁` is the `k`-algebra that `Ξ` generates. It is of finite type, its elements lie in `R_V`, and `κ` is the inclusion (`exists_chartMap`). -/
theorem lemmaQFChoices_of_qfChoicesData (h : QFChoicesData k F W) : LemmaQFChoices k F W := by
  intro A₀ D₀ hA₀ P hP
  obtain ⟨G, hG, V, RV, hlocV, DV, ξV, YV, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, ψ, c₀, η₀, hmonic,
    hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV, hrsop, hξY, hDY, hYF, hΞ,
    hspan, hu, hψ, hη, ⟨r, hr, hrψ⟩, hΨ, hχ, hχi, hsolve⟩ := h A₀ D₀ hA₀ P hP
  let C₁ : Subalgebra k F := Algebra.adjoin k (Ξ : Set F)
  have hC₁ : Algebra.FiniteType k C₁ :=
    (Subalgebra.fg_iff_finiteType C₁).1 (Subalgebra.fg_adjoin_finset Ξ)
  let S : Subalgebra k F := (RV.map V.val).comap (IsScalarTower.toAlgHom k F G)
  have hCS : C₁ ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨r, hr⟩ := hΞ x hx
    exact ⟨r, r.2, hr⟩
  have hC : ∀ c : C₁, ∃ r : RV, ((r : V) : G) = algebraMap F G c := by
    intro c
    obtain ⟨r, hr, hrc⟩ := hCS c.2
    exact ⟨⟨r, hr⟩, hrc⟩
  obtain ⟨κ, hκ⟩ := exists_chartMap hC
  have hinj : Function.Injective fun r : RV => ((r : V) : G) :=
    Subtype.val_injective.comp Subtype.val_injective
  have h7 : ChartStepSeven (k := k) RV κ := by
    refine ⟨u, wV, ψ, c₀, ⟨η₀, Algebra.subset_adjoin hη⟩, hspan, fun y hy => ?_, hψ, ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hu y hy
      exact ⟨⟨x, Algebra.subset_adjoin hx⟩, hinj ((hκ _).trans hxy)⟩
    · have : κ ⟨η₀, Algebra.subset_adjoin hη⟩ = r := hinj ((hκ _).trans hr.symm)
      rw [this]
      exact hrψ
  exact ⟨G, hG, V, RV, hlocV, DV, ξV, YV, C₁, hC₁, κ, Φ, roots, b, t₁, π, ϖ, ω, hmonic, hirr,
    hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV, hrsop, hξY, hDY, hYF, hκ, h7,
    mem_lifts_adjoin hΨ, mem_lifts_adjoin hχ, mem_lifts_adjoin hχi, hsolve⟩

variable (k F) in
/-- **The data of Lemma QF up to Step 4** (Volume 9, Lemma 9.100.5, Steps 1 to 4, with Construction 9.96.9, Lemma 9.100.4 and Theorem 9.85.14, of the handbook). This is `QFChoicesData` with `ψ` and `η₀` replaced by the data of Steps 3 and 4:

* `t₂ = a + d Z₁` with `ν(t₂ - a) > ν(t₂ - α₀)` and `ν(d) > ν(t₂ - α₀)`, where `α₀ = P(c)/Q(c)` (Step 3);
* `a Q(V₀) = P(V₀)` with `V₀ = c + ℓ (c₀ + w)`, and `Q(V₀) = Q(c) ε` with `ε ≡ 1` modulo `(u)` (Step 4 and Proposition 4.6.13);
* for each least term `ϖ = J^{[i]}(c) ℓ^i` with `i ≥ 1`, each `J^{[j]}(c) ℓ^j / ϖ` lies in `R_V` with a residue in `k` modulo `(u)`, and `θ = d Q(c)² / ϖ` lies in `(u)` if `ν(θ) > 0` (Lemma 9.100.4 (d)).

This is a named statement, not an axiom. -/
def QFStepFourData (W : ValuationSubring Ω) : Prop :=
  ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
    ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) →
      ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V)
        (_ : IsLocalRing RV) (DV : Finset RV) (ξV : RV) (YV : Finset RV) (Ξ : Finset F)
        (Φ : F[X]) (roots : Finset Ω) (b : G) (t₁ π ϖ : F) (ω : G) (u : Finset RV) (wV : RV)
        (c₀ : k) (Pa Qa : F[X]) (t₂ c ℓ d : F) (a V₀ : Ω) (Z₁ ε : RV),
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
        (∀ x ∈ Ξ, ∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
        Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV ∧
        (∀ y ∈ u, ∃ x ∈ Ξ, algebraMap F G x = ((y : V) : G)) ∧
        ℓ ≠ 0 ∧ Qa.eval c ≠ 0 ∧ ε - 1 ∈ Ideal.span (u : Set RV) ∧
        algebraMap F Ω t₂ = a + algebraMap F Ω d * (((Z₁ : V) : G) : Ω) ∧
        V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * (((algebraMap k RV c₀ + wV : RV) : V) : G) ∧
        a * (Qa.map (algebraMap F Ω)).eval V₀ = (Pa.map (algebraMap F Ω)).eval V₀ ∧
        (Qa.map (algebraMap F Ω)).eval V₀ = algebraMap F Ω (Qa.eval c) * (((ε : V) : G) : Ω) ∧
        W.valuation (algebraMap F Ω t₂ - a) <
          W.valuation (algebraMap F Ω (t₂ - Pa.eval c / Qa.eval c)) ∧
        W.valuation (algebraMap F Ω d) <
          W.valuation (algebraMap F Ω (t₂ - Pa.eval c / Qa.eval c)) ∧
        (∀ i, 1 ≤ i → (taylor c (step4Poly Pa Qa c)).coeff i ≠ 0 →
          (∀ j, W.valuation (algebraMap F Ω ((taylor c (step4Poly Pa Qa c)).coeff j * ℓ ^ j)) ≤
            W.valuation (algebraMap F Ω ((taylor c (step4Poly Pa Qa c)).coeff i * ℓ ^ i))) →
          (∀ j, ∃ r : RV, ((r : V) : G) = algebraMap F G (step4Ratio Pa Qa c ℓ i j) ∧
            ∃ c' : k, r - algebraMap k RV c' ∈ Ideal.span (u : Set RV)) ∧
          (W.valuation (algebraMap F Ω (step4Theta Pa Qa c ℓ d i)) < 1 →
            ∃ r ∈ Ideal.span (u : Set RV), ((r : V) : G) = algebraMap F G (step4Theta Pa Qa c ℓ d i))) ∧
        (∀ n, (psiPoly roots (algebraMap F Ω π)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        (∀ n, (chiPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        (∀ n, (chiInvPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        ChartSolves W D₀ P V RV DV ω

set_option synthInstance.maxHeartbeats 200000 in
/-- **Lemma 9.100.5, Steps 4 to 7** (Volume 9 of the handbook). The data up to Step 4 give the data as elements. The proof follows the handbook. `J ≠ 0`, since otherwise `a = α₀`. The least term `ϖ₀ = J^{[j₀]}(c) ℓ^{j₀}` has `j₀ ≥ 1` (`T5LemmaQF.exists_leastTerm`). The claim `ν(θ) > 0` holds (`T5LemmaQF.valuation_theta_lt_one`). The expansion of `η₀ = (t₂ - α₀) Q(c)² / ϖ₀` (`step4_expansion`) shows that `η₀` lies in `R_V`, and its residues give `ψ` with `ζ̄_{j₀} = 1` (`stepSeven_of_residues`). -/
theorem qfChoicesData_of_qfStepFourData (h : QFStepFourData k F W) : QFChoicesData k F W := by
  intro A₀ D₀ hA₀ P hP
  obtain ⟨G, hG, V, RV, hlocV, DV, ξV, YV, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa, t₂, c,
    ℓ, d, a, V₀, Z₁, ε, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV,
    hrsop, hξY, hDY, hYF, hΞ, hspan, hu, hℓ, hQc, hε1, ht₂, hV₀, ha, hε, hta, hd, hdata, hΨ, hχ,
    hχi, hsolve⟩ := h A₀ D₀ hA₀ P hP
  subst hV₀
  let f : F →+* Ω := algebraMap F Ω
  let ρ : RV →+* Ω := (G.val.toRingHom).comp ((V.val.toRingHom).comp RV.val.toRingHom)
  let e : RV := algebraMap k RV c₀ + wV
  have ht₂' : f t₂ = a + f d * ρ Z₁ := ht₂
  have ha' : a * (Qa.map f).eval (f c + f ℓ * ρ e) = (Pa.map f).eval (f c + f ℓ * ρ e) := ha
  have hε2 : (Qa.map f).eval (f c + f ℓ * ρ e) = f (Qa.eval c) * ρ ε := hε
  have hta' : W.valuation (f t₂ - a) < W.valuation (f (t₂ - Pa.eval c / Qa.eval c)) := hta
  have hd' : W.valuation (f d) < W.valuation (f (t₂ - Pa.eval c / Qa.eval c)) := hd
  have hinj : Function.Injective fun r : RV => ((r : V) : G) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hum : Ideal.span (u : Set RV) ≤ maximalIdeal RV :=
    (Ideal.span_mono (Set.subset_insert _ _)).trans hspan.le
  have hone : (1 : RV) ∉ Ideal.span (u : Set RV) := fun h1 =>
    (maximalIdeal.isMaximal RV).ne_top ((Ideal.eq_top_iff_one _).2 (hum h1))
  -- `ε` is a unit of `R_V` of value 1
  have hεu : IsUnit ε := by
    by_contra hn
    have hm : ε ∈ maximalIdeal RV := (mem_maximalIdeal ε).2 hn
    have h1 : ε - (ε - 1) ∈ maximalIdeal RV := Ideal.sub_mem _ hm (hum hε1)
    rw [sub_sub_cancel] at h1
    exact (maximalIdeal.isMaximal RV).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨ε', hεε'⟩ : ∃ ε' : RV, ε * ε' = 1 := ⟨_, hεu.mul_val_inv⟩
  have hv1 : ∀ r : RV, W.valuation (ρ r) ≤ 1 := fun r =>
    (W.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1
      (ValuationSubring.mem_comap.1 (hstate.mem r.2)))
  have hρεε : ρ ε * ρ ε' = 1 := by rw [← map_mul, hεε', map_one]
  have hρε0 : ρ ε ≠ 0 := left_ne_zero_of_mul_eq_one hρεε
  have hvε : W.valuation (ρ ε) = 1 := by
    have h1 := congrArg W.valuation hρεε
    rw [map_mul, map_one] at h1
    refine le_antisymm (hv1 ε) ?_
    calc (1 : _) = W.valuation (ρ ε) * W.valuation (ρ ε') := h1.symm
      _ ≤ W.valuation (ρ ε) * 1 := by have := hv1 ε'; gcongr
      _ = W.valuation (ρ ε) := mul_one _
  have hQc' : f (Qa.eval c) ≠ 0 := (map_ne_zero f).2 hQc
  have hqV : (Qa.map f).eval (f c + f ℓ * ρ e) ≠ 0 := by
    rw [hε2]
    exact mul_ne_zero hQc' hρε0
  -- `J ≠ 0`
  have hJ0 : step4Poly Pa Qa c ≠ 0 := by
    intro h0
    have h1 : ((step4Poly Pa Qa c).map f).eval (f c + f ℓ * ρ e) = 0 := by
      rw [h0, Polynomial.map_zero, eval_zero]
    simp only [step4Poly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub,
      eval_mul, eval_C] at h1
    have h2 : a = f (Pa.eval c / Qa.eval c) := by
      rw [map_div₀, eq_div_iff hQc']
      apply mul_left_cancel₀ hqV
      linear_combination f (Qa.eval c) * ha' + h1
    rw [h2, ← map_sub] at hta'
    exact lt_irrefl _ hta'
  -- the least term
  obtain ⟨j₀, hj1, hjne, hmax⟩ :=
    exists_leastTerm (W.valuation.comap f) hJ0 (eval_step4Poly_self Pa Qa c) hℓ
  have hmax' : ∀ j, W.valuation (f ((taylor c (step4Poly Pa Qa c)).coeff j * ℓ ^ j)) ≤
      W.valuation (f ((taylor c (step4Poly Pa Qa c)).coeff j₀ * ℓ ^ j₀)) := fun j => by
    have := hmax j
    rwa [Valuation.comap_apply, Valuation.comap_apply] at this
  obtain ⟨hrat, hθimp⟩ := hdata j₀ hj1 hjne hmax'
  have hϖ₀ : (taylor c (step4Poly Pa Qa c)).coeff j₀ * ℓ ^ j₀ ≠ 0 :=
    mul_ne_zero hjne (pow_ne_zero _ hℓ)
  -- the claim of Step 4: `ν(θ) > 0`
  have hθlt : W.valuation (f (step4Theta Pa Qa c ℓ d j₀)) < 1 := by
    have hθ := valuation_theta_lt_one (v := W.valuation) (t := f t₂) (a := a)
      (α₀ := f (Pa.eval c / Qa.eval c)) (d := f d) (qc := f (Qa.eval c))
      (qV := (Qa.map f).eval (f c + f ℓ * ρ e))
      (jV := ((step4Poly Pa Qa c).map f).eval (f c + f ℓ * ρ e))
      (ϖ := f ((taylor c (step4Poly Pa Qa c)).coeff j₀ * ℓ ^ j₀))
      (δ := W.valuation (f (t₂ - Pa.eval c / Qa.eval c))) (by rw [map_sub]) hta' hd' ?_ ?_ hQc' ?_
    · simpa only [step4Theta, map_div₀, map_mul, map_pow] using hθ
    · simp only [step4Poly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub,
        eval_mul, eval_C]
      rw [map_div₀, div_eq_mul_inv]
      linear_combination f (Qa.eval c) * ha' -
        (f (Pa.eval c) * (Qa.map f).eval (f c + f ℓ * ρ e)) * mul_inv_cancel₀ hQc'
    · rw [hε2, map_mul, hvε, mul_one]
    · refine valuation_eval_le_leastTerm (fun j => ?_) (hv1 e)
      rw [← map_taylor, coeff_map, ← map_pow, ← map_mul]
      exact hmax' j
  obtain ⟨rθ, hrθu, hrθ⟩ := hθimp hθlt
  choose r hr hres using hrat
  choose ζbar hζbar using hres
  -- `ζ̄_{j₀} ≠ 0`, since `J^{[j₀]}(c) ℓ^{j₀} / ϖ₀ = 1`
  have hr1 : r j₀ = 1 := hinj (by simp [hr, step4Ratio, hϖ₀])
  have hζ0 : ζbar j₀ ≠ 0 := by
    intro h0
    have := hζbar j₀
    rw [hr1, h0, map_zero, sub_zero] at this
    exact hone this
  have hj₀s : j₀ ∈ Finset.range ((step4Poly Pa Qa c).natDegree + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← natDegree_taylor _ c]
    exact le_natDegree_of_ne_zero hjne
  have hε' : ε' - 1 ∈ Ideal.span (u : Set RV) := by
    have h1 : ε' - 1 = -(ε' * (ε - 1)) := by linear_combination hεε'
    rw [h1]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ hε1)
  obtain ⟨ψ, hψ, hψmem⟩ := stepSeven_of_residues (Finset.range ((step4Poly Pa Qa c).natDegree + 1))
    r ζbar hj₀s hj1 hζ0 (fun j _ => hζbar j) (y := e) (z := Z₁) hε' hrθu
  -- the expansion of `η₀`
  obtain ⟨R, hRdef⟩ : ∃ R : RV,
      R = ε' * ∑ j ∈ Finset.range ((step4Poly Pa Qa c).natDegree + 1), r j * e ^ j + rθ * Z₁ :=
    ⟨_, rfl⟩
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : F, η₀ = (t₂ - Pa.eval c / Qa.eval c) * Qa.eval c ^ 2 /
      ((taylor c (step4Poly Pa Qa c)).coeff j₀ * ℓ ^ j₀) := ⟨_, rfl⟩
  have hexp := step4_expansion f Pa Qa ht₂' ha' hε2 hQc hρε0 hϖ₀
  have hρr : ∀ j, ρ (r j) = f ((taylor c (step4Poly Pa Qa c)).coeff j * ℓ ^ j /
      ((taylor c (step4Poly Pa Qa c)).coeff j₀ * ℓ ^ j₀)) := fun j =>
    congrArg Subtype.val (hr j)
  have hρθ : ρ rθ = f (d * Qa.eval c ^ 2 / ((taylor c (step4Poly Pa Qa c)).coeff j₀ * ℓ ^ j₀)) :=
    congrArg Subtype.val hrθ
  have hρε' : ρ ε' = (ρ ε)⁻¹ := (inv_eq_of_mul_eq_one_right hρεε).symm
  have hR : ρ R = f η₀ := by
    rw [hη₀, hexp, hRdef, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, hρε', hρθ, map_sum ρ]
    refine congrArg₂ (· + ·) (congrArg (fun x => (ρ ε)⁻¹ * x)
      (Finset.sum_congr rfl fun j _ => ?_)) rfl
    rw [RingHom.map_mul, map_pow ρ, hρr]
  have hRG : ((R : V) : G) = algebraMap F G η₀ := Subtype.ext hR
  refine ⟨G, hG, V, RV, hlocV, DV, ξV, YV, insert η₀ Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, ψ, c₀, η₀,
    hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV, hrsop, hξY, hDY, hYF,
    ?_, hspan, ?_, hψ, Finset.mem_insert_self _ _, ⟨R, hRG, hRdef ▸ hψmem⟩, ?_, ?_, ?_, hsolve⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨R, hRG⟩
    · exact hΞ x hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hu y hy
    exact ⟨x, Finset.mem_insert_of_mem hx, hxy⟩
  · exact fun n => Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) (hΨ n)
  · exact fun n => Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) (hχ n)
  · exact fun n => Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) (hχi n)

/-- **Lemma 9.100.5, Steps 1 to 7, with Construction 9.96.9 and Theorem 9.85.14** (Volume 9 of the handbook), from the data up to Step 4. -/
theorem lemmaQFChoices_of_qfStepFourData (h : QFStepFourData k F W) : LemmaQFChoices k F W :=
  lemmaQFChoices_of_qfChoicesData (qfChoicesData_of_qfStepFourData h)

end Choices

end T5LemmaQFSteps

end Singularity
