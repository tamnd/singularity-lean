/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CapturedRoot
import Singularity.Valuation.T5KrasnerClass
import Singularity.Valuation.T4Final
import Singularity.Valuation.T1HenselizationDense
import Singularity.Scheme.BlowupSequence
import Singularity.Statements.Principalization

/-!
# Supported modification and M on the Krasner class for `m = 2` (Target T5, Section 9.98)

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Volume 9, Section 9.98 of the handbook, Parts A, D and E, with the results of `Singularity.Valuation.T5CapturedRoot` for Parts B and C.

## The two cited theorems

* `TheoremCP` is Theorem 9.98.1, [CP19, Proposition 4.4]: principalization of a nonzero ideal sheaf on a regular, Noetherian, irreducible, excellent scheme of dimension three, by a finite sequence of blowups along regular integral centers in the locus where the ideal is not principal (`IsPrincipalizationSequence`).
* `TheoremCJS` is Theorem 9.98.2, [CJS20, Corollary 0.4], with the facts (S1) and (S2) of Section 3.48: embedded resolution of a reduced closed subscheme of dimension at most two of a regular, Noetherian, excellent scheme.

Both are theorems from the literature. Each is a definition of a proposition, not an axiom, and the library does not prove it. Mathlib has no projective morphisms, so `TheoremCJS` asks for a proper morphism.

## What is proved

* Lemma 9.98.8, the algebraic part: `valuation_le_of_mem_span` (a generator of least value is `μ`-minimal), `chart_le_integer` (the chart `R[I/f]` lies in the valuation ring, Lemma 14.13.5, part 1) and `div_mem_chart_of_mem_span` (`H^M ∈ I` gives `H^M/f ∈ R[I/f]`).
* Lemma 9.98.9, parts 2 and 3, as algebra: `pow_mul_aeval_mem` (`h₀^A P(g) ∈ C_E` for `deg P ≤ A`), `transfer_mem` (part 2) and `transfer_div_mem` (part 3).
* The facts of the two pairs `(E_j, t_i)` of the data (`IsLevelPair`): M(`E_j`) by Target T4 (`Singularity.T4Final.rationalFieldM_holds`), `t_i` transcendental over `E_j`, `F = E_j(t_i)`, and elements of `E_j` of small value (`IsLevelPair.facts`).
* Theorem 9.98.11: `hasPropertyM_of_cka`, from `TheoremCP`, `TheoremCJS` and the named statement `CapturedRootDescentOfLiterature`. The case `n = 1` is proved in full, with no hypothesis (`Singularity.T5CapturedRoot.exists_state_of_shift`).
* Corollary 9.98.12, parts 1 to 3, for the class `cofinalKrasnerClass` (`m = 2`, and CKA(`E_2`, `t_1`) or CKA(`E_1`, `t_2`)): `propertyMKrasner_cofinal`, `cpTwoPrime_cofinal` and `krasnerNOne_and_krasnerNTwo_cofinal`. By Lemma 9.98.4, this class contains the Krasner class `𝒦_i` and its mirror.

## Named statements

* `TheoremCP` and `TheoremCJS` (literature).
* `CapturedRootDescent`: the case `n ≥ 2` of the proof of Theorem 9.98.11. It is Proposition 9.98.10 with Theorem 9.95.18 and Corollary 9.95.11. `CapturedRootDescentOfLiterature` says that `TheoremCP` and `TheoremCJS` give it. Its proof needs Lemmas 9.98.6 and 9.98.7 (blowups, the valuative criterion, Picard groups and projective morphisms) and Section 9.95 (étale pairs and the descent of states), which are not in Lean. It is a definition of a proposition, not an axiom, and it is not proved.

## What is not proved

* Lemmas 9.98.6 and 9.98.7, the geometric part of Lemma 9.98.8, Lemma 9.98.9, part 1, and Proposition 9.98.10. They need schemes and morphisms that Mathlib does not have.
* Corollary 9.98.12, part 4 (the field `F_ex`). It needs Theorem 9.71.10, which is not in Lean.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SupportedModification

open T5FrobeniusLadder T5CapturedRoot T5KrasnerClass

universe u

/-! ### Part A: the two cited theorems -/

section Literature

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- **A principalization sequence** (Volume 9, Theorem 9.98.1, part 1, of the handbook). `π : T ⟶ S` is a composite of a finite sequence of blowups `S(r) ⟶ ... ⟶ S(0) = S`. The center `Y(j)` of the blowup `S(j+1) ⟶ S(j)` is regular and integral, and its points are points `s` of `S(j)` where the ideal `I 𝒪_{S(j), s}` is not principal. -/
inductive IsPrincipalizationSequence {S : Scheme.{u}} (I : S.IdealSheafData) :
    {T : Scheme.{u}} → (T ⟶ S) → Prop
  | refl : IsPrincipalizationSequence I (𝟙 S)
  | blowup {T T' : Scheme.{u}} {π : T ⟶ S} (h : IsPrincipalizationSequence I π)
      (Y : T.IdealSheafData) (hYreg : IsRegularScheme Y.subscheme) (hYint : IsIntegral Y.subscheme)
      (hY : ∀ t ∈ (Y.support : Set T), ¬ (pullbackStalkIdeal I π t).IsPrincipal)
      (b : T' ⟶ T) (hb : IsBlowup b Y) : IsPrincipalizationSequence I (b ≫ π)

/-- **Theorem CP, principalization in dimension three** (Volume 9, Theorem 9.98.1, of the handbook, [CP19, Proposition 4.4]). Let `S` be a regular, Noetherian, irreducible, excellent scheme of dimension three, and let `I` be a nonzero ideal sheaf on `S`. Then there is a principalization sequence `π : T ⟶ S` (`IsPrincipalizationSequence`) such that `I 𝒪_T` is locally principal.

This is a theorem from the literature, quoted and not proved. It is a definition of a proposition, not an axiom, and the library does not prove it. -/
def TheoremCP : Prop :=
  ∀ (S : Scheme.{u}) [IsNoetherian S] [IrreducibleSpace S], IsExcellentScheme S →
    IsRegularScheme S → topologicalKrullDim S = 3 → ∀ I : S.IdealSheafData, I ≠ ⊥ →
      ∃ (T : Scheme.{u}) (π : T ⟶ S), IsPrincipalizationSequence I π ∧
        ∀ t : T, (pullbackStalkIdeal I π t).IsPrincipal

/-- **Theorem CJS, embedded resolution in dimension two** (Volume 9, Theorem 9.98.2, of the handbook, [CJS20, Corollary 0.4], with the facts (S1) and (S2) of Section 3.48). Let `Z` be a regular, Noetherian, excellent scheme, and let `X ⊆ Z` be a reduced closed subscheme of dimension at most two. Then there is a surjective morphism `π : Z' ⟶ Z` that is an isomorphism over `Z \ X`, with `Z'` regular (S1), such that `π⁻¹(X)` with its reduced structure is a divisor `E` with simple normal crossings. A divisor with simple normal crossings has components that meet transversally (S2).

The handbook asks for a projective morphism. Mathlib has no projective morphisms, so this statement asks for a proper morphism. This is a theorem from the literature, quoted and not proved. It is a definition of a proposition, not an axiom, and the library does not prove it. -/
def TheoremCJS : Prop :=
  ∀ (Z : Scheme.{u}) [IsNoetherian Z], IsExcellentScheme Z → IsRegularScheme Z →
    ∀ X : Z.IdealSheafData, IsReduced X.subscheme → topologicalKrullDim X.subscheme ≤ 2 →
      ∃ (Z' : Scheme.{u}) (π : Z' ⟶ Z) (E : Z'.IdealSheafData), IsProper π ∧ Surjective π ∧
        IsIso (π ∣_ supportCompl X) ∧
        (E.support : Set Z') = π.base ⁻¹' (X.support : Set Z) ∧ IsSncDivisor E ∧
        IsRegularScheme Z'

end Literature

/-! ### Part D: Lemma 9.98.8, the algebraic part -/

section Blowup

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
  {R : Subring K} {ι : Type*}

/-- **Lemma 9.98.8: a generator of least value is `μ`-minimal** (Volume 9 of the handbook). Let `R ⊆ 𝒪_μ`, and let `f_{i₀}` be a generator of least value of `I = (f_i)`. Then each element of `I` has a value at least the value of `f_{i₀}`. In multiplicative notation, `v(g) ≤ v(f_{i₀})` for `g ∈ I`. -/
theorem valuation_le_of_mem_span (hR : ∀ r ∈ R, v r ≤ 1) (f : ι → R) {i₀ : ι}
    (hmax : ∀ i, v (f i : K) ≤ v (f i₀ : K)) {g : R} (hg : g ∈ Ideal.span (Set.range f)) :
    v (g : K) ≤ v (f i₀ : K) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hmax i
  | zero => simp
  | add x y _ _ hx hy =>
    push_cast
    exact (v.map_add _ _).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact mul_le_of_le_one_of_le (hR _ r.2) hx

/-- **The chart `R[I/f]`** (Volume 9, Lemma 9.98.8, of the handbook). The subring of `K` generated by `R` and the quotients `f_i/f_{i₀}`. -/
def chart (R : Subring K) (f : ι → R) (i₀ : ι) : Subring K :=
  Subring.closure ((R : Set K) ∪ Set.range fun i => (f i : K) / f i₀)

/-- **The chart lies in the valuation ring** (Volume 9, Lemma 14.13.5, part 1, used in Lemma 9.98.8). If `R ⊆ 𝒪_μ` and `f_{i₀}` is a generator of least value, then `R[I/f_{i₀}] ⊆ 𝒪_μ`. -/
theorem chart_le_integer (hR : ∀ r ∈ R, v r ≤ 1) (f : ι → R) {i₀ : ι}
    (hmax : ∀ i, v (f i : K) ≤ v (f i₀ : K)) : chart R f i₀ ≤ v.integer := by
  refine Subring.closure_le.2 fun y hy => ?_
  rcases hy with hy | ⟨i, rfl⟩
  · exact hR y hy
  · change v ((f i : K) / f i₀) ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i) zero_le

/-- **Lemma 9.98.8: `H^M/f ∈ R[I/f]`** (Volume 9 of the handbook). If `h ∈ I = (f_i)`, then `h/f_{i₀}` lies in the chart `R[I/f_{i₀}]`. For `h = H^M` this is the last claim of Lemma 9.98.8. -/
theorem div_mem_chart_of_mem_span [Fintype ι] (f : ι → R) (i₀ : ι) {h : R}
    (hh : h ∈ Ideal.span (Set.range f)) : (h : K) / f i₀ ∈ chart R f i₀ := by
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hh
  rw [← hc]
  push_cast
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc]
  exact mul_mem (Subring.subset_closure (Or.inl (c i).2))
    (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

end Blowup

/-! ### Part D: Lemma 9.98.9, parts 2 and 3 -/

section Transfer

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {C : Subalgebra k K} {M : ℕ}

/-- **Lemma 9.98.9, part 2: `h₀^A P(g) ∈ C_E`** (Volume 9 of the handbook). Let `h₀ ∈ C` and `h₀ g_l ∈ C` for each `l`. Then `h₀^A P(g) ∈ C` for each polynomial `P` over `k` of total degree at most `A`, because `h₀^A g^α = h₀^{A - |α|} ∏_l (h₀ g_l)^{α_l}` for `|α| ≤ A`. -/
theorem pow_mul_aeval_mem {h₀ : K} (hh₀ : h₀ ∈ C) {g : Fin M → K} (hg : ∀ l, h₀ * g l ∈ C)
    {A : ℕ} {P : MvPolynomial (Fin M) k} (hP : P.totalDegree ≤ A) :
    h₀ ^ A * MvPolynomial.aeval g P ∈ C := by
  rw [P.as_sum, map_sum, Finset.mul_sum]
  refine sum_mem fun m hm => ?_
  have hdeg : (∑ l, m l) ≤ A := by
    have := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have key : h₀ ^ A * ∏ l, g l ^ m l = h₀ ^ (A - ∑ l, m l) * ∏ l, (h₀ * g l) ^ m l := by
    rw [Finset.prod_congr rfl fun l _ => mul_pow h₀ (g l) (m l), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hdeg]
  rw [mul_left_comm, key]
  exact mul_mem (Subalgebra.algebraMap_mem C _)
    (mul_mem (pow_mem hh₀ _) (prod_mem fun l _ => pow_mem (hg l) _))

/-- **Lemma 9.98.9, part 2** (Volume 9 of the handbook). Let `h₀ ∈ C` with `h₀ g_l ∈ C`, let `v f_i = P_i(g)` with `P_i` of total degree at most `A`, and put `h̃₀ = h₀^{A+1} v f_{i₀}`. Then `h̃₀ ∈ C`, `h̃₀ g_l ∈ C` and `h̃₀ (f_i/f_{i₀}) ∈ C`. So `h̃₀` is an element `h₀` of Proposition 9.95.16, part 4, for the presentation `k[g, f/f_{i₀}]` of the new ring. -/
theorem transfer_mem {h₀ : K} (hh₀ : h₀ ∈ C) {g : Fin M → K} (hg : ∀ l, h₀ * g l ∈ C)
    {ι : Type*} {f : ι → K} {w : K} {A : ℕ} {P : ι → MvPolynomial (Fin M) k}
    (hP : ∀ i, (P i).totalDegree ≤ A) (hwf : ∀ i, w * f i = MvPolynomial.aeval g (P i)) (i₀ : ι)
    (hf : f i₀ ≠ 0) :
    h₀ ^ (A + 1) * w * f i₀ ∈ C ∧ (∀ l, h₀ ^ (A + 1) * w * f i₀ * g l ∈ C) ∧
      ∀ i, h₀ ^ (A + 1) * w * f i₀ * (f i / f i₀) ∈ C := by
  have hw : ∀ i, h₀ ^ A * (w * f i) ∈ C := fun i => by rw [hwf]; exact pow_mul_aeval_mem hh₀ hg (hP i)
  refine ⟨?_, fun l => ?_, fun i => ?_⟩
  · have := mul_mem hh₀ (hw i₀)
    rwa [show h₀ * (h₀ ^ A * (w * f i₀)) = h₀ ^ (A + 1) * w * f i₀ by ring] at this
  · have := mul_mem (hg l) (hw i₀)
    rwa [show h₀ * g l * (h₀ ^ A * (w * f i₀)) = h₀ ^ (A + 1) * w * f i₀ * g l by ring] at this
  · have := mul_mem hh₀ (hw i)
    rwa [show h₀ * (h₀ ^ A * (w * f i)) = h₀ ^ (A + 1) * w * f i₀ * (f i / f i₀) by
      field_simp; ring] at this

/-- **Lemma 9.98.9, part 3** (Volume 9 of the handbook). Let `h̃ = h h₀^A v f` in the ring `R̃`, with `h | H`, `h₀ | h`, `v` a unit, `f | H^M`, and `ℓ^N/H ∈ R̃`. Then `h̃ | H^{1+A+M}` and `ℓ^{N(1+A+M)}/h̃ ∈ R̃`. -/
theorem transfer_div_mem {R : Subalgebra k K} {H h h₀ w f ℓ : K} {A N : ℕ} (hH : H ≠ 0)
    (hh : h ≠ 0) (hHh : H / h ∈ R) (hhh₀ : h / h₀ ∈ R)
    (hwinv : w⁻¹ ∈ R) (hHf : H ^ M / f ∈ R) (hℓ : ℓ ^ N / H ∈ R) :
    H ^ (1 + A + M) / (h * h₀ ^ A * w * f) ∈ R ∧
      ℓ ^ (N * (1 + A + M)) / (h * h₀ ^ A * w * f) ∈ R := by
  have h1 : H ^ (1 + A + M) / (h * h₀ ^ A * w * f) =
      H / h * (H / h₀) ^ A * w⁻¹ * (H ^ M / f) := by
    rw [div_pow, inv_eq_one_div, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    congr 1
    ring
  have hmem : H ^ (1 + A + M) / (h * h₀ ^ A * w * f) ∈ R := by
    rw [h1]
    have hHh₀ : H / h₀ = H / h * (h / h₀) := by rw [div_mul_div_cancel₀ hh]
    rw [hHh₀]
    exact mul_mem (mul_mem (mul_mem hHh (pow_mem (mul_mem hHh hhh₀) _)) hwinv) hHf
  refine ⟨hmem, ?_⟩
  have h2 : ℓ ^ (N * (1 + A + M)) / (h * h₀ ^ A * w * f) =
      (ℓ ^ N / H) ^ (1 + A + M) * (H ^ (1 + A + M) / (h * h₀ ^ A * w * f)) := by
    rw [pow_mul, ← mul_div_assoc, ← mul_pow, div_mul_cancel₀ _ hH]
  rw [h2]
  exact mul_mem (pow_mem hℓ _) hmem

end Transfer

/-! ### Part E: the pairs of the data -/

section Pairs

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- **A pair `(E_j, t_i)` of the data** (Volume 9, Theorem 9.98.11, of the handbook). With `{i, j} = {1, 2}`, `E_j = k(x, t_j)` and the element `t_i`. -/
def IsLevelPair {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) (E : IntermediateField k F) (t : F) : Prop :=
  (E = adjoin k (insert t₂ (Set.range x)) ∧ t = t₁) ∨
    (E = adjoin k (insert t₁ (Set.range x)) ∧ t = t₂)

end Pairs

/-- **The descent of a captured root of degree `n ≥ 2`** (Volume 9, the case `n ≥ 2` of the proof of Theorem 9.98.11, of the handbook). Let `F` be a field of the data of Target T5 with `m = 2`, let `(E, t)` be a pair `(E_j, t_i)` of the data (`IsLevelPair`), and let `Σ ⊆ F^×` be finite, with `s = P₁(t)/P₂(t)` for `s ∈ Σ`. Let `a ∈ Ω` be separable over `E` and not in `E`, a Krasner approximant of `t` over `E`, and closer to `t` than each root of each `P₁` and `P₂`. Then a state of `F` makes each element of `Σ` a monomial and orders `Σ` by divisibility.

In the handbook this is Proposition 9.98.10 with Theorem 9.95.18 and Corollary 9.95.11. It needs Lemma 9.95.15, Lemmas 9.98.6 and 9.98.7, and the descent of states along étale pairs, which are not in Lean. This is a definition of a proposition, not an axiom, and it is not proved. -/
def CapturedRootDescent (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (x : Fin 2 → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (E : IntermediateField k F) (t : F), IsLevelPair x t₁ t₂ E t →
          ∀ (S : Finset F) (num den : F → E[X]),
            (∀ s ∈ S, s = aeval t (num s) / aeval t (den s)) →
            ∀ a : Ω, IsSeparable (E.map (IsScalarTower.toAlgHom k F Ω)) a →
              a ∉ E.map (IsScalarTower.toAlgHom k F Ω) →
              IsKrasnerApproximant W.valuation (E.map (IsScalarTower.toAlgHom k F Ω))
                (algebraMap F Ω t) a →
              (∀ s ∈ S, ∀ g ∈ ({num s, den s} : Set E[X]), g ≠ 0 ∧
                ∀ θ ∈ (g.map ((algebraMap F Ω).comp (algebraMap E F))).roots,
                  W.valuation (algebraMap F Ω t - a) < W.valuation (algebraMap F Ω t - θ)) →
              ∃ (A : Subalgebra k F) (D : Finset A), IsState V A D ∧
                (∀ s ∈ S, IsMonomial A D s) ∧ IsTotallyOrderedByDivisibility A S

/-- **The cited theorems give the descent** (Volume 9, Proposition 9.98.10, with Theorem 9.95.18 and Corollary 9.95.11, of the handbook). Theorems CP and CJS give `CapturedRootDescent`. This is a definition of a proposition, not an axiom, and it is not proved. -/
def CapturedRootDescentOfLiterature (p : ℕ) : Prop :=
  TheoremCP.{u} → TheoremCJS.{u} → CapturedRootDescent.{u} p

section Facts

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] [IsScalarTower k F Ω] in
/-- The value for `V = W ∩ F` is less than `1` if and only if the value for `W` is. -/
theorem valuation_lt_one_iff_of_comap (hW : W.comap (algebraMap F Ω) = V) (z : F) :
    V.valuation z < 1 ↔ W.valuation (algebraMap F Ω z) < 1 := by
  subst hW
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff _ (algebraMap F Ω).injective]

omit [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k F Ω] in
/-- **The facts of a pair `(E_j, t_i)`** (Volume 9, Lemma 9.98.5, part 2, for `n = 1`, and the proof of Theorem 9.98.11, of the handbook). M(`E_j`) holds (Target T4), `t_i` is transcendental over `E_j`, `F = E_j(t_i)`, and `E_j` has nonzero elements of arbitrarily small value. -/
theorem IsLevelPair.facts (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {x : Fin 2 → F} {t₁ t₂ : F}
    (hd : IsRationalSecondLevel k V x t₁ t₂) {E : IntermediateField k F} {t : F}
    (hE : IsLevelPair x t₁ t₂ E t) :
    HasPropertyM k (V.comap (algebraMap E F)) ∧ Transcendental E t ∧ adjoin E {t} = ⊤ ∧
      ∀ y : Ω, y ≠ 0 → ∃ c : E, c ≠ 0 ∧
        W.valuation (algebraMap F Ω (c : F)) < W.valuation y := by
  -- An element of `K₀ ⊆ E` of value less than `1`.
  have hx0 : x 0 ≠ 0 := hd.1.1 0
  have hval : V.valuation (x 0) ≠ 1 := by
    intro h1
    have hn := hd.1.2 (Pi.single 0 1) (by
      rw [Fintype.prod_eq_single 0 (fun i hi => by rw [Pi.single_eq_of_ne hi, zpow_zero]),
        Pi.single_eq_same, zpow_one]
      exact h1)
    have := congrFun hn 0
    simp at this
  have hsmall : ∀ E' : IntermediateField k F, x 0 ∈ E' →
      ∀ y : Ω, y ≠ 0 → ∃ c : E', c ≠ 0 ∧
        W.valuation (algebraMap F Ω (c : F)) < W.valuation y := by
    intro E' hxE' y hy
    have hV' : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
    obtain ⟨e, heE, he0, he⟩ : ∃ e : F, e ∈ E' ∧ e ≠ 0 ∧ W.valuation (algebraMap F Ω e) < 1 := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact ⟨x 0, hxE', hx0, (valuation_lt_one_iff_of_comap hW _).1 hlt⟩
      · refine ⟨(x 0)⁻¹, inv_mem hxE', inv_ne_zero hx0, (valuation_lt_one_iff_of_comap hW _).1 ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_comap_eq rfl hV' he hy
    refine ⟨⟨e, heE⟩ ^ n, pow_ne_zero _ (fun h => he0 (congrArg Subtype.val h)), ?_⟩
    rw [IntermediateField.coe_pow, map_pow, map_pow]
    exact hn
  have hxmem : ∀ z : F, x 0 ∈ adjoin k (insert z (Set.range x)) := fun z =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- The pair `(E_2, t_1)`.
    have himm : IsImmediateOver V (adjoin k (Set.range x)) (adjoin k (insert t₂ (Set.range x))) := by
      refine ⟨fun z _ => ?_, fun z _ hz => ?_⟩
      · obtain ⟨c₁, hc₁, h₁⟩ := hd.2.2.2.1.1 z (IntermediateField.mem_top)
        obtain ⟨c, hc, h⟩ := hd.2.1.1 c₁ hc₁
        exact ⟨c, hc, h₁.trans h⟩
      · obtain ⟨c₁, hc₁, h₁⟩ := hd.2.2.2.1.2 z (IntermediateField.mem_top) hz
        have hc₁1 : V.valuation c₁ = 1 := by
          rw [← hz, show c₁ = z - (z - c₁) by ring]
          exact Valuation.map_sub_eq_of_lt_left _ (by rwa [hz])
        obtain ⟨c, hc, h⟩ := hd.2.1.2 c₁ hc₁ hc₁1
        refine ⟨c, hc, ?_⟩
        rw [show z - c = (z - c₁) + (c₁ - c) by ring]
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h₁ h)
    refine ⟨T4Final.rationalFieldM_holds p hp k F V hk hV 2 x t₂ (by norm_num) hd.1
      (T5Bridge.transcendental_adjoin_range hk hd) himm,
      T5Bridge.transcendental_swap hk hd, ?_, hsmall _ (hxmem t₂)⟩
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.union_singleton, Set.insert_comm]
    exact hd.2.2.2.2.2.2
  · -- The pair `(E_1, t_2)`.
    exact ⟨T4Final.rationalFieldM_holds p hp k F V hk hV 2 x t₁ (by norm_num) hd.1 hd.2.2.1 hd.2.1,
      hd.2.2.2.2.1, T5Bridge.adjoin_eq_top hd, hsmall _ (hxmem t₁)⟩

end Facts

/-! ### Part E: Theorem 9.98.11 -/

section Main

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **Theorem 9.98.11: M from cofinal Krasner approximation for `m = 2`** (Volume 9 of the handbook). Assume Theorems CP and CJS and the named statement `CapturedRootDescentOfLiterature`. Let `F` be a field of the data of Target T5 with `m = 2`, and let `(E, t)` be a pair `(E_j, t_i)` of the data. If CKA(`E_j`, `t_i`) holds, then M(`F`) holds.

The proof is the one of the handbook. For a finite set `Σ`, write each element as `P₁(t)/P₂(t)`, choose a bound below the distances from `t` to the roots of the polynomials (repair R7), and take a Krasner approximant `a` closer to `t` than the bound. If `a ∈ E` (the case `n = 1`), the chart `u = (t - a)/d` solves `Σ` (`Singularity.T5CapturedRoot.exists_state_of_shift`). If `a ∉ E` (the case `n ≥ 2`), `CapturedRootDescent` solves `Σ`. Lemma 5.9.3 gives M(`F`). -/
theorem hasPropertyM_of_cka (hp : p.Prime) (hCP : TheoremCP.{u}) (hCJS : TheoremCJS.{u})
    (hB : CapturedRootDescentOfLiterature.{u} p) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {x : Fin 2 → F} {t₁ t₂ : F}
    (hd : IsRationalSecondLevel k V x t₁ t₂) {E : IntermediateField k F} {t : F}
    (hE : IsLevelPair x t₁ t₂ E t)
    (hcka : IsKrasnerApproximable W.valuation (E.map (IsScalarTower.toAlgHom k F Ω))
      (algebraMap F Ω t)) : HasPropertyM k V := by
  classical
  obtain ⟨hME, htr, htop, hsmall⟩ := IsLevelPair.facts hp hW hk hV hd hE
  refine T2Transfer.hasPropertyM_of_forall_finset fun S hS => ?_
  set φ : E →+* Ω := (algebraMap F Ω).comp (algebraMap E F) with hφ
  set ι := algebraMap F Ω with hι
  -- Each element of `F = E(t)` is a quotient of two polynomials in `t`.
  have hrep : ∀ s : F, ∃ r q : E[X], s = aeval t r / aeval t q := fun s =>
    (IntermediateField.mem_adjoin_simple_iff E s).mp (by rw [htop]; exact IntermediateField.mem_top)
  choose num den hnd using hrep
  set Z : Finset E[X] := S.image num ∪ S.image den with hZ
  have hZ0 : ∀ g ∈ Z, g ≠ 0 := by
    intro g hg h0
    rw [hZ, Finset.mem_union] at hg
    rcases hg with hg | hg
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      apply hS s hs
      rw [hnd s, h0, map_zero, zero_div]
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      apply hS s hs
      rw [hnd s, h0, map_zero, div_zero]
  have hgZ : ∀ s ∈ S, ∀ g ∈ ({num s, den s} : Set E[X]), g ∈ Z := by
    intro s hs g hg
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  -- The element `t` is not a root of a nonzero polynomial over `E`.
  have hne : ∀ g ∈ Z, ∀ θ ∈ (g.map φ).roots, ι t - θ ≠ 0 := by
    intro g hg θ hθ h0
    rw [sub_eq_zero] at h0
    have hroot := (mem_roots (Polynomial.map_ne_zero (hZ0 g hg))).1 hθ
    rw [← h0, IsRoot, eval_map] at hroot
    apply htr ⟨g, hZ0 g hg, ?_⟩
    apply (algebraMap F Ω).injective
    rw [map_zero, aeval_def, hom_eval₂]
    exact hroot
  -- Step 1: the bound `y` below the distances to the roots (repair R7).
  obtain ⟨y, hy0, hy⟩ : ∃ y : Ω, y ≠ 0 ∧ ∀ g ∈ Z, ∀ θ ∈ (g.map φ).roots,
      W.valuation y ≤ W.valuation (ι t - θ) := by
    set Ys : Finset Ω := Z.biUnion fun g => (g.map φ).roots.toFinset.image fun θ => ι t - θ
    by_cases hYs : Ys.Nonempty
    · obtain ⟨y, hyY, hymin⟩ := Ys.exists_min_image W.valuation hYs
      obtain ⟨g, hg, hy⟩ := Finset.mem_biUnion.mp hyY
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨_, hne g hg θ (Multiset.mem_toFinset.mp hθ), fun g' hg' θ' hθ' => hymin _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨g', hg', Finset.mem_image.mpr
        ⟨θ', Multiset.mem_toFinset.mpr hθ', rfl⟩⟩
    · refine ⟨1, one_ne_zero, fun g hg θ hθ => absurd ?_ hYs⟩
      exact ⟨_, Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr
        ⟨θ, Multiset.mem_toFinset.mpr hθ, rfl⟩⟩⟩
  -- Step 2: the scale `c` and the root `a`.
  obtain ⟨c, hc0, hcy⟩ := hsmall y hy0
  have hφc : φ c ≠ 0 := (_root_.map_ne_zero φ).2 hc0
  have hwc : W.valuation (φ c) ≠ 0 := (Valuation.ne_zero_iff _).2 hφc
  obtain ⟨a, hsep, hta, hK⟩ := hcka _ hwc
  have hclose : ∀ g ∈ Z, ∀ θ ∈ (g.map φ).roots, W.valuation (ι t - a) < W.valuation (ι t - θ) :=
    fun g hg θ hθ => hta.trans (hcy.trans_le (hy g hg θ hθ))
  by_cases ha : a ∈ E.map (IsScalarTower.toAlgHom k F Ω)
  · -- The case `n = 1`.
    obtain ⟨e, he, rfl⟩ := (IntermediateField.mem_map _).1 ha
    set e' : E := ⟨e, he⟩
    have hφe : φ e' = IsScalarTower.toAlgHom k F Ω e := by
      rw [IsScalarTower.toAlgHom_apply]
      rfl
    have hgood : ∀ g ∈ Z, IsShiftGood (V.comap (algebraMap E F)) e' c g := by
      intro g hg
      have hroot : ∀ θ ∈ (g.map φ).roots, W.valuation (φ c) ≤ W.valuation (φ e' - θ) := by
        intro θ hθ
        rw [hφe, valuation_sub_root_eq W.valuation (hclose g hg θ hθ)]
        exact hcy.le.trans (hy g hg θ hθ)
      have hev : g.eval e' ≠ 0 := by
        intro h0
        have hθ : φ e' ∈ (g.map φ).roots := by
          rw [mem_roots (Polynomial.map_ne_zero (hZ0 g hg)), IsRoot, eval_map, eval₂_at_apply, h0,
            map_zero]
        have := hroot _ hθ
        rw [sub_self, map_zero] at this
        exact hwc (le_antisymm this zero_le)
      refine ⟨hev, fun n => ?_⟩
      have hφev : (g.map φ).eval (φ e') ≠ 0 := by
        rw [eval_map, eval₂_at_apply]
        exact (_root_.map_ne_zero φ).2 hev
      have hle := valuation_coeff_shiftPoly_le_one W.valuation (Polynomial.map_ne_zero (hZ0 g hg))
        hφev hroot n
      rw [← map_shiftPoly, coeff_map] at hle
      rw [ValuationSubring.mem_comap, ← hW, ValuationSubring.mem_comap,
        ← ValuationSubring.valuation_le_one_iff]
      exact hle
    have hu : V.valuation ((t - algebraMap E F e') / algebraMap E F c) < 1 := by
      rw [valuation_lt_one_iff_of_comap hW, map_div₀, map_div₀, map_sub]
      have hc' : 0 < W.valuation (ι (algebraMap E F c)) := zero_lt_iff.2 hwc
      rw [div_lt_one₀ hc']
      exact hta
    exact exists_state_of_shift hME htr htop hc0 hu S num den (fun s _ => hnd s)
      (fun s hs => hgood _ (hgZ s hs _ (Set.mem_insert _ _)))
      (fun s hs => hgood _ (hgZ s hs _ (Set.mem_insert_of_mem _ rfl)))
  · -- The case `n ≥ 2`.
    exact hB hCP hCJS hp k F Ω V W hW hk hV x t₁ t₂ hd E t hE S num den (fun s _ => hnd s) a hsep ha hK
      fun s hs g hg => ⟨hZ0 g (hgZ s hs g hg), fun θ hθ => hclose g (hgZ s hs g hg) θ hθ⟩

end Main

/-! ### Corollary 9.98.12 -/

section Corollary

/-- **The class of cofinal Krasner approximation for `m = 2`** (Volume 9, Corollary 9.98.12, part 1, of the handbook). The data with `m = 2` such that CKA(`E_2`, `t_1`) or CKA(`E_1`, `t_2`) holds, with `E_j = k(x, t_j)` seen in `Ω`. By Lemma 9.98.4 this is the class of the data with `t_1` Krasner approximable over `L_{t_2}` or `t_2` Krasner approximable over `L_{t_1}`. It contains the Krasner class `𝒦_i` and its mirror. The transcendence clause of Definition 9.69.1, part 1, is not used. -/
def cofinalKrasnerClass : DataClass.{u} :=
  fun k F Ω _ _ _ _ _ _ _ W m x t₁ t₂ => m = 2 ∧
    (IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x)))
        (algebraMap F Ω t₁) ∨
      IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x)))
        (algebraMap F Ω t₂))

/-- The field `k(ι X)` is the image of `k(X)` under `ι : F → Ω`. -/
theorem adjoin_image_eq_map {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω]
    [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] (X : Set F) :
    adjoin k (algebraMap F Ω '' X) = (adjoin k X).map (IsScalarTower.toAlgHom k F Ω) := by
  rw [IntermediateField.adjoin_map, IsScalarTower.coe_toAlgHom']

/-- **Corollary 9.98.12, part 1** (Volume 9 of the handbook). Assume Theorems CP and CJS and `CapturedRootDescentOfLiterature`. Then M holds on each field of the data of Target T5 in `cofinalKrasnerClass`, so on each field of `𝒦_i` and of its mirror. -/
theorem propertyMKrasner_cofinal {p : ℕ} (hCP : TheoremCP.{u}) (hCJS : TheoremCJS.{u})
    (hB : CapturedRootDescentOfLiterature.{u} p) : PropertyMKrasner.{u} p cofinalKrasnerClass := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
  obtain ⟨rfl, hK⟩ := hK
  rcases hK with hK | hK
  · rw [adjoin_image_eq_map] at hK
    exact hasPropertyM_of_cka hp hCP hCJS hB hW hk hV hd (Or.inl ⟨rfl, rfl⟩) hK
  · rw [adjoin_image_eq_map] at hK
    exact hasPropertyM_of_cka hp hCP hCJS hB hW hk hV hd (Or.inr ⟨rfl, rfl⟩) hK

/-- **Corollary 9.98.12, part 2** (Volume 9 of the handbook). CP2' holds for `cofinalKrasnerClass`, by Proposition 9.69.2, part 1. -/
theorem cpTwoPrime_cofinal {p : ℕ} (hCP : TheoremCP.{u}) (hCJS : TheoremCJS.{u})
    (hB : CapturedRootDescentOfLiterature.{u} p) : CPTwoPrime.{u} p cofinalKrasnerClass :=
  cpTwoPrime_iff_propertyMKrasner.2 (propertyMKrasner_cofinal hCP hCJS hB)

/-- **Corollary 9.98.12, part 3** (Volume 9 of the handbook). (N1-K) and (N2-K) hold for `cofinalKrasnerClass`, by Proposition 9.69.2, part 2. -/
theorem krasnerNOne_and_krasnerNTwo_cofinal {p : ℕ} (hCP : TheoremCP.{u})
    (hCJS : TheoremCJS.{u}) (hB : CapturedRootDescentOfLiterature.{u} p) :
    KrasnerNOne.{u} p cofinalKrasnerClass ∧ KrasnerNTwo.{u} p cofinalKrasnerClass :=
  cpTwoPrime_iff.1 (cpTwoPrime_cofinal hCP hCJS hB)

/-- **Corollary 9.98.12 for a subclass** (Volume 9 of the handbook). M holds on each class of data inside `cofinalKrasnerClass`, such as the Krasner class `𝒦_i` by Lemma 9.98.4. -/
theorem propertyMKrasner_of_le {p : ℕ} {K : DataClass.{u}} (hCP : TheoremCP.{u})
    (hCJS : TheoremCJS.{u}) (hB : CapturedRootDescentOfLiterature.{u} p)
    (hK : ∀ (k F Ω : Type u) [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]
      [Algebra F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω) (m : ℕ) (x : Fin m → F)
      (t₁ t₂ : F), K k F Ω V W m x t₁ t₂ → cofinalKrasnerClass k F Ω V W m x t₁ t₂) :
    PropertyMKrasner.{u} p K := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hKd
  exact propertyMKrasner_cofinal hCP hCJS hB hp k F Ω V W hW hk hV m x t₁ t₂ hd
    (hK k F Ω V W m x t₁ t₂ hKd)

end Corollary

end T5SupportedModification

end Singularity
