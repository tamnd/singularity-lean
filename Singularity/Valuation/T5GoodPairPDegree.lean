/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ContinuousBiClosed
import Singularity.Valuation.T5FrobeniusGrading
import Singularity.Valuation.T5ConditionC
import Singularity.Valuation.BoundedDerivationExtension
import Singularity.Valuation.T5TauOnePDegree

/-!
# A henselian good pair forces full `p`-degree, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the referee report on the henselian good pairs (Theorems B and C and Corollary D of that report), with the consequence for (TERM) on the class (O) at `τ = 1`. Theorem B is proved here, from the general facts of `Singularity/Valuation/BoundedDerivationExtension.lean`.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a field over `k` with a valuation `V` of rank one, let `x = (x₁, ..., xₘ)` be elements of `F` with independent values, and let `F` be immediate over `K₀ = k(x)` with `trdeg_k F = m + 2`. Let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `N₂ = h(F)` in `Ω`, and let `(u, v)` be a henselian good pair of `N₂`. The field `K' = K₀(u, v)` is the subfield `Singularity.T5TermSepHR.fieldIn` of `Ω`, with the valuation `W ∩ K'`.

The statement `Singularity.T5HenselDescent.IsDiscontinuous` depends on the presentation. So this file does not compare the presentation `(t₁, t₂)` of `F` with the pair `(u, v)`. It applies the statements to the field `K'` with the presentation `(u, v)` (Way 1 of the referee report).

## The words

* **Bounded partial derivatives** (`HasBoundedPartials`). The field `K' = k(X, u, v)` has derivations `∂_u` and `∂_v` over `k(X)` with `∂_u u = 1`, `∂_u v = 0`, `∂_v u = 0` and `∂_v v = 1`, and each of them has a bound `w(∂ z) ≤ w(e) * w(z)` for a nonzero `e`.
* **Theorem B** (`BoundedPartialDerivations`). If the distance of `u` from `k(X)^ac` is finite, and if `v` has a finite distance and the transcendental type over `k(X, u)`, then `K'` has bounded partial derivatives. The statement is a definition of a proposition, and `boundedPartialDerivations_holds` proves it.

## Main results

* `hasFiniteDistance_of_derivation`: a bounded derivation that is zero on a set `S` and sends `t` to 1 gives a finite distance of `t` from `k(S)`.
* `boundedPartialDerivations_holds`: Theorem B of the referee report. The derivation `∂_u` of `K₀(u)` comes from Lemma 9.4.2 of the handbook, its extension to `K'` with `∂_u v = 0` comes from Theorem A of the referee report, and `∂_v` comes from Lemma 9.4.2 again.
* `not_isDiscontinuous_fieldIn_of_isHenselianGoodPair`: Theorem C of the referee report. Let (C) fail, and let `(u, v)` be a henselian good pair. Then the field `K' = K₀(u, v)` with the presentation `(u, v)` has full `p`-degree: the distances of `u` from `K₀(u^p, v)` and of `v` from `K₀(u, v^p)` are finite.
* `not_isHenselianGoodPair_of_isDiscontinuous`: the contrapositive, Corollary E of the referee report in the `p`-degree form.
* `not_exists_isHenselianGoodPair_of_isClassO` and `classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne`: Corollary D of the referee report. Under Theorem 9.8.4 (`TwoAgainstOne`), no field of (O) with `τ = 1` has a henselian good pair, so (TERM)`_{(O),τ=1}` gives that (O) has no field with `τ = 1`.
* `algebraicTypeTerminationClassOTauOne_iff_classOTauOneEmpty`: under Theorem 9.8.4, (TERM)`_{(O),τ=1}` holds if and only if (O) has no field with `τ = 1`. The direction from the emptiness is `algebraicTypeTerminationClassOTauOne_of_classOTauOneEmpty`, with no hypothesis.
* `algebraicTypeTerminationClassOTauOne_of_classOEmpty`, `algebraicTypeTerminationClassOTauOne_of_weakSecondLevelExchange` and `terminationClassOTauOne_of_exchange`: if (O) is empty, then (TERM)`_{(O),τ=1}` holds with no content. WSLE is equivalent to "(O) is empty", so the field `terminationClassOTauOne` of `Singularity.T5FrobeniusGrading.T5OpenHypotheses` follows from its field `exchange`.

## What is not proved

* The results on (O) take Theorem 9.8.4 (`TwoAgainstOne`) as a hypothesis. It is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`), which states these results with no such hypothesis. The negative answer to Question 9.11.21 (`FullPDegreeTauOneEmpty`) is `Singularity.T5TauOnePDegree.fullPDegreeTauOneEmpty_holds`.

## References

* The handbook, Volume 9, Section 9.4 (Lemma 9.4.2), Section 9.8 (Theorem 9.8.4, Proposition 9.8.6), Section 9.11 (Lemma 9.11.11, Question 9.11.21), Section 9.24 (Definition 9.24.17), Section 9.73 and Section 9.74.
* The referee report on the henselian good pairs of the external note N1 (B2.24.4 to B2.24.10).
-/

open IntermediateField

namespace Singularity

namespace T5GoodPairPDegree

open T5Bridge T5Assembly T5Exchange T5ClassO T5CellThree T5ExchangeTauOne T5HenselDescent
  T5TermSepHR T5KindsTwoToFour T5ContinuousBiClosed

universe u

/-! ### A bounded derivation gives a finite distance -/

section Kernel

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A bounded derivation gives a finite distance** (Volume 9, Lemma 9.13.6 of the handbook, and Theorem B, step 4, of the referee report). Let `D` be a derivation of `K` over `k` with `v(D z) ≤ v(e) * v(z)` for each `z` and `e ≠ 0`. If `D` is zero on the set `S` and `D t = 1`, then the distance of `t` from `k(S)` is finite: `v(e)⁻¹ ≤ v(t - c)` for each `c ∈ k(S)`. The map `D` is zero on `k(S)`, so `1 = v(D(t - c)) ≤ v(e) * v(t - c)`. -/
theorem hasFiniteDistance_of_derivation (V : ValuationSubring K) (D : Derivation k K K) {e : K}
    (he : e ≠ 0) (hD : ∀ z, V.valuation (D z) ≤ V.valuation e * V.valuation z) {S : Set K}
    (hS : ∀ s ∈ S, D s = 0) {t : K} (ht : D t = 1) : HasFiniteDistance V (adjoin k S) t := by
  have hle : adjoin k S ≤
      (T5ConditionC.kerSubfield D).toIntermediateField fun a => D.map_algebraMap a :=
    adjoin_le_iff.2 fun s hs => hS s hs
  refine ⟨e⁻¹, inv_ne_zero he, fun c hc => ?_⟩
  have hc0 : D c = 0 := hle hc
  have key := hD (t - c)
  rw [map_sub, ht, hc0, sub_zero, map_one] at key
  have hne : V.valuation e ≠ 0 := (Valuation.ne_zero_iff _).2 he
  rw [map_inv₀]
  calc (V.valuation e)⁻¹ = (V.valuation e)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (V.valuation e)⁻¹ * (V.valuation e * V.valuation (t - c)) := mul_le_mul' le_rfl key
    _ = V.valuation (t - c) := inv_mul_cancel_left₀ hne _

end Kernel

/-! ### Theorem B: bounded partial derivatives -/

section Statements

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Bounded partial derivatives** (Theorem B of the referee report). The field `K' = k(X, u, v)` in `Ω`, with the valuation `w = W ∩ K'`, has derivations `D₁ = ∂_u` and `D₂ = ∂_v` over `k`. Both are zero on `X`, `D₁ u = 1`, `D₁ v = 0`, `D₂ u = 0` and `D₂ v = 1`, and there are nonzero `e₁` and `e₂` with `w(D₁ z) ≤ w(e₁) * w(z)` and `w(D₂ z) ≤ w(e₂) * w(z)` for each `z`. In additive notation, both derivations are bounded. -/
def HasBoundedPartials (W : ValuationSubring Ω) {m : ℕ} (X : Fin m → Ω) (u v : Ω) : Prop :=
  ∃ (D₁ D₂ : Derivation k (fieldIn k X u v) (fieldIn k X u v)) (e₁ e₂ : fieldIn k X u v),
    e₁ ≠ 0 ∧ e₂ ≠ 0 ∧
      (∀ i, D₁ (xIn k X u v i) = 0) ∧ D₁ (firstIn k X u v) = 1 ∧ D₁ (secondIn k X u v) = 0 ∧
      (∀ i, D₂ (xIn k X u v i) = 0) ∧ D₂ (firstIn k X u v) = 0 ∧ D₂ (secondIn k X u v) = 1 ∧
      (∀ z, (W.comap (algebraMap (fieldIn k X u v) Ω)).valuation (D₁ z) ≤
        (W.comap (algebraMap (fieldIn k X u v) Ω)).valuation e₁ *
          (W.comap (algebraMap (fieldIn k X u v) Ω)).valuation z) ∧
      ∀ z, (W.comap (algebraMap (fieldIn k X u v) Ω)).valuation (D₂ z) ≤
        (W.comap (algebraMap (fieldIn k X u v) Ω)).valuation e₂ *
          (W.comap (algebraMap (fieldIn k X u v) Ω)).valuation z

/-- **Theorem B of the referee report** (cell 2 with a finite distance has full `p`-degree). Let `W` have rank one. Let the distance of `u` from `k(X)^ac` be finite, and let `v` have a finite distance and the transcendental type over `k(X, u)`. Then `K' = k(X, u, v)` has bounded partial derivatives `∂_u` and `∂_v`. The proof on paper takes Lemma 9.4.2 of the handbook for `∂_u` on `k(X, u)`, Theorem A of the referee report for the extension of `∂_u` to `K'` with `∂_u v = 0`, and Lemma 9.4.2 again for `∂_v` on `K'`.

This is a definition of a proposition, not an axiom. `boundedPartialDerivations_holds` proves it. -/
def BoundedPartialDerivations (p : ℕ) : Prop :=
  p.Prime → ∀ (k Ω : Type u) [Field k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (W : ValuationSubring Ω),
    (∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) →
      ∀ (m : ℕ) (X : Fin m → Ω) (u v : Ω),
        HasFiniteAlgebraicDistance W (adjoin k (Set.range X)) u →
        HasFiniteDistance W (adjoin k (insert u (Set.range X))) v →
        HasTranscendentalApproximationType W (adjoin k (insert u (Set.range X))) v →
        HasBoundedPartials k W X u v

end Statements

/-! ### The proof of Theorem B -/

section TheoremB

open BoundedDerivationExtension

/-- **Theorem B of the referee report** (B2.24.6 of the note N1). The statement `BoundedPartialDerivations` holds. Let `B₀ = k(X)` and `E' = k(X, u)`.

1. The element `u` is transcendental over `B₀`, since its distance from `B₀^ac` is finite. So `E'` has a derivation `∂_u` that is zero on `B₀` with `∂_u u = 1`, and Lemma 9.4.2 of the handbook bounds it.
2. The element `v` has the algebraic point condition over `E'`, since its type is transcendental and the value group is archimedean. So `v` is transcendental over `E'`, and its distance from `E'^ac` is finite.
3. The field `K' = E'(v)` has a derivation `∂_v` that is zero on `E'` with `∂_v v = 1`. Lemma 9.4.2 bounds it.
4. The field `K'` has a derivation `∂_u` that extends `∂_u` of `E'` with `∂_u v = 0`. Theorem A of the referee report bounds it.
5. The element `(v - c) / v` of `K'` has value less than 1 for a `c ∈ E'` near `v`. With the archimedean property, this gives the constants `e₁` and `e₂` in `K'`. -/
theorem boundedPartialDerivations_holds (p : ℕ) : BoundedPartialDerivations.{u} p := by
  intro _ k Ω _ _ _ _ _ W harch m X u v hu hfd htt
  classical
  have := T9ApproximationType.mulArchimedean_of_forall_pow_lt harch
  set B₀ : IntermediateField k Ω := adjoin k (Set.range X) with hB₀
  set E' : IntermediateField k Ω := adjoin k (insert u (Set.range X)) with hE'
  -- `u` is transcendental over `B₀`
  obtain ⟨yu, hyu0, hyu⟩ := hu
  have hutr : Transcendental B₀ u := fun halg => by
    have h := hyu u halg
    rw [sub_self, map_zero] at h
    exact hyu0 ((Valuation.zero_iff _).1 (le_antisymm h zero_le))
  -- `v` has the algebraic point condition over `E'`
  have hapc : T5SwapLemma.AlgebraicPointCondition W E' v :=
    T5SwapLemma.apc_of_hasTranscendentalApproximationType htt
  have hvtr : Transcendental E' v := T5SwapLemma.transcendental_of_apc hapc
  obtain ⟨yd, hyd0, hyd⟩ := hfd
  have hyv : ∀ a : Ω, IsAlgebraic E' a → W.valuation yd ≤ W.valuation (v - a) := by
    intro a ha
    obtain ⟨c, hc, hlt⟩ := hapc a ha
    exact (hyd c hc).trans hlt.le
  -- the fields `E'` and `K'` as simple extensions
  have hK₁ : E' = (adjoin B₀ {u}).restrictScalars k := by
    rw [hE', hB₀, adjoin_adjoin_left, Set.union_singleton]
  have hK₂ : fieldIn k X u v = (adjoin E' {v}).restrictScalars k := by
    rw [hE', adjoin_adjoin_left, Set.union_singleton]
  have hB₀E' : B₀ ≤ E' := adjoin.mono k _ _ (Set.subset_insert _ _)
  have hE'K : E' ≤ fieldIn k X u v := adjoin.mono k _ _ (Set.subset_insert _ _)
  have hmem₁ : ∀ x : Ω, x ∈ E' → x ∈ adjoin B₀ {u} := fun x hx => by
    rw [hK₁, mem_restrictScalars] at hx
    exact hx
  have hmem₂ : ∀ x : Ω, x ∈ fieldIn k X u v → x ∈ adjoin E' {v} := fun x hx => by
    rw [hK₂, mem_restrictScalars] at hx
    exact hx
  have huE : u ∈ E' := subset_adjoin k _ (Set.mem_insert _ _)
  have hXB : ∀ i, X i ∈ B₀ := fun i => subset_adjoin k _ (Set.mem_range_self i)
  have hXE : ∀ i, X i ∈ E' := fun i => hB₀E' (hXB i)
  -- the derivation `∂_u` of `E'`
  obtain ⟨D₀, hD₀B, hD₀u⟩ := exists_derivation_adjoin B₀ hutr 0 1 hK₁
  have hD₀0 : ∀ z : E', (z : Ω) ∈ B₀ → D₀ z = 0 := fun z hz =>
    Subtype.ext (by rw [hD₀B z ⟨z, hz⟩ rfl]; simp)
  have hD₀1 : D₀ ⟨u, huE⟩ = 1 := Subtype.ext (by rw [hD₀u _ rfl]; simp)
  have hbd₀ : ∀ z : E', W.valuation ((D₀ z : E') : Ω) * W.valuation yu ≤
      1 * W.valuation (z : Ω) := fun z =>
    valuation_derivation_mul_le_of_eq_one D₀ hB₀E' hD₀0 hD₀1 hyu z (hmem₁ _ z.2)
  -- the derivation `∂_v` of `K'`
  obtain ⟨D₂, hD₂E, hD₂v⟩ := exists_derivation_adjoin E' hvtr 0 1 hK₂
  have hD₂0 : ∀ z : fieldIn k X u v, (z : Ω) ∈ E' → D₂ z = 0 := fun z hz =>
    Subtype.ext (by rw [hD₂E z ⟨z, hz⟩ rfl]; simp)
  have hD₂1 : D₂ (secondIn k X u v) = 1 := Subtype.ext (by rw [hD₂v _ rfl]; simp)
  have hbd₂ : ∀ z : fieldIn k X u v, W.valuation ((D₂ z : fieldIn k X u v) : Ω) *
      W.valuation yd ≤ 1 * W.valuation (z : Ω) := fun z =>
    valuation_derivation_mul_le_of_eq_one D₂ hE'K hD₂0 hD₂1 hyv z (hmem₂ _ z.2)
  -- the derivation `∂_u` of `K'`
  obtain ⟨D₁, hD₁E, hD₁v⟩ := exists_derivation_adjoin E' hvtr D₀ 0 hK₂
  have hD₁B : ∀ z : fieldIn k X u v, (z : Ω) ∈ E' →
      ((D₁ z : fieldIn k X u v) : Ω) ∈ E' :=
    fun z hz => by
      rw [hD₁E z ⟨z, hz⟩ rfl]
      exact (D₀ _).2
  have hD₁bd : ∀ z : fieldIn k X u v, (z : Ω) ∈ E' →
      W.valuation ((D₁ z : fieldIn k X u v) : Ω) * W.valuation yu ≤ 1 * W.valuation (z : Ω) :=
    fun z hz => by
      rw [hD₁E z ⟨z, hz⟩ rfl]
      exact hbd₀ ⟨z, hz⟩
  have hD₁v0 : D₁ (secondIn k X u v) = 0 := Subtype.ext (by rw [hD₁v _ rfl]; simp)
  have hbd₁ : ∀ z : fieldIn k X u v, W.valuation ((D₁ z : fieldIn k X u v) : Ω) *
      (W.valuation yu * W.valuation yd) ≤ (1 * W.valuation v) * W.valuation (z : Ω) :=
    fun z =>
      valuation_derivation_mul_le_of_eq_zero D₁ hE'K hD₁B hD₁bd hD₁v0 hapc hyd z
        (hmem₂ _ z.2)
  -- a nonzero element of `K'` with value less than 1
  obtain ⟨c, hcE, hc⟩ := hapc 0 isAlgebraic_zero
  rw [sub_zero] at hc
  have hv0 : v ≠ 0 := fun h => hvtr (by rw [h]; exact isAlgebraic_zero)
  have hvc0 : v - c ≠ 0 := fun h =>
    hvtr (by rw [sub_eq_zero.1 h]; exact T5SwapLemma.isAlgebraic_of_mem hcE)
  set g : fieldIn k X u v :=
    (secondIn k X u v - ⟨c, hE'K hcE⟩) / secondIn k X u v with hg
  have hgΩ : (g : Ω) = (v - c) / v := rfl
  have hg0 : g ≠ 0 := fun h => by
    have h' : (g : Ω) = 0 := by rw [h]; rfl
    rw [hgΩ] at h'
    exact div_ne_zero hvc0 hv0 h'
  have hg1 : W.valuation (g : Ω) < 1 := by
    rw [hgΩ, map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hv0))]
    exact hc
  -- the constants
  obtain ⟨e₁, he₁, hb₁⟩ :=
    exists_bound_of_forall harch D₁ (mul_ne_zero hyu0 hyd0) (y₂ := v)
      (fun z => by rw [map_mul]; simpa only [one_mul] using hbd₁ z) hg0 hg1
  obtain ⟨e₂, he₂, hb₂⟩ := exists_bound_of_forall harch D₂ hyd0 (y₂ := 1)
    (fun z => by rw [map_one]; exact hbd₂ z) hg0 hg1
  refine ⟨D₁, D₂, e₁, e₂, he₁, he₂, fun i => ?_, ?_, hD₁v0,
    fun i => hD₂0 _ (hXE i),
    hD₂0 _ huE, hD₂1, hb₁, hb₂⟩
  · exact Subtype.ext (by rw [hD₁E _ ⟨X i, hXE i⟩ rfl, hD₀0 _ (hXB i)]; simp)
  · exact Subtype.ext (by rw [hD₁E _ ⟨u, huE⟩ rfl, hD₀1]; simp)

end TheoremB

/-! ### Theorem C: a henselian good pair forces full `p`-degree -/

section GoodPair

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Theorem C of the referee report** (a henselian good pair forces full `p`-degree). Let `F` be immediate over `K₀`, let (C) fail, and let `(u, v)` be a henselian good pair of `N₂`. Then the field `K' = K₀(u, v)` with the presentation `(u, v)` is not discontinuous: the distance of `u` from `K₀(u^p, v)` and the distance of `v` from `K₀(u, v^p)` are finite.

The distance of `u` from `K₀` is finite (Lemma 9.73.5, part 2), so the distance of `u` from `K₀^ac` is finite (Proposition 9.8.6). The element `v` has a finite distance and the transcendental type over `K₀(u)` (Proposition 9.74.4, part 1). Theorem B (`boundedPartialDerivations_holds`) gives bounded derivations `∂_u` and `∂_v` of `K'`. The derivation `∂_u` is zero on `K₀(u^p, v)`, and `∂_v` is zero on `K₀(u, v^p)`. -/
theorem not_isDiscontinuous_fieldIn_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) :
    ¬ IsDiscontinuous k p (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) u v) Ω))
      (xIn k (algebraMap F Ω ∘ x) u v) (firstIn k (algebraMap F Ω ∘ x) u v)
      (secondIn k (algebraMap F Ω ∘ x) u v) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hu : HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) u :=
    hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hX hF hP.1.1
      (hasFiniteDistance_first hW hV hX hF hC hP.1)
  obtain ⟨hfd, htt⟩ := hasFiniteDistance_and_hasTranscendentalApproximationType hW hV hX hF hC hP
  obtain ⟨D₁, D₂, e₁, e₂, he₁, he₂, hx₁, hu₁, hv₁, hx₂, hu₂, hv₂, hb₁, hb₂⟩ :=
    boundedPartialDerivations_holds p hp k Ω W harch m (algebraMap F Ω ∘ x) u v hu hfd htt
  have : CharP (fieldIn k (algebraMap F Ω ∘ x) u v) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  rintro (h | h)
  · refine h (hasFiniteDistance_of_derivation _ D₁ he₁ hb₁ ?_ hu₁)
    rintro s (rfl | rfl | ⟨i, rfl⟩)
    · exact hv₁
    · exact T5ConditionC.derivation_pow_char p D₁ _
    · exact hx₁ i
  · refine h (hasFiniteDistance_of_derivation _ D₂ he₂ hb₂ ?_ hv₂)
    rintro s (rfl | rfl | ⟨i, rfl⟩)
    · exact T5ConditionC.derivation_pow_char p D₂ _
    · exact hu₂
    · exact hx₂ i

/-- **Corollary E of the referee report, the `p`-degree form**. Let `F` be immediate over `K₀`, and let (C) fail. If the field `K₀(u, v)` with the presentation `(u, v)` is discontinuous, then `(u, v)` is not a henselian good pair of `N₂`. -/
theorem not_isHenselianGoodPair_of_isDiscontinuous (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hD : IsDiscontinuous k p (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) u v) Ω))
      (xIn k (algebraMap F Ω ∘ x) u v) (firstIn k (algebraMap F Ω ∘ x) u v)
      (secondIn k (algebraMap F Ω ∘ x) u v)) :
    ¬ IsHenselianGoodPair k W x u v :=
  fun hP => not_isDiscontinuous_fieldIn_of_isHenselianGoodPair hp hW hk hV hX hF hC hP hD

/-- **Corollary D of the referee report, at one field.** Assume Theorem 9.8.4. Let `F` lie in (O) with `τ(F) = 1`. Then `N₂` has no henselian good pair. For a henselian good pair `(u, v)`, the field `K' = K₀(u, v)` is a field of the data of T5-R with `τ(K') = 1` (Lemma 9.74.3, part 1), so it is discontinuous by the negative answer to Question 9.11.21 (`Singularity.T5TauOnePDegree.fullPDegreeTauOneEmpty_holds`). Theorem C says that it is not. -/
theorem not_exists_isHenselianGoodPair_of_isClassO (hTA : TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {t₁ t₂ : F} (hO : IsClassO k V W x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂) : ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v := by
  rintro ⟨u, v, hP⟩
  obtain ⟨-, hX, hF, htr, hc, -, hC, -⟩ := isClassOG_of_isClassO hp hW hk hV hO hτ
  have := isAlgebraic_fieldIn hP.1
  exact not_isDiscontinuous_fieldIn_of_isHenselianGoodPair hp hW hk hV hX hF hC hP
    (T5TauOnePDegree.fullPDegreeTauOneEmpty_holds hp k (fieldIn k (algebraMap F Ω ∘ x) u v) Ω _ W rfl (mem_comap_fieldIn hW hk u v)
      (ringKrullDim_comap_fieldIn hW hk hV hX hF u v) m _ _ _
      (isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP.1)
      (hasTauOne_fieldIn hTA hp hW hk hV hc hP.1))

end GoodPair

/-! ### Corollary D: (TERM) on (O) at `τ = 1` -/

section Termination

variable {p : ℕ}

/-- **Corollary D of the referee report.** Assume Theorem 9.8.4. Then (TERM)`_{(O),τ=1}` gives that (O) has no field with `τ = 1`. At a field of (O) with `τ = 1`, (TERM) gives a henselian good pair, and `not_exists_isHenselianGoodPair_of_isClassO` says that there is none. -/
theorem classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne (hTA : TwoAgainstOne.{u} p)
    (hT : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p) : ClassOTauOneEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩
  exact not_exists_isHenselianGoodPair_of_isClassO hTA hp hW hk hV hO hτ
    (T5KindsTwoToFour.algebraicTypeTerminationClassOTauOne_iff.2 hT hp k F Ω V W hW hk hV m x
      t₁ t₂ hO hτ)

/-- **(TERM)`_{(O),τ=1}` from the emptiness.** If (O) has no field with `τ = 1`, then (TERM)`_{(O),τ=1}` holds with no content. -/
theorem algebraicTypeTerminationClassOTauOne_of_classOTauOneEmpty (h : ClassOTauOneEmpty.{u} p) :
    T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
  exact absurd ⟨hO, hτ⟩ (h hp k F Ω V W hW hk hV m x t₁ t₂)

/-- **Corollary D of the referee report, the equivalence.** Assume Theorem 9.8.4. Then (TERM)`_{(O),τ=1}` holds if and only if (O) has no field with `τ = 1`. So (TERM)`_{(O),τ=1}` is not a weaker step to Target T5: it is the part of the goal at `τ = 1`. -/
theorem algebraicTypeTerminationClassOTauOne_iff_classOTauOneEmpty (hTA : TwoAgainstOne.{u} p) :
    T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p ↔ ClassOTauOneEmpty.{u} p :=
  ⟨classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne hTA,
    algebraicTypeTerminationClassOTauOne_of_classOTauOneEmpty⟩

/-- **(TERM)`_{(O),τ=1}` on an empty class (O).** If (O) is empty, then (TERM)`_{(O),τ=1}` holds with no content. -/
theorem algebraicTypeTerminationClassOTauOne_of_classOEmpty (h : ClassOEmpty.{u} p) :
    T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _
  exact absurd hO (h hp k F Ω V W hW hk hV m x t₁ t₂)

/-- **WSLE gives (TERM)`_{(O),τ=1}`.** WSLE is equivalent to "(O) is empty" (Corollary 9.46.2, part 2), and an empty class (O) makes (TERM)`_{(O),τ=1}` true with no content. -/
theorem algebraicTypeTerminationClassOTauOne_of_weakSecondLevelExchange
    (h : WeakSecondLevelExchange.{u} p) : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p :=
  algebraicTypeTerminationClassOTauOne_of_classOEmpty (classOEmpty_iff_weakSecondLevelExchange.2 h)

/-- **The field `terminationClassOTauOne` follows from the field `exchange`.** In the open hypotheses `Singularity.T5FrobeniusGrading.T5OpenHypotheses`, the field `exchange` (WSLE) gives the field `terminationClassOTauOne`. -/
theorem terminationClassOTauOne_of_exchange (h : T5FrobeniusGrading.T5OpenHypotheses.{u} p) :
    T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p :=
  algebraicTypeTerminationClassOTauOne_of_weakSecondLevelExchange h.exchange

end Termination

end T5GoodPairPDegree

end Singularity
