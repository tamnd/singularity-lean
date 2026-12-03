/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AssemblyDischarged
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# The separability of the perturbed coordinate (Target T5, box E7)

This file proves the named statement `Singularity.T5Perturb.PerturbationSeparable`, Step 2 of the proof of Lemma P4 of Section 9.4 of the handbook. It is a step to Target T5 of the milestone HR3 (issue #678), box E7.

**The statement.** Let `Ω` be algebraically closed with an archimedean value group, let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, let `w(η' - η) < w(y)` and let `η' ∈ K(η)^h`. Then `η` is separable over `K(η')`.

We write `w` for the valuation of `W`, so that `w(a) < w(b)` means `v(a) > v(b)` in additive notation.

## The proof

The proof does not use the Hasse derivative on the henselization. It uses the bound of Lemma P2 for one derivative only, on polynomials.

1. `η` and `η'` are transcendental over `K` (Lemma P3 (1)). The element `η'` is separable over `K(η)`, because the henselization is in the separable closure. So `η` is algebraic over `K(η')`, by the exchange of algebraically independent elements (`isAlgebraic_adjoin_of_isAlgebraic_adjoin`).
2. In characteristic `0` the field `K(η')` is perfect, so `η` is separable over `K(η')`.
3. Let the characteristic be a prime `p`. Put `F₀ = K(η^p)` and `M₀ = F₀^h`.
   * Each `r ∈ F₀` has `w(y) ≤ w(η - r)` (`valuation_le_valuation_sub_of_mem_adjoin_pow`). Write `r = A(η^p) / C(η^p)` and put `N = X C(X^p) - A(X^p)`. Then `∂^[1] N = C(X^p)` in characteristic `p`, and the bound of Lemma P2 for `l = 1` gives `w(C(η^p)) w(y) ≤ w(N(η)) = w(C(η^p)) w(η - r)`.
   * The density of `F₀` in `M₀` gives the same bound for each element of `M₀`. So `η' ∉ M₀`, because `w(η' - η) < w(y)`.
   * The element `η'^p` is separable over `F₀`, because the Frobenius maps `K(η)` into `F₀`. It is also a limit of elements of `F₀`. So `η'^p ∈ M₀` (`pow_mem_henselization_adjoin_pow`), by the Krasner step `Singularity.T5Perturb.mem_bot_of_isSeparable_of_limit`.
   * Put `A = K(η^p, η'^p) ⊆ M₀`. Then `η' ∉ A`, so `[A(η') : A] = p`. Also `[A(η) : A] ≤ p`, and `η' ∈ A(η)` because `η'` is separable over `K(η)`. So `A(η') = A(η)`, and `η ∈ A(η') ⊆ K(η')(η^p)`.
   * An element `x` integral over a field `E` of characteristic `p` with `x ∈ E(x^p)` is separable over `E` (`isSeparable_of_mem_adjoin_pow`). This gives the separability of `η` over `K(η')`.

## Main results

* `Singularity.T5PerturbSeparable.isSeparable_of_mem_adjoin_pow`: `x ∈ E(x^p)` gives the separability of `x` over `E`.
* `Singularity.T5PerturbSeparable.valuation_le_valuation_sub_of_mem_adjoin_pow`: the distance of `η` from `K(η^p)`.
* `Singularity.T5PerturbSeparable.perturbationSeparable_holds`: `PerturbationSeparable`, with no hypothesis.
* `Singularity.T5PerturbSeparable.relativePerturbation_holds`: Lemma P4 (box E5), with no hypothesis.
* `Singularity.T5PerturbSeparable.descentByPerturbation_holds`: Theorem P (box E7), with no hypothesis.
* `Singularity.T5PerturbSeparable.assembly_descentByPerturbation_holds`: the form `Singularity.T5Assembly.DescentByPerturbation p` of Theorem P, with no hypothesis.

## References

* Section 9.4 of the handbook (Lemmas P2, P3 and P4 and Theorem P).
* Volume 9, Lemma 3.45.11 and Lemma 4.5.1 of the handbook.
-/

universe u

open Polynomial IntermediateField

namespace Singularity

namespace T5PerturbSeparable

open T5Perturb

/-! ### Separability from the Frobenius -/

section Separable

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Separability from `F(x) = F(x^p)`.** Let `F` have the prime characteristic `p`, and let `x` be integral over `F` with `x ∈ F(x^p)`. Then `x` is separable over `F`. -/
theorem isSeparable_of_mem_adjoin_pow {p : ℕ} [CharP F p] (hp : p.Prime) {x : L}
    (hx : IsIntegral F x) (hmem : x ∈ F⟮x ^ p⟯) : IsSeparable F x := by
  have hxp : IsIntegral F (x ^ p) := hx.pow p
  have heq : F⟮x⟯ = F⟮x ^ p⟯ := le_antisymm (adjoin_simple_le_iff.2 hmem)
    (adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self F x) p))
  have hdeg : (minpoly F x).natDegree = (minpoly F (x ^ p)).natDegree := by
    rw [← adjoin.finrank hx, ← adjoin.finrank hxp, heq]
  rcases separable_or p (minpoly.irreducible hx) with h | ⟨-, g, hg, hfg⟩
  · exact h
  exfalso
  have hg0 : aeval (x ^ p) g = 0 := by
    rw [← expand_aeval, hfg, minpoly.aeval]
  have hle := natDegree_le_of_dvd (minpoly.dvd F (x ^ p) hg0) hg.ne_zero
  have hfdeg : (minpoly F x).natDegree = g.natDegree * p := by
    rw [← hfg, natDegree_expand]
  have hpos := minpoly.natDegree_pos hx
  have hp2 := hp.two_le
  rw [hfdeg] at hdeg hpos
  have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  nlinarith

end Separable

/-! ### The Frobenius on `K(η)` -/

section Frobenius

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The Frobenius maps `K(η)` into `K(η^p)`: if `r ∈ K(η)`, then `r^p ∈ K(η^p)`. -/
theorem pow_mem_adjoin_pow (p : ℕ) [ExpChar Ω p] {η r : Ω} (hr : r ∈ K⟮η⟯) :
    r ^ p ∈ K⟮η ^ p⟯ := by
  let S : IntermediateField K Ω :=
    (K⟮η ^ p⟯.toSubfield.comap (frobenius Ω p)).toIntermediateField fun c => by
      change frobenius Ω p (algebraMap K Ω c) ∈ K⟮η ^ p⟯
      rw [frobenius_def, ← map_pow]
      exact IntermediateField.algebraMap_mem _ _
  have hS : K⟮η⟯ ≤ S := adjoin_simple_le_iff.2 (by
    change frobenius Ω p η ∈ K⟮η ^ p⟯
    rw [frobenius_def]
    exact mem_adjoin_simple_self K _)
  have h := hS hr
  change frobenius Ω p r ∈ K⟮η ^ p⟯ at h
  rwa [frobenius_def] at h

variable (K) in
/-- The Frobenius as a ring homomorphism `K(η) → K(η^p)`. -/
noncomputable def frobeniusAdjoin (p : ℕ) [ExpChar Ω p] (η : Ω) : K⟮η⟯ →+* K⟮η ^ p⟯ where
  toFun r := ⟨(r : Ω) ^ p, pow_mem_adjoin_pow p r.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_pow]
  map_zero' := by ext; simp [zero_pow (expChar_pos Ω p).ne']
  map_add' a b := by ext; simp [add_pow_expChar]

/-- Let `η'` be separable over `K(η)`. Then `η'^p` is separable over `K(η^p)`. -/
theorem isSeparable_pow_adjoin_pow (p : ℕ) [ExpChar Ω p] {η η' : Ω}
    (hsep : IsSeparable K⟮η⟯ η') : IsSeparable K⟮η ^ p⟯ (η' ^ p) := by
  have hg : ((minpoly K⟮η⟯ η').map (frobeniusAdjoin K p η)).Separable := Polynomial.Separable.map hsep
  have hcomp : (algebraMap K⟮η ^ p⟯ Ω).comp (frobeniusAdjoin K p η) =
      (frobenius Ω p).comp (algebraMap K⟮η⟯ Ω) := by
    ext r
    simp [frobeniusAdjoin, frobenius_def]
  have hroot : aeval (η' ^ p) ((minpoly K⟮η⟯ η').map (frobeniusAdjoin K p η)) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← frobenius_def p η', ← hom_eval₂, ← aeval_def, minpoly.aeval,
      map_zero]
  exact hg.of_dvd (minpoly.dvd _ _ hroot)

end Frobenius

/-! ### The distance of `η` from `K(η^p)` -/

section Distance

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **The distance of `η` from `K(η^p)`.** Let `K` have the prime characteristic `p`, and let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, with `y ≠ 0`. Then `w(y) ≤ w(η - r)` for each `r ∈ K(η^p)`. -/
theorem valuation_le_valuation_sub_of_mem_adjoin_pow {p : ℕ} (hp : p.Prime) [CharP K p] {η y : Ω}
    (hy : y ≠ 0) (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    {r : Ω} (hr : r ∈ K⟮η ^ p⟯) : W.valuation y ≤ W.valuation (η - r) := by
  have hη := transcendental_of_valuation_le W hy hdist
  have hs : Transcendental K (η ^ p) := fun h => hη (h.of_pow hp.pos)
  set u := (RatFunc.algEquivOfTranscendental (η ^ p) hs).symm (⟨r, hr⟩ : K⟮η ^ p⟯)
  have hr' : r = aeval (η ^ p) u.num / aeval (η ^ p) u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply (η ^ p) hs u, AlgEquiv.apply_symm_apply]
  have hD0 : aeval (η ^ p) u.denom ≠ 0 := fun h => hs ⟨u.denom, u.denom_ne_zero, h⟩
  have hp0 : (p : K[X]) = 0 := by
    rw [← map_natCast (C : K →+* K[X]), CharP.cast_eq_zero, map_zero]
  have hN : aeval η (X * expand K p u.denom - expand K p u.num) =
      (η - r) * aeval (η ^ p) u.denom := by
    rw [map_sub, map_mul, aeval_X, expand_aeval, expand_aeval, hr', sub_mul,
      div_mul_cancel₀ _ hD0]
  have hN' : aeval η (hasseDeriv 1 (X * expand K p u.denom - expand K p u.num)) =
      aeval (η ^ p) u.denom := by
    rw [hasseDeriv_one', derivative_sub, derivative_mul, derivative_X, derivative_expand,
      derivative_expand, hp0]
    simp [expand_aeval]
  have h := valuation_aeval_hasseDeriv_mul_pow_le W hdist
    (X * expand K p u.denom - expand K p u.num) 1
  rw [hN', hN, pow_one, map_mul, mul_comm (W.valuation (η - r))] at h
  have hwD0 : W.valuation (aeval (η ^ p) u.denom) ≠ 0 := (W.valuation.ne_zero_iff).2 hD0
  calc W.valuation y
      = (W.valuation (aeval (η ^ p) u.denom))⁻¹ *
          (W.valuation (aeval (η ^ p) u.denom) * W.valuation y) := by
        rw [inv_mul_cancel_left₀ hwD0]
    _ ≤ (W.valuation (aeval (η ^ p) u.denom))⁻¹ *
          (W.valuation (aeval (η ^ p) u.denom) * W.valuation (η - r)) := mul_le_mul' le_rfl h
    _ = W.valuation (η - r) := by rw [inv_mul_cancel_left₀ hwD0]

/-- **The distance of `η` from `K(η^p)^h`.** Under the hypotheses of `valuation_le_valuation_sub_of_mem_adjoin_pow`, with an archimedean value group, `w(y) ≤ w(η - m)` for each `m` in the henselization of `K(η^p)`. -/
theorem valuation_le_valuation_sub_of_mem_henselization_adjoin_pow
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {p : ℕ} (hp : p.Prime) [CharP K p] {η y : Ω} (hy : y ≠ 0)
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    {m : Ω} (hm : m ∈ henselization W.valuation K⟮η ^ p⟯) :
    W.valuation y ≤ W.valuation (η - m) := by
  obtain ⟨c, hc, hmc⟩ := exists_valuation_sub_lt_of_mem_henselization W harch K⟮η ^ p⟯ hm hy
  have h1 := valuation_le_valuation_sub_of_mem_adjoin_pow W hp hy hdist hc
  by_contra hlt
  rw [not_le] at hlt
  have e : η - c = (η - m) + (m - c) := by ring
  have h2 : W.valuation (η - c) < W.valuation y := by
    rw [e]
    exact (W.valuation.map_add _ _).trans_lt (max_lt hlt hmc)
  exact absurd h1 (not_le.2 h2)

/-- **The `p`-th power of the perturbation is in `K(η^p)^h`.** Let `K` have the prime characteristic `p`, let the value group be archimedean and let `η' ∈ K(η)^h`. Then `η'^p ∈ K(η^p)^h`. -/
theorem pow_mem_henselization_adjoin_pow
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {p : ℕ} (hp : p.Prime) [CharP Ω p] {η η' : Ω} (hη' : η' ∈ henselization W.valuation K⟮η⟯) :
    η' ^ p ∈ henselization W.valuation K⟮η ^ p⟯ := by
  have : Fact p.Prime := ⟨hp⟩
  set w := W.valuation
  have hsep : IsSeparable K⟮η⟯ η' := mem_separableClosure_iff.1
    (henselizationOver_le_separableClosure (F := K⟮η⟯) w.valuationSubring hη')
  have hsepp := isSeparable_pow_adjoin_pow p hsep
  -- `η'^p` is a limit of elements of `K(η^p)`
  have hlim : ∀ y₀ : Ω, y₀ ≠ 0 → ∃ c : K⟮η ^ p⟯, w (η' ^ p - (c : Ω)) < w y₀ := by
    intro y₀ hy₀
    obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_pow_nat_eq y₀ hp.pos
    have hy₁0 : y₁ ≠ 0 := by
      rintro rfl
      exact hy₀ (by rw [← hy₁, zero_pow hp.ne_zero])
    obtain ⟨r, hr, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch K⟮η⟯ hη' hy₁0
    refine ⟨⟨r ^ p, pow_mem_adjoin_pow p hr⟩, ?_⟩
    change w (η' ^ p - r ^ p) < w y₀
    have hfrob : (η' - r) ^ p = η' ^ p - r ^ p := sub_pow_char ..
    rw [← hfrob, map_pow, ← hy₁, map_pow]
    exact pow_lt_pow_left₀ hlt zero_le hp.ne_zero
  have hM := isHenselizationIn_henselization w K⟮η ^ p⟯
  set M' := extendScalars hM.le
  have : HenselianLocalRing (w.valuationSubring.comap (algebraMap M' Ω)) := hM.isHenselianIn
  have hsep' : IsSeparable M' (η' ^ p) := hsepp.tower_top M'
  have hmem := mem_bot_of_isSeparable_of_limit w hsep' fun y₀ hy₀ => by
    obtain ⟨c, hc⟩ := hlim y₀ hy₀
    exact ⟨⟨c, hM.le c.2⟩, hc⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hmem
  rw [← hc]
  exact c.2

end Distance

/-! ### The exchange of transcendental elements -/

section Exchange

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- **The exchange.** Let `η'` be transcendental over `K` and algebraic over `K(η)`. Then `η` is algebraic over `K(η')`. -/
theorem isAlgebraic_adjoin_of_isAlgebraic_adjoin {η η' : Ω} (hη' : Transcendental K η')
    (h : IsAlgebraic K⟮η⟯ η') : IsAlgebraic K⟮η'⟯ η := by
  by_contra hne
  have hη : Transcendental (Algebra.adjoin K {η'}) η :=
    IntermediateField.transcendental_adjoin_iff.1 hne
  have : Subsingleton {j : Fin 2 // j ≠ 1} := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    Subtype.ext (by revert ha hb; revert a b; decide)⟩
  have himg : (![η', η] '' {1}ᶜ : Set Ω) = {η'} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  have hind : AlgebraicIndependent K ![η', η] := by
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image 1]
    refine ⟨?_, ?_⟩
    · rw [algebraicIndependent_singleton_iff ⟨0, by decide⟩]
      simpa using hη'
    · rw [himg]
      simpa using hη
  have h2 := hind.transcendental_adjoin (s := {1}) (i := 0) (by simp)
  rw [Set.image_singleton] at h2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2
  exact (IntermediateField.transcendental_adjoin_iff.2 h2) h

end Exchange

/-! ### The separability -/

section Main

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **The separability in the prime characteristic `p`** (Step 2 of the proof of Lemma P4 of the handbook). Let `Ω` have the prime characteristic `p`, let the value group be archimedean, let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, let `w(η' - η) < w(y)` and let `η' ∈ K(η)^h`. If `η` is integral over `K(η')`, then `η` is separable over `K(η')`. -/
theorem isSeparable_of_charP
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {p : ℕ} (hp : p.Prime) [CharP Ω p] {η η' y : Ω}
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (hη' : η' ∈ henselization W.valuation K⟮η⟯)
    (hint : IsIntegral K⟮η'⟯ η) : IsSeparable K⟮η'⟯ η := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := (algebraMap K Ω).charP (algebraMap K Ω).injective p
  set w := W.valuation
  have hy := ne_zero_of_valuation_sub_lt W hz
  have hsep : IsSeparable K⟮η⟯ η' := mem_separableClosure_iff.1
    (henselizationOver_le_separableClosure (F := K⟮η⟯) w.valuationSubring hη')
  -- `η'^p ∈ K(η^p)^h` and `η' ∉ K(η^p)^h`
  have hM0 := pow_mem_henselization_adjoin_pow W harch hp hη'
  have hnot : η' ∉ henselization w K⟮η ^ p⟯ := fun h => by
    have := valuation_le_valuation_sub_of_mem_henselization_adjoin_pow W harch hp hy hdist h
    rw [Valuation.map_sub_swap] at this
    exact absurd hz (not_lt.2 this)
  -- the field `A = K(η^p, η'^p)`
  set A : IntermediateField K Ω := adjoin K {η ^ p, η' ^ p} with hAdef
  have hηpA : η ^ p ∈ A := subset_adjoin K _ (Set.mem_insert _ _)
  have hη'pA : η' ^ p ∈ A := subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
  have hAM : A ≤ henselization w K⟮η ^ p⟯ := by
    refine adjoin_le_iff.2 ?_
    rintro x (rfl | rfl)
    · exact (isHenselizationIn_henselization w _).le (mem_adjoin_simple_self K _)
    · exact hM0
  have hη'A : η' ∉ A := fun h => hnot (hAM h)
  have : CharP A p := (algebraMap A Ω).charP (algebraMap A Ω).injective p
  have : CharP K⟮η⟯ p := (algebraMap K⟮η⟯ Ω).charP (algebraMap K⟮η⟯ Ω).injective p
  have : CharP K⟮η'⟯ p := (algebraMap K⟮η'⟯ Ω).charP (algebraMap K⟮η'⟯ Ω).injective p
  -- `η' ∈ A(η)`
  have hη'Aη : η' ∈ A⟮η⟯ := by
    have h1 : η' ∈ K⟮η⟯⟮η' ^ p⟯ := by
      rw [← adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K⟮η⟯ Ω hsep p]
      exact mem_adjoin_simple_self _ _
    have h2 : (K⟮η⟯⟮η' ^ p⟯).restrictScalars K ≤ (A⟮η⟯).restrictScalars K := by
      rw [restrictScalars_adjoin]
      refine adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · have h3 : K⟮η⟯ ≤ (A⟮η⟯).restrictScalars K :=
          adjoin_simple_le_iff.2 (mem_adjoin_simple_self A η)
        exact fun x hx => h3 hx
      · rw [Set.singleton_subset_iff]
        exact (A⟮η⟯).algebraMap_mem ⟨η' ^ p, hη'pA⟩
    exact h2 h1
  -- the degrees over `A`
  have hrootη : aeval η (X ^ p - C (⟨η ^ p, hηpA⟩ : A)) = 0 := by simp
  have hintη : IsIntegral A η := ⟨_, monic_X_pow_sub_C _ hp.ne_zero, hrootη⟩
  have hminη' : minpoly A η' = X ^ p - C (⟨η' ^ p, hη'pA⟩ : A) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (monic_X_pow_sub_C _ hp.ne_zero)).symm
    · refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hη'A ?_
      have h1 : (b : Ω) ^ p = η' ^ p := by simpa using congrArg (fun z : A => (z : Ω)) hb
      have h2 : (b : Ω) = η' := frobenius_inj Ω p h1
      exact h2 ▸ b.2
    · simp
  have hintη' : IsIntegral A η' := ⟨_, monic_X_pow_sub_C _ hp.ne_zero,
    show aeval η' (X ^ p - C (⟨η' ^ p, hη'pA⟩ : A)) = 0 by simp⟩
  have hdegη' : Module.finrank A A⟮η'⟯ = p := by
    rw [adjoin.finrank hintη', hminη', natDegree_X_pow_sub_C]
  have hdegη : Module.finrank A A⟮η⟯ ≤ p := by
    rw [adjoin.finrank hintη]
    calc (minpoly A η).natDegree ≤ (X ^ p - C (⟨η ^ p, hηpA⟩ : A)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd A η hrootη) (X_pow_sub_C_ne_zero hp.pos _)
      _ = p := natDegree_X_pow_sub_C
  have := adjoin.finiteDimensional hintη
  have hle : A⟮η'⟯ ≤ A⟮η⟯ := adjoin_simple_le_iff.2 hη'Aη
  have heq : A⟮η'⟯ = A⟮η⟯ :=
    IntermediateField.eq_of_le_of_finrank_le hle (by rw [hdegη']; exact hdegη)
  have hηAη' : η ∈ A⟮η'⟯ := by
    rw [heq]
    exact mem_adjoin_simple_self A η
  -- `η ∈ K(η')(η^p)`
  have hηE : η ∈ K⟮η'⟯⟮η ^ p⟯ := by
    have h2 : (A⟮η'⟯).restrictScalars K ≤ (K⟮η'⟯⟮η ^ p⟯).restrictScalars K := by
      rw [restrictScalars_adjoin]
      refine adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · have h3 : A ≤ (K⟮η'⟯⟮η ^ p⟯).restrictScalars K := by
          refine adjoin_le_iff.2 ?_
          rintro x (rfl | rfl)
          · exact mem_adjoin_simple_self K⟮η'⟯ (η ^ p)
          · exact (K⟮η'⟯⟮η ^ p⟯).algebraMap_mem
              ⟨η' ^ p, pow_mem (mem_adjoin_simple_self K η') p⟩
        exact fun x hx => h3 hx
      · rw [Set.singleton_subset_iff]
        exact (K⟮η'⟯⟮η ^ p⟯).algebraMap_mem ⟨η', mem_adjoin_simple_self K η'⟩
    exact h2 hηAη'
  exact isSeparable_of_mem_adjoin_pow hp hint hηE

/-- **The separability of `η` over `K(η')`** (Step 2 of the proof of Lemma P4 of the handbook). The named statement `Singularity.T5Perturb.PerturbationSeparable` holds. -/
theorem perturbationSeparable_holds : PerturbationSeparable.{u} := by
  intro K Ω _ _ _ _ W harch η η' y hdist hz hη'
  have hy := ne_zero_of_valuation_sub_lt W hz
  have hη'tr := transcendental_of_valuation_sub_lt W hdist hz
  have hsep : IsSeparable K⟮η⟯ η' := mem_separableClosure_iff.1
    (henselizationOver_le_separableClosure (F := K⟮η⟯) W.valuation.valuationSubring hη')
  have hint : IsIntegral K⟮η'⟯ η :=
    (isAlgebraic_adjoin_of_isAlgebraic_adjoin hη'tr hsep.isIntegral.isAlgebraic).isIntegral
  obtain ⟨p, hchar⟩ := CharP.exists Ω
  rcases CharP.char_is_prime_or_zero Ω p with hp | rfl
  · exact isSeparable_of_charP W harch hp hdist hz hη' hint
  · have : CharP K⟮η'⟯ 0 := (algebraMap K⟮η'⟯ Ω).charP (algebraMap K⟮η'⟯ Ω).injective 0
    have : CharZero K⟮η'⟯ := CharP.charP_to_charZero _
    exact PerfectField.separable_of_irreducible (minpoly.irreducible hint)

end Main

/-! ### The consequences -/

/-- **Lemma P4 of the handbook** (box E5). The named statement `Singularity.T5Perturb.RelativePerturbation` holds. -/
theorem relativePerturbation_holds : RelativePerturbation.{u} :=
  relativePerturbation_of_perturbationSeparable perturbationSeparable_holds

/-- **Theorem P of the handbook** (box E7). The named statement `Singularity.T5Perturb.DescentByPerturbation` holds. -/
theorem descentByPerturbation_holds : DescentByPerturbation.{u} :=
  descentByPerturbation_of_perturbationSeparable perturbationSeparable_holds

/-- **Theorem P in the form of the assembly** (box E7). The hypothesis `Singularity.T5Assembly.DescentByPerturbation p` of the assembly of Target T5 holds. -/
theorem assembly_descentByPerturbation_holds (p : ℕ) : T5Assembly.DescentByPerturbation.{u} p :=
  T5AssemblyDischarged.descentByPerturbation_of_perturbationSeparable perturbationSeparable_holds

end T5PerturbSeparable

end Singularity
