/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.PropertyM
import Singularity.Valuation.T1ApproximationType
import Singularity.Valuation.Kaplansky.Lemma8
import Singularity.Valuation.Kaplansky.Transcendental

/-!
# The theory of Kaplansky and the definitions of the repository

This file connects the definitions of `Singularity.Valuation.Kaplansky.Defs` with the older definitions of the repository, and proves the form of Theorem 3 of [Kap42] that the Target T5 files use.

## Main results

* `Singularity.Kaplansky.isPseudoCauchy_iff_isPseudoCauchySeq`, `Singularity.Kaplansky.isPseudoLimit_iff_isPseudoLimit`: the definitions of `Singularity.Valuation.PropertyM` are the definitions of this folder for the valuation of a valuation subring.
* `Singularity.Kaplansky.isTranscendentalType_comap_iff`: the transcendental type of `Singularity.Valuation.PropertyM`, with values taken in an extension field, is the transcendental type of this folder for the restricted valuation.
* `Singularity.Kaplansky.pseudoCauchyTranscendental_iff`: the hypothesis `Singularity.PseudoCauchyTranscendental` of `Singularity.Valuation.T1ApproximationType` says that each pseudo Cauchy sequence with no pseudo limit is of transcendental type.
* `Singularity.Kaplansky.IsAlgebraicallyMaximal.pseudoCauchyTranscendental`: **Theorem 3 of [Kap42].** An algebraically maximal valued field satisfies `Singularity.PseudoCauchyTranscendental`.
* `Singularity.Kaplansky.isImmediateIn_adjoin_of_isPseudoLimit`: let `γ ∈ Ω` be a root of a minimal polynomial of a pseudo Cauchy sequence `a` of algebraic type, and a pseudo limit of `a`. Then `K(γ)` is an immediate extension of `K` in the sense of `Singularity.IsImmediateIn`.
* `Singularity.Kaplansky.isTranscendentalType_of_isAlgebraicallyMaximalIn`: **Theorem 3 of [Kap42], in `Ω`.** Let `Ω` be algebraically closed, and let `K` be algebraically maximal in `Ω` (`Singularity.IsAlgebraicallyMaximalIn`). Then each pseudo Cauchy sequence in `K` with no pseudo limit in `K` is of transcendental type.
* `Singularity.Kaplansky.isTranscendentalType_of_isAlgebraicallyMaximalIn'`, `Singularity.Kaplansky.pseudoCauchyTranscendental_of_isAlgebraicallyMaximalIn`: the same result, with the definitions of `Singularity.Valuation.PropertyM` and of `Singularity.Valuation.T1ApproximationType`. The repository has a second proof of the last form, through best approximations (`Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn` and `Singularity.pseudoCauchyTranscendental_comap`).

## The proof

Assume that `a` is of algebraic type, and let `q` be a minimal polynomial. The polynomial `q` splits over `Ω`, so some root `γ` of `q` is a pseudo limit of `a` (`exists_root_isPseudoLimit`). Each element of `K(γ)` is `r(γ) / s(γ)`, and we can take `deg r, deg s < deg q`. For these polynomials the Taylor expansion at `γ` gives `u (r(γ) - r(a n)) < u (r(γ))` for `n` large. So `K(γ)` is immediate and algebraic over `K`, and algebraic maximality gives `γ ∈ K`. Then `γ` is a pseudo limit of `a` in `K`, which contradicts the hypothesis.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Theorem 3.
-/

open Filter Polynomial
open scoped IntermediateField

namespace Singularity.Kaplansky

section Repository

variable {K : Type*} [Field K]

/-- A pseudo Cauchy sequence for the valuation of a valuation subring is a pseudo Cauchy sequence in the sense of `Singularity.Valuation.PropertyM`. -/
theorem isPseudoCauchy_iff_isPseudoCauchySeq (V : ValuationSubring K) (c : ℕ → K) :
    Kaplansky.IsPseudoCauchy V.valuation c ↔ Singularity.IsPseudoCauchySeq V c :=
  Iff.rfl

/-- A pseudo limit for the valuation of a valuation subring is a limit in the sense of `Singularity.Valuation.PropertyM`. -/
theorem isPseudoLimit_iff_isPseudoLimit (V : ValuationSubring K) (c : ℕ → K) (t : K) :
    Kaplansky.IsPseudoLimit V.valuation c t ↔ Singularity.IsPseudoLimit V c t :=
  Iff.rfl

/-- The transcendental type of `Singularity.Valuation.PropertyM`, with values in the extension field `F`, is the transcendental type for the restriction of the valuation of `W` to `E`. -/
theorem isTranscendentalType_comap_iff {E F : Type*} [Field E] [Field F] [Algebra E F]
    (W : ValuationSubring F) (c : ℕ → E) :
    Kaplansky.IsTranscendentalType (W.valuation.comap (algebraMap E F)) c ↔
      Singularity.IsTranscendentalType W c :=
  isTranscendentalType_iff

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The hypothesis `Singularity.PseudoCauchyTranscendental` of `Singularity.Valuation.T1ApproximationType`: each pseudo Cauchy sequence with no pseudo limit in `K` is of transcendental type. -/
theorem pseudoCauchyTranscendental_iff (v : Valuation K Γ₀) :
    Singularity.PseudoCauchyTranscendental v ↔
      ∀ a : ℕ → K, Kaplansky.IsPseudoCauchy v a → (∀ b : K, ¬ Kaplansky.IsPseudoLimit v a b) →
        Kaplansky.IsTranscendentalType v a :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    isTranscendentalType_iff.symm

/-- **Theorem 3 of [Kap42]**, in the form of `Singularity.Valuation.T1ApproximationType`. An algebraically maximal valued field satisfies `Singularity.PseudoCauchyTranscendental`. -/
theorem IsAlgebraicallyMaximal.pseudoCauchyTranscendental {v : Valuation K Γ₀}
    (hmax : IsAlgebraicallyMaximal v) : Singularity.PseudoCauchyTranscendental v :=
  (pseudoCauchyTranscendental_iff v).2 fun _ ha hnl => hmax.isTranscendentalType ha hnl

end Repository

section AlgebraicallyMaximal

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  (u : Valuation Ω Γ₀) {a : ℕ → K}

/-- The restriction of `u` to `K` is extended by `u`. -/
theorem extends_comap : Extends (u.comap (algebraMap K Ω)) u := fun _ => rfl

/-- A pseudo limit in `K` of the image of `a` in `Ω` is a pseudo limit of `a` for the restricted valuation. -/
theorem isPseudoLimit_comap_of_isPseudoLimit {b : K}
    (h : Kaplansky.IsPseudoLimit u (fun n => algebraMap K Ω (a n)) (algebraMap K Ω b)) :
    Kaplansky.IsPseudoLimit (u.comap (algebraMap K Ω)) a b := fun ρ σ hρσ => by
  simpa only [Valuation.comap_apply, map_sub] using h ρ σ hρσ

/-- **An immediate simple extension.** Let `q` be a minimal polynomial of a pseudo Cauchy sequence `a` of algebraic type, and let `γ ∈ Ω` be a root of `q` and a pseudo limit of `a`. Then each `y ≠ 0` in `K(γ)` has `c ∈ K` with `u (y - c) < u y`. -/
theorem exists_valuation_sub_lt_of_mem_adjoin {q : K[X]}
    (ha : Kaplansky.IsPseudoCauchy (u.comap (algebraMap K Ω)) a)
    (hq : IsMinimalPoly (u.comap (algebraMap K Ω)) a q) {γ : Ω} (hγ : aeval γ q = 0)
    (hx : Kaplansky.IsPseudoLimit u (fun n => algebraMap K Ω (a n)) γ) {y : Ω}
    (hy : y ∈ K⟮γ⟯) (hy0 : y ≠ 0) : ∃ c : K, u (y - algebraMap K Ω c) < u y := by
  have hu := extends_comap (K := K) u
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hy
  rw [← aeval_modByMonic_eq_self_of_root hγ,
    ← aeval_modByMonic_eq_self_of_root (p := s) hγ] at hy0 ⊢
  have hr0 : aeval γ (r %ₘ q) ≠ 0 := fun h => hy0 (by rw [h, zero_div])
  have hs0 : aeval γ (s %ₘ q) ≠ 0 := fun h => hy0 (by rw [h, div_zero])
  -- The value of a remainder at `γ` is approximated by its values at `a n`.
  have key : ∀ f : K[X], aeval γ (f %ₘ q) ≠ 0 → ∀ᶠ n in atTop,
      u (aeval γ (f %ₘ q) - algebraMap K Ω ((f %ₘ q).eval (a n))) < u (aeval γ (f %ₘ q)) := by
    intro f hf
    have hlt := natDegree_modByMonic_lt f hq.monic hq.ne_one
    have hH := hq.hasseConst_of_lt hlt
    have hc := hq.valEventuallyConst_of_lt _ hlt
    refine ha.eventually_valuation_aeval_sub_lt hu hx hH hc ?_
    rw [← ha.valuation_aeval_eq_evalVal hu hx hH hc]
    exact (Valuation.ne_zero_iff u).2 hf
  obtain ⟨n, hr, hs⟩ := ((key r hr0).and (key s hs0)).exists
  exact ⟨(r %ₘ q).eval (a n) / (s %ₘ q).eval (a n), by
    rw [map_div₀]
    exact valuation_div_sub_div_lt u hr hs⟩

/-- **An immediate simple extension**, in the sense of `Singularity.IsImmediateIn`. Let `q` be a minimal polynomial of a pseudo Cauchy sequence `a` of algebraic type, and let `γ ∈ Ω` be a root of `q` and a pseudo limit of `a`. Then `K(γ)` is immediate over `K`. -/
theorem isImmediateIn_adjoin_of_isPseudoLimit {q : K[X]}
    (ha : Kaplansky.IsPseudoCauchy (u.comap (algebraMap K Ω)) a)
    (hq : IsMinimalPoly (u.comap (algebraMap K Ω)) a q) {γ : Ω} (hγ : aeval γ q = 0)
    (hx : Kaplansky.IsPseudoLimit u (fun n => algebraMap K Ω (a n)) γ) :
    IsImmediateIn u K⟮γ⟯ := by
  refine ⟨fun y hy hy0 => ?_, fun y hy h1 => ?_⟩
  · obtain ⟨c, hc⟩ := exists_valuation_sub_lt_of_mem_adjoin u ha hq hγ hx hy hy0
    exact ⟨c, (valuation_eq_of_sub_lt u hc).symm⟩
  · have hy0 : y ≠ 0 := fun h => by rw [h, u.map_zero] at h1; exact zero_ne_one h1
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_of_mem_adjoin u ha hq hγ hx hy hy0
    exact ⟨c, h1 ▸ hc⟩

/-- **Theorem 3 of [Kap42], in `Ω`.** Let `Ω` be algebraically closed, let `u` be a valuation of `Ω`, and let `K` be algebraically maximal in `Ω` for `u`. Then each pseudo Cauchy sequence in `K` with no pseudo limit in `K` is of transcendental type, for the restriction of `u` to `K`. -/
theorem isTranscendentalType_of_isAlgebraicallyMaximalIn [IsAlgClosed Ω]
    (hK : IsAlgebraicallyMaximalIn K u)
    (ha : Kaplansky.IsPseudoCauchy (u.comap (algebraMap K Ω)) a)
    (hnl : ∀ b : K, ¬ Kaplansky.IsPseudoLimit (u.comap (algebraMap K Ω)) a b) :
    Kaplansky.IsTranscendentalType (u.comap (algebraMap K Ω)) a := by
  by_contra ht
  obtain ⟨q, hq⟩ := exists_isMinimalPoly ht
  obtain ⟨γ, hγ, hx⟩ :=
    exists_root_isPseudoLimit (extends_comap (K := K) u) ha hq (IsAlgClosed.splits _)
  have hint : IsIntegral K γ := ⟨q, hq.monic, by rwa [← aeval_def]⟩
  have : FiniteDimensional K K⟮γ⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hE := hK _ (Algebra.IsAlgebraic.of_finite K K⟮γ⟯)
    (isImmediateIn_adjoin_of_isPseudoLimit u ha hq hγ hx)
  have hmem : γ ∈ (⊥ : IntermediateField K Ω) := hE ▸ IntermediateField.mem_adjoin_simple_self K γ
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 hmem
  exact hnl b (isPseudoLimit_comap_of_isPseudoLimit u hx)

/-- **Theorem 3 of [Kap42], with the definitions of `Singularity.Valuation.PropertyM`.** Let `Ω` be algebraically closed, let `W` be a valuation subring of `Ω`, and let `K` be algebraically maximal in `Ω` for `W`. Let `c` be a pseudo Cauchy sequence in `K` for the restricted valuation, with no pseudo limit in `K`. Then `c` is of transcendental type. -/
theorem isTranscendentalType_of_isAlgebraicallyMaximalIn' [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (hK : IsAlgebraicallyMaximalIn K W.valuation) {c : ℕ → K}
    (hc : Kaplansky.IsPseudoCauchy (W.valuation.comap (algebraMap K Ω)) c)
    (hnl : ∀ b : K, ¬ Kaplansky.IsPseudoLimit (W.valuation.comap (algebraMap K Ω)) c b) :
    Singularity.IsTranscendentalType W c :=
  (isTranscendentalType_comap_iff W c).1
    (isTranscendentalType_of_isAlgebraicallyMaximalIn W.valuation hK hc hnl)

/-- **Theorem 3 of [Kap42], in `Ω`**, in the form of `Singularity.Valuation.T1ApproximationType`. If `K` is algebraically maximal in an algebraically closed field `Ω`, then the restriction of `u` to `K` satisfies `Singularity.PseudoCauchyTranscendental`. -/
theorem pseudoCauchyTranscendental_of_isAlgebraicallyMaximalIn [IsAlgClosed Ω]
    (hK : IsAlgebraicallyMaximalIn K u) :
    Singularity.PseudoCauchyTranscendental (u.comap (algebraMap K Ω)) :=
  (pseudoCauchyTranscendental_iff _).2 fun _ ha hnl =>
    isTranscendentalType_of_isAlgebraicallyMaximalIn u hK ha hnl

end AlgebraicallyMaximal

end Singularity.Kaplansky
