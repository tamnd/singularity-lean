/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.KaplanskyHypothesisA
import Singularity.Monomialization.Valuation.KaplanskyRoot

/-!
# Kaplansky's uniqueness theorem: one more element

Steps 2 and 3 of the proof of A.4.15 of Volume 10 of the handbook, Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A. Let `(M₁, w₁)` and `(M₂, w₂)` be maximal extensions of `K` that restrict to the same valuation ring of `K`, with `M₁ / K` immediate, both satisfying hypothesis A. If `M₁ ≠ K`, some intermediate field `F` of `M₁ / K` with `F ≠ K` embeds over `K` into `M₂`, and the embedding pulls `w₂` back to `w₁`. Valuations are multiplicative.

## Main results

* `Singularity.Monomialization.isMinimalPoly_of_isEquiv`: equivalent valuations have the same minimal polynomials of a sequence.
* `Singularity.Monomialization.exists_valuation_aeval_eq_of_isMinimalPoly`: Lemma 2, for a polynomial `f` of degree less than that of the minimal polynomial and a limit `x`, `w(f(x)) = w(f(a_ρ))` for `ρ` large.
* `Singularity.Monomialization.exists_isPseudoLimit_of_isMaximallyComplete`: a pseudo-Cauchy sequence of `K` has a limit in a maximal extension.
* `Singularity.Monomialization.exists_algHom_compatible`: Steps 2 and 3, the extension by one element.

## The proof

Take `s ∈ M₁ \ K`. By Theorem 4.6.4(a), `s` is a limit of a pseudo-Cauchy sequence `(a_ρ)` in `K` without a limit in `K`, and `(a_ρ)` has a limit `y` in the maximal field `M₂`. If `(a_ρ)` is of transcendental type, `T ↦ s` and `T ↦ y` both pull back the valuation rings to the one valuation ring of `K(T)` with `T` a limit (Theorem 4.6.4(c), `exists_algHom_ratFunc_isPseudoLimit`), so `K(s) ≅ K(T) → M₂` works. If `(a_ρ)` is of algebraic type with minimal polynomial `q`, Lemma 5 (`exists_aeval_eq_zero_of_isMaximallyComplete`) gives roots `x₁ ∈ M₁` and `x₂ ∈ M₂` of `q` that are limits, and `x₁ ↦ x₂` gives `K(x₁) → M₂`. Each element of `K(x₁)` is `f(x₁)` with `deg f < deg q`, and by Lemma 2 both `w₁(f(x₁))` and `w₂(f(x₂))` are the values of `f(a_ρ)` for `ρ` large, so `f(x₁) ∈ O_{w₁}` if and only if `f(x₂) ∈ O_{w₂}`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 5.
-/

open Polynomial Filter IntermediateField

open Singularity.Kaplansky (IsMinimalPoly Extends)

universe u

namespace Singularity.Monomialization

section Transfer

variable {ι K : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  {v₁ : Valuation K Γ₀} {v₂ : Valuation K Γ₁} {a : ι → K}

omit [SuccOrder ι] [NoMaxOrder ι] in
/-- Equivalent valuations have the same polynomials with eventually constant values along a sequence. -/
theorem valEventuallyConst_iff_of_isEquiv (h : v₁.IsEquiv v₂) (f : K[X]) :
    Kaplansky.ValEventuallyConst v₁ a f ↔ Kaplansky.ValEventuallyConst v₂ a f := by
  rw [valEventuallyConst_iff, valEventuallyConst_iff]
  exact exists_congr fun _ => forall₂_congr fun _ _ => h.eq_iff

omit [SuccOrder ι] [NoMaxOrder ι] in
/-- Equivalent valuations have the same minimal polynomials of a sequence of algebraic type. -/
theorem isMinimalPoly_of_isEquiv (h : v₁.IsEquiv v₂) {q : K[X]} (hq : IsMinimalPoly v₁ a q) :
    IsMinimalPoly v₂ a q :=
  ⟨hq.monic, fun h' => hq.not_valEventuallyConst ((valEventuallyConst_iff_of_isEquiv h q).2 h'),
    fun f hf => (valEventuallyConst_iff_of_isEquiv h f).1 (hq.valEventuallyConst_of_lt f hf)⟩

end Transfer

section Limit

variable {ι K L : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [Field L] [Algebra K L] {W : ValuationSubring L} {a : ι → K}

/-- The restriction of `W` to `K` is the valuation ring of the restriction of `w` to `K`. -/
theorem valuationSubring_comap (W : ValuationSubring L) :
    (W.valuation.comap (algebraMap K L)).valuationSubring = W.comap (algebraMap K L) := by
  ext c
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, W.valuation_le_one_iff,
    ValuationSubring.mem_comap]

/-- **Lemma 2 of the proof of A.4.15, the values.** Let `q` be the minimal polynomial of `(a_ρ)` for the restriction of `w` to `K`, `x ∈ L` a limit, and `deg f < deg q`. Then `w(f(x)) = w(f(a_ρ))` for `ρ` large. -/
theorem exists_valuation_aeval_eq_of_isMinimalPoly {q : K[X]}
    (ha : Kaplansky.IsPseudoCauchy (W.valuation.comap (algebraMap K L)) a)
    (hq : IsMinimalPoly (W.valuation.comap (algebraMap K L)) a q) {x : L}
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x) {f : K[X]}
    (hf : f.natDegree < q.natDegree) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → W.valuation (aeval x f) = W.valuation (algebraMap K L (f.eval (a ρ))) := by
  have hc := hq.valEventuallyConst_of_lt f hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc.eventually_eq
  refine ⟨N, fun ρ hρ => ?_⟩
  rw [ha.valuation_aeval_eq_evalVal (fun _ => rfl) hx (hq.hasseConst_of_lt hf) hc, ← hN ρ hρ]
  rfl

end Limit

section Maximal

variable {K : Type*} {ι L : Type u} [Field K] [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι]
  [NoMaxOrder ι] [Nonempty ι] [Field L] [Algebra K L] {W : ValuationSubring L} {a : ι → K}

/-- A pseudo-Cauchy sequence of `K` has a limit in a maximal extension `(L, w)`, for the restriction of `w` to `K`. -/
theorem exists_isPseudoLimit_of_isMaximallyComplete (hmax : IsMaximallyComplete W)
    (ha : IsPseudoCauchy (W.valuation.comap (algebraMap K L)) a) :
    ∃ y, IsPseudoLimit W.valuation a y := by
  have hb : IsPseudoCauchy W.valuation fun n => algebraMap K L (a n) :=
    isPseudoCauchy_iff_kaplansky.2
      ((isPseudoCauchy_iff_kaplansky.1 ha).map (u := W.valuation) fun _ => rfl)
  obtain ⟨y, hy⟩ := (isMaximallyComplete_iff W.valuation).1
    (by rwa [W.valuationSubring_valuation]) ι _ hb
  exact ⟨y, by simpa only [IsPseudoLimit, Algebra.algebraMap_self, RingHom.id_apply] using hy⟩

end Maximal

section Extension

variable {K M₁ M₂ : Type u} [Field K] [Field M₁] [Field M₂] [Algebra K M₁] [Algebra K M₂]
  {W₁ : ValuationSubring M₁} {W₂ : ValuationSubring M₂} {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Steps 2 and 3 of the proof of A.4.15.** Let `(M₁, w₁)` and `(M₂, w₂)` be maximal, satisfy hypothesis A, and restrict to the same valuation ring of `K`, with `M₁ / K` immediate. If `M₁ ≠ K`, some intermediate field `F ≠ K` of `M₁ / K` has a `K`-embedding `ψ : F → M₂` with `ψ(z) ∈ O_{w₂}` if and only if `z ∈ O_{w₁}`. -/
theorem exists_algHom_compatible (hc : W₂.comap (algebraMap K M₂) = W₁.comap (algebraMap K M₁))
    (hi : IsImmediate K W₁) (hmax₁ : IsMaximallyComplete W₁) (hmax₂ : IsMaximallyComplete W₂)
    (hA₁ : SatisfiesHypothesisA W₁ p) (hA₂ : SatisfiesHypothesisA W₂ p) {s : M₁}
    (hs : s ∉ Set.range (algebraMap K M₁)) :
    ∃ F : IntermediateField K M₁, (∃ t ∈ F, t ∉ Set.range (algebraMap K M₁)) ∧
      ∃ ψ : F →ₐ[K] M₂, ∀ z : F, ψ z ∈ W₂ ↔ (z : M₁) ∈ W₁ := by
  set v₁ := W₁.valuation.comap (algebraMap K M₁)
  set v₂ := W₂.valuation.comap (algebraMap K M₂)
  have hv₁ : v₁.valuationSubring = W₁.comap (algebraMap K M₁) := valuationSubring_comap W₁
  have hv₂ : v₂.valuationSubring = W₂.comap (algebraMap K M₂) := valuationSubring_comap W₂
  have hequiv : v₁.IsEquiv v₂ :=
    (Valuation.isEquiv_iff_valuationSubring _ _).2 (by rw [hv₁, hv₂, hc])
  have hext₁ : IsExtension v₁.valuationSubring W₁ := hv₁.symm
  have hext₂ : IsExtension v₁.valuationSubring W₂ := hc.trans hv₁.symm
  obtain ⟨ι, _, _, _, _, _, a, ha, hs', hno⟩ := exists_isPseudoCauchy_isPseudoLimit hext₁ hi hs
  have ha₂ : IsPseudoCauchy v₂ a := (isPseudoCauchy_iff_of_isEquiv hequiv a).1 ha
  obtain ⟨y, hy⟩ := exists_isPseudoLimit_of_isMaximallyComplete hmax₂ ha₂
  by_cases ht : IsTranscendentalType v₁ a
  · obtain ⟨w, hw, -, hX, -⟩ := exists_ratFunc_isPseudoLimit ha ht
    have hextX := isExtension_valuationSubring hw
    have hX' : IsPseudoLimit w.valuationSubring.valuation a RatFunc.X :=
      (isPseudoLimit_iff_of_isEquiv w.isEquiv_valuation_valuationSubring a _).1 hX
    obtain ⟨φ₁, hφ₁X, -, hφ₁⟩ := exists_algHom_ratFunc_isPseudoLimit hext₁ hextX ha ht hs' hX'
    obtain ⟨φ₂, -, -, hφ₂⟩ := exists_algHom_ratFunc_isPseudoLimit hext₂ hextX ha ht hy hX'
    let e : RatFunc K ≃ₐ[K] φ₁.fieldRange.toSubalgebra :=
      (AlgEquiv.ofInjective φ₁ φ₁.toRingHom.injective).trans
        (Subalgebra.equivOfEq _ _ (AlgHom.fieldRange_toSubalgebra φ₁).symm)
    refine ⟨φ₁.fieldRange, ⟨s, ⟨RatFunc.X, hφ₁X⟩, hs⟩, φ₂.comp e.symm.toAlgHom, fun z => ?_⟩
    obtain ⟨r, rfl⟩ := e.surjective z
    rw [show (φ₂.comp e.symm.toAlgHom) (e r) = φ₂ r from congrArg φ₂ (e.symm_apply_apply r)]
    show r ∈ W₂.comap (φ₂ : RatFunc K →+* M₂) ↔ r ∈ W₁.comap (φ₁ : RatFunc K →+* M₁)
    rw [hφ₂, hφ₁]
  have hal : Kaplansky.IsAlgebraicType v₁ a := fun h => ht (isTranscendentalType_iff_kaplansky.2 h)
  obtain ⟨q, hq₁⟩ := Kaplansky.exists_isMinimalPoly hal
  have hq₂ := isMinimalPoly_of_isEquiv hequiv hq₁
  have ha₁ : Kaplansky.IsPseudoCauchy v₁ a := ha
  have ha₂' : Kaplansky.IsPseudoCauchy v₂ a := ha₂
  have hu₁ : Extends v₁ W₁.valuation := fun _ => rfl
  have hu₂ : Extends v₂ W₂.valuation := fun _ => rfl
  obtain ⟨x₁, hx₁, hq₁x⟩ := exists_aeval_eq_zero_of_isMaximallyComplete hmax₁ hA₁ hu₁ ha₁ hq₁
    (hs'.kaplansky (ha₁.map hu₁))
  obtain ⟨x₂, hx₂, hq₂x⟩ := exists_aeval_eq_zero_of_isMaximallyComplete hmax₂ hA₂ hu₂ ha₂' hq₂
    (hy.kaplansky (ha₂'.map hu₂))
  have hint : IsIntegral K x₁ := ⟨q, hq₁.monic, by rwa [← aeval_def]⟩
  have hmin : minpoly K x₁ = q := (minpoly.eq_of_irreducible_of_monic hq₁.irreducible hq₁x
    hq₁.monic).symm
  let ψ : K⟮x₁⟯ →ₐ[K] M₂ := (algHomAdjoinIntegralEquiv K hint).symm
    ⟨x₂, by rw [mem_aroots, hmin]; exact ⟨hq₁.monic.ne_zero, hq₂x⟩⟩
  have hψ : ψ (AdjoinSimple.gen K x₁) = x₂ := algHomAdjoinIntegralEquiv_symm_apply_gen K hint _
  refine ⟨K⟮x₁⟯, ⟨x₁, mem_adjoin_simple_self K x₁, fun ⟨c, hc'⟩ => hno c ?_⟩, ψ, fun z => ?_⟩
  · refine (isPseudoLimit_comap_iff W₁.valuation a c).2 ?_
    rw [hc']
    exact isPseudoLimit_of_kaplansky hx₁
  obtain ⟨f, hf, rfl⟩ := (adjoin.powerBasis hint).exists_eq_aeval z
  rw [adjoin.powerBasis_dim, hmin] at hf
  rw [adjoin.powerBasis_gen, ← aeval_algHom_apply, hψ]
  have hz : ((aeval (AdjoinSimple.gen K x₁) f : K⟮x₁⟯) : M₁) = aeval x₁ f := by
    conv_rhs => rw [← AdjoinSimple.algebraMap_gen K x₁]
    exact (aeval_algebraMap_apply M₁ (AdjoinSimple.gen K x₁) f).symm
  rw [hz, ← W₁.valuation_le_one_iff, ← W₂.valuation_le_one_iff]
  obtain ⟨ρ₁, h₁⟩ := exists_valuation_aeval_eq_of_isMinimalPoly ha₁ hq₁ hx₁ hf
  obtain ⟨ρ₂, h₂⟩ := exists_valuation_aeval_eq_of_isMinimalPoly ha₂' hq₂ hx₂ hf
  rw [h₁ (max ρ₁ ρ₂) (le_max_left _ _), h₂ (max ρ₁ ρ₂) (le_max_right _ _),
    W₁.valuation_le_one_iff, W₂.valuation_le_one_iff]
  exact SetLike.ext_iff.1 hc _

end Extension

end Singularity.Monomialization
