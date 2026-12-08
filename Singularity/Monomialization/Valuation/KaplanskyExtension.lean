/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.MaximalImmediate
import Singularity.Valuation.Kaplansky.Lemma8
import Singularity.Valuation.Kaplansky.Transcendental

/-!
# Kaplansky's theorems on pseudo-Cauchy sequences

Theorem 4.6.4(b), (c) and (d) and Corollary 4.6.5(a) and (b) of Volume 10 of the handbook, for the definitions of `Singularity/Monomialization/Valuation/Extension.lean`. The proofs are Kaplansky's Lemma 8 and Theorems 2 and 3 [Kap42] in `Singularity/Valuation/Kaplansky`, for sequences indexed by an order with successors. This file translates between the two sets of definitions.

## Main results

* `Singularity.Monomialization.IsPseudoCauchy.eventually_eq_or_strictAntiOn`: Theorem 4.6.4(b). Along a pseudo-Cauchy sequence, `v(q(a_ρ))` is eventually constant or eventually strictly increasing, in additive notation.
* `Singularity.Monomialization.IsPseudoCauchy.isTranscendentalType_iff_not_isAlgebraicType`: a pseudo-Cauchy sequence is of exactly one of the two types of Definition 4.6.2.
* `Singularity.Monomialization.exists_ratFunc_isPseudoLimit`: Theorem 4.6.4(c). For a sequence of transcendental type, `K(T)` has a valuation extending `v` for which the extension is immediate, `T` is a limit, and `w(q)` is the eventual value of `v(q(a_ρ))`.
* `Singularity.Monomialization.transcendental_of_isPseudoLimit`: Theorem 4.6.4(c). A limit of a sequence of transcendental type in any extension is transcendental over `K`.
* `Singularity.Monomialization.exists_valuation_aeval_eq_of_isPseudoLimit`: Theorem 4.6.4(c). For such a limit `x` and `q ∈ K[T]`, `w(q(x)) = w(q(a_ρ))` for `ρ` large.
* `Singularity.Monomialization.exists_algHom_ratFunc_isPseudoLimit`: Theorem 4.6.4(c). For such a limit `x`, `T ↦ x` is an isomorphism of valued fields from `K(T)` onto `K(x)`.
* `Singularity.Monomialization.eq_of_isPseudoLimit_X`: Theorem 4.6.4(c). The valuation ring of `K(T)` that extends `O_v` and has `T` as a limit is unique.
* `Singularity.Monomialization.exists_isPseudoLimit_root`: Theorem 4.6.4(d). For a sequence of algebraic type without a limit in `K`, a polynomial `q` of least degree with `v(q(a_ρ))` eventually strictly increasing is irreducible, and `K(a)` for a root `a` of `q` has a valuation extending `v` for which the extension is immediate and `a` is a limit.
* `Singularity.Monomialization.isMaximallyComplete_iff`: Corollary 4.6.5(a).
* `Singularity.Monomialization.isAlgebraicallyMaximal_iff`: Corollary 4.6.5(b).

## The two sets of definitions

In Volume 3 (`Singularity.Kaplansky`), a limit `x` satisfies `v(x - a_ρ) = v(a_σ - a_ρ)` for all `ρ < σ`. Definition 4.6.1 asks `w(x - a_ρ) = v(a_{ρ+1} - a_ρ)` only for `ρ ≥ ρ_0`. For a pseudo-Cauchy sequence the two agree (`isPseudoLimit_of_kaplansky`, `IsPseudoLimit.kaplansky`). In Volume 3 an extension `(L, u)` of `(K, v)` has the same value group, with `u(c) = v(c)` for `c ∈ K`. Here an extension is a valuation ring `W` of `L` with `W ∩ K = O_v`. The proof of `transcendental_of_isPseudoLimit` passes to the restriction of `W.valuation` to `K`, which is equivalent to `v`.

## The isomorphism and the uniqueness

The value `w(q(x))` at a limit `x` is `w(q(a_ρ))` for `ρ` large (Volume 3, `Singularity.Kaplansky.valuation_aeval_eq_evalVal_of_isTranscendentalType`, for the restriction of `W.valuation` to `K`). So two limits, in two extensions, order the values of polynomials in the same way (`valuation_aeval_le_iff_of_isPseudoLimit`). Writing an element of `K(T)` as `f / g` with `f, g ∈ K[T]`, a `K`-algebra map `K(T) → L` with `T ↦ x` pulls the valuation ring of `L` back to that of `K(T)` (`comap_eq_of_isPseudoLimit`). For `L = K(T)` and `x = T` this is the uniqueness.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
-/

open Filter Polynomial

universe u v w

namespace Singularity.Monomialization

section Translate

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀] {ι : Type*} [LinearOrder ι] {a : ι → K}

/-- A pseudo-Cauchy sequence of Definition 4.6.1 is a pseudo Cauchy sequence of Volume 3. -/
theorem isPseudoCauchy_iff_kaplansky {v : Valuation K Γ₀} :
    IsPseudoCauchy v a ↔ Kaplansky.IsPseudoCauchy v a :=
  Iff.rfl

/-- The value `v(f(a_ρ))` is eventually constant in the sense of Volume 3 if and only if it is constant from some index on. -/
theorem valEventuallyConst_iff [Nonempty ι] {v : Valuation K Γ₀} {f : K[X]} :
    Kaplansky.ValEventuallyConst v a f ↔
      ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → v (f.eval (a ρ)) = v (f.eval (a ρ₀)) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    exact ⟨N, fun ρ hρ => (hN ρ hρ).trans (hN N le_rfl).symm⟩
  · rintro ⟨ρ₀, h⟩
    exact ⟨_, eventually_atTop.2 ⟨ρ₀, h⟩⟩

/-- A sequence of transcendental type in the sense of Definition 4.6.2 is one in the sense of Volume 3. -/
theorem isTranscendentalType_iff_kaplansky [Nonempty ι] {v : Valuation K Γ₀} :
    IsTranscendentalType v a ↔ Kaplansky.IsTranscendentalType v a := by
  refine ⟨fun h f => ?_, fun h q _ => valEventuallyConst_iff.1 (h q)⟩
  by_cases hf : f = 0
  · exact ⟨0, Eventually.of_forall fun n => by simp [hf]⟩
  · exact valEventuallyConst_iff.2 (h f hf)

/-- Equivalent valuations have the same sequences of transcendental type. -/
theorem isTranscendentalType_iff_of_isEquiv {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    {v₁ : Valuation K Γ₀} {v₂ : Valuation K Γ₁} (h : v₁.IsEquiv v₂) (a : ι → K) :
    IsTranscendentalType v₁ a ↔ IsTranscendentalType v₂ a :=
  forall₂_congr fun _ _ => exists_congr fun _ => forall₂_congr fun _ _ => h.eq_iff

/-- A limit in the sense of Volume 3, `u(x - a_ρ) = u(a_σ - a_ρ)` for all `ρ < σ`, is a limit in the sense of Definition 4.6.1. -/
theorem isPseudoLimit_of_kaplansky [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] {u : Valuation L Γ₀}
    {x : L} (h : Kaplansky.IsPseudoLimit u (fun ρ => algebraMap K L (a ρ)) x) :
    IsPseudoLimit u a x :=
  ⟨Classical.arbitrary ι, fun ρ _ => h ρ _ (Order.lt_succ ρ)⟩

/-- **Fact (ii) of Section 4.6.** For a pseudo-Cauchy sequence, a limit in the sense of Definition 4.6.1 is a limit in the sense of Volume 3: `u(x - a_ρ) = u(a_σ - a_ρ)` for all `ρ < σ`. -/
theorem IsPseudoLimit.kaplansky [SuccOrder ι] [NoMaxOrder ι] {u : Valuation L Γ₀} {x : L}
    (hx : IsPseudoLimit u a x) (ha : Kaplansky.IsPseudoCauchy u fun ρ => algebraMap K L (a ρ)) :
    Kaplansky.IsPseudoLimit u (fun ρ => algebraMap K L (a ρ)) x := by
  obtain ⟨_, h⟩ := hx
  exact ha.isPseudoLimit_of_le h

/-- A limit for a valuation `w` of `L` that extends `v` with the same values, which lies in `K`, is a limit in `K`. -/
theorem isPseudoLimit_of_extends [SuccOrder ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hw : ∀ c : K, w (algebraMap K L c) = v c) {y : K} (hy : IsPseudoLimit w a (algebraMap K L y)) :
    IsPseudoLimit v a y := by
  have hv : w.comap (algebraMap K L) = v := Valuation.ext hw
  rw [← hv]
  exact (isPseudoLimit_comap_iff w a y).2 hy

/-- A valuation `w` of `L` that extends `v` with the same values gives an extension of valuation rings. -/
theorem isExtension_valuationSubring {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hw : ∀ c : K, w (algebraMap K L c) = v c) :
    IsExtension v.valuationSubring w.valuationSubring := by
  unfold IsExtension
  ext c
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
    Valuation.mem_valuationSubring_iff, hw]

/-- An immediate extension in the sense of Volume 3 is immediate in the sense of Definition 4.4.2. -/
theorem isImmediate_valuationSubring {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (h : Kaplansky.IsImmediate v w) : IsImmediate K w.valuationSubring := by
  refine isImmediate_iff.2 fun y hy => ?_
  obtain ⟨c, hc⟩ := h.2 y hy
  exact ⟨c, w.isEquiv_valuation_valuationSubring.lt_iff_lt.1 hc⟩

end Translate

section Types

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
  {ι : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι]
  {v : Valuation K Γ₀} {a : ι → K}

/-- **Theorem 4.6.4(b) (Kaplansky [Kap42, Lemma 8]).** Let `(a_ρ)` be pseudo-Cauchy in `K` and `q ∈ K[T]`. Then `v(q(a_ρ))` is eventually constant or eventually strictly increasing, in additive notation. Valuations are multiplicative here, so the second case is eventually strictly decreasing. -/
theorem IsPseudoCauchy.eventually_eq_or_strictAntiOn (ha : IsPseudoCauchy v a) (q : K[X]) :
    (∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → v (q.eval (a ρ)) = v (q.eval (a ρ₀))) ∨
      ∃ ρ₀, StrictAntiOn (fun ρ => v (q.eval (a ρ))) (Set.Ici ρ₀) := by
  rcases (isPseudoCauchy_iff_kaplansky.1 ha).valEventuallyConst_or_eventually_strictAnti q with
    hc | ⟨δ, hδ, hev⟩
  · exact Or.inl (valEventuallyConst_iff.1 hc)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine Or.inr ⟨N, fun ρ hρ σ hσ hρσ => ?_⟩
    dsimp only
    rw [hN ρ hρ, hN σ hσ]
    exact hδ hρσ

/-- **Theorem 4.6.4(b): the two types.** A pseudo-Cauchy sequence is of exactly one of the two types of Definition 4.6.2: it is of transcendental type if and only if it is not of algebraic type. -/
theorem IsPseudoCauchy.isTranscendentalType_iff_not_isAlgebraicType (ha : IsPseudoCauchy v a) :
    IsTranscendentalType v a ↔ ¬ IsAlgebraicType v a := by
  constructor
  · rintro ht ⟨q, ρ₀, hq⟩
    obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ∀ ρ, ρ₁ ≤ ρ → v (q.eval (a ρ)) = v (q.eval (a ρ₁)) := by
      by_cases h0 : q = 0
      · exact ⟨ρ₀, fun ρ _ => by simp [h0]⟩
      · exact ht q h0
    have hm : ρ₀ ≤ max ρ₀ ρ₁ := le_max_left _ _
    have h := hq (Set.mem_Ici.2 hm) (Set.mem_Ici.2 (hm.trans (Order.le_succ _)))
      (Order.lt_succ (max ρ₀ ρ₁))
    dsimp only at h
    rw [hρ₁ _ ((le_max_right _ _).trans (Order.le_succ _)), hρ₁ _ (le_max_right _ _)] at h
    exact lt_irrefl _ h
  · intro hal q _
    exact (ha.eventually_eq_or_strictAntiOn q).resolve_right fun h => hal ⟨q, h⟩

/-- A pseudo-Cauchy sequence that is not of transcendental type is of algebraic type. -/
theorem IsPseudoCauchy.isAlgebraicType_of_not (ha : IsPseudoCauchy v a)
    (ht : ¬ IsTranscendentalType v a) : IsAlgebraicType v a := by
  by_contra hal
  exact ht (ha.isTranscendentalType_iff_not_isAlgebraicType.2 hal)

/-- **Theorem 4.6.4(c) (Kaplansky [Kap42, Theorem 2]), the valuation of `K(T)`.** Let `(a_ρ)` be pseudo-Cauchy of transcendental type. There is a valuation `w` of the rational function field `K(T)` extending `v`, with the values of `v`, for which `(K(T), w) / (K, v)` is immediate and `T` is a limit of `(a_ρ)`. For `q ∈ K[T]`, `w(q)` is the eventual value of `v(q(a_ρ))`. -/
theorem exists_ratFunc_isPseudoLimit (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) :
    ∃ w : Valuation (RatFunc K) Γ₀, (∀ c : K, w (algebraMap K (RatFunc K) c) = v c) ∧
      IsImmediate K w.valuationSubring ∧ IsPseudoLimit w a RatFunc.X ∧
      ∀ q : K[X], ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → w (algebraMap K[X] (RatFunc K) q) = v (q.eval (a ρ)) := by
  have ht' := isTranscendentalType_iff_kaplansky.1 ht
  obtain ⟨w, hw, hx, hq⟩ :=
    Kaplansky.exists_immediate_transcendental (isPseudoCauchy_iff_kaplansky.1 ha) ht'
  refine ⟨w, hw.1, isImmediate_valuationSubring hw, isPseudoLimit_of_kaplansky hx, fun q => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht' q).eventually_eq
  exact ⟨N, fun ρ hρ => (hq q).trans (hN ρ hρ).symm⟩

/-- **Theorem 4.6.4(c), the limits are transcendental.** Let `(a_ρ)` be pseudo-Cauchy of transcendental type in `(K, v)`, and `W` a valuation ring of an extension `L` of `K` that extends `O_v`. A limit of `(a_ρ)` in `(L, w)` is transcendental over `K`. -/
theorem transcendental_of_isPseudoLimit {W : ValuationSubring L}
    (hext : IsExtension v.valuationSubring W) (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) {x : L} (hx : IsPseudoLimit W.valuation a x) :
    Transcendental K x := by
  have he := isEquiv_comap_of_isExtension hext
  have hu : Kaplansky.Extends (W.valuation.comap (algebraMap K L)) W.valuation := fun _ => rfl
  have ha' := isPseudoCauchy_iff_kaplansky.1 ((isPseudoCauchy_iff_of_isEquiv he a).2 ha)
  exact Kaplansky.transcendental_of_isPseudoLimit hu ha'
    (isTranscendentalType_iff_kaplansky.1 ((isTranscendentalType_iff_of_isEquiv he a).2 ht))
    (hx.kaplansky (ha'.map hu))

/-- **Theorem 4.6.4(c), the values at a limit.** Let `(a_ρ)` be pseudo-Cauchy of transcendental type in `(K, v)`, `W` a valuation ring of an extension `L` of `K` that extends `O_v`, and `x` a limit of `(a_ρ)` in `(L, w)`. For `q ∈ K[T]`, `w(q(x)) = w(q(a_ρ))` for `ρ` large. -/
theorem exists_valuation_aeval_eq_of_isPseudoLimit {W : ValuationSubring L}
    (hext : IsExtension v.valuationSubring W) (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) {x : L} (hx : IsPseudoLimit W.valuation a x) (q : K[X]) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ →
      W.valuation (aeval x q) = W.valuation (algebraMap K L (q.eval (a ρ))) := by
  have he := isEquiv_comap_of_isExtension hext
  have hu : Kaplansky.Extends (W.valuation.comap (algebraMap K L)) W.valuation := fun _ => rfl
  have ha' := isPseudoCauchy_iff_kaplansky.1 ((isPseudoCauchy_iff_of_isEquiv he a).2 ha)
  have ht' :=
    isTranscendentalType_iff_kaplansky.1 ((isTranscendentalType_iff_of_isEquiv he a).2 ht)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht' q).eventually_eq
  refine ⟨N, fun ρ hρ => ?_⟩
  rw [Kaplansky.valuation_aeval_eq_evalVal_of_isTranscendentalType hu ha' ht'
    (hx.kaplansky (ha'.map hu)) q, ← hN ρ hρ]
  rfl

/-- Two limits of a pseudo-Cauchy sequence of transcendental type, in two extensions of `(K, v)`, order the values of polynomials in the same way. -/
theorem valuation_aeval_le_iff_of_isPseudoLimit {L' : Type*} [Field L'] [Algebra K L']
    {W : ValuationSubring L} {W' : ValuationSubring L'}
    (hext : IsExtension v.valuationSubring W) (hext' : IsExtension v.valuationSubring W')
    (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) {x : L} {x' : L'}
    (hx : IsPseudoLimit W.valuation a x) (hx' : IsPseudoLimit W'.valuation a x') (f g : K[X]) :
    W.valuation (aeval x f) ≤ W.valuation (aeval x g) ↔
      W'.valuation (aeval x' f) ≤ W'.valuation (aeval x' g) := by
  obtain ⟨ρ₁, h₁⟩ := exists_valuation_aeval_eq_of_isPseudoLimit hext ha ht hx f
  obtain ⟨ρ₂, h₂⟩ := exists_valuation_aeval_eq_of_isPseudoLimit hext ha ht hx g
  obtain ⟨ρ₃, h₃⟩ := exists_valuation_aeval_eq_of_isPseudoLimit hext' ha ht hx' f
  obtain ⟨ρ₄, h₄⟩ := exists_valuation_aeval_eq_of_isPseudoLimit hext' ha ht hx' g
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, hρ₄⟩ : ∃ ρ, ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ ∧ ρ₃ ≤ ρ ∧ ρ₄ ≤ ρ :=
    ⟨max (max ρ₁ ρ₂) (max ρ₃ ρ₄), by simp, by simp, by simp, by simp⟩
  rw [h₁ ρ hρ₁, h₂ ρ hρ₂, h₃ ρ hρ₃, h₄ ρ hρ₄]
  exact (isEquiv_comap_of_isExtension hext).le_iff_le.trans
    (isEquiv_comap_of_isExtension hext').le_iff_le.symm

/-- **Theorem 4.6.4(c), the valued embedding.** Let `(a_ρ)` be pseudo-Cauchy of transcendental type in `(K, v)`, `W` a valuation ring of an extension `L` of `K` that extends `O_v`, and `x` a limit of `(a_ρ)` in `(L, w)`. Let `W'` be a valuation ring of `K(T)` that extends `O_v`, with `T` a limit of `(a_ρ)`. Then each `K`-algebra map `φ : K(T) → L` with `φ(T) = x` pulls `W` back to `W'`. -/
theorem comap_eq_of_isPseudoLimit {W : ValuationSubring L} {W' : ValuationSubring (RatFunc K)}
    (hext : IsExtension v.valuationSubring W) (hext' : IsExtension v.valuationSubring W')
    (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) {x : L}
    (hx : IsPseudoLimit W.valuation a x) (hX : IsPseudoLimit W'.valuation a RatFunc.X)
    (φ : RatFunc K →ₐ[K] L) (hφ : φ RatFunc.X = x) :
    W.comap (φ : RatFunc K →+* L) = W' := by
  have hT : ∀ q : K[X], algebraMap K[X] (RatFunc K) q = aeval RatFunc.X q := fun q => by
    rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have hpol : ∀ q : K[X], φ (algebraMap K[X] (RatFunc K) q) = aeval x q := fun q => by
    rw [hT, ← aeval_algHom_apply, hφ]
  ext y
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective K[X] y
  have hg0 : algebraMap K[X] (RatFunc K) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (nonZeroDivisors.ne_zero hg)
  have hx0 : aeval x g ≠ 0 := by
    rw [← hpol]
    exact (_root_.map_ne_zero φ).2 hg0
  rw [ValuationSubring.mem_comap]
  change φ _ ∈ W ↔ _
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
    map_div₀ φ, map_div₀ W.valuation, map_div₀ W'.valuation, hpol, hpol,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)), hT f, hT g]
  exact valuation_aeval_le_iff_of_isPseudoLimit hext hext' ha ht hx hX f g

/-- **Theorem 4.6.4(c), the isomorphism of valued fields.** Let `(a_ρ)` be pseudo-Cauchy of transcendental type in `(K, v)`, `W` a valuation ring of an extension `L` of `K` that extends `O_v`, and `x` a limit of `(a_ρ)` in `(L, w)`. Let `W'` be a valuation ring of `K(T)` that extends `O_v`, with `T` a limit of `(a_ρ)`, for instance that of `exists_ratFunc_isPseudoLimit`. Then `T ↦ x` is a `K`-algebra map `φ : K(T) → L` with image `K(x)` that pulls `W` back to `W'`: an isomorphism of valued fields from `(K(T), W')` onto `K(x)` with the valuation ring `W ∩ K(x)`. -/
theorem exists_algHom_ratFunc_isPseudoLimit {W : ValuationSubring L}
    {W' : ValuationSubring (RatFunc K)}
    (hext : IsExtension v.valuationSubring W) (hext' : IsExtension v.valuationSubring W')
    (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) {x : L}
    (hx : IsPseudoLimit W.valuation a x) (hX : IsPseudoLimit W'.valuation a RatFunc.X) :
    ∃ φ : RatFunc K →ₐ[K] L, φ RatFunc.X = x ∧ φ.fieldRange = IntermediateField.adjoin K {x} ∧
      W.comap (φ : RatFunc K →+* L) = W' := by
  have htr := transcendental_of_isPseudoLimit hext ha ht hx
  have hφ : nonZeroDivisors K[X] ≤ (nonZeroDivisors L).comap (aeval x : K[X] →ₐ[K] L) :=
    fun f hf => mem_nonZeroDivisors_of_ne_zero fun h0 => htr ⟨f, nonZeroDivisors.ne_zero hf, h0⟩
  have hφX : RatFunc.liftAlgHom (aeval x) hφ RatFunc.X = x := by
    have : RatFunc.X = algebraMap K[X] (RatFunc K) X / algebraMap K[X] (RatFunc K) 1 := by
      rw [map_one, div_one, RatFunc.algebraMap_X]
    rw [this, RatFunc.liftAlgHom_apply_div, aeval_X, map_one, div_one]
  have hmem : ∀ q : K[X], aeval x q ∈ IntermediateField.adjoin K {x} := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin K {x} (aeval_mem_adjoin_singleton K x)
  refine ⟨RatFunc.liftAlgHom (aeval x) hφ, hφX, le_antisymm (fun z hz => ?_)
    (IntermediateField.adjoin_simple_le_iff.2 ⟨RatFunc.X, hφX⟩),
    comap_eq_of_isPseudoLimit hext hext' ha ht hx hX _ hφX⟩
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective K[X] y
  rw [RatFunc.liftAlgHom_apply_div]
  exact div_mem (hmem f) (hmem g)

/-- **Theorem 4.6.4(c), the uniqueness.** Let `(a_ρ)` be pseudo-Cauchy of transcendental type in `(K, v)`. There is at most one valuation ring of `K(T)` that extends `O_v` and has `T` as a limit of `(a_ρ)`: it is the valuation ring of `exists_ratFunc_isPseudoLimit`. -/
theorem eq_of_isPseudoLimit_X {W₁ W₂ : ValuationSubring (RatFunc K)}
    (h₁ : IsExtension v.valuationSubring W₁) (h₂ : IsExtension v.valuationSubring W₂)
    (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a)
    (hX₁ : IsPseudoLimit W₁.valuation a RatFunc.X) (hX₂ : IsPseudoLimit W₂.valuation a RatFunc.X) :
    W₁ = W₂ := by
  rw [← comap_eq_of_isPseudoLimit h₁ h₂ ha ht hX₁ hX₂ (AlgHom.id K _) rfl]
  ext
  rfl

/-- **Theorem 4.6.4(d) (Kaplansky [Kap42, Theorem 3]).** Let `(a_ρ)` be pseudo-Cauchy of algebraic type without a limit in `K`. There is an irreducible `q ∈ K[T]` of least degree among the polynomials with `v(q(a_ρ))` eventually strictly increasing, in additive notation: for `f` of smaller degree, `v(f(a_ρ))` is eventually constant. For a root `x` of `q`, `K(x)` is a finite extension with a valuation `w` extending `v`, with the values of `v`, for which `(K(x), w) / (K, v)` is immediate and `x` is a limit of `(a_ρ)`. The book cites this part; it is proved in Volume 3 with `K(x) = K[T] / (q)`. -/
theorem exists_isPseudoLimit_root (ha : IsPseudoCauchy v a) (hal : IsAlgebraicType v a)
    (hnl : ∀ y : K, ¬ IsPseudoLimit v a y) :
    ∃ q : K[X], Irreducible q ∧ (∃ ρ₀, StrictAntiOn (fun ρ => v (q.eval (a ρ))) (Set.Ici ρ₀)) ∧
      (∀ f : K[X], f.natDegree < q.natDegree →
        ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → v (f.eval (a ρ)) = v (f.eval (a ρ₀))) ∧
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (w : Valuation L Γ₀) (x : L),
        (∀ c : K, w (algebraMap K L c) = v c) ∧ IsImmediate K w.valuationSubring ∧
          Module.Finite K L ∧ aeval x q = 0 ∧ Algebra.adjoin K {x} = ⊤ ∧ IsPseudoLimit w a x := by
  have ha' := isPseudoCauchy_iff_kaplansky.1 ha
  obtain ⟨q, hq⟩ := Kaplansky.exists_isMinimalPoly (v := v) (a := a) fun h =>
    ha.isTranscendentalType_iff_not_isAlgebraicType.1 (isTranscendentalType_iff_kaplansky.2 h) hal
  have : Fact (Irreducible q) := ⟨hq.irreducible⟩
  have h1 := hq.one_lt_natDegree ha' fun y h => hnl y (isPseudoLimit_of_kaplansky h)
  refine ⟨q, hq.irreducible, (ha.eventually_eq_or_strictAntiOn q).resolve_left fun h =>
      hq.not_valEventuallyConst (valEventuallyConst_iff.2 h),
    fun f hf => valEventuallyConst_iff.1 (hq.valEventuallyConst_of_lt f hf), AdjoinRoot q,
    inferInstance, inferInstance, Kaplansky.adjoinRootValuation ha' hq, AdjoinRoot.root q,
    Kaplansky.extends_adjoinRootValuation ha' hq,
    isImmediate_valuationSubring (Kaplansky.isImmediate_adjoinRootValuation ha' hq),
    Kaplansky.finite_adjoinRoot hq, by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
    AdjoinRoot.adjoinRoot_eq_top, isPseudoLimit_of_kaplansky (Kaplansky.isPseudoLimit_root ha' hq h1)⟩

/-- **Theorem 4.6.4(c) and (d), in the form used by Corollary 4.6.5(a).** A pseudo-Cauchy sequence without a limit in `K` has a limit in an immediate extension `(L, w)` of `(K, v)`, where `w` has the values of `v`. -/
theorem exists_isImmediate_isPseudoLimit (ha : IsPseudoCauchy v a)
    (hnl : ∀ y : K, ¬ IsPseudoLimit v a y) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (w : Valuation L Γ₀) (x : L),
      (∀ c : K, w (algebraMap K L c) = v c) ∧ IsImmediate K w.valuationSubring ∧
        IsPseudoLimit w a x := by
  by_cases ht : IsTranscendentalType v a
  · obtain ⟨w, hw, hW, hx, -⟩ := exists_ratFunc_isPseudoLimit ha ht
    exact ⟨RatFunc K, inferInstance, inferInstance, w, RatFunc.X, hw, hW, hx⟩
  · obtain ⟨-, -, -, -, L, _, _, w, x, hw, hW, -, -, -, hx⟩ :=
      exists_isPseudoLimit_root ha (ha.isAlgebraicType_of_not ht) hnl
    exact ⟨L, _, _, w, x, hw, hW, hx⟩

end Types

section Maximal

variable {K : Type u} [Field K] {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Corollary 4.6.5(a) (Kaplansky [Kap42, Theorem 4]).** The valued field `(K, v)` is maximal if and only if every pseudo-Cauchy sequence in `K` has a limit in `K`. The sequences are indexed by well ordered types in the universe of `K`. -/
theorem isMaximallyComplete_iff (v : Valuation K Γ₀) :
    IsMaximallyComplete v.valuationSubring ↔
      ∀ (ι : Type u) [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι] [NoMaxOrder ι]
        [Nonempty ι] (a : ι → K), IsPseudoCauchy v a → ∃ y, IsPseudoLimit v a y := by
  refine ⟨fun hmax ι _ _ _ _ _ a ha => ?_, isMaximallyComplete_of_forall_exists_isPseudoLimit v⟩
  by_contra hno
  push Not at hno
  obtain ⟨L, _, _, w, x, hw, hW, hx⟩ := exists_isImmediate_isPseudoLimit ha hno
  obtain ⟨y, rfl⟩ := hmax L _ (isExtension_valuationSubring hw) hW x
  exact hno y (isPseudoLimit_of_extends hw hx)

/-- **Corollary 4.6.5(b).** The valued field `(K, v)` is algebraically maximal if and only if every pseudo-Cauchy sequence of algebraic type in `K` has a limit in `K`. The sequences are indexed by well ordered types in the universe of `K`. -/
theorem isAlgebraicallyMaximal_iff (v : Valuation K Γ₀) :
    IsAlgebraicallyMaximal v.valuationSubring ↔
      ∀ (ι : Type u) [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι] [NoMaxOrder ι]
        [Nonempty ι] (a : ι → K), IsPseudoCauchy v a → IsAlgebraicType v a →
          ∃ y, IsPseudoLimit v a y := by
  constructor
  · intro hmax ι _ _ _ _ _ a ha hal
    by_contra hno
    push Not at hno
    obtain ⟨-, -, -, -, L, _, _, w, x, hw, hW, hfin, -, -, hx⟩ :=
      exists_isPseudoLimit_root ha hal hno
    obtain ⟨y, rfl⟩ := hmax L (@Algebra.IsAlgebraic.of_finite K L _ _ _ _ hfin) _
      (isExtension_valuationSubring hw) hW x
    exact hno y (isPseudoLimit_of_extends hw hx)
  · intro h L _ _ halg W hext hW x
    by_contra hx
    obtain ⟨ι, _, _, _, _, _, a, ha, hlim, hno⟩ := exists_isPseudoCauchy_isPseudoLimit hext hW hx
    have hal : IsAlgebraicType v a := by
      by_contra hal
      exact transcendental_of_isPseudoLimit hext ha
        (ha.isTranscendentalType_iff_not_isAlgebraicType.2 hal) hlim (halg.isAlgebraic x)
    obtain ⟨y, hy⟩ := h ι a ha hal
    exact hno y hy

end Maximal

end Singularity.Monomialization
