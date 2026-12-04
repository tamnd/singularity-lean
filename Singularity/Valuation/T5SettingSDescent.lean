/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingSKrasner
import Singularity.Valuation.T5OneStep
import Singularity.Valuation.T9Subfield
import Singularity.Valuation.T9ApproximationType
import Singularity.Valuation.CompletionPrinciple

/-!
# The property M of `F(η)` and of `F` under the condition H2

This file is Level 7 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), boxes G5 and G6. It proves Theorem 3.59.14, part 2, of Volume 9 of the handbook (box G5), and Corollaries 9.4.8, part 2, and 9.4.9 of Volume 9 (box G6).

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## Box G5: M(`F(η)`)

Let `L` be an intermediate field of `Ω/K` with M(`L`), and let `t ∈ Ω`.

1. **The step of transcendental type** (`hasPropertyM_adjoin_of_sub`). Let `η ∈ L`, and let `z = t - η` be a limit of a pseudo Cauchy sequence `(e_n)` in `L` of transcendental type. Then `t` is a limit of `(e_n + η)`, and this sequence is of transcendental type, because `f(e_n + η) = f₁(e_n)` with `f₁(X) = f(X + η)` (`isPseudoLimit_add`). Theorem 3.58.7 for a subfield (`Singularity.T9Subfield.hasPropertyM_adjoin`, Target T9) gives M(`L(t)`).
2. **The dense step** (`hasPropertyM_adjoin_of_dense`). Let `t` be transcendental over `L` and in the closure of `L`. Then `L` is dense in `L(t)` (`adjoin_le_limits`), and the purely transcendental step (`Singularity.CompletionPrinciple.hasPropertyM_of_transcendental`, Proposition 3.45.10 and Remark 3.58.8) gives M(`L(t)`).
3. **Theorem 3.59.14, parts 1 and 2** (`SettingS.hasPropertyM_adjoin_root`). In Setting S with `g` separable and the condition (K), put `L = E(η)` and `F = E(t)`. Then `η ∈ F^h` (box G3), and M(`E(η)`) with one of the two conditions above gives M(`F(η)`). The fields `E(η)(t)` and `F(η) = E(t)(η)` are equal (`adjoin_adjoin_comm`).

## Box G6: M(`F`)

Assume the data of Part T5-R, let `ι : F → Ω` be the embedding, and let `B = k(x, t₂)` in `Ω`. The descent goes through the exchange pairs of Definition 9.4.19 (`Singularity.T5Assembly.IsExchangePair`). If `t₁` is dense over `k(x)`, then cell 1 gives M(`F`). Otherwise the exchange pair and Theorem 9.4.6 give M(`F`) (`hasPropertyM_of_isExchangePair_holds`).

1. **Corollary 9.4.8, part 2** (`hasPropertyM_of_isGoodOver_baseIn`). Let `η ∈ F^h` with `F ⊆ h(B(η))`, and let `η` be dense or of transcendental type over `B`.
   * If the distance of `η` from `B` is finite, then the approximation type of `η` over `B` is transcendental. So `η` is a limit of a pseudo Cauchy sequence in `B` of transcendental type, and each element `a` that is algebraic over `B` has `v(η - c_n) < v(η - a)` for some `n` (Lemma 9.4.1, `Singularity.T5Perturb.exists_valuation_sub_lt_of_isTranscendentalType`). This gives the finite distance of `η` from `B^ac`, and also that `η` is transcendental over `B` (take `a = η`). So `(t₂, η)` is an exchange pair.
   * If `η` is dense over `B`, then `B(η)` and its henselization are in the closure of `B`, so `ι t₁ ∈ F ⊆ h(B(η))` is dense over `B` (`not_hasFiniteDistance_of_mem_henselization`). The element `ι t₁` is transcendental over `B` (`transcendental_baseIn`), and `ι t₁ ∈ ι F`. So `(t₂, ι t₁)` is an exchange pair. This is the pair `(y₁, y₂) = (t₂, t₁)` of the proof in the handbook.
2. **Corollary 9.4.9** (`hasPropertyM_of_krasner_mainCase`). Let `η` be a root of a separable polynomial `g` over `k(x, t₁)` with the condition (K), let `ι t₁ ∈ k(x, η)` (the main case, for example `g = P(X) - t₁`), let `z = t₂ - η` be dense or of transcendental type over `k(x, η)`, and let the distance of `η` from `B^ac` be finite. The finite distance gives that `η` is transcendental over `B`. So `η` is in the class `Singularity.T5Assembly.IsOneStepCase`, and `(t₂, η)` is an exchange pair (box G7).

## Main results

* `Singularity.T5SettingS.hasPropertyM_adjoin_of_sub`: M(`L`) gives M(`L(t)`) if `t - η` is a limit of a pseudo Cauchy sequence in `L` of transcendental type, for `η ∈ L`.
* `Singularity.T5SettingS.hasPropertyM_adjoin_of_dense`: M(`L`) gives M(`L(t)`) if `t` is transcendental over `L` and in the closure of `L`.
* `Singularity.T5SettingS.SettingS.hasPropertyM_adjoin_root`: Theorem 3.59.14, parts 1 and 2 (box G5).
* `Singularity.T5SettingS.hasPropertyM_of_isExchangePair_holds`: an exchange pair gives M(`F`), with no hypothesis on the distance `λ₁`.
* `Singularity.T5SettingS.hasPropertyM_of_isGoodOver_baseIn`: Corollary 9.4.8, part 2 (box G6, first claim).
* `Singularity.T5SettingS.hasPropertyM_of_krasner_mainCase`: Corollary 9.4.9 (box G6, second claim).

## The choices

* Box G6 does not use box G4 or box G5. The exchange pairs of `Singularity.T5Assembly` hold the descent of Theorem 9.4.6 and the property M of `k(x, u, v)` (Corollaries 9.4.21 and 9.4.22), and they are proved on main with the Targets T1, T4 and T9.
* The hypothesis of Corollary 9.4.9 that `η` is transcendental over `B` is not needed: it follows from the finite distance of `η` from `B^ac`.
* The main case is the condition `ι t₁ ∈ k(x, η)`, as in `Singularity.T5Assembly.IsOneStepCase`. For `g = P(X) - t₁` with `P ∈ k(x)[X]`, the condition holds because `t₁ = P(η)`.

## What is not proved

* Box G4 (Theorem 3.59.14, part 4: `k(x, t₁, η) = k(x, η)` and M(`k(x, η)`)) is not proved here.
* Theorem 3.59.14, part 3 (`η ∉ F`) is not proved here.
* The descent from M(`F'`) to M(`F`) for a general finite extension `F ⊆ F' ⊆ F^h` (Question 3.59.15) is open, and it is not proved here.
* The second level exchange (box G8) is not proved here.

## References

* The handbook, Volume 9, Theorem 3.59.14, parts 1 and 2, Theorem 3.58.7 and Remark 3.58.8.
* The handbook, Volume 9, Section 9.4: Lemma 9.4.1, Theorem 9.4.6, Corollaries 9.4.8 and 9.4.9, and Definition 9.4.19.
* The plan of Target T5 (issue #678): the boxes G5 and G6.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SettingS

universe u

/-! ### Box G5 -/

section StepOverL

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)

/-- **The closure contains `L(t)`.** If `t` is in the closure of `L`, then `L(t)` is in the closure of `L`. -/
theorem adjoin_le_limits (L : IntermediateField K Ω) {t : Ω}
    (hd : ∀ y : Ω, y ≠ 0 → ∃ c ∈ L, W.valuation (t - c) < W.valuation y) :
    (adjoin L {t}).restrictScalars K ≤ T1CompleteCase.limits W.valuation L := by
  rw [restrictScalars_adjoin, adjoin_le_iff]
  rintro z (hz | hz)
  · exact T1CompleteCase.le_limits _ _ hz
  · rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact T4PBasis.mem_limits_of_forall hd

/-- **The dense step** (Volume 9, Theorem 3.59.14, part 2, the dense case, with Remark 3.58.8 and Proposition 3.45.10). Let `t` be transcendental over `L` and in the closure of `L`. If `L` has the property M, then `L(t)` has the property M. -/
theorem hasPropertyM_adjoin_of_dense (L : IntermediateField K Ω) {t : Ω} (ht : Transcendental L t)
    (hd : ∀ y : Ω, y ≠ 0 → ∃ c ∈ L, W.valuation (t - c) < W.valuation y)
    (hM : HasPropertyM K (W.comap (algebraMap L Ω))) :
    HasPropertyM K (W.comap (algebraMap (adjoin L {t}) Ω)) := by
  set M := adjoin L {t} with hMdef
  set t' : M := ⟨t, mem_adjoin_simple_self L t⟩
  -- The transcendence of `t` over `L` inside `M`.
  have ht' : Transcendental L t' :=
    (transcendental_algebraMap_iff (A := Ω) (algebraMap M Ω).injective).mp ht
  -- Each element of `M` is a quotient of two polynomials in `t` over `L`.
  have hgen : ∀ z : M, ∃ p q : L[X], z = aeval t' p / aeval t' q := by
    intro z
    obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff L (z : Ω)).mp z.2
    refine ⟨p, q, Subtype.ext ?_⟩
    rw [hpq, IntermediateField.coe_div]
    congr 1
    · exact aeval_algebraMap_apply Ω t' p
    · exact aeval_algebraMap_apply Ω t' q
  -- The density of `L` in `M`.
  have hle := adjoin_le_limits W L hd
  have hdense : DenseSubfield (W.comap (algebraMap M Ω)).valuation
      (algebraMap L M).fieldRange := by
    intro z w hw
    have hw' : (w : Ω) ≠ 0 := fun h => hw (Subtype.ext h)
    have hz : (z : Ω) ∈ (adjoin L {t}).restrictScalars K := z.2
    obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.mp (hle hz) (W.valuation (w : Ω))
      ((W.valuation.ne_zero_iff).2 hw')
    refine ⟨algebraMap L M ⟨c, hc⟩, RingHom.mem_fieldRange.mpr ⟨_, rfl⟩, ?_⟩
    refine (CompletionPrinciple.valuation_comap_lt_iff W (algebraMap M Ω) hw).mpr ?_
    rw [map_sub]
    exact hlt
  have hW : (W.comap (algebraMap M Ω)).comap (algebraMap L M) = W.comap (algebraMap L Ω) := by
    rw [ValuationSubring.comap_comap]
    rfl
  exact CompletionPrinciple.hasPropertyM_of_transcendental ht' hgen hdense (by rw [hW]; exact hM)

/-- **The shift by `η`** (Volume 9, proof of Theorem 3.59.14, part 2). Let `η ∈ L`, and let `t - η` be a limit of a pseudo Cauchy sequence `(e_n)` in `L` of transcendental type. Then `t` is a limit of the pseudo Cauchy sequence `(e_n + η)`, and this sequence is of transcendental type: `f(e_n + η) = f₁(e_n)` with `f₁(X) = f(X + η)`. -/
theorem isPseudoLimit_add (L : IntermediateField K Ω) {η t : Ω} (hη : η ∈ L) {e : ℕ → L}
    (hcs : IsPseudoCauchySeq W fun n => algebraMap L Ω (e n))
    (hlim : IsPseudoLimit W (fun n => algebraMap L Ω (e n)) (t - η))
    (htt : IsTranscendentalType W e) :
    IsPseudoCauchySeq W (fun n => algebraMap L Ω (e n + ⟨η, hη⟩)) ∧
      IsPseudoLimit W (fun n => algebraMap L Ω (e n + ⟨η, hη⟩)) t ∧
      IsTranscendentalType W fun n => e n + ⟨η, hη⟩ := by
  have hη' : algebraMap L Ω ⟨η, hη⟩ = η := rfl
  refine ⟨fun ρ σ τ hρσ hστ => ?_, fun ρ σ hρσ => ?_, fun f => ?_⟩
  · simp only [map_add, add_sub_add_right_eq_sub]
    exact hcs ρ σ τ hρσ hστ
  · have h := hlim ρ σ hρσ
    simp only [map_add, hη']
    rw [add_sub_add_right_eq_sub, sub_add_eq_sub_sub_swap]
    exact h
  · obtain ⟨N, hN⟩ := htt (f.comp (X + C ⟨η, hη⟩))
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    simp only [eval_comp, eval_add, eval_X, eval_C] at h
    exact h

/-- **The step of transcendental type** (Volume 9, Theorem 3.59.14, part 2, with Theorem 3.58.7). Let `η ∈ L`, and let `t - η` be a limit of a pseudo Cauchy sequence in `L` of transcendental type. If `L` has the property M, then `L(t)` has the property M. -/
theorem hasPropertyM_adjoin_of_sub (L : IntermediateField K Ω) {η t : Ω} (hη : η ∈ L)
    {e : ℕ → L} (hcs : IsPseudoCauchySeq W fun n => algebraMap L Ω (e n))
    (hlim : IsPseudoLimit W (fun n => algebraMap L Ω (e n)) (t - η))
    (htt : IsTranscendentalType W e) (hM : HasPropertyM K (W.comap (algebraMap L Ω))) :
    HasPropertyM K (W.comap (algebraMap (adjoin L {t}) Ω)) := by
  obtain ⟨h1, h2, h3⟩ := isPseudoLimit_add W L hη hcs hlim htt
  exact T9Subfield.hasPropertyM_adjoin W t _ h1 h2 h3 hM

/-- **The two orders of adjunction.** For `E ≤ Ω` and `η, t ∈ Ω`, the fields `E(η)(t)` and `E(t)(η)` are equal. -/
theorem adjoin_adjoin_comm (E : IntermediateField K Ω) (η t : Ω) :
    (adjoin ((adjoin E {η}).restrictScalars K) {t}).restrictScalars K =
      (adjoin ((adjoin E {t}).restrictScalars K) {η}).restrictScalars K := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, restrictScalars_adjoin,
    restrictScalars_adjoin]
  simp only [Set.union_singleton]
  rw [adjoin_insert_adjoin, adjoin_insert_adjoin, Set.insert_comm]

variable [IsAlgClosed Ω] {W} {E : IntermediateField K Ω} {t : Ω} {c : ℕ → Ω} {g : E[X]}

/-- **Theorem 3.59.14, parts 1 and 2** (Volume 9 of the handbook, box G5). In Setting S, let `g` be separable, let `η` be a root of `g`, and let (K) hold. Put `F = E(t)` and `F' = F(η) = E(η)(t)`. Then `η ∈ F^h`. Let `E(η)` have the property M, and let `z = t - η` be a limit of a pseudo Cauchy sequence in `E(η)` of transcendental type, or let `t` be transcendental over `E(η)` and in the closure of `E(η)`. Then `F'` has the property M. -/
theorem SettingS.hasPropertyM_adjoin_root (S : SettingS W E t c g) (hsep : g.Separable) {η : Ω}
    (hη : aeval η g = 0)
    (hK : ∀ η' : Ω, aeval η' g = 0 → η' ≠ η → W.valuation (t - η) < W.valuation (η - η'))
    (hM : HasPropertyM K (W.comap (algebraMap ((adjoin E {η}).restrictScalars K) Ω)))
    (hz : (∃ e : ℕ → (adjoin E {η}).restrictScalars K,
        IsPseudoCauchySeq W (fun n => algebraMap ((adjoin E {η}).restrictScalars K) Ω (e n)) ∧
        IsPseudoLimit W (fun n => algebraMap ((adjoin E {η}).restrictScalars K) Ω (e n))
          (t - η) ∧
        IsTranscendentalType W e) ∨
      (Transcendental ((adjoin E {η}).restrictScalars K) t ∧
        ∀ y : Ω, y ≠ 0 → ∃ c ∈ (adjoin E {η}).restrictScalars K,
          W.valuation (t - c) < W.valuation y)) :
    η ∈ henselization W.valuation ((adjoin E {t}).restrictScalars K) ∧
      HasPropertyM K (W.comap (algebraMap
        ((adjoin ((adjoin E {t}).restrictScalars K) {η}).restrictScalars K) Ω)) := by
  refine ⟨(S.mem_henselization_adjoin hsep hη hK).1, ?_⟩
  set L := (adjoin E {η}).restrictScalars K
  have hL : HasPropertyM K (W.comap (algebraMap (adjoin L {t}) Ω)) := by
    rcases hz with ⟨e, hcs, hlim, htt⟩ | ⟨ht, hd⟩
    · exact hasPropertyM_adjoin_of_sub W L (mem_adjoin_simple_self E η) hcs hlim htt hM
    · exact hasPropertyM_adjoin_of_dense W L ht hd hM
  have hL' : HasPropertyM K (W.comap (algebraMap ((adjoin L {t}).restrictScalars K) Ω)) := hL
  rw [adjoin_adjoin_comm] at hL'
  exact hL'

end StepOverL

/-! ### Box G6 -/

section Descent

/-- **An element of `h(B(η))` is dense over `B` if `η` is dense over `B`** (Volume 9, Lemma 3.57.1, parts 1 and 2, in the form that the proof of Corollary 9.4.8 uses). Let `η` be dense over `B`. Then `B(η)` is in the closure of `B`, and each element of the henselization `h(B(η))` is a limit of elements of `B(η)`. So each element of `h(B(η))` is dense over `B`. -/
theorem not_hasFiniteDistance_of_mem_henselization {k Ω : Type*} [Field k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : IntermediateField k Ω} {η z : Ω}
    (hz : z ∈ henselization W.valuation (B ⊔ adjoin k {η})) (hη : ¬ HasFiniteDistance W B η) :
    ¬ HasFiniteDistance W B z := by
  have hcl : B ⊔ adjoin k {η} ≤ T1CompleteCase.limits W.valuation B :=
    sup_le (T1CompleteCase.le_limits _ _)
      (adjoin_simple_le_iff.2 (T5ExchangeOfLevels.not_hasFiniteDistance_iff.1 hη))
  rw [T5ExchangeOfLevels.not_hasFiniteDistance_iff]
  refine T1CompleteCase.mem_limits_iff.2 fun γ hγ => ?_
  obtain ⟨y, rfl⟩ := W.valuation_surjective γ
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hz
    ((W.valuation.ne_zero_iff).1 hγ)
  obtain ⟨c', hc', hlt'⟩ := T1CompleteCase.mem_limits_iff.1 (hcl hc) _ hγ
  refine ⟨c', hc', ?_⟩
  rw [show z - c' = (z - c) + (c - c') by ring]
  exact Valuation.map_add_lt _ hlt hlt'

/-- **The transcendental type gives the finite distance from `B^ac`** (Volume 9, Lemma 9.4.1, with Lemma 3.58.4, part 2). Let the distance of `η` from `B` be finite, and let the approximation type of `η` over `B` be transcendental. Then `η` is transcendental over `B`, and the distance of `η` from `B^ac` is finite. -/
theorem transcendental_and_hasFiniteAlgebraicDistance {k Ω : Type*} [Field k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : IntermediateField k Ω} {η : Ω} (hfd : HasFiniteDistance W B η)
    (htt : T5Bridge.HasTranscendentalApproximationType W B η) :
    Transcendental B η ∧ T5Assembly.HasFiniteAlgebraicDistance W B η := by
  have := T9ApproximationType.mulArchimedean_of_forall_pow_lt harch
  obtain ⟨c, hc, hlim, -, -, hct⟩ := T5Bridge.exists_isTranscendentalType htt
  obtain ⟨y, hy, hyle⟩ := hfd
  refine ⟨fun ha => ?_, ⟨y, hy, fun a ha => ?_⟩⟩
  · obtain ⟨n, hn⟩ := T5Perturb.exists_valuation_sub_lt_of_isTranscendentalType W hc hlim hct ha
    rw [sub_self, map_zero] at hn
    exact not_lt_zero hn
  · obtain ⟨n, hn⟩ := T5Perturb.exists_valuation_sub_lt_of_isTranscendentalType W hc hlim hct ha
    exact le_trans (hyle _ (c n).2) (le_of_lt hn)

/-- **The finite distance from `B^ac` gives the transcendence.** If the distance of `η` from `B^ac` is finite, then `η` is transcendental over `B`. -/
theorem transcendental_of_hasFiniteAlgebraicDistance {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {W : ValuationSubring Ω} {B : IntermediateField k Ω} {η : Ω}
    (h : T5Assembly.HasFiniteAlgebraicDistance W B η) : Transcendental B η := by
  obtain ⟨y, hy, hle⟩ := h
  intro ha
  have h0 := hle η ha
  rw [sub_self, map_zero] at h0
  exact hy ((W.valuation.zero_iff).1 (le_antisymm h0 zero_le))

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

/-- **The field `k(x, t₂)` in `Ω`.** The field `k(x, u)` in `Ω` is generated by `ι u` and `ι x`. -/
theorem baseIn_eq {m : ℕ} (x : Fin m → F) (u : F) :
    T5Assembly.baseIn k Ω x u = adjoin k (insert (algebraMap F Ω u) (Set.range (algebraMap F Ω ∘ x))) := by
  rw [T5Assembly.baseIn, adjoin_map, Set.image_insert_eq, ← Set.range_comp]
  rfl

/-- **The element `ι t₁` is transcendental over `k(x, t₂)`** (box B1, in `Ω`). In the data of Part T5-R, the family `(x, t₂, t₁)` is algebraically independent over `k`, and so is its image in `Ω`. -/
theorem transcendental_baseIn {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V)
    {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) :
    Transcendental (T5Assembly.baseIn k Ω x t₂) (algebraMap F Ω t₁) := by
  have h := (T5Bridge.algebraicIndependent_swap hk hd).map' (f := IsScalarTower.toAlgHom k F Ω)
    (fun a b hab => (algebraMap F Ω).injective hab)
  have heq : ((IsScalarTower.toAlgHom k F Ω) ∘
      fun o : Option (Option (Fin m)) => o.elim t₁ fun o' => o'.elim t₂ x) =
      fun o : Option (Option (Fin m)) =>
        o.elim (algebraMap F Ω t₁) fun o' => o'.elim (algebraMap F Ω t₂) (algebraMap F Ω ∘ x) := by
    funext o
    rcases o with _ | (_ | i) <;> rfl
  rw [heq] at h
  rw [baseIn_eq, IntermediateField.transcendental_adjoin_iff,
    ← Option.range_elim (algebraMap F Ω t₂) (algebraMap F Ω ∘ x)]
  exact (AlgebraicIndependent.option_iff.1 h).2

end Descent

section Main

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **An exchange pair gives M(`F`)** (Volume 9, Corollary 9.4.23, with no hypothesis on `λ₁`). In the data of Part T5-R, let `(u, v)` be an exchange pair. If the distance `λ₁` of `t₁` from `k(x)` is finite, then the exchange pair gives M(`F`) (`Singularity.T5Assembly.hasPropertyM_of_isExchangePair`). If `λ₁` is infinite, then cell 1 gives M(`F`). -/
theorem hasPropertyM_of_isExchangePair_holds (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {u : F} {v : Ω}
    (hpair : T5Assembly.IsExchangePair k W x u v) : HasPropertyM k V := by
  by_cases hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁
  · exact T5Assembly.hasPropertyM_of_isExchangePair (T5Descent.t5DescentHypotheses_holds p) hp hW
      hk hV hd hlam hpair
  · exact T5ExchangeOfLevels.hasPropertyM_of_not_hasFiniteDistance hp hk hV hd hlam

/-- **Corollary 9.4.8, part 2** (Volume 9 of the handbook, box G6). Assume the data of Part T5-R, and put `B = k(x, t₂)`. Let `η ∈ F^h` with `F ⊆ h(B(η))`, and let `η` be dense or of transcendental type over `B`. Then `F` has the property M. -/
theorem hasPropertyM_of_isGoodOver_baseIn (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {η : Ω}
    (hηN : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (T5Assembly.baseIn k Ω x t₂ ⊔ adjoin k {η}))
    (hgood : T5Assembly.IsGoodOver W (T5Assembly.baseIn k Ω x t₂) η) : HasPropertyM k V := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  by_cases hfd : HasFiniteDistance W (T5Assembly.baseIn k Ω x t₂) η
  · -- The case of transcendental type: the exchange pair `(t₂, η)`.
    obtain ⟨htr, hdist⟩ :=
      transcendental_and_hasFiniteAlgebraicDistance harch hfd (hgood.resolve_left (not_not.2 hfd))
    exact hasPropertyM_of_isExchangePair_holds hp hW hk hV hd (u := t₂) (v := η)
      ⟨hηN, htr, hle, Or.inl hgood, fun _ => hdist⟩
  · -- The dense case: the exchange pair `(t₂, ι t₁)`.
    have ht₁ : algebraMap F Ω t₁ ∈ (IsScalarTower.toAlgHom k F Ω).fieldRange :=
      AlgHom.mem_fieldRange.2 ⟨t₁, rfl⟩
    have hle₁ : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
        T5Assembly.baseIn k Ω x t₂ ⊔ adjoin k {algebraMap F Ω t₁} :=
      T5OneStep.fieldRange_le_of_mem_adjoin hd.2.2.2.2.2.2
        (subset_adjoin k _ (Set.mem_insert _ _))
    refine hasPropertyM_of_isExchangePair_holds hp hW hk hV hd (u := t₂) (v := algebraMap F Ω t₁)
      ⟨(isHenselizationIn_henselization W.valuation _).le ht₁, transcendental_baseIn hk hd,
        hle₁.trans (isHenselizationIn_henselization W.valuation _).le,
        Or.inl (Or.inl (not_hasFiniteDistance_of_mem_henselization harch (hle ht₁) hfd)),
        fun h => absurd ht₁ h⟩

/-- **Corollary 9.4.9** (Volume 9 of the handbook, box G6). Assume the data of Part T5-R and Setting S in its main case. Let `η` be a root of a separable polynomial `g` over `k(x, t₁)` with the condition (K), and let `ι t₁ ∈ k(x, η)` (for example `g = P(X) - t₁`, so that `t₁ = P(η)`). Let `z = t₂ - η` be dense or of transcendental type over `k(x, η)`, and let the distance of `η` from `B^ac` be finite, with `B = k(x, t₂)`. Then `F` has the property M. -/
theorem hasPropertyM_of_krasner_mainCase (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {η : Ω}
    {g : Polynomial (T5Assembly.baseIn k Ω x t₁)} (hsep : g.Separable) (hgη : aeval η g = 0)
    (hK : ∀ η' : Ω, aeval η' g = 0 → η' ≠ η →
      W.valuation (algebraMap F Ω t₂ - η) < W.valuation (η' - η))
    (hmain : algebraMap F Ω t₁ ∈ adjoin k (insert η (Set.range (algebraMap F Ω ∘ x))))
    (hz : T5Assembly.IsGoodOver W (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x))))
      (algebraMap F Ω t₂ - η))
    (hdist : T5Assembly.HasFiniteAlgebraicDistance W (T5Assembly.baseIn k Ω x t₂) η) :
    HasPropertyM k V :=
  hasPropertyM_of_isExchangePair_holds hp hW hk hV hd
    (T5OneStep.isExchangePair_of_isOneStepCase W hd.2.2.2.2.2.2
      ⟨⟨g, hsep, hgη, hK⟩, hmain, transcendental_of_hasFiniteAlgebraicDistance hdist, Or.inr hz,
        fun _ => hdist⟩)

end Main

end T5SettingS

end Singularity
