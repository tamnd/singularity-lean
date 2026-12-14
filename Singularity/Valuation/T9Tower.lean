/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Assembly
import Singularity.Valuation.T9Immediate
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.PropertyMLocalUniformization

/-!
# Towers of transcendental type

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It is box F3 of the proof tree of #677. It proves Volume 9, Corollary 3.58.14, parts 1 and 2 of the handbook. Let `k ⊆ E ⊆ K` be fields, and let `V` be a valuation subring of `K`. Let `t₁ ∈ K` be a limit of a pseudo Cauchy sequence in `E` of transcendental type, and let `t₂ ∈ K` be a limit of a pseudo Cauchy sequence in `E(t₁)` of transcendental type. If `E` has the property M, then:

1. `E(t₁)` and `E(t₁, t₂)` have the property M, the extension `E(t₁, t₂)|E` is immediate, and `t₁, t₂` are algebraically independent over `E`.
2. If `K` is a function field over `k`, the valuation has rank one, and `K` lies in the henselization of `E(t₁, t₂)`, then `K` has the property M and local uniformization.

The fields are intermediate fields of `K/k`, as in `Singularity.hasPropertyM_adjoin_insert` of `Singularity/Valuation/CompletionPrinciple.lean`. So `E(t₁)` is `k(E ∪ {t₁})` and `E(t₁, t₂)` is `k(E(t₁) ∪ {t₂})`.

## Main results

* `Singularity.T9Tower.hasPropertyM_adjoin_insert`: Theorem 3.58.7 for an intermediate field `E` of `K/k`.
* `Singularity.T9Tower.isImmediateWithin_adjoin_insert`: `E(t)|E` is immediate (box F1 for an intermediate field).
* `Singularity.IsImmediateWithin.trans`: a tower of immediate extensions is immediate.
* `Singularity.T9Tower.hasPropertyM_of_le_henselization`: Lemma 3.45.8 and Lemma 3.45.6 in the form used by part 2. If `K` is a function field, `V` has rank one, `K` lies in the henselization of a subfield `F` with M(`F`), then M(`K`) and local uniformization hold.
* `Singularity.T9Tower.tower` (F3, part 1).
* `Singularity.T9Tower.tower_le_henselization` (F3, part 2).

## The proof

Part 1 is Theorem 3.58.7 twice (`Singularity.T9Assembly.hasPropertyM_of_isPseudoLimit`), and box F1 twice (`Singularity.T9Immediate.isImmediateWithin_adjoin`). The element `t₁` is transcendental over `E`, and `t₂` is transcendental over `E(t₁)` (`Singularity.IsTranscendentalPseudoLimit.transcendental`). This gives the algebraic independence.

Part 2. The field `K` is finitely generated over `k` and algebraic over `F`, and `F` is dense in its henselization because the valuation has rank one (Lemma 4.5.1). So `K/F` is finite and separable, and `F` is dense in `K` (`Singularity.T2Assembly.finite_separable_dense_of_le_henselization`). The transfer of Theorem 5.10.3 (`Singularity.T2Transfer.hasPropertyM_of_denseSubfield`) gives M(`K`). This is the content of Lemma 3.45.8 that part 2 uses. Lemma 3.45.6 (`Singularity.hasLocalUniformization_of_hasPropertyM`) gives local uniformization.

Part 3 of the corollary is a remark on Test 2. It is not proved here.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Theorem 3.58.7 and Corollary 3.58.14, and Section 5.10 for the transfer of the property M.
-/

open Polynomial

namespace Singularity

/-- **A tower of immediate extensions is immediate.** Let `F ⊆ M ⊆ E` be sets of `Ω`. If `M` is immediate over `F` and `E` is immediate over `M`, then `E` is immediate over `F`. -/
theorem IsImmediateWithin.trans {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {F M E : Set Ω}
    (hM : IsImmediateWithin W F M) (hE : IsImmediateWithin W M E) : IsImmediateWithin W F E := by
  intro z hz hz0
  obtain ⟨a, haM, ha⟩ := hE z hz hz0
  have hva : W.valuation a = W.valuation z := by
    rw [show a = z - (z - a) by ring]
    exact Valuation.map_sub_eq_of_lt_left _ ha
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, sub_zero] at ha
    exact lt_irrefl _ ha
  obtain ⟨b, hbF, hb⟩ := hM a haM ha0
  refine ⟨b, hbF, ?_⟩
  rw [show z - b = (z - a) + (a - b) by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha (hva ▸ hb))

namespace T9Tower

universe u

section Adjoin

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- The intermediate field `k(E ∪ {t})` of `K/k` is `E(t)`, with the scalars restricted to `k`. -/
theorem adjoin_insert_eq (E : IntermediateField k K) (t : K) :
    IntermediateField.adjoin k (insert t (E : Set K)) =
      (IntermediateField.adjoin E {t}).restrictScalars k := by
  rw [IntermediateField.restrictScalars_adjoin, Set.union_singleton]

/-- **The step of transcendental type, inside `K`** (Volume 9, Theorem 3.58.7 of the handbook). Let `E` be an intermediate field of `K/k`, and let `t ∈ K` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. If `E` has the property M for the restriction of `V`, then `E(t) = k(E ∪ {t})` has the property M for the restriction of `V`. -/
theorem hasPropertyM_adjoin_insert {E : IntermediateField k K} {t : K} {c : ℕ → E}
    (h : IsTranscendentalPseudoLimit V c t) (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k (insert t (E : Set K))) K)) := by
  set F' := IntermediateField.adjoin k (insert t (E : Set K)) with hF'
  have hle : E ≤ F' := fun z hz => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hz)
  have htF' : t ∈ F' := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  let _ : Algebra E F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E F' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set t' : F' := ⟨t, htF'⟩
  have hmap : ∀ x : E, algebraMap F' K (algebraMap E F' x) = algebraMap E K x := fun _ => rfl
  -- Each element of `F'` is a quotient of two polynomials in `t'` over `E`.
  have hadj : IntermediateField.adjoin E {t'} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : K) ∈ IntermediateField.adjoin E {t} := by
      have hsub : ∀ w : K, w ∈ F' → w ∈ IntermediateField.adjoin E {t} := by
        intro w hw
        rw [hF', adjoin_insert_eq] at hw
        exact hw
      exact hsub _ z.2
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff E (z : K)).mp hz
    have hz' : z = aeval t' p / aeval t' q := by
      refine Subtype.ext ?_
      rw [hpq, IntermediateField.coe_div]
      congr 1
      · exact aeval_algebraMap_apply K t' p
      · exact aeval_algebraMap_apply K t' q
    rw [hz']
    exact (IntermediateField.mem_adjoin_simple_iff E _).mpr ⟨p, q, rfl⟩
  have hcs : IsPseudoCauchySeq (V.comap (algebraMap F' K)) (fun n => algebraMap E F' (c n)) :=
      fun ρ σ τ hρσ hστ => by
    rw [T1DescentAssembly.valuation_lt_iff_of_comap_eq rfl]
    simp only [map_sub, hmap]
    exact h.pseudoCauchy ρ σ τ hρσ hστ
  have hlim : IsPseudoLimit (V.comap (algebraMap F' K)) (fun n => algebraMap E F' (c n)) t' :=
      fun ρ σ hρσ => by
    rw [T1DescentAssembly.valuation_eq_iff_of_comap_eq rfl]
    simp only [map_sub, hmap]
    exact h.pseudoLimit ρ σ hρσ
  have htt : IsTranscendentalType (V.comap (algebraMap F' K)) c := fun f => by
    obtain ⟨N, hN⟩ := h.transcendentalType f
    refine ⟨N, fun n hn => ?_⟩
    rw [T1DescentAssembly.valuation_eq_iff_of_comap_eq rfl, hmap, hmap]
    exact hN n hn
  have hW : (V.comap (algebraMap F' K)).comap (algebraMap E F') = V.comap (algebraMap E K) := by
    rw [ValuationSubring.comap_comap]
    rfl
  exact T9Assembly.hasPropertyM_of_isPseudoLimit (k := k) (V.comap (algebraMap F' K)) t' c hadj
    hcs hlim htt (by rw [hW]; exact hM)

/-- **The step of transcendental type is immediate, inside `K`** (box F1 for an intermediate field). Let `E` be an intermediate field of `K/k`, and let `t ∈ K` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. Then `k(E ∪ {t})` is immediate over `E`. -/
theorem isImmediateWithin_adjoin_insert {E : IntermediateField k K} {t : K} {c : ℕ → E}
    (h : IsTranscendentalPseudoLimit V c t) :
    IsImmediateWithin V (E : Set K) (IntermediateField.adjoin k (insert t (E : Set K)) : Set K) := by
  have h1 := T9Immediate.isImmediateWithin_adjoin h.pseudoCauchy h.pseudoLimit h.transcendentalType
  have hrange : Set.range (algebraMap E K) = (E : Set K) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hrange] at h1
  rw [adjoin_insert_eq]
  exact h1

/-- **Transcendence over a smaller ring.** Let `R` be a ring with an injective map to `K` whose image lies in the intermediate field `B` of `K/k`. If `x ∈ K` is transcendental over `B`, then `x` is transcendental over `R`. -/
theorem transcendental_of_forall_mem {R : Type*} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (B : IntermediateField k K)
    (hR : ∀ r : R, algebraMap R K r ∈ B) {x : K} (h : Transcendental B x) : Transcendental R x := by
  rw [transcendental_iff]
  intro p hp
  set f : R →+* B := (algebraMap R K).codRestrict B hR
  have hcomp : (algebraMap B K).comp f = algebraMap R K := RingHom.ext fun _ => rfl
  have h1 : aeval x (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← aeval_def, hp]
  have h2 := transcendental_iff.mp h _ h1
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  exact Polynomial.map_injective f hf (by rw [h2, Polynomial.map_zero])

end Adjoin

section Henselization

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} {W : ValuationSubring Ω}

/-- **M goes to a finite step inside the henselization** (Volume 9, Lemmas 3.45.8 and 3.45.6 of the handbook, in the form used by Corollary 3.58.14, part 2). Let `K` be a function field over `k`, let `Ω` be an algebraically closed field algebraic over `K`, and let `V = W ∩ K` have dimension 1 (rank one). Let `F` be an intermediate field of `K/k` with the property M for the restriction of `V`, such that `K` lies in the henselization of `F` in `Ω`. Then `K` has the property M for `V`, and `V` has local uniformization. -/
theorem hasPropertyM_of_le_henselization (hVW : W.comap (algebraMap K Ω) = V)
    (hdim : ringKrullDim V = 1) (hK : IsFunctionField k K) {F : IntermediateField k K}
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤
      henselization W.valuation (F.map (IsScalarTower.toAlgHom k K Ω)))
    (hM : HasPropertyM k (V.comap (algebraMap F K))) :
    HasPropertyM k V ∧ HasLocalUniformization k V := by
  obtain ⟨hfin, hsep, hden⟩ := T2Assembly.finite_separable_dense_of_le_henselization hVW hK hle
    (fun z y hz hy => exists_valuation_sub_lt_of_mem_henselization W
      (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hVW hdim he hy) _ hz hy)
  have hMV : HasPropertyM k V := T2Transfer.hasPropertyM_of_denseSubfield hden hM
  exact ⟨hMV, hasLocalUniformization_of_hasPropertyM hMV⟩

end Henselization

section Tower

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **Two transcendental elements in a tower are algebraically independent.** Let `E` be an intermediate field of `K/k`, let `t₁ ∈ K` be transcendental over `E`, and let `t₂ ∈ K` be transcendental over `E(t₁) = k(E ∪ {t₁})`. Then `t₁, t₂` are algebraically independent over `E`. -/
theorem algebraicIndependent_pair {E : IntermediateField k K} {t₁ t₂ : K} (h₁ : Transcendental E t₁)
    (h₂ : Transcendental (IntermediateField.adjoin k (insert t₁ (E : Set K))) t₂) :
    AlgebraicIndependent E ![t₁, t₂] := by
  have hx : AlgebraicIndependent E (fun _ : Unit => t₁) := algebraicIndependent_unique_type_iff.mpr h₁
  have htr : Transcendental (Algebra.adjoin E (Set.range fun _ : Unit => t₁)) t₂ := by
    refine transcendental_of_forall_mem Subtype.val_injective _ (fun r => ?_) h₂
    have hr : (r : K) ∈ IntermediateField.adjoin E {t₁} :=
      Algebra.adjoin_le (S := (IntermediateField.adjoin E {t₁}).toSubalgebra)
        (by rintro _ ⟨_, rfl⟩; exact IntermediateField.mem_adjoin_simple_self E t₁) r.2
    rw [adjoin_insert_eq]
    exact hr
  have hy := (hx.option_iff_transcendental t₂).mpr htr
  have he : Function.Injective (![some (), none] : Fin 2 → Option Unit) := by decide
  convert hy.comp _ he using 1
  funext i
  fin_cases i <;> rfl

/-- **Towers of transcendental type** (box F3, Volume 9, Corollary 3.58.14, part 1 of the handbook). Let `E` be an intermediate field of `K/k` with the property M for the restriction of `V`. Let `t₁ ∈ K` be a limit of a pseudo Cauchy sequence in `E` of transcendental type, and let `t₂ ∈ K` be a limit of a pseudo Cauchy sequence in `E(t₁) = k(E ∪ {t₁})` of transcendental type. Put `E(t₁, t₂) = k(E(t₁) ∪ {t₂})`. Then `E(t₁)` and `E(t₁, t₂)` have the property M, `E(t₁, t₂)` is immediate over `E`, and `t₁, t₂` are algebraically independent over `E`. -/
theorem tower {E : IntermediateField k K} {t₁ t₂ : K} {c₁ : ℕ → E}
    {c₂ : ℕ → IntermediateField.adjoin k (insert t₁ (E : Set K))}
    (h₁ : IsTranscendentalPseudoLimit V c₁ t₁) (h₂ : IsTranscendentalPseudoLimit V c₂ t₂)
    (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k (insert t₁ (E : Set K))) K)) ∧
      HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k
        (insert t₂ (IntermediateField.adjoin k (insert t₁ (E : Set K)) : Set K))) K)) ∧
      IsImmediateWithin V (E : Set K) (IntermediateField.adjoin k
        (insert t₂ (IntermediateField.adjoin k (insert t₁ (E : Set K)) : Set K)) : Set K) ∧
      AlgebraicIndependent E ![t₁, t₂] := by
  have hM₁ := hasPropertyM_adjoin_insert h₁ hM
  exact ⟨hM₁, hasPropertyM_adjoin_insert h₂ hM₁,
    (isImmediateWithin_adjoin_insert h₁).trans (isImmediateWithin_adjoin_insert h₂),
    algebraicIndependent_pair h₁.transcendental h₂.transcendental⟩

/-- **A finite step inside the henselization after a tower** (box F3, Volume 9, Corollary 3.58.14, part 2 of the handbook). Let `K` be a function field over `k`, let `Ω` be an algebraically closed field algebraic over `K`, and let `V = W ∩ K` have dimension 1 (rank one). Let `E`, `t₁` and `t₂` be as in `Singularity.T9Tower.tower`, and let `K` lie in the henselization of `E(t₁, t₂)` in `Ω`. Then `K` has the property M for `V`, and `V` has local uniformization. -/
theorem tower_le_henselization {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {W : ValuationSubring Ω}
    (hVW : W.comap (algebraMap K Ω) = V) (hdim : ringKrullDim V = 1) (hK : IsFunctionField k K)
    {E : IntermediateField k K} {t₁ t₂ : K} {c₁ : ℕ → E}
    {c₂ : ℕ → IntermediateField.adjoin k (insert t₁ (E : Set K))}
    (h₁ : IsTranscendentalPseudoLimit V c₁ t₁) (h₂ : IsTranscendentalPseudoLimit V c₂ t₂)
    (hM : HasPropertyM k (V.comap (algebraMap E K)))
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((IntermediateField.adjoin k (insert t₂
        (IntermediateField.adjoin k (insert t₁ (E : Set K)) : Set K))).map
          (IsScalarTower.toAlgHom k K Ω))) :
    HasPropertyM k V ∧ HasLocalUniformization k V :=
  hasPropertyM_of_le_henselization hVW hdim hK hle (tower h₁ h₂ hM).2.1

end Tower

end T9Tower

end Singularity
