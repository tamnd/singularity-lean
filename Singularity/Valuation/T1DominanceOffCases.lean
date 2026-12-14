/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DominanceOffValue
import Singularity.Valuation.T1DominanceInputs
import Singularity.Valuation.T1ZeroDistanceData

/-!
# The cases of the dominant index theorem off the values for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It continues `Singularity.Valuation.T1DominanceOffValue`, which reduces the hypothesis `Singularity.T1DefectStep.DominanceOffValue` (Volume 9, Theorem 4.4.4 of the handbook, for the instances off the values) to three named hypotheses. This file proves one of them and reduces another one to Sub-case 2b of the proof of Theorem 4.4.4.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω` with a valuation `w`. Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be an Artin-Schreier defect step. Write `℘(x) = x^p - x`. A representative is a polynomial `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L`. Write `β_j = w(g_j(θ₀))` for the values of the Hasse derivatives `g_j` of `g`. We use multiplicative notation. Off the values, no `y₀ ∈ B` has as its value the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b ∈ B`. Case 2 occurs when `ℓ = w(ϖ)` for some `ϖ ∈ Ω`.

## Main definitions

* `SubCaseTwoB p r`: Sub-case 2b of the proof of Theorem 4.4.4, off the values. Let `ℓ = w(ϖ)`. Let `g` be a representative with `β_j ℓ^j ≤ 1` for each `j ≥ 1`, and let `J ≥ 2` be an index with `β_J ℓ^J = 1` and `β_j ℓ^j < 1` for each `j > J`. Let `J = p^(e + 1)`. Then `β_J` is the `p`-th power of a value of `B`. In additive notation, `β_J ∈ pΓ`. The handbook proves this by contradiction: if `β_J ∉ pΓ`, then Lemma 4.4.3 and Corollary 4.2.37 give a root of an Artin-Schreier equation with a value outside `Γ` in the immediate field `L(θ)`.

## Main results

* `baseAlgebraicallyMaximal_holds`: the hypothesis `BaseAlgebraicallyMaximal p r` holds. It is `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting` (Volume 5, Corollary 4.5.6).
* `false_of_le_one`: off the values, with `ℓ = w(ϖ)`, no representative has `β_j ℓ^j ≤ 1` for each `j ≥ 1`. The hypotheses are algebraic maximality, the values of the base (H1), a pseudo Cauchy sequence of transcendental type (H2) and Sub-case 2b for this instance.
* `caseTwoOffValue_of_subCaseTwoB`: `SubCaseTwoB p r` implies `CaseTwoOffValue p r`.
* `dominanceOffValue_of_caseOne_of_subCaseTwoB`: `CaseOneDichotomy p r` and `SubCaseTwoB p r` imply `DominanceOffValue p r`.

## The proof

The proof of `false_of_le_one` is kernel 12 (`Singularity.exists_isLinearlyDominant_of_zeroDistance`) for the fields `K = B` and `N = L`, the restriction of `w`, the point `t = θ₀`, the endpoint `ℓ = w(ϖ)` and the set `Singularity.artinSchreierRep B p θ₀ ℘(θ)` of the representatives. Kernel 12 is the induction on the top index `J` of Case 2 with Sub-case 2a. Its data `Singularity.ZeroDistanceData` come from these facts.

* The monomials `z^a` with `0 ≤ a_i < p` are a graded `p`-basis of `B` (Lemmas 4.2.18 and 4.3.5, from H1).
* The extension `L/B` is immediate, because `θ₀` is a coordinate.
* No representative has all its weights smaller than `1`. This is Lemma 4.2.30 (2) (`Singularity.T1DominanceOffValue.one_le_valuation_sub_of_isAlgebraicallyMaximalIn`) with the greatest lower bound.
* The peeling step `g - ℘(δ X^(p^b))` keeps a representative.
* A top index `J ≥ 2` is a power of `p` (Lemma 4.2.27, from H2).
* The value `β_J` of a top index is in `pΓ`. This is Sub-case 2b.

Kernel 12 gives a representative `g'` with the weight `β_1 ℓ = 1`. The extension `L/B` is immediate, so `β_1` is the value of some `y ∈ B`, and `ℓ` is the value of `1 / y`. This is false off the values.

The hypothesis `CaseTwoOffValue` asks for less: it adds `β_1 ℓ < 1` and `β_j ℓ^j = 1` for some `j ≥ 2`. These two hypotheses are not used.

## What is not proved

* `CaseOneDichotomy` is not proved. It contains the reduction (Lemmas 4.2.29 and 4.2.19), the Frobenius reduction of Section 4.3, the components (a) and (b), and Case 1 with Theorem 4.4.2. Kernel 13 (`Singularity.exists_dominantIndex_one_of_descent_of_radical`) formalizes the Frobenius reduction with Theorem 4.4.2 as a hypothesis, but it needs `ℓ` in the value group of the field of roots. Off the values, `ℓ` is in this value group only after the tame base change of Theorem 4.4.2, and in the case `λ ∉ QΓ` the bound `ℓ` does not exist.
* `SubCaseTwoB` is not proved. Its proof in the handbook uses the embedding of `L(θ)` into a Hahn field, the additive normal form of Lemma 4.4.3 (`Singularity.GradedPBasis.exists_normalForm`) and Corollary 4.2.37 (`Singularity.HahnRepresentative.pow_sub_self_ne_add`). The embedding is not formalized in this setting.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4 (the proof, Case 2 with Sub-cases 2a and 2b), Lemmas 4.2.18, 4.2.27, 4.2.30, 4.3.5 and 4.4.3, Corollary 4.2.37, and Volume 5, Corollary 4.5.6.
-/

namespace Singularity.T1DominanceOffCases

open Polynomial IntermediateField T1DescentAssembly T1DefectStep T1DominanceAtValue
  T1DominanceOffValue

universe u

/-! ### Algebraic maximality of the base -/

/-- **The base is algebraically maximal** (Volume 5, Corollary 4.5.6 of the handbook). The hypothesis `BaseAlgebraicallyMaximal p r` holds. It is `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`. -/
theorem baseAlgebraicallyMaximal_holds (p r : ℕ) : BaseAlgebraicallyMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hp hS z hz hfree
  have : Fact p.Prime := ⟨hp⟩
  exact isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS hz hfree

/-! ### Case 2 from kernel 12 -/

section Core

set_option maxHeartbeats 800000 in
/-- **No representative of distance `0` off the values.** Let `B = k(z)^h` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Assume H1 (each nonzero element of `B` has the value of a Laurent monomial in `z`) and H2 (`θ₀` is a limit of a pseudo Cauchy sequence in `B` of transcendental type). Let no `y₀ ∈ B` have as its value the greatest lower bound `w(ϖ)` of the values `w(θ₀ - b)`, and assume Sub-case 2b for this instance (`h2b`). Then no representative `g` has `w(g_j(θ₀)) w(ϖ)^j ≤ 1` for `1 ≤ j ≤ deg g`.

The proof is kernel 12 for the representatives over `L`. It gives a representative with the weight `1` at the index `1`, and then `w(ϖ)` is a value of `B`. -/
theorem false_of_le_one {k Ω : Type*} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r : ℕ} {z : Fin r → Ω}
    {L B : IntermediateField k Ω} {θ₀ θ : Ω}
    (hBdef : henselization W.valuation (adjoin k (Set.range z)) = B)
    (hz : HasFreeValues W z) (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (hM : IsAlgebraicallyMaximalIn B W.valuation)
    (h1 : ∀ b ∈ B, b ≠ 0 → ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m))
    {cs : ℕ → B} (hT : IsTranscendentalPseudoLimit W cs θ₀)
    (hoff : ∀ y₀ ∈ B, y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation y₀))
    {ϖ : Ω} (hϖ0 : ϖ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation ϖ))
    (h2b : ∀ c ∈ L, ∀ g : B[X], aeval θ₀ g = (θ - c) ^ p - (θ - c) → ∀ J, 2 ≤ J →
      (∃ e, J = p ^ (e + 1)) →
      (∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1) →
      W.valuation (aeval θ₀ (hasseDeriv J g)) * W.valuation ϖ ^ J = 1 →
      (∀ j, J < j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j < 1) →
      ∃ b ∈ B, W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p)
    {c : Ω} (hc : c ∈ L) {g : B[X]} (hg : aeval θ₀ g = (θ - c) ^ p - (θ - c))
    (hle : ∀ j ∈ Finset.Icc 1 g.natDegree,
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1) :
    False := by
  -- Lemma 4.2.30 (2) over `B`.
  have h4230 : ∀ c ∈ L, ∀ b : B, 1 ≤ W.valuation ((θ - c) ^ p - (θ - c) - algebraMap B Ω b) := by
    subst hBdef
    exact fun c hc b => one_le_valuation_sub_of_isAlgebraicallyMaximalIn hM hC hD hc b
  -- The characteristic.
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hz0 : ∀ i, z i ≠ 0 := fun i => hC.algebraicIndependent.ne_zero (some i)
  -- The fields and the valuations.
  have hBL : B ≤ L := hBdef ▸ base_le_of_isCoordinate hC
  have hzB : ∀ i, z i ∈ B := fun i => hBdef ▸ mem_base i
  have hvalC := hC.value
  have hresC := hC.residue
  rw [hBdef] at hvalC hresC
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let wN : Valuation L W.ValueGroup := W.valuation.comap (algebraMap L Ω)
  let v : Valuation B W.ValueGroup := wN.comap (algebraMap B L)
  have hNM : ∀ y : L, W.valuation (algebraMap L Ω y) = wN y := fun _ => rfl
  -- The elements.
  let tL : L := ⟨θ₀, hC.mem⟩
  let zL : L := ⟨θ ^ p - θ, hD.artinSchreier⟩
  let zB : Fin r → B := fun i => ⟨z i, hzB i⟩
  set ℓ := W.valuation ϖ with hℓdef
  have hℓ0 : ℓ ≠ 0 := (Valuation.ne_zero_iff _).2 hϖ0
  have hfeval : ∀ f : B[X], (((f.map (algebraMap B L)).eval tL : L) : Ω) = aeval θ₀ f :=
    fun f => by
      rw [eval_map_algebraMap]
      change algebraMap L Ω (aeval tL f) = _
      rw [← aeval_algebraMap_apply]
      rfl
  have hw : ∀ (f : B[X]) (j : ℕ), endpointWeight wN tL ℓ (f.map (algebraMap B L)) j =
      W.valuation (aeval θ₀ (hasseDeriv j f)) * ℓ ^ j := fun f j => by
    rw [endpointWeight, hasseDeriv_map]
    change W.valuation (((((hasseDeriv j f).map (algebraMap B L)).eval tL : L)) : Ω) * ℓ ^ j = _
    rw [hfeval]
  have hAS : ∀ s : Ω, (θ - s) ^ p - (θ - s) = (θ ^ p - θ) - (s ^ p - s) := fun s => by
    rw [sub_pow_char]
    ring
  -- The graded `p`-basis of `B` and the immediate extension `L/B`.
  have hB : GradedPBasis v p fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) :=
    gradedPBasis_henselization hBdef hz hz0
      (hC.algebraicIndependent.comp some (Option.some_injective _)) h1 (fun _ => rfl) v
      fun _ _ => Iff.rfl
  have hL : ImmediateOver v wN := by
    refine immediateOver_of_values wN (fun _ _ => Iff.rfl) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨b, hb, h⟩ := hvalC u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨b, hb⟩, h⟩
    · obtain ⟨b, hb, h⟩ := hresC u u.2 hu
      exact ⟨⟨b, hb⟩, h⟩
  -- The greatest lower bound and Lemma 4.2.30 (2).
  have hglb' : IsGLB (Set.range fun a : B => W.valuation (algebraMap L Ω tL - algebraMap B Ω a))
      ℓ := hglb
  have hℓ : ∀ a : B, ℓ ≤ W.valuation (algebraMap L Ω tL - algebraMap B Ω a) := fun a =>
    hglb'.1 (Set.mem_range_self a)
  have hA36 : ∀ s : L, ∀ b : B, 1 ≤ wN (zL - (s ^ p - s) - algebraMap B L b) := by
    intro s b
    have h := h4230 s s.2 b
    rw [hAS] at h
    exact h
  -- Sub-case 2b for the representatives over `L`.
  have h2bL : ∀ f ∈ artinSchreierRep B p tL zL, ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN tL ℓ f j ≤ 1) → endpointWeight wN tL ℓ f J = 1 →
      (∀ j, J < j → endpointWeight wN tL ℓ f j < 1) →
      ∃ y : B, wN ((hasseDeriv J f).eval tL) = v y ^ p := by
    rintro f ⟨⟨f₀, rfl⟩, s, hs⟩ J hJ hf1 hJ1 hJ2
    have hs' : aeval θ₀ f₀ = (θ - s) ^ p - (θ - s) := by
      rw [← hfeval, hs, hAS]
      rfl
    have hwΩ : ∀ j, endpointWeight wN tL ℓ (f₀.map (algebraMap B L)) j =
        endpointWeight W.valuation (algebraMap L Ω tL) ℓ (f₀.map (algebraMap B Ω)) j := by
      intro j
      rw [← endpointWeight_map hNM, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hpow := hT.exists_pow_of_top hp hℓ0 hℓ f₀ hJ
      (fun j hj => by
        have h := hf1 j hj
        rw [hwΩ] at h
        exact h)
      (by
        have h := hJ1
        rw [hwΩ] at h
        exact h)
    obtain ⟨b, hb, hbv⟩ := h2b s s.2 f₀ hs' J hJ hpow
      (fun j hj => by rw [← hw]; exact hf1 j hj) (by rw [← hw]; exact hJ1)
      (fun j hj => by rw [← hw]; exact hJ2 j hj)
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [hasseDeriv_map]
    change W.valuation ((((hasseDeriv J f₀).map (algebraMap B L)).eval tL : L) : Ω) = _
    rw [hfeval]
    exact hbv
  -- The zero distance data.
  have Z : ZeroDistanceData v wN p tL ℓ (artinSchreierRep B p tL zL) :=
    ZeroDistanceData.of_transcendental_map hNM hT hℓ0 hℓ (fun f hf => hf.1)
      (fun f hf => artinSchreierRep.not_forall_lt_one wN hℓ0 (isGLB_valuation_sub_of_map hNM hglb')
        hA36 hf)
      (fun f hf b δ => artinSchreierRep.peel_mem hf b δ) h2bL
  -- The representative `g` over `L`.
  have hgRep : g.map (algebraMap B L) ∈ artinSchreierRep B p tL zL := by
    refine ⟨⟨g, rfl⟩, ⟨c, hc⟩, Subtype.ext ?_⟩
    rw [hfeval, hg, hAS]
    rfl
  have hg1 : ∀ j, 1 ≤ j → endpointWeight wN tL ℓ (g.map (algebraMap B L)) j ≤ 1 := by
    intro j hj
    rw [hw]
    by_cases hjd : j ≤ g.natDegree
    · exact hle j (Finset.mem_Icc.2 ⟨hj, hjd⟩)
    · rw [hasseDeriv_eq_zero_of_lt_natDegree g j (not_le.1 hjd), map_zero, map_zero, zero_mul]
      exact zero_le
  -- Kernel 12 and the contradiction.
  obtain ⟨y₀, hy₀⟩ := (exists_isLinearlyDominant_artinSchreierRep_map_iff hB hL hNM hT hℓ0 hglb'
    hA36 hgRep hg1).1 (exists_isLinearlyDominant_of_zeroDistance hB hL hℓ0 Z hgRep hg1)
  have hy₀0 : (y₀ : Ω) ≠ 0 := fun h0 => by
    have h : v y₀ = 0 := by
      change W.valuation (y₀ : Ω) = 0
      rw [h0, map_zero]
    exact hℓ0 (hy₀ ▸ h)
  refine hoff y₀ y₀.2 hy₀0 ?_
  have h : W.valuation (y₀ : Ω) = ℓ := hy₀
  rw [h]
  exact hglb

end Core

/-! ### Sub-case 2b -/

section Hypotheses

/-- **Sub-case 2b off the values** (Volume 9, Theorem 4.4.4, the proof, Case 2, Sub-case 2b). Off the values, let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be `ℓ = w(ϖ)` with `ϖ ∈ Ω`. Let `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L`. Let `β_j ℓ^j ≤ 1` for each `j ≥ 1`, and let `J = p^(e + 1)` be an index with `β_J ℓ^J = 1` and `β_j ℓ^j < 1` for each `j > J`. Then `β_J` is the `p`-th power of a value of `B`.

In the handbook, `g` is a representative `f_1` with `λ_{f_1(t)} = 0` and the top index `J = max M(f_1)`. Sub-case 2b assumes `β_J ∉ pΓ`. Then `λ ∉ Γ` and `1 ∉ M(f_1)`. The Taylor formula, Lemma 4.4.3 and Lemma 4.2.15 give a representative `g̃ = O + z` in the Hahn field with `acc(O) = 0` and `acc(z) > 0`, where `O` is odd. Corollary 4.2.37 says that a field with the value group `Γ` contains no root of `℘(X) = g̃`. The field `L(θ)` has the value group `Γ` and contains such a root. This is a contradiction. The proof does not use the minimality of `J`. -/
def SubCaseTwoB (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
          ∀ c ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ - c) ^ p - (θ - c) → ∀ J, 2 ≤ J → (∃ e, J = p ^ (e + 1)) →
            (∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1) →
            W.valuation (aeval θ₀ (hasseDeriv J g)) * W.valuation ϖ ^ J = 1 →
            (∀ j, J < j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j < 1) →
            ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)),
              W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p

end Hypotheses

/-! ### The reductions -/

section Reduction

variable {p r : ℕ}

/-- **Case 2 off the values from Sub-case 2b.** `SubCaseTwoB p r` implies `Singularity.T1DominanceOffValue.CaseTwoOffValue p r`. The other inputs of `false_of_le_one` are proved: algebraic maximality (`baseAlgebraicallyMaximal_holds`), H1 (`Singularity.T1DominanceInputs.baseValues_holds`) and H2 (`Singularity.T1DominanceInputs.transcendentalLimit_holds`). -/
theorem caseTwoOffValue_of_subCaseTwoB (h2b : SubCaseTwoB.{u} p r) :
    CaseTwoOffValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hoff ϖ hϖ0 hglb c hc g hg hle
    _ _
  obtain ⟨cs, hT⟩ := T1DominanceInputs.transcendentalLimit_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  exact false_of_le_one rfl hz hC hD
    (baseAlgebraicallyMaximal_holds p r k K Ω V W (prime_of_isDefectStep hD) hS z
      (AlgebraicIndependent.option_iff.1 hC.algebraicIndependent).1 hz)
    (T1DominanceInputs.baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD) hT hoff hϖ0 hglb
    (h2b k K Ω V W hS z L θ₀ θ hz hC hD hoff ϖ hϖ0 hglb) hc hg hle

/-- **The dominant index theorem off the values from Case 1 and Sub-case 2b.** `CaseOneDichotomy p r` and `SubCaseTwoB p r` imply `Singularity.T1DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_caseOne_of_subCaseTwoB (h₁ : CaseOneDichotomy.{u} p r)
    (h2b : SubCaseTwoB.{u} p r) : DominanceOffValue.{u} p r :=
  dominanceOffValue_of_cases (baseAlgebraicallyMaximal_holds p r) h₁
    (caseTwoOffValue_of_subCaseTwoB h2b)

end Reduction

end Singularity.T1DominanceOffCases
