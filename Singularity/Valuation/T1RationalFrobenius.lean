/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2RadicalBase
import Singularity.Valuation.T2TieRational
import Singularity.Valuation.T1TieValue

/-!
# The Frobenius reduction in the rational case for Target T1

This file is part of the Lean work on Target T1 (issue #509) and Target T2 (issue #580) of the milestone S10. It proves the named hypothesis `Singularity.T2CaseOneRational.FrobeniusDescentRational p r` of `Singularity/Valuation/T2CaseOneRational.lean`. This is the Frobenius reduction at a good centre (Volume 9, Definition 4.3.10 and Corollary 4.3.11 of the handbook) in the rational case of Case 1 of Theorem 4.4.4 (`λ ∈ QΓ`, `λ ∉ Γ`), over the henselian monomial base `B = k(z)^h` of Target T1. The same hypothesis over the union base of Target T2 is `Singularity.T2RadicalBase.unionFrobeniusDescentRational_holds`.

## The setting

Let `B = k(z)^h` be the henselian monomial base in an algebraically closed field `Ω` of characteristic `p`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. The valuations are multiplicative. Let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`, and let `ℓ` not be a value of `B`. Let `s₀ ∈ L` and `g₀ ∈ B[X]` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`, where `℘(X) = X ^ p - X`. Let `y_i ^ (p ^ n) = z_i` with `n = deg g₀ + 1`, and let `K_E = B(y)` be the field of roots.

## Main results

* `Singularity.T1RationalFrobenius.isCoordinateOver_of_isCoordinate`: a coordinate over `k(z)^h` that is transcendental over `k(z)^h` is a coordinate over the intermediate field `k(z)^h`.
* `Singularity.T1RationalFrobenius.transcendental_of_not_isGLB`: in the rational case off the values, `θ₀` is transcendental over `B`.
* `Singularity.T1RationalFrobenius.frobeniusDescentRational_holds`: the named hypothesis `Singularity.T2CaseOneRational.FrobeniusDescentRational p r` holds.
* `Singularity.T1RationalFrobenius.caseOneRational_of_tieRational`: the tie theorem in its top form (`Singularity.T2CaseOneRational.TieRational p r`) alone gives `Singularity.T1CaseOne.CaseOneRational p r`.
* `Singularity.T1RationalFrobenius.caseOneRational_of_tameRootChange`: the tame base change `Singularity.T2TieRational.TameRootChange p r` alone gives `Singularity.T1CaseOne.CaseOneRational p r`.
* `Singularity.T1RationalFrobenius.localUniformizationDefectOneFinitelyGenerated_of_tameRootChange`: for a prime `p`, `TameRootChange p r` alone gives the statement of Target T1 for the rational rank `r`.

## The proof

1. In the rational case no value `w(θ₀ - b)` with `b ∈ B` is the smallest. If `w(θ₀ - b) = ℓ`, then `θ₀ - b ∈ L` is not zero, so it has the value of some `y₀ ∈ B`, and `w(y₀)` is the greatest lower bound. This is false. The coordinate `θ₀` is the limit of a pseudo Cauchy sequence in `B` of transcendental type (`Singularity.T1DominanceInputs.transcendentalLimit_holds`).
2. The base `B` is algebraically maximal. An algebraic `θ₀` has a best approximation in `B` (`Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn`), and by step 1 this is false. So `θ₀` is transcendental over `B` (`transcendental_of_not_isGLB`), and `θ₀` is a coordinate of `L` over `B` in the sense of `Singularity.T2Assembly.IsCoordinateOver` (`isCoordinateOver_of_isCoordinate`).
3. The facts about `K_E` come from merged results. The graded `p`-bases of `B` and `K_E` are `Singularity.T1DominanceAtValue.gradedPBasis_henselization` and `Singularity.T1DominanceAtValue.gradedPBasis_radical`. The field `K_E` is algebraically maximal (`Singularity.T1DominanceInputs.rootFieldMaximal_holds`). Each value of `B` is a `p ^ n`-th power of a value of `K_E`, and each residue of `Ω` is a residue of `K_E` (`Singularity.T1TieValue.exists_valuation_sub_lt_one_of_isT1Setting`). The values `w(c y ^ a)` with `c ∈ B` are different for different `a` (`Singularity.T1DominanceAtValue.valuation_mul_prod_ne`).
4. The Frobenius reduction over a base with a field of roots (`Singularity.T2RadicalBase.exists_isFrobeniusDescent_of_roots`, Corollary 4.3.11 (1) to (5)) with `E = K_E` gives `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` and `Singularity.IsFrobeniusDescent` at `ℓ`.

The constant descent `G - ℘(y (X - a) ^ (J / p))` is not used. The research notes give an example where it does not end. The Frobenius reduction at a good centre replaces it.

With `frobeniusDescentRational_holds`, `Singularity.T2CaseOneRational.caseOneRational_of_frobeniusDescent` gives `CaseOneRational` from `TieRational`, and `Singularity.T2TieRational.tieRational_of_tameRootChange` gives `TieRational` from `TameRootChange`. Then `Singularity.T2RadicalBase.localUniformizationDefectOneFinitelyGenerated_of_caseOneRational` gives the statement of Target T1.

## What is not proved

* `Singularity.T2TieRational.TameRootChange p r` is not proved. It is the tame base change of Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook for the roots `y_i = z_i ^ (1 / d)`. So `Singularity.T2CaseOneRational.TieRational p r` and `Singularity.T1CaseOne.CaseOneRational p r` stay open.
* Target T1 and Target T2 of the milestone S10 are not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Definition 4.3.10, Corollary 4.3.11, Theorem 4.4.2, Theorem 4.4.4 (the proof, Case 1), Lemmas 4.3.1 and 4.3.4.
-/

open Polynomial IntermediateField

namespace Singularity.T1RationalFrobenius

open T1DescentAssembly T1DefectStep T1DominanceAtValue T1DominanceInputs T2Assembly
  T2CaseOneRational T2RadicalBase T2TieRational

universe u

/-! ### The coordinate over the base -/

section Coordinate

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {r : ℕ} {z : Fin r → Ω} {L : IntermediateField k Ω} {θ₀ : Ω}

/-- **A coordinate over the base.** Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, and let `θ₀` be transcendental over `B`. Then `θ₀` is a coordinate of `L` over the intermediate field `B`: the field `L` is `B(θ₀)^h`. The field `B(θ₀)` lies between `k(z, θ₀)` and `L = k(z, θ₀)^h`. -/
theorem isCoordinateOver_of_isCoordinate (hC : IsCoordinate k W z L θ₀)
    (ht : Transcendental (henselization W.valuation (adjoin k (Set.range z))) θ₀) :
    IsCoordinateOver W (henselization W.valuation (adjoin k (Set.range z))) L θ₀ where
  transcendental := ht
  henselization_eq := by
    rw [henselization_eq_iff]
    refine ⟨sup_le (base_le_of_isCoordinate hC) (adjoin_simple_le_iff.2 hC.mem),
      isHenselianIn_of_isCoordinate hC, fun E hE hle => ?_⟩
    rw [← hC.henselization_eq]
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE ?_
    rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hle ((le_sup_right : adjoin k {x} ≤ _) (mem_adjoin_simple_self k x))
    · exact hle ((le_sup_left : henselization W.valuation (adjoin k (Set.range z)) ≤ _)
        (mem_base i))
  value := hC.value
  residue := hC.residue
  distance := hC.distance

/-- **The coordinate is transcendental over the base** (Kaplansky, Theorem 3). Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, and let `B` be algebraically maximal. Let the greatest lower bound `w(ϖ)` of the values `w(θ₀ - b)` with `b ∈ B` not be a value of `B`. Then `θ₀` is transcendental over `B`. If `θ₀` is algebraic, then it has a best approximation `b ∈ B`, and `w(θ₀ - b)` is the greatest lower bound. But `θ₀ - b ∈ L` is not zero, so its value is a value of `B`. -/
theorem transcendental_of_not_isGLB (hC : IsCoordinate k W z L θ₀)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (hoff : ∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀))
    {ϖ : Ω} (hϖ0 : ϖ ≠ 0)
    (hglb : IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
      W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ)) :
    Transcendental (henselization W.valuation (adjoin k (Set.range z))) θ₀ := by
  intro halg
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax halg
  have hglb' : IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
      W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation (θ₀ - algebraMap _ Ω b)) :=
    ⟨by rintro _ ⟨a, rfl⟩; exact hb a, fun _ hx => hx ⟨b, rfl⟩⟩
  have hne : θ₀ - algebraMap _ Ω b ≠ 0 := by
    intro h0
    have h := hglb.unique hglb'
    rw [h0, map_zero, Valuation.zero_iff] at h
    exact hϖ0 h
  obtain ⟨y₀, hy₀, hval⟩ := hC.value _ (sub_mem hC.mem (base_le_of_isCoordinate hC b.2)) hne
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hval
    exact hne hval
  exact hoff y₀ hy₀ hy₀0 (hval ▸ hglb')

end Coordinate

/-! ### The Frobenius reduction in the rational case -/

section Main

variable {p r : ℕ}

set_option maxHeartbeats 800000 in
/-- **The Frobenius reduction in the rational case holds for Target T1** (Volume 9, Definition 4.3.10 and Corollary 4.3.11 of the handbook, and the descent of Case 1 of Theorem 4.4.4). The named hypothesis `Singularity.T2CaseOneRational.FrobeniusDescentRational p r` holds.

The proof. Let `B = k(z)^h`. H3 gives `s₀ ∈ L` and `g₀ ∈ B[X]` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`, and H2 gives a pseudo Cauchy sequence in `B` of transcendental type with the limit `θ₀`. Let `n = deg g₀ + 1`, let `y_i ^ (p ^ n) = z_i`, and let `K_E = B(y)`. The coordinate `θ₀` is a coordinate over `B` (`isCoordinateOver_of_isCoordinate` with `transcendental_of_not_isGLB`). The inputs on `K_E` are merged results, and `Singularity.T2RadicalBase.exists_isFrobeniusDescent_of_roots` gives the conclusion. -/
theorem frobeniusDescentRational_holds (p r : ℕ) : FrobeniusDescentRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hoff ϖ hϖ0 hglb
  classical
  -- The characteristic and the value group.
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have : MulArchimedean W.ValueGroup :=
    archimedeanValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  -- The base `B`.
  set B := henselization W.valuation (adjoin k (Set.range z)) with hBdef
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hz0 : ∀ i, z i ≠ 0 := fun i => hC.algebraicIndependent.ne_zero (some i)
  have hind : AlgebraicIndependent k z :=
    hC.algebraicIndependent.comp some (Option.some_injective _)
  have hzB : ∀ i, z i ∈ B := fun i => mem_base i
  have h1 := baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  obtain ⟨cs, hcs⟩ := transcendentalLimit_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ := polynomialRepresentative_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  -- The coordinate over `B`.
  have hBmax : IsAlgebraicallyMaximalIn B W.valuation :=
    isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS hind hz
  have hCo : IsCoordinateOver W B L θ₀ :=
    isCoordinateOver_of_isCoordinate hC (transcendental_of_not_isGLB hC hBmax hoff hϖ0 hglb)
  -- The roots `y_i ^ (p ^ n) = z_i` and the field `K_E = B(y)`.
  obtain ⟨n, hn⟩ : ∃ n, n = g₀.natDegree + 1 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (z i) (pow_pos hp.pos n)
  obtain ⟨KE, hKE⟩ : ∃ KE : IntermediateField k Ω, B ⊔ adjoin k (Set.range y) = KE := ⟨_, rfl⟩
  have hBKE : B ≤ KE := hKE ▸ le_sup_left
  have hyKE : ∀ i, y i ∈ KE := fun i =>
    hKE ▸ (le_sup_right : adjoin k (Set.range y) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hTB : ∀ t ∈ Set.range y, t ^ p ^ n ∈ B := by
    rintro _ ⟨i, rfl⟩
    rw [hy i]
    exact hzB i
  have hKEpow : ∀ e ∈ KE, e ^ p ^ n ∈ B := fun e he => pow_mem_of_mem_sup hTB (hKE ▸ he)
  have hmax : IsAlgebraicallyMaximalIn KE W.valuation :=
    hKE ▸ rootFieldMaximal_holds p r k K Ω V W hS z L θ₀ θ hz hC hD n y hy
  let : Algebra B KE := (inclusion hBKE).toRingHom.toAlgebra
  let zB : Fin r → B := fun i => ⟨z i, hzB i⟩
  let yE : Fin r → KE := fun i => ⟨y i, hyKE i⟩
  have hyE : ∀ i, yE i ^ p ^ n = algebraMap B KE (zB i) := fun i => Subtype.ext (hy i)
  -- The graded `p`-bases of `B` and of `K_E` (Corollary 4.3.11 (1)).
  have hX : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) :=
    gradedPBasis_henselization rfl hz hz0 hind h1 (fun _ => rfl) _ fun _ _ => Iff.rfl
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hKbox : ∀ b : B, IsBoxSum (p ^ n) zB b := isBoxSum_of_gradedPBasis hX hx n
  have hEK : ∀ e : KE, ∃ b : B, e ^ p ^ n = algebraMap B KE b := fun e =>
    ⟨⟨_, hKEpow e e.2⟩, Subtype.ext rfl⟩
  have hvalKE : ∀ e ∈ KE, e ≠ 0 → ∃ m, W.valuation e = W.valuation (laurentMonomial y m) :=
    fun e he he0 => exists_valuation_eq_of_pow_mem hp.ne_zero hy h1 (hKEpow e he) he0
  have hyE0 : ∀ i, yE i ≠ 0 := fun i h0 => hz0 i (by
    rw [← hy i, show y i = 0 from congrArg Subtype.val h0, zero_pow (NeZero.ne _)])
  have hXE : GradedPBasis (W.valuation.comap (algebraMap KE Ω)) p
      fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ) :=
    gradedPBasis_radical hn1 hyE hEK hKbox (hasFreeValues_of_pow_eq_self hz hy) hyE0
      (fun s hs => hvalKE s s.2 fun h0 => hs (Subtype.ext h0)) _ fun _ _ => Iff.rfl
  -- The values and the residues of `K_E`.
  have hvalE : ∀ b ∈ B, b ≠ 0 → ∃ d ∈ KE, W.valuation b = W.valuation d ^ p ^ n := by
    intro b hb hb0
    obtain ⟨m, hm⟩ := h1 b hb hb0
    refine ⟨laurentMonomial y m, by
      rw [laurentMonomial]
      exact prod_mem fun i _ => zpow_mem (hyKE i) (m i), ?_⟩
    have e1 := laurentMonomial_pow_eq (RingHom.id Ω) (x := z) hy m
    rw [RingHom.id_apply] at e1
    rw [hm, ← map_pow]
    exact congrArg W.valuation e1.symm
  have hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ KE, W.valuation (e - d) < 1 := by
    intro e he
    obtain ⟨c, hc⟩ := T1TieValue.exists_valuation_sub_lt_one_of_isT1Setting hS he.le
    exact ⟨_, IntermediateField.algebraMap_mem _ c, hc⟩
  have hsep : ∀ c ∈ B, ∀ c' ∈ B, c ≠ 0 → c' ≠ 0 → ∀ a b : Fin r → Fin (p ^ n), a ≠ b →
      W.valuation (c * ∏ i, y i ^ (a i : ℕ)) ≠ W.valuation (c' * ∏ i, y i ^ (b i : ℕ)) := by
    intro c hc c' hc' hc0 hc0' a b hab
    obtain ⟨m, hm⟩ := h1 c hc hc0
    obtain ⟨m', hm'⟩ := h1 c' hc' hc0'
    exact valuation_mul_prod_ne hz hz0 (pow_ne_zero n hp.ne_zero) hy hm hm' hab
  -- The degree.
  have hdeg : g₀.natDegree < p ^ (n + 1) :=
    (by omega : g₀.natDegree < n + 1).trans (Nat.lt_pow_self hp.one_lt)
  exact exists_isFrobeniusDescent_of_roots hCo hD hzB hyKE hy hTB hBKE hKE.ge hX hXE hmax hvalE
    hres hsep hcs hs₀ hg₀ hdeg hϖ0 hglb

/-- **The rational case of Case 1 from the tie theorem** (Target T1). `Singularity.T2CaseOneRational.TieRational p r` implies `Singularity.T1CaseOne.CaseOneRational p r`. The Frobenius reduction is `frobeniusDescentRational_holds`. -/
theorem caseOneRational_of_tieRational (hT : TieRational.{u} p r) :
    T1CaseOne.CaseOneRational.{u} p r :=
  caseOneRational_of_frobeniusDescent (frobeniusDescentRational_holds p r) hT

/-- **The rational case of Case 1 from the tame base change** (Target T1). `Singularity.T2TieRational.TameRootChange p r` implies `Singularity.T1CaseOne.CaseOneRational p r`. The tie theorem comes from `Singularity.T2TieRational.tieRational_of_tameRootChange`. `TameRootChange p r` (Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook) is not proved here. -/
theorem caseOneRational_of_tameRootChange (h : TameRootChange.{u} p r) :
    T1CaseOne.CaseOneRational.{u} p r :=
  caseOneRational_of_tieRational (tieRational_of_tameRootChange h)

/-- **Target T1 from the tame base change.** For a prime `p`, the named hypothesis `Singularity.T2TieRational.TameRootChange p r` alone gives the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`). This is not a proof of Target T1, because `TameRootChange p r` is not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_tameRootChange (p r : ℕ) [Fact p.Prime]
    (h : TameRootChange.{u} p r) : LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_caseOneRational p r
    (caseOneRational_of_tameRootChange h)

end Main

end Singularity.T1RationalFrobenius
