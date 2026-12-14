/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2DominanceAtValue
import Singularity.Valuation.T2CaseOneRational
import Singularity.Valuation.T1OddPart
import Singularity.Valuation.T1DominanceInputs

/-!
# The tie theorem in the rational case off the values

This file is a step to Target T2 of the milestone HR2 (issue #580) and to Target T1 (issue #509). It reduces the named hypotheses `Singularity.T2CaseOneRational.UnionTieRational` and `Singularity.T2CaseOneRational.TieRational` of `Singularity/Valuation/T2CaseOneRational.lean` (Volume 9, Theorem 4.4.2 and Theorem 5.3.7 of the handbook, in the top form, off the values) to the tame base change of Step 0 (Lemma 4.3.1 and Lemma 4.3.4 of the handbook). All the other steps of the proof are proved here.

## The setting

Let `θ₀` be a coordinate of `L` over the base `B`, and let `L(θ)/L` be an Artin-Schreier defect step. In Target T2 the base is the union base `B = h(k(ψ(G)))` of `G' = n₀⁻¹G`. In Target T1 the base is `B = k(z)^h`. Let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be `ℓ = w(ϖ)`, and let it not be a value of `B`. Let `f ∈ B[X]` have `f(θ₀) = ℘(θ - c)` with `c ∈ L`, and write `β_j = w(f_j(θ₀))`. Let `1 < β_1 ℓ`, let `β_j ℓ^j ≤ β_1 ℓ` for each `j ≥ 1`, and let `J ≥ 2` have `β_J ℓ^J = β_1 ℓ`. The conclusion (`Singularity.IsTopTie`) is that `β_J` is the `p`-th power of a value of `B`.

## Main definitions

* `UnionTameRootChange p r`: the tame base change over the union base. Let `d > 0` be prime to `p`, and let `ψ'(u) ^ d = ψ(u)`. Then `θ₀` is a coordinate over the union base `B'` of `ψ'` of a field `L' ⊇ L`, `L'(θ)/L'` is a defect step, and the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B'` is still `w(ϖ)`. This is Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook. It is a named hypothesis.
* `TameRootChange p r`: the same statement over the T1 base, for the roots `y_i ^ d = z_i`. It is a named hypothesis.

## Main results

* `unionTieRational_of_unionTameRootChange`: `UnionTameRootChange p r` implies `Singularity.T2CaseOneRational.UnionTieRational p r`.
* `tieRational_of_tameRootChange`: `TameRootChange p r` implies `Singularity.T2CaseOneRational.TieRational p r`.
* `exists_root_hom`: a homomorphism `ψ : G → Ωˣ` from a torsion-free commutative group into the units of an algebraically closed field has a `d`-th root `ψ'` with `ψ'(u) ^ d = ψ(u)`. The proof uses Baer's criterion: the group `Ωˣ` is divisible.
* `exists_pow_of_tie`: Lemma 4.2.27 at a lower bound `ℓ` of the distance. The index `J` is a power `p ^ (e + 1)` of `p`.
* `eq_zpow_mul_zpow`: if `p` and `d` are coprime, then `γ = (γ ^ p) ^ a (γ ^ d) ^ b` for integers `a` and `b`. This is Lemma 4.3.3 of the handbook in the form that the proof uses.
* `exists_eq_pow_of_coprime`: the descent of Lemma 4.3.3 to a base `B`. If `γ ^ p` and `γ ^ d` are values of `B`, then `γ ^ p` is the `p`-th power of a value of `B`.
* `exists_map_of_le`: a polynomial over `B ≤ B'` read over `B'`, with the same values of its Hasse derivatives.

## The proof

The proof follows Step 0 of Theorem 4.4.2. The root base of `(n₀ d)⁻¹G` absorbs the base change, in the way the root base of `n₀⁻¹G` serves the tie theorem at a value (`Singularity.T2DominanceAtValue.dominanceAtValue_holds`).

1. The index. Lemma 4.2.27 (`exists_pow_of_tie`) gives `J = p ^ (e + 1)`, from Lemma A3.2 (`Singularity.IsTranscendentalPseudoLimit.endpointWeight_lt_of_not_dvd_choose`). Put `d = J - 1`. Then `d > 0`, and `d` is prime to `p`.
2. The order. The equation `β_J ℓ^J = β_1 ℓ` gives `ℓ^d = β_1 / β_J`. The elements `f_1(θ₀)` and `f_J(θ₀)` lie in `L`, and `L/B` is immediate, so `ℓ^d` is a value of `B`. Each value of `B` is the value of a monomial (`Singularity.T2DefectStep.exists_valuation_root_eq`), so `ℓ^d = w(ψ(u₀))`.
3. The root base. Let `ψ'(u) ^ d = ψ(u)` (`exists_root_hom`), so `ψ'(u) ^ (n₀ d) = φ(u)` and `n₀ d` is prime to `p`. Then `w(ψ'(u₀)) ^ d = ℓ ^ d`, so `ℓ = w(ψ'(u₀))` is the value of an element `y₀` of the union base `B'` of `ψ'`.
4. The tie at a value. The tame base change `UnionTameRootChange` gives the coordinate, the defect step and the greatest lower bound `w(y₀)` over `B'`. The tie theorem at a value over `B'` (`Singularity.T2DominanceAtValue.exists_valuation_eq_pow_of_tie`, with `not_root_of_oddPart` and `oddPart_rootBase` for `n₀ d`) gives `b' ∈ B'` with `β_J = w(b')^p`.
5. The descent (Lemma 4.3.3). Put `γ = w(b')`. Then `γ = w(ψ'(u))` for some `u`, so `γ^d = w(ψ(u))` is a value of `B`. Also `γ^p = β_J` is a value of `B`. Since `p` and `d` are coprime, `γ = (γ^p)^a (γ^d)^b` is a value of `B`.

The proof for Target T1 is the same with the roots `y_i ^ d = z_i`, the Laurent monomials in `y` (`Singularity.T1DominanceInputs.baseValues_holds`), and the tie theorem at a value of Target T1 (`Singularity.T1OddPart.tieValue_holds`).

## What is not proved

* `UnionTameRootChange` and `TameRootChange` are not proved here. They are the tame base change of Step 0 of Theorem 4.4.2: Lemma 4.3.1 (1) (a base change keeps the distance) and Lemma 4.3.4 (the base change keeps the coordinate and the defect step). The handbook states them for `K' = K(x^ϖ)`. Here the base change adjoins the `d`-th roots of all the monomials. The proofs of the handbook apply with the cosets of `G'` in `d⁻¹G'`, and the degree of the base change is a power of `d`, so it is prime to `p`. These statements are not the radical base change `K_E` of Lemma 4.3.1 (2).
* `Singularity.FrobeniusDescentRational` and `Singularity.UnionFrobeniusDescentRational` are not proved here.
* Targets T1 and T2 are not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.2 (Step 0), Lemmas 4.2.27, 4.3.1, 4.3.3 and 4.3.4, Lemma 4.4.11, and Theorem 5.3.7.
-/

open Polynomial hiding monomial
open IntermediateField

namespace Singularity.T2TieRational

open T1DescentAssembly T1DominanceAtValue T2Assembly T2Dominance T2DominanceAtValue T2CaseOneRational

universe u

/-! ### Roots of a homomorphism -/

section RootHom

/-- The units of an algebraically closed field are divisible. -/
@[instance_reducible] noncomputable def divisibleByUnits (Ω : Type*) [Field Ω] [IsAlgClosed Ω] :
    DivisibleBy (Additive Ωˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · have hm : 0 < m := by omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : Ωˣ) : Ω) hm
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hm.ne'] at hz
        exact (Additive.toMul x).ne_zero hz.symm
      refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, zpow_natCast]
      exact Units.ext (by simpa using hz)
    · have hm : 0 < m := by omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((Additive.toMul x)⁻¹ : Ωˣ) : Ω) hm
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hm.ne'] at hz
        exact (Additive.toMul x)⁻¹.ne_zero hz.symm
      refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
      exact Units.ext (by simpa using hz)

/-- **A root of a homomorphism** (Volume 9, Lemma 5.4.1, part 1, of the handbook, for the root of order `d`). Let `u ↦ u ^ d` be injective on the commutative group `G`, and let `Ω` be algebraically closed. Then each homomorphism `ψ : G → Ωˣ` has a root `ψ'` with `ψ'(u) ^ d = ψ(u)`. The group `Ωˣ` is divisible, so it is an injective `ℤ`-module (Baer's criterion), and `ψ` extends from the subgroup `G ^ d ≅ G` to `G`. -/
theorem exists_root_hom {G Ω : Type*} [CommGroup G] [Field Ω] [IsAlgClosed Ω] {d : ℕ}
    (hinj : Function.Injective fun u : G => u ^ d) (ψ : G →* Ωˣ) :
    ∃ ψ' : G →* Ωˣ, ∀ u, ψ' u ^ d = ψ u := by
  let := divisibleByUnits Ω
  let f : Additive G →+ Additive G := d • AddMonoidHom.id _
  have hf : Function.Injective f := fun a b h => by
    apply Additive.toMul.injective
    apply hinj
    simpa [f] using congrArg Additive.toMul h
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom f hf
    ψ.toAdditive
  refine ⟨AddMonoidHom.toMultiplicative h, fun u => ?_⟩
  have := DFunLike.congr_fun hh (Additive.ofMul u)
  simp [f] at this
  have h2 := congrArg Additive.toMul this
  rw [toMul_nsmul, toMul_ofMul] at h2
  exact h2

/-- Equal `d`-th powers in a linearly ordered group with zero are equal, for `d ≠ 0`. -/
theorem eq_of_pow_eq_pow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {a b : Γ₀} {d : ℕ}
    (hd : d ≠ 0) (h : a ^ d = b ^ d) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (pow_lt_pow_left₀ hlt zero_le hd).ne
  · exact heq
  · exact absurd h (pow_lt_pow_left₀ hgt zero_le hd).ne'

/-- The map `u ↦ u ^ d` is injective on the value group of a valuation ring, for `d ≠ 0`. -/
theorem pow_injective_units {K : Type*} [Field K] (V : ValuationSubring K) {d : ℕ} (hd : d ≠ 0) :
    Function.Injective fun u : V.ValueGroupˣ => u ^ d := fun u v h =>
  Units.ext (eq_of_pow_eq_pow hd (by simpa using congrArg Units.val h))

/-- **The tame index keeps `p`-divisibility, in Bezout form** (Volume 9, Lemma 4.3.3 of the handbook). If `p` and `d` are coprime and `γ ≠ 0`, then `γ = (γ ^ p) ^ a (γ ^ d) ^ b` with the Bezout coefficients `a` and `b` of `p` and `d`. -/
theorem eq_zpow_mul_zpow {G₀ : Type*} [CommGroupWithZero G₀] {γ : G₀} (hγ : γ ≠ 0) {p d : ℕ}
    (hpd : p.Coprime d) : γ = (γ ^ p) ^ Nat.gcdA p d * (γ ^ d) ^ Nat.gcdB p d := by
  have h := Nat.gcd_eq_gcd_ab p d
  rw [show Nat.gcd p d = 1 from hpd, Nat.cast_one] at h
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hγ, ← h, zpow_one]

/-- A power `p ^ (e + 1)` minus one is prime to `p`. -/
theorem coprime_pow_sub_one {p : ℕ} (hp : p.Prime) (e : ℕ) : (p ^ (e + 1) - 1).Coprime p := by
  refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
  have h1 : p ∣ p ^ (e + 1) := dvd_pow_self p (Nat.succ_ne_zero e)
  have hpos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  have h2 := Nat.dvd_sub h1 h
  rw [show p ^ (e + 1) - (p ^ (e + 1) - 1) = 1 by omega] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

end RootHom

/-! ### The index of a tie -/

section Index

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω} {t : Ω}
  {ℓ : W.ValueGroup}

/-- **Lemma 4.2.27 at a lower bound of the distance.** Let `t` be a limit of a pseudo Cauchy sequence of transcendental type in `K`, and let `ℓ ≠ 0` be at most each value `w(t - a)` with `a ∈ K`. Let the weights `β_j ℓ^j` of `g ∈ K[X]` with `j ≥ 1` be at most the weight `β_1 ℓ`, let `J ≥ 2` have `β_J ℓ^J = β_1 ℓ`, and let `β_J ≠ 0`. Then `J = p ^ (e + 1)` for some `e`. If `J` is not a power of `p`, then `p ∤ C(J, p ^ e)` for some `p ^ e < J` (Lucas), and Lemma A3.2 gives a weight of `p ^ e` larger than the weight of `J`. -/
theorem exists_pow_of_tie {p : ℕ} [CharP K p] (hp : p.Prime) {c : ℕ → K}
    (hT : IsTranscendentalPseudoLimit W c t) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K Ω a)) (g : K[X]) {J : ℕ} (hJ : 2 ≤ J)
    (hle : ∀ j, 1 ≤ j → W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j ≤
      W.valuation (aeval t (hasseDeriv 1 g)) * ℓ)
    (heq : W.valuation (aeval t (hasseDeriv J g)) * ℓ ^ J =
      W.valuation (aeval t (hasseDeriv 1 g)) * ℓ)
    (hJ0 : W.valuation (aeval t (hasseDeriv J g)) ≠ 0) :
    ∃ e, J = p ^ (e + 1) := by
  by_contra hne
  have hpow : ¬ ∃ a, J = p ^ a := by
    rintro ⟨a, ha⟩
    cases a with
    | zero => rw [pow_zero] at ha; omega
    | succ e => exact hne ⟨e, ha⟩
  obtain ⟨e, he, hd⟩ := exists_pow_lt_not_dvd_choose hp (by omega) hpow
  have hJne : hasseDeriv J g ≠ 0 := fun h0 => hJ0 (by rw [h0, map_zero, map_zero])
  have h := hT.endpointWeight_lt_of_not_dvd_choose hp hℓ0 hℓ g he hd hJne
  rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, heq] at h
  have h2 := hle (p ^ e) (Nat.one_le_pow _ _ hp.pos)
  exact absurd (h.trans_le h2) (lt_irrefl _)

/-- The tie `β_J ℓ^(d + 1) = β_1 ℓ` gives `β_J ℓ^d = β_1`, for `ℓ ≠ 0`. -/
theorem mul_pow_eq_of_tie {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {a b ℓ : Γ₀}
    (hℓ0 : ℓ ≠ 0) {d : ℕ} (h : a * ℓ ^ (d + 1) = b * ℓ) : a * ℓ ^ d = b := by
  rw [pow_succ, ← mul_assoc] at h
  exact mul_right_cancel₀ hℓ0 h

end Index

/-! ### Two steps over a subfield -/

section Base

/-- A polynomial over a field `B ≤ B'` is a polynomial over `B'` with the same values and the same values of its Hasse derivatives at each point. -/
theorem exists_map_of_le {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {B B' : IntermediateField k Ω} (h : B ≤ B') (f : B[X]) (t : Ω) :
    ∃ f' : B'[X], (∀ j, aeval t (hasseDeriv j f') = aeval t (hasseDeriv j f)) ∧
      aeval t f' = aeval t f := by
  have hc : (algebraMap B' Ω).comp (inclusion h).toRingHom = algebraMap B Ω :=
    RingHom.ext fun _ => rfl
  refine ⟨f.map (inclusion h).toRingHom, fun j => ?_, ?_⟩
  · rw [hasseDeriv_map, aeval_def, aeval_def, eval₂_map, hc]
  · rw [aeval_def, aeval_def, eval₂_map, hc]

/-- **The descent to the base** (Volume 9, Lemma 4.3.3 of the handbook). Let `p` and `d` be coprime, let `γ = w(b') ≠ 0`, and let `γ ^ p` and `γ ^ d` be the values of `b_J` and `m` in `B`. If `β = γ ^ p`, then `β` is the `p`-th power of a value of `B`. -/
theorem exists_eq_pow_of_coprime {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {W : ValuationSubring Ω} {B : IntermediateField k Ω} {p d : ℕ} (hpd : p.Coprime d)
    {β : W.ValueGroup} {b' bJ m : Ω} (hb'0 : W.valuation b' ≠ 0) (hbJ : bJ ∈ B) (hm : m ∈ B)
    (hp : W.valuation b' ^ p = W.valuation bJ) (hd : W.valuation b' ^ d = W.valuation m)
    (hβ : β = W.valuation b' ^ p) : ∃ y : B, β = W.valuation (algebraMap B Ω y) ^ p := by
  refine ⟨⟨_, mul_mem (zpow_mem hbJ (Nat.gcdA p d)) (zpow_mem hm (Nat.gcdB p d))⟩, ?_⟩
  change β = W.valuation (bJ ^ Nat.gcdA p d * m ^ Nat.gcdB p d) ^ p
  rw [map_mul, map_zpow₀, map_zpow₀, ← hp, ← hd, ← eq_zpow_mul_zpow hb'0 hpd]
  exact hβ

end Base

/-! ### The named hypotheses -/

section Hypotheses

/-- **The tame base change over the union base** (Volume 9, Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook, for the root base of `(n₀ d)⁻¹G`). In the setting of `Singularity.T2CaseOneRational.UnionTieRational`, let `d > 0` be prime to `p`, and let `ψ'(u) ^ d = ψ(u)` for each `u`. Then there is a field `L' ⊇ L` such that `θ₀` is a coordinate of `L'` over the union base `B'` of `ψ'`, `L'(θ)/L'` is a defect step, and the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B'` is still `w(ϖ)`. This is a named hypothesis. `Singularity.T2TameRootChange.unionTameRootChange_holds` proves it. -/
def UnionTameRootChange (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ → ∀ ϖ : Ω, ϖ ≠ 0 →
        IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
          (W.valuation ϖ) →
        ∀ d : ℕ, 0 < d → d.Coprime p → ∀ ψ' : V.ValueGroupˣ →* Ωˣ,
          (∀ u, (ψ' u : Ω) ^ d = ψ u) →
          ∃ L' : IntermediateField k Ω, L ≤ L' ∧ IsCoordinateOver W (unionBase k W ψ') L' θ₀ ∧
            IsDefectStep p k W L' θ ∧
            IsGLB (Set.range fun b : unionBase k W ψ' => W.valuation (θ₀ - algebraMap _ Ω b))
              (W.valuation ϖ)

/-- **The tame base change over the T1 base** (Volume 9, Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook, for the roots `y_i = z_i ^ (1 / d)`). In the setting of `Singularity.T2CaseOneRational.TieRational`, let `d > 0` be prime to `p`, and let `y_i ^ d = z_i` for each `i`. Then there is a field `L' ⊇ L` such that `θ₀` is a coordinate of `L'` over `k(y)^h`, `L'(θ)/L'` is a defect step, and the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ k(y)^h` is still `w(ϖ)`. This is a named hypothesis. `Singularity.T2TameRootChange.tameRootChange_holds` proves it. -/
def TameRootChange (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
          ∀ d : ℕ, 0 < d → d.Coprime p → ∀ y : Fin r → Ω, (∀ i, y i ^ d = z i) →
            ∃ L' : IntermediateField k Ω, L ≤ L' ∧ IsCoordinate k W y L' θ₀ ∧
              IsDefectStep p k W L' θ ∧
              IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range y)) =>
                W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ)

end Hypotheses

/-! ### The tie theorem in the rational case -/

section Main

variable {p r : ℕ}

/-- **The tie theorem in the rational case for Target T2** (Volume 9, Theorem 5.3.7 of the handbook, in the top form, with Step 0 of Theorem 4.4.2). `UnionTameRootChange p r` implies `Singularity.T2CaseOneRational.UnionTieRational p r`. The root base of `(n₀ d)⁻¹G` with `d = J - 1` makes the distance a value, and the tie theorem at a value over it gives the conclusion. Lemma 4.3.3 brings the value back to `B`. -/
theorem unionTieRational_of_unionTameRootChange (h : UnionTameRootChange.{u} p r) :
    UnionTieRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD _
    ϖ hϖ0 hglb c hc f hf J hJ h1 hle heq _
  classical
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP (unionBase k W ψ) p :=
    charP_of_injective_algebraMap (algebraMap k (unionBase k W ψ)).injective p
  have hℓ0 : W.valuation ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 hϖ0
  have hβ1 : W.valuation (aeval θ₀ (hasseDeriv 1 f)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact absurd h1 (not_lt.2 zero_le)
  have hβJ : W.valuation (aeval θ₀ (hasseDeriv J f)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, eq_comm, mul_eq_zero] at heq
    exact heq.elim hβ1 hℓ0
  -- The base `B` and a pseudo Cauchy sequence.
  have h1ψ : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have hM := T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1ψ
  have := T2UnionMaximal.mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  obtain ⟨cs, hcs⟩ := exists_isTranscendentalPseudoLimit hC hM
  -- Step 1: the index `J = p ^ (e + 1)`.
  obtain ⟨e, he⟩ := exists_pow_of_tie hp hcs hℓ0 (fun a => hglb.1 ⟨a, rfl⟩) f hJ hle heq hβJ
  obtain ⟨d, hd_def⟩ : ∃ d, d = p ^ (e + 1) - 1 := ⟨_, rfl⟩
  have hJd : J = d + 1 := by
    have : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    omega
  have hd0 : 0 < d := by omega
  have hdp : d.Coprime p := hd_def ▸ coprime_pow_sub_one hp e
  -- Step 2: `ℓ ^ d` is a value of `B`.
  have hℓd : W.valuation (aeval θ₀ (hasseDeriv J f)) * W.valuation ϖ ^ d =
      W.valuation (aeval θ₀ (hasseDeriv 1 f)) :=
    mul_pow_eq_of_tie hℓ0 (by rw [← hJd]; exact heq)
  obtain ⟨b1, hb1, hb1v⟩ := hC.value _ (T2DefectStep.aeval_mem_of_isCoordinateOver hC _)
    ((Valuation.ne_zero_iff _).1 hβ1)
  obtain ⟨bJ, hbJ, hbJv⟩ := hC.value _ (T2DefectStep.aeval_mem_of_isCoordinateOver hC _)
    ((Valuation.ne_zero_iff _).1 hβJ)
  have hbJ0 : W.valuation bJ ≠ 0 := hbJv ▸ hβJ
  have hℓdv : W.valuation ϖ ^ d = W.valuation (b1 / bJ) := by
    rw [map_div₀, ← hb1v, ← hbJv, eq_div_iff hβJ, mul_comm]
    exact hℓd
  have hq0 : b1 / bJ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hℓdv
    exact pow_ne_zero d hℓ0 hℓdv
  obtain ⟨u₀, hu₀⟩ := T2DefectStep.exists_valuation_root_eq g hS h1ψ
    (div_mem hb1 hbJ) hq0
  -- Step 3: the root base of `(n₀ d)⁻¹G`.
  obtain ⟨ψ', hψ'u⟩ := exists_root_hom (pow_injective_units V hd0.ne') ψ
  have hψ' : ∀ u, (ψ' u : Ω) ^ d = ψ u := fun u => by
    rw [← Units.val_pow_eq_pow_val, hψ'u]
  have hψ'φ : ∀ u, ψ' u ^ (n₀ * d) = φ u := fun u => by
    rw [mul_comm, pow_mul, hψ'u, hψ]
  have hy₀ℓ : W.valuation (ψ' u₀ : Ω) = W.valuation ϖ := by
    refine eq_of_pow_eq_pow hd0.ne' ?_
    rw [← map_pow, hψ', hu₀, hℓdv]
  -- Step 4: the tie at a value over the root base.
  obtain ⟨L', hLL', hC', hD', hglb'⟩ :=
    h k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD ϖ hϖ0 hglb d hd0 hdp ψ' hψ'
  have hBB' : unionBase k W ψ ≤ unionBase k W ψ' := unionBase_le_of_pow hψ'
  have h1ψ' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ'φ hu
  have hM' := T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1ψ'
  obtain ⟨cs', hcs'⟩ := exists_isTranscendentalPseudoLimit hC' hM'
  have hobs' := oddPart_rootBase hS hd hφ (Nat.mul_pos hn₀ hd0) (Nat.Coprime.mul_left hcop hdp) hψ'φ
    (T2Perturbation.IsCoordinateOver.base_le hC') hC'.value
  obtain ⟨f', hf'j, hf'0⟩ := exists_map_of_le hBB' f θ₀
  have hf' : aeval θ₀ f' = (θ ^ p - θ) - (c ^ p - c) := by
    rw [hf'0, hf, sub_pow_char]
    ring
  have hglb'' : IsGLB (Set.range fun b : unionBase k W ψ' => W.valuation (θ₀ - algebraMap _ Ω b))
      (W.valuation (ψ' u₀ : Ω)) := hy₀ℓ ▸ hglb'
  have hy₀0 : (ψ' u₀ : Ω) ≠ 0 := Units.ne_zero _
  have hle' : ∀ j, 1 ≤ j →
      W.valuation (aeval θ₀ (hasseDeriv j f')) * W.valuation (ψ' u₀ : Ω) ^ j ≤
        W.valuation (aeval θ₀ (hasseDeriv 1 f')) * W.valuation (ψ' u₀ : Ω) := fun j hj => by
    rw [hf'j, hf'j, hy₀ℓ]
    exact hle j hj
  have heq' : W.valuation (aeval θ₀ (hasseDeriv J f')) * W.valuation (ψ' u₀ : Ω) ^ J =
      W.valuation (aeval θ₀ (hasseDeriv 1 f')) * W.valuation (ψ' u₀ : Ω) := by
    rw [hf'j, hf'j, hy₀ℓ]
    exact heq
  obtain ⟨b', hb', hb'v⟩ := exists_valuation_eq_pow_of_tie hS hC' hD' hcs'
    (mem_unionBase ψ' u₀) hy₀0 hglb''
    (fun m hm hμ hnp e' he' A hA X hX => not_root_of_oddPart hS hC' hD' hM' hcs' hobs' hy₀0
      hglb'' (hLL' hc) hf' hle' hm hμ hnp he' hA hX) hJ hle' heq'
  rw [hf'j] at hb'v
  -- Step 5: the descent to `B` (Lemma 4.3.3).
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.ne_zero] at hb'v
    exact hβJ hb'v
  obtain ⟨u, hu⟩ := T2DefectStep.exists_valuation_root_eq g hS h1ψ' hb' hb'0
  have hγd : W.valuation b' ^ d = W.valuation (ψ u : Ω) := by
    rw [← hu, ← map_pow, hψ']
  have hγp : W.valuation b' ^ p = W.valuation bJ := hb'v.symm.trans hbJv
  have hγ0 : W.valuation b' ≠ 0 := (Valuation.ne_zero_iff _).2 hb'0
  exact exists_eq_pow_of_coprime hdp.symm hγ0 hbJ (mem_unionBase ψ u) hγp hγd hb'v

/-- **The tie theorem in the rational case for Target T1** (Volume 9, Theorem 4.4.2 of the handbook, in the top form, with Step 0). `TameRootChange p r` implies `Singularity.T2CaseOneRational.TieRational p r`. The proof is the proof of `unionTieRational_of_unionTameRootChange` with the roots `y_i ^ d = z_i` and the tie theorem at a value of Target T1 (`Singularity.T1OddPart.tieValue_holds`). -/
theorem tieRational_of_tameRootChange (h : TameRootChange.{u} p r) : TieRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD _ ϖ hϖ0 hglb c hc f hf
    J hJ h1 hle heq _
  classical
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP (henselization W.valuation (adjoin k (Set.range z))) p :=
    charP_of_injective_algebraMap
      (algebraMap k (henselization W.valuation (adjoin k (Set.range z)))).injective p
  have hℓ0 : W.valuation ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 hϖ0
  have hβ1 : W.valuation (aeval θ₀ (hasseDeriv 1 f)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact absurd h1 (not_lt.2 zero_le)
  have hβJ : W.valuation (aeval θ₀ (hasseDeriv J f)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, eq_comm, mul_eq_zero] at heq
    exact heq.elim hβ1 hℓ0
  have hBL := T1DefectStep.base_le_of_isCoordinate hC
  have hmemL : ∀ j, aeval θ₀ (hasseDeriv j f) ∈ L := fun j =>
    aeval_mem (fun b => hBL b.2) hC.mem _
  obtain ⟨cs, hcs⟩ := T1DominanceInputs.transcendentalLimit_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  -- Step 1: the index `J = p ^ (e + 1)`.
  obtain ⟨e, he⟩ := exists_pow_of_tie hp hcs hℓ0 (fun a => hglb.1 ⟨a, rfl⟩) f hJ hle heq hβJ
  obtain ⟨d, hd_def⟩ : ∃ d, d = p ^ (e + 1) - 1 := ⟨_, rfl⟩
  have hJd : J = d + 1 := by
    have : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    omega
  have hd0 : 0 < d := by omega
  have hdp : d.Coprime p := hd_def ▸ coprime_pow_sub_one hp e
  -- Step 2: `ℓ ^ d` is the value of a quotient of Laurent monomials in `z`.
  have hℓd : W.valuation (aeval θ₀ (hasseDeriv J f)) * W.valuation ϖ ^ d =
      W.valuation (aeval θ₀ (hasseDeriv 1 f)) :=
    mul_pow_eq_of_tie hℓ0 (by rw [← hJd]; exact heq)
  obtain ⟨b1, hb1, hb1v⟩ := hC.value _ (hmemL 1) ((Valuation.ne_zero_iff _).1 hβ1)
  obtain ⟨bJ, hbJ, hbJv⟩ := hC.value _ (hmemL J) ((Valuation.ne_zero_iff _).1 hβJ)
  have hb10 : b1 ≠ 0 := (Valuation.ne_zero_iff _).1 (hb1v ▸ hβ1)
  have hbJ0 : bJ ≠ 0 := (Valuation.ne_zero_iff _).1 (hbJv ▸ hβJ)
  obtain ⟨m1, hm1⟩ :=
    T1DominanceInputs.baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD b1 hb1 hb10
  obtain ⟨mJ, hmJ⟩ :=
    T1DominanceInputs.baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD bJ hbJ hbJ0
  -- Step 3: the roots `y_i ^ d = z_i`.
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (z i) hd0
  have hyfree : HasFreeValues W y := hasFreeValues_of_pow_eq_self hz hy
  have hyz : ∀ m, laurentMonomial y m ^ d = laurentMonomial z m := fun m => by
    simpa using laurentMonomial_pow_eq (RingHom.id Ω) hy m
  obtain ⟨y₀, hy₀_def⟩ : ∃ y₀, y₀ = laurentMonomial y m1 / laurentMonomial y mJ := ⟨_, rfl⟩
  have hy₀ℓ : W.valuation y₀ = W.valuation ϖ := by
    refine eq_of_pow_eq_pow hd0.ne' ?_
    rw [← map_pow, hy₀_def, div_pow, hyz, hyz, map_div₀, ← hm1, ← hmJ, ← hb1v, ← hbJv,
      div_eq_iff hβJ]
    exact hℓd.symm.trans (mul_comm _ _)
  have hlaurent : ∀ m, laurentMonomial y m ∈ henselization W.valuation (adjoin k (Set.range y)) :=
    fun m => T1OddPart.laurentMonomial_mem (fun i =>
      (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k (Set.range y) ⟨i, rfl⟩)) _
  have hy₀B : y₀ ∈ henselization W.valuation (adjoin k (Set.range y)) :=
    hy₀_def ▸ div_mem (hlaurent m1) (hlaurent mJ)
  have hy₀0 : y₀ ≠ 0 := (Valuation.ne_zero_iff _).1 (hy₀ℓ ▸ hℓ0)
  -- Step 4: the tie at a value over `k(y)^h`.
  obtain ⟨L', hLL', hC', hD', hglb'⟩ :=
    h k K Ω V W hS z L θ₀ θ hz hC hD ϖ hϖ0 hglb d hd0 hdp y hy
  have hBB' : henselization W.valuation (adjoin k (Set.range z)) ≤
      henselization W.valuation (adjoin k (Set.range y)) := by
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      (isHenselizationIn_henselization W.valuation _).isHenselianIn ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← hy i]
    exact (isHenselizationIn_henselization W.valuation _).le
      (pow_mem (subset_adjoin k (Set.range y) ⟨i, rfl⟩) d)
  obtain ⟨f', hf'j, hf'0⟩ := exists_map_of_le hBB' f θ₀
  have hf' : aeval θ₀ f' = (θ ^ p - θ) - (c ^ p - c) := by
    rw [hf'0, hf, sub_pow_char]
    ring
  have hglb'' : IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range y)) =>
      W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀) := hy₀ℓ ▸ hglb'
  obtain ⟨b', hb', hb'v⟩ := T1OddPart.tieValue_holds p r k K Ω V W hS y L' θ₀ θ hyfree hC' hD'
    y₀ hy₀B hy₀0 hglb'' c (hLL' hc) f' hf' J hJ
    (fun j hj => by
      rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, hf'j, hf'j, hy₀ℓ, pow_one]
      exact hle j hj)
    (by
      rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, hf'j, hf'j, hy₀ℓ, pow_one]
      exact heq)
  rw [hf'j] at hb'v
  -- Step 5: the descent to `k(z)^h` (Lemma 4.3.3).
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.ne_zero] at hb'v
    exact hβJ hb'v
  obtain ⟨m, hm⟩ :=
    T1DominanceInputs.baseValues_holds p r k K Ω V W hS y L' θ₀ θ hyfree hC' hD' b' hb' hb'0
  have hγd : W.valuation b' ^ d = W.valuation (laurentMonomial z m) := by
    rw [hm, ← map_pow, hyz]
  have hγp : W.valuation b' ^ p = W.valuation bJ := hb'v.symm.trans hbJv
  have hγ0 : W.valuation b' ≠ 0 := (Valuation.ne_zero_iff _).2 hb'0
  have hzm : laurentMonomial z m ∈ henselization W.valuation (adjoin k (Set.range z)) :=
    T1OddPart.laurentMonomial_mem (fun i =>
      (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k (Set.range z) ⟨i, rfl⟩)) _
  exact exists_eq_pow_of_coprime hdp.symm hγ0 hbJ hzm hγp hγd hb'v

end Main

end Singularity.T2TieRational
