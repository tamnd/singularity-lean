/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2DefectStep
import Singularity.Valuation.T1SubCaseTwoB

/-!
# Case 2 of the dominant index theorem over the union base for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580, item B6). It proves the named hypothesis `Singularity.T2DefectStep.CaseTwoOffValue` of `Singularity/Valuation/T2DefectStep.lean`. This is Case 2 of the dominant index theorem over a union base (Volume 9, Theorem 5.3.8 of the handbook, the proof, Case 2 with Sub-cases 2a and 2b), over the union base `B = h(k(ψ(G)))` of `G' = n₀⁻¹G`, where `ψ(u) ^ n₀ = φ(u)`. The file also proves the graded `p`-basis of the union base (Lemma 4.2.18 for the base `B`) and the inputs of the tie theorem over `B` (Theorem 5.7.15, part 1, and Theorem 5.7.9, Step 2). The hypotheses `DominanceAtValue` and `CaseOneDichotomy` stay open.

## Main results

* `gradedPBasis_unionBase`: the monomials `ψ(∑ a_i g_i)` with `0 ≤ a_i < p` are a graded `p`-basis of the union base of `ψ`, for each map `ψ` that takes the value `1` only at `1`.
* `exists_isTranscendentalPseudoLimit`: a coordinate over an algebraically maximal base is a limit of a pseudo Cauchy sequence of transcendental type in the base, when the value group is archimedean.
* `false_of_le_one`: Case 2 off the values over each algebraically maximal base with a graded `p`-basis, from Sub-case 2b for the instance. This is the proof of `Singularity.T1DominanceOffCases.false_of_le_one` with a general graded `p`-basis.
* `exists_valuation_eq_pow_of_top`: Sub-case 2b over the union base of `ψ`, from `Singularity.T1SubCaseTwoB.exists_valuation_eq_pow`.
* `caseTwoOffValue_holds`: the hypothesis `CaseTwoOffValue p r` holds.
* `dominanceOffValue_of_caseOne`: `CaseOneDichotomy p r` gives `DominanceOffValue p r`.
* `defectStep_of_caseOne_of_dominanceAtValue`: `DominanceAtValue p r` and `CaseOneDichotomy p r` give `Singularity.T2Assembly.DefectStep p r`.
* `tieOddDistance_rootBase`, `tieOddPartObstruction_rootBase`: `Singularity.TieOddDistance` and `Singularity.TieOddPartObstruction` over the union base of `ψ`.

## The proof

The proof of Case 2 follows the proof of Target T1 in `Singularity/Valuation/T1DominanceOffCases.lean` and `Singularity/Valuation/T1SubCaseTwoB.lean`, with these changes.

* The graded `p`-basis. Over `k(z)^h` the monomials `z^a` are a graded `p`-basis by the algebraic independence of `z`. Over the union base we use the decomposition `u = ∑ d_i g_i + p w` in `G` (`exists_eq_sum_nsmul_add_nsmul`). It holds because `G / ⟨g⟩` has no `p`-torsion (the union base pair of Lemma 5.4.1). So each monomial `ψ(u)` is `ψ(w) ^ p ∏ ψ(g_i) ^ d_i`. The sums `∑ b_a ^ p ψ(g)^a` form a subfield (`powSumSubfield`). It contains `k`, the monomials and the `p`-th powers, so it contains `B`, because `B` is separable algebraic over `k(ψ(G))`. The values `g_i` are independent modulo `p`, so the values of the basis lie in different classes.
* The maximality. The union base of `ψ` is algebraically maximal by `Singularity.T2DefectStep.rootBaseMaximal_holds`.
* Sub-case 2b. `Singularity.T1SubCaseTwoB.exists_valuation_eq_pow` is stated for a general map `φ : G →* Ωˣ`. We apply it to `ψ`. Its hypothesis on `p`-th powers in `G` is `dvd_of_pow_eq_pow`, which holds in each group with unique roots.

## The tame base change of Step 0

Step 0 of Theorem 5.7.9 changes the base to `G_λ = G' + ℤλ`, where `λ` is the distance of `θ₀` to `B`. In `DominanceAtValue` the distance is the value of some `y₀ ∈ B`, so `λ ∈ G'`, `G_λ = G'` and the base does not change. So the root base absorbs Step 0 in this case, and `tieOddDistance_rootBase` and `tieOddPartObstruction_rootBase` hold over the base of `DominanceAtValue` with no base change. The hypotheses of `Singularity.T2TieOddDistance.tieOddDistance_of_dense` hold for `ψ`: the value group is archimedean, the nonzero elements of `k` have the value `1`, the map `u ↦ w(ψ(u))` is injective (`injective_valuation_root`) and `k` is algebraically closed. In `CaseOneDichotomy` the distance is not a value of `B`. A tie there gives `(J - 1)λ ∈ G'` with `J = p ^ e`, so the order `d` of `λ` modulo `G'` is prime to `p` but can be larger than `1`. The fixed root `ψ` does not absorb this base change.

## What is not proved

* `DominanceAtValue` (Theorem 5.3.8 for `λ ∈ G'`, kernel 13 in Target T1) is not proved here. The Target T1 proof (`Singularity/Valuation/T1DominanceAtValue.lean`, `Singularity/Valuation/T1TieValue.lean`, `Singularity/Valuation/T1TieRootObstruction.lean`, `Singularity/Valuation/T1OddPart.lean`) uses the Laurent monomials of `k(z)` with free values in the radical grading of `L(θ, y)` with `y_i ^ (p ^ n) = z_i`. Over the union base we can take as the field of roots the union base of the map `u ↦ ψ(u) ^ (1 / p ^ n)`. This is a map of groups, because the Frobenius map of `Ω` is bijective. `gradedPBasis_unionBase` and `Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one` apply to it. The radical grading of `L(θ, y)`, the tie value (Theorem 5.3.7 from `TieOddPartObstruction`) and the application of kernel 13 are not ported.
* `CaseOneDichotomy` is not proved here.
* Target T2 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Theorem 5.3.8, Theorem 5.3.7, Theorem 5.7.9, Theorem 5.7.15, Lemma 5.4.1, Proposition 5.4.9, Lemma 4.2.18 and Theorem 4.4.4 (the model for Target T1).
-/

open Polynomial hiding monomial
open IntermediateField

namespace Singularity.T2Dominance

open T1DescentAssembly T2Assembly T2UnionMaximal

universe u

/-! ### The sums of `p`-th powers times monomials -/

section PowSum

variable {R σ : Type*} [Field R] [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] [CharP R p]

omit [CharP R p] in
/-- The element `1` is a sum `∑ a, b a ^ p * t^a` over the monomials `t^a` with `0 ≤ a_i < p`. -/
theorem isPowSum_one (t : σ → R) :
    IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) 1 := by
  simpa using isPowSum_prod_pow (p := p) t 0

/-- The sums `∑ a, b a ^ p * t^a` are closed under multiplication. -/
theorem isPowSum_mul (t : σ → R) {z z' : R}
    (hz : IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) z)
    (hz' : IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) z') :
    IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) (z * z') := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨b', rfl⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine isPowSum_sum _ _ fun a _ => isPowSum_sum _ _ fun a' _ => ?_
  have h : b a ^ p * (∏ i, t i ^ (a i : ℕ)) * (b' a' ^ p * ∏ i, t i ^ (a' i : ℕ)) =
      (b a * b' a') ^ p * ∏ i, t i ^ ((a i : ℕ) + (a' i : ℕ)) := by
    simp only [mul_pow, pow_add, Finset.prod_mul_distrib]
    ring
  rw [h]
  exact IsPowSum.pow_mul _ (isPowSum_prod_pow t fun i => (a i : ℕ) + (a' i : ℕ))

/-- The sums `∑ a, b a ^ p * t^a` are closed under powers. -/
theorem isPowSum_pow (t : σ → R) {z : R}
    (hz : IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) z) (n : ℕ) :
    IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) (z ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isPowSum_one t
  | succ n ih =>
    rw [pow_succ]
    exact isPowSum_mul t ih hz

variable (p) in
/-- **The subfield of the sums `∑ a, b a ^ p * t^a`** over the monomials `t^a` with `0 ≤ a_i < p`. In characteristic `p` these sums form a subfield. -/
def powSumSubfield (t : σ → R) : Subfield R where
  carrier := {z | IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) z}
  mul_mem' ha hb := isPowSum_mul t ha hb
  one_mem' := isPowSum_one t
  add_mem' ha hb := IsPowSum.add ha hb
  zero_mem' := isPowSum_zero (Fact.out : p.Prime).ne_zero
  neg_mem' {z} hz := by
    have h := IsPowSum.pow_mul (-1) hz
    rwa [neg_one_pow_char, neg_one_mul] at h
  inv_mem' z hz := by
    by_cases h0 : z = 0
    · rw [h0, inv_zero]
      exact isPowSum_zero (Fact.out : p.Prime).ne_zero
    · obtain ⟨m, hm⟩ : ∃ m, p = m + 1 :=
        ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
      have h := IsPowSum.pow_mul z⁻¹ (isPowSum_pow t hz m)
      have he : z⁻¹ = z⁻¹ ^ p * z ^ m := by
        rw [hm, pow_succ, mul_comm (z⁻¹ ^ m) z⁻¹, mul_assoc, ← mul_pow, inv_mul_cancel₀ h0,
          one_pow, mul_one]
      change IsPowSum p _ z⁻¹
      rw [he]
      exact h

theorem mem_powSumSubfield {t : σ → R} {z : R} :
    z ∈ powSumSubfield p t ↔ IsPowSum p (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) z :=
  Iff.rfl

end PowSum

/-! ### A decomposition in the value group -/

section Lattice

variable {A ι : Type*} [AddCommGroup A] [Fintype ι]

/-- **A decomposition modulo `p`.** Let each element `a` have a multiple `N a` with `N` prime to `p` in the lattice of `g`. Then `a = ∑ i, d_i g_i + p w` with `d_i ∈ ℕ`. -/
theorem exists_eq_sum_nsmul_add_nsmul {p : ℕ} (hp : p.Prime) {g : ι → A}
    (hg : PrimeToPDenominators p (UnionBase.lattice g) ⊤) (a : A) :
    ∃ (d : ι → ℕ) (w : A), a = ∑ i, d i • g i + p • w := by
  obtain ⟨N, hN, hNa⟩ := hg a (AddSubgroup.mem_top a)
  obtain ⟨c, hc⟩ := UnionBase.mem_lattice_iff.1 hNa
  obtain ⟨M, -, hM⟩ := Nat.exists_mul_mod_eq_one_of_coprime hN hp.one_lt
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hNM : (N : ℤ) * M = p * ((N * M / p : ℕ) : ℤ) + 1 := by
    have h := Nat.div_add_mod (N * M) p
    rw [hM] at h
    exact_mod_cast h.symm
  refine ⟨fun i => ((M : ℤ) * c i % p).toNat,
    ∑ i, ((M : ℤ) * c i / p) • g i - ((N * M / p : ℕ) : ℤ) • a, ?_⟩
  have hd : ∀ i, ((((M : ℤ) * c i % p).toNat : ℕ) : ℤ) = (M : ℤ) * c i % p := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)
  have hc' : ∑ i, c i • g i = (N : ℤ) • a := by rw [hc, Nat.cast_smul_eq_nsmul]
  have key : ∀ i, ((M : ℤ) * c i % p).toNat • g i + (p : ℤ) • (((M : ℤ) * c i / p) • g i) =
      ((M : ℤ) * c i) • g i := fun i => by
    rw [← Nat.cast_smul_eq_nsmul ℤ, hd i, smul_smul, ← add_smul, Int.emod_add_mul_ediv]
  have hsum : ∑ i, ((M : ℤ) * c i) • g i = (M : ℤ) • ((N : ℤ) • a) := by
    rw [← hc', Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  show a = ∑ i, ((M : ℤ) * c i % p).toNat • g i +
    p • (∑ i, ((M : ℤ) * c i / p) • g i - ((N * M / p : ℕ) : ℤ) • a)
  rw [← Nat.cast_smul_eq_nsmul ℤ p, smul_sub, Finset.smul_sum, ← add_sub_assoc,
    ← Finset.sum_add_distrib]
  simp only [key]
  rw [hsum, smul_smul, smul_smul, ← sub_smul, mul_comm (M : ℤ), hNM, add_sub_cancel_left,
    one_smul]

end Lattice

/-! ### The monomials of the union base -/

section Monomials

variable {k K Ω : Type*} [Field k] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {V : ValuationSubring K}
  {W : ValuationSubring Ω} {ψ : V.ValueGroupˣ →* Ωˣ}

omit [IsAlgClosed Ω] in
theorem monomial_ne_zero (ψ : V.ValueGroupˣ →* Ωˣ) (a : Additive V.ValueGroupˣ) :
    monomial ψ a ≠ 0 :=
  Units.ne_zero _

omit [IsAlgClosed Ω] in
theorem monomial_sum {ι : Type*} (ψ : V.ValueGroupˣ →* Ωˣ) (s : Finset ι)
    (f : ι → Additive V.ValueGroupˣ) :
    monomial ψ (∑ i ∈ s, f i) = ∏ i ∈ s, monomial ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_add, ih]

omit [IsAlgClosed Ω] in
/-- **The values of the monomials are injective.** Let a monomial `ψ(u)` of value `1` have `u = 1`. If two monomials have the same value, then they are equal. -/
theorem eq_of_valuation_monomial_eq
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    {s s' : Additive V.ValueGroupˣ}
    (h : W.valuation (monomial ψ s) = W.valuation (monomial ψ s')) : s = s' := by
  have hs : monomial ψ s = monomial ψ (s - s') * monomial ψ s' := by
    rw [← monomial_add, sub_add_cancel]
  have h0 : W.valuation (monomial ψ s') ≠ 0 :=
    (W.valuation.ne_zero_iff).2 (monomial_ne_zero ψ s')
  have h2 : W.valuation (monomial ψ (s - s')) = 1 := by
    rw [hs, map_mul] at h
    exact (mul_eq_right₀ h0).1 h
  have h3 : Additive.toMul (s - s') = 1 := h1 _ h2
  exact sub_eq_zero.1 (Additive.toMul.injective (h3.trans toMul_zero.symm))

/-- **Distinct monomials have distinct values.** Let a monomial `ψ(u)` of value `1` have `u = 1`. Then `u ↦ w(ψ(u))` is injective. -/
theorem injective_valuation_root {K Ω : Type*} [Field K] [Field Ω] {V : ValuationSubring K}
    {W : ValuationSubring Ω} {ψ : V.ValueGroupˣ →* Ωˣ}
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1) :
    Function.Injective fun u => W.valuation (ψ u : Ω) := fun u u' h =>
  Additive.ofMul.injective (eq_of_valuation_monomial_eq h1 (s := Additive.ofMul u)
    (s' := Additive.ofMul u') h)

variable (k W) in
/-- The monomial `x^a = ψ(a)` as an element of the union base of `ψ`. -/
def unionMonomial (ψ : V.ValueGroupˣ →* Ωˣ) (a : Additive V.ValueGroupˣ) : unionBase k W ψ :=
  ⟨monomial ψ a, mem_unionBase ψ (Additive.toMul a)⟩

theorem coe_unionMonomial (a : Additive V.ValueGroupˣ) :
    (unionMonomial k W ψ a : Ω) = monomial ψ a :=
  rfl

theorem unionMonomial_add (a b : Additive V.ValueGroupˣ) :
    unionMonomial k W ψ (a + b) = unionMonomial k W ψ a * unionMonomial k W ψ b :=
  Subtype.ext (monomial_add ψ a b)

theorem unionMonomial_nsmul (N : ℕ) (a : Additive V.ValueGroupˣ) :
    unionMonomial k W ψ (N • a) = unionMonomial k W ψ a ^ N :=
  Subtype.ext (monomial_nsmul ψ N a)

theorem unionMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → Additive V.ValueGroupˣ) :
    unionMonomial k W ψ (∑ i ∈ s, f i) = ∏ i ∈ s, unionMonomial k W ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Subtype.ext (by simp [unionMonomial, monomial])
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, unionMonomial_add, ih]

end Monomials

/-! ### The graded `p`-basis of the union base -/

section Basis

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {ψ : V.ValueGroupˣ →* Ωˣ}

/-- **The graded `p`-basis of the union base** (Volume 9, Lemma 4.2.18 for the union base of `G'`). Let `x` be monomial data, and let a monomial `ψ(u)` of value `1` have `u = 1`. Then the monomials `x^a = ψ(∑ a_i g_i)` with `0 ≤ a_i < p` are a graded `p`-basis of the union base `B = h(k(ψ(G)))`, for each valuation `v` of `B` that compares the values as `w`.

The proof. The field `B` is separable algebraic over `k(ψ(G))`, so `B` is generated by `k(ψ(G))` and the `p`-th powers. Each monomial `ψ(u)` is `∏ ψ(g_i) ^ d_i ψ(w) ^ p`, because `G / ⟨g⟩` has no `p`-torsion (the union base pair of Lemma 5.4.1). So the sums `∑ b_a ^ p x^a` form a subfield that contains `B`. Each nonzero value of `B` is the value of a monomial, and the values `g_i` are independent modulo `p`, so the classes of the monomials modulo the `p`-th powers of the values are different. -/
theorem gradedPBasis_unionBase [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x)
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    (v : Valuation (unionBase k W ψ) W.ValueGroup)
    (hv : ∀ a b : unionBase k W ψ, v a ≤ v b ↔ W.valuation (a : Ω) ≤ W.valuation (b : Ω)) :
    GradedPBasis v p fun a : Fin r → Fin p => ∏ i, unionMonomial k W ψ (g i) ^ (a i : ℕ) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP (unionBase k W ψ) p :=
    charP_of_injective_algebraMap (algebraMap k (unionBase k W ψ)).injective p
  set X : (Fin r → Fin p) → (unionBase k W ψ) :=
    fun a => ∏ i, unionMonomial k W ψ (g i) ^ (a i : ℕ) with hX
  have hpair := UnionBase.isUnionBasePair_of_valueGroup V hp hS.data.rationalRank_eq
    hd.independent
  have hXval : ∀ a, ((X a : (unionBase k W ψ)) : Ω) = monomial ψ (∑ i, (a i : ℕ) • g i) :=
      fun a => by
    rw [← coe_unionMonomial (k := k) (W := W), unionMonomial_sum]
    simp only [unionMonomial_nsmul, hX]
  have hX0 : X 0 = 1 := by simp [hX]
  have hvalB : ∀ b : (unionBase k W ψ), b ≠ 0 →
      ∃ s, W.valuation (b : Ω) = W.valuation (monomial ψ s) := by
    intro b hb
    obtain ⟨u, hu⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 b.2
      fun h => hb (Subtype.ext h)
    exact ⟨Additive.ofMul u, hu.symm⟩
  refine ⟨fun a => ?_, ⟨0, hX0⟩, fun c => ?_, fun a a' haa' α β hα hβ heq => ?_⟩
  · -- The monomials are not zero.
    refine Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ fun h => ?_
    exact monomial_ne_zero ψ (g i) (congrArg Subtype.val h)
  · -- Each element of `(unionBase k W ψ)` is a sum `∑ b_a ^ p x^a`.
    set S := powSumSubfield p fun i => unionMonomial k W ψ (g i) with hSdef
    have hpowS : ∀ y : (unionBase k W ψ), y ^ p ∈ S := fun y => by
      have h := isPowSum_pow_mul (x := X) hp.ne_zero y 0
      rw [hX0, mul_one] at h
      exact h
    have hkS : Set.range (algebraMap k (unionBase k W ψ)) ⊆ S := by
      rintro _ ⟨e, rfl⟩
      obtain ⟨e', he'⟩ := IsAlgClosed.exists_pow_nat_eq e hp.pos
      rw [← he', map_pow]
      exact hpowS _
    set ψB : V.ValueGroupˣ → (unionBase k W ψ) :=
      fun u => unionMonomial k W ψ (Additive.ofMul u) with hψB
    have hψS : Set.range ψB ⊆ S := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨d, w, hdw⟩ := exists_eq_sum_nsmul_add_nsmul hp hpair.primeToP (Additive.ofMul u)
      have h : ψB u = unionMonomial k W ψ w ^ p * ∏ i, unionMonomial k W ψ (g i) ^ d i := by
        change unionMonomial k W ψ (Additive.ofMul u) = _
        rw [hdw, unionMonomial_add, unionMonomial_sum, unionMonomial_nsmul, mul_comm]
        simp only [unionMonomial_nsmul]
      rw [h]
      exact IsPowSum.pow_mul _ (isPowSum_prod_pow _ d)
    -- The field `(unionBase k W ψ)` is separable over `k(ψ(G))`.
    let E₀ := adjoin k (Set.range fun u => (ψ u : Ω))
    have hE₀B : E₀ ≤ (unionBase k W ψ) := (isHenselizationIn_henselization W.valuation E₀).le
    let E₀' : IntermediateField k (unionBase k W ψ) := adjoin k (Set.range ψB)
    have hcomp : ⇑(unionBase k W ψ).val ∘ ψB = fun u => (ψ u : Ω) := rfl
    have hmem' : ∀ y : E₀, (⟨y, hE₀B y.2⟩ : (unionBase k W ψ)) ∈ E₀' := by
      intro y
      have h : (y : Ω) ∈ E₀'.map (unionBase k W ψ).val := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp, hcomp]
        exact y.2
      obtain ⟨y', hy', hyy⟩ := h
      have hy'' : y' = ⟨y, hE₀B y.2⟩ := Subtype.ext (by exact hyy)
      rw [← hy'']
      exact hy'
    let φ₀ : E₀ →+* E₀' :=
      { toFun := fun y => ⟨⟨y, hE₀B y.2⟩, hmem' y⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let : Algebra E₀ E₀' := φ₀.toAlgebra
    let : Algebra E₀ (unionBase k W ψ) := (inclusion hE₀B).toRingHom.toAlgebra
    have : IsScalarTower E₀ E₀' (unionBase k W ψ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower E₀ (unionBase k W ψ) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsSeparable E₀' (unionBase k W ψ) := by
      refine ⟨fun b => ?_⟩
      have hb : (b : Ω) ∈ henselizationOver (F := E₀) W.valuation.valuationSubring := b.2
      have hs := henselizationOver_le_separableClosure (F := E₀) W.valuation.valuationSubring hb
      exact (IsSeparable.of_algHom (f := IsScalarTower.toAlgHom E₀ (unionBase k W ψ) Ω)
        (h := mem_separableClosure_iff.1 hs)).tower_top E₀'
    have htop :=
      Singularity.Algebra.pSubring_eq_top_of_isSeparable (p := p) E₀' (unionBase k W ψ)
    have hE₀'S : E₀'.toSubfield ≤ S := adjoin_le_subfield k _ hkS hψS
    have hcl : Singularity.Algebra.pSubring (K := (unionBase k W ψ)) E₀' p ≤ S.toSubring := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨e, rfl⟩ | ⟨y, rfl⟩)
      · exact hE₀'S e.2
      · exact hpowS y
    have hc : c ∈ Singularity.Algebra.pSubring (K := (unionBase k W ψ)) E₀' p := by
      rw [htop]
      exact Subring.mem_top c
    exact hcl hc
  · -- The classes of the values modulo `p`-th powers are different.
    obtain ⟨s, hs⟩ := hvalB α hα
    obtain ⟨s', hs'⟩ := hvalB β hβ
    have hW : W.valuation ((X a * α ^ p : (unionBase k W ψ)) : Ω) =
        W.valuation ((X a' * β ^ p : (unionBase k W ψ)) : Ω) := by
      have h : v (X a * α ^ p) = v (X a' * β ^ p) := by
        rw [map_mul, map_mul, map_pow, map_pow]
        exact heq
      exact le_antisymm ((hv _ _).1 h.le) ((hv _ _).1 h.ge)
    have hcoe : ∀ (b : Fin r → Fin p) (γ : (unionBase k W ψ)) (t : Additive V.ValueGroupˣ),
        W.valuation (γ : Ω) = W.valuation (monomial ψ t) →
        W.valuation ((X b * γ ^ p : (unionBase k W ψ)) : Ω) =
          W.valuation (monomial ψ (∑ i, (b i : ℕ) • g i + p • t)) := by
      intro b γ t ht
      have h : ((X b * γ ^ p : (unionBase k W ψ)) : Ω) = (X b : Ω) * (γ : Ω) ^ p := rfl
      rw [h, map_mul, map_pow, ht, hXval, monomial_add, monomial_nsmul, map_mul, map_pow]
    have hmon := eq_of_valuation_monomial_eq h1
      ((hcoe a α s hs).symm.trans (hW.trans (hcoe a' β s' hs')))
    have hlin : ∑ i, (((a i : ℕ) : ℤ) - ((a' i : ℕ) : ℤ)) • g i = p • (s' - s) := by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, smul_sub]
      rw [sub_eq_sub_iff_add_eq_add, hmon, add_comm]
    apply haa'
    funext i
    have hdvd := hd.independent _ _ hlin i
    have hlt := (a i).isLt
    have hlt' := (a' i).isLt
    have h0 : ((a i : ℕ) : ℤ) - ((a' i : ℕ) : ℤ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
      rw [abs_lt]
      constructor <;> omega
    exact Fin.ext (by omega)

end Basis

/-! ### A pseudo Cauchy sequence of transcendental type -/

section Limit

/-- **A pseudo Cauchy sequence of transcendental type** (Volume 9, Lemma 4.2.19, over a base). Let the value group be archimedean, let `B` be algebraically maximal in `Ω`, and let `θ₀` be a coordinate of `L` over `B`. Then `θ₀` is a limit of a pseudo Cauchy sequence in `B` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {W : ValuationSubring Ω} [MulArchimedean W.ValueGroup]
    {B L : IntermediateField k Ω} {θ₀ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hmax : IsAlgebraicallyMaximalIn B W.valuation) :
    ∃ cs : ℕ → B, IsTranscendentalPseudoLimit W cs θ₀ := by
  have hBL := T2Perturbation.IsCoordinateOver.base_le hC
  have : MulArchimedean (W.comap (algebraMap (extendScalars hBL) Ω)).ValueGroup :=
    T1DominanceAtValue.mulArchimedean_comap
  have ht : (⟨θ₀, hC.mem⟩ : extendScalars hBL) ∉ Set.range (algebraMap B (extendScalars hBL)) := by
    rintro ⟨b, hb⟩
    obtain ⟨y, hy0, hy⟩ := hC.distance
    have h := hy b b.2
    have hbθ : (b : Ω) = θ₀ := congrArg Subtype.val hb
    rw [hbθ, sub_self, map_zero] at h
    exact hy0 ((Valuation.zero_iff _).1 (le_antisymm h zero_le))
  have hL : ImmediateOver ((W.comap (algebraMap (extendScalars hBL) Ω)).valuation.comap
      (algebraMap B (extendScalars hBL))) (W.comap (algebraMap (extendScalars hBL) Ω)).valuation := by
    refine ⟨fun c => rfl, fun y hy => ?_, fun y hy => ?_⟩
    · have hy' : (y : Ω) ≠ 0 := fun h => hy (Subtype.ext h)
      obtain ⟨b, hb, hyb⟩ := hC.value y y.2 hy'
      exact ⟨⟨b, hb⟩, (valuation_eq_iff_of_comap_eq (A := W)
        (f := algebraMap (extendScalars hBL) Ω) rfl _ _).2 hyb⟩
    · have hy' : W.valuation (y : Ω) = 1 := by
        have h := (valuation_eq_iff_of_comap_eq (A := W) (f := algebraMap (extendScalars hBL) Ω)
          rfl y 1).1 (by rw [hy, map_one])
        rwa [map_one, map_one] at h
      obtain ⟨b, hb, hyb⟩ := hC.residue y y.2 hy'
      refine ⟨⟨b, hb⟩, ?_⟩
      have h2 : W.valuation (algebraMap (extendScalars hBL) Ω (y - algebraMap B
          (extendScalars hBL) ⟨b, hb⟩)) < W.valuation (algebraMap (extendScalars hBL) Ω 1) := by
        rw [map_one, map_one, map_sub]
        exact hyb
      have h := (valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap (extendScalars hBL) Ω)
        rfl _ _).2 h2
      rwa [map_one] at h
  have hu : ((W.comap (algebraMap (extendScalars hBL) Ω)).valuation.comap
      (algebraMap B (extendScalars hBL))).IsEquiv (W.valuation.comap (algebraMap B Ω)) :=
    fun a b => valuation_le_iff_of_comap_eq (A := W) (f := algebraMap (extendScalars hBL) Ω) rfl _ _
  obtain ⟨c, hc, -⟩ := hL.exists_isTranscendentalPseudoLimit_of_best ht W.valuation hu
    (fun α hα => exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax hα)
  exact ⟨c, T1DominanceInputs.isTranscendentalPseudoLimit_of_comap hc⟩

end Limit

/-! ### Case 2 from kernel 12 over a base with a graded `p`-basis -/

section Core

set_option maxHeartbeats 800000 in
/-- **No representative of distance `0` off the values, over a base with a graded `p`-basis.** Let `B` be algebraically maximal in `Ω` with a graded `p`-basis `X`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Let `θ₀` be a limit of a pseudo Cauchy sequence in `B` of transcendental type. Let no `y₀ ∈ B` have as its value the greatest lower bound `w(ϖ)` of the values `w(θ₀ - b)`, and assume Sub-case 2b for this instance (`h2b`). Then no representative `f` has `w(f_j(θ₀)) w(ϖ)^j ≤ 1` for `1 ≤ j ≤ deg f`. The proof is the proof of `Singularity.T1DominanceOffCases.false_of_le_one`, with `X` in place of the monomials `z^a`. -/
theorem false_of_le_one {k Ω : Type*} [Field k] {p : ℕ} [CharP k p] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {W : ValuationSubring Ω} {L B : IntermediateField k Ω} {θ₀ θ : Ω}
    {ι : Type*} [Fintype ι] {X : ι → B}
    (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ)
    (hM : IsAlgebraicallyMaximalIn B W.valuation)
    (hX : ∀ v : Valuation B W.ValueGroup,
      (∀ a b : B, v a ≤ v b ↔ W.valuation (a : Ω) ≤ W.valuation (b : Ω)) → GradedPBasis v p X)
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
  have h4230 : ∀ c ∈ L, ∀ b : B, 1 ≤ W.valuation ((θ - c) ^ p - (θ - c) - algebraMap B Ω b) :=
    fun c hc b => T2DefectStep.one_le_valuation_sub_of_isAlgebraicallyMaximalIn hM hC hD hc b
  -- The characteristic.
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  -- The fields and the valuations.
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let wN : Valuation L W.ValueGroup := W.valuation.comap (algebraMap L Ω)
  let v : Valuation B W.ValueGroup := wN.comap (algebraMap B L)
  have hNM : ∀ y : L, W.valuation (algebraMap L Ω y) = wN y := fun _ => rfl
  -- The elements.
  let tL : L := ⟨θ₀, hC.mem⟩
  let zL : L := ⟨θ ^ p - θ, hD.artinSchreier⟩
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
  have hB : GradedPBasis v p X := hX v fun _ _ => Iff.rfl
  have hL : ImmediateOver v wN := by
    refine T1DominanceAtValue.immediateOver_of_values wN (fun _ _ => Iff.rfl) (fun u hu => ?_)
      fun u hu => ?_
    · obtain ⟨b, hb, h⟩ := hC.value u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨b, hb⟩, h⟩
    · obtain ⟨b, hb, h⟩ := hC.residue u u.2 hu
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
  have hy₀0 : (y₀ : Ω) ≠ 0 := fun h => by
    have h' : v y₀ = 0 := by
      change W.valuation (y₀ : Ω) = 0
      rw [h, map_zero]
    exact hℓ0 (hy₀ ▸ h')
  refine hoff y₀ y₀.2 hy₀0 ?_
  have h : W.valuation (y₀ : Ω) = ℓ := hy₀
  rw [h]
  exact hglb

end Core

/-! ### Sub-case 2b over the union base -/

section SubCaseTwoB

/-- **Divisibility in a torsion-free group.** Let `G` have unique roots. If `m` is not a `p`-th power and `a ^ (p ^ n) = m ^ j`, then `p ^ n` divides `j`. Write `j = p ^ s j'` with `p ∤ j'`. If `s < n`, then `a ^ (p ^ (n - s)) = m ^ j'`, so `m ^ j'` is a `p`-th power, and so is `m`, because `j'` is prime to `p`. -/
theorem dvd_of_pow_eq_pow {G : Type*} [CommGroup G] [HasUniqueRoots G] {p n : ℕ} (hp : p.Prime)
    {a m : G} {j : ℕ} (hm : ∀ v : G, m ≠ v ^ p) (h : a ^ (p ^ n) = m ^ j) : p ^ n ∣ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact dvd_zero _
  obtain ⟨s, j', hj', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' p hp.ne_one
  by_cases hns : n ≤ s
  · exact (pow_dvd_pow p hns).mul_right j'
  exfalso
  obtain ⟨t, rfl⟩ : ∃ t, n = s + (t + 1) := ⟨n - s - 1, by omega⟩
  have h2 : (a ^ (p ^ (t + 1))) ^ (p ^ s) = (m ^ j') ^ (p ^ s) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, add_comm (t + 1) s, h, mul_comm j']
  have h3 : a ^ (p ^ (t + 1)) = m ^ j' := (pow_left_inj (pow_ne_zero s hp.ne_zero)).1 h2
  have hcop : Nat.Coprime j' p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hj')
  obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have hjy : j' * y = p * (j' * y / p) + 1 := by
    have := Nat.div_add_mod (j' * y) p
    rw [hy] at this
    omega
  set q := j' * y / p with hq
  apply hm ((a ^ (p ^ t)) ^ y * (m ^ q)⁻¹)
  have h5 : ((a ^ (p ^ t)) ^ y) ^ p = (a ^ (p ^ (t + 1))) ^ y := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h4 : ((a ^ (p ^ t)) ^ y) ^ p = m ^ (j' * y) := by
    rw [h5, h3, ← pow_mul]
  have hm' : m ^ (j' * y) = m ^ (p * q) * m := by
    rw [← pow_succ, ← hjy]
  rw [mul_pow, h4, inv_pow, ← pow_mul, mul_comm q p, hm', mul_comm (m ^ (p * q)) m, mul_assoc,
    mul_inv_cancel, mul_one]

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {ψ : V.ValueGroupˣ →* Ωˣ}

/-- **Sub-case 2b over the union base of `G'`** (Volume 9, Theorem 5.3.8, the proof, Case 2, Sub-case 2b). Off the values, let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(θ₀ - b)` with `b` in the union base `B` of `ψ`. Let `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` for some `c ∈ L`, let `β_j ℓ ^ j ≤ 1` for each `j ≥ 1`, and let `J = p ^ (e + 1)` have `β_J ℓ ^ J = 1` and `β_j ℓ ^ j < 1` for each `j > J`. Then `β_J` is the `p`-th power of a value of `B`. This is `Singularity.T1SubCaseTwoB.exists_valuation_eq_pow` for the union base of `ψ`. -/
theorem exists_valuation_eq_pow_of_top (hS : IsT2Setting r k K Ω V W)
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    {L : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W (unionBase k W ψ) L θ₀)
    (hD : IsDefectStep p k W L θ)
    (hoff : ∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
        (W.valuation y₀))
    {ϖ : Ω} (hϖ0 : ϖ ≠ 0)
    (hglb : IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
      (W.valuation ϖ)) :
    ∀ c ∈ L, ∀ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) → ∀ J, 2 ≤ J →
      (∃ e, J = p ^ (e + 1)) →
      (∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j ≤ 1) →
      W.valuation (aeval θ₀ (hasseDeriv J f)) * W.valuation ϖ ^ J = 1 →
      (∀ j, J < j → W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j < 1) →
      ∃ b ∈ unionBase k W ψ, W.valuation (aeval θ₀ (hasseDeriv J f)) = W.valuation b ^ p := by
  intro c hc f hf J _ hJe hle heq hlt
  classical
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hBL : unionBase k W ψ ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc =>
    valuation_algebraMap_eq_one_of_isT2Setting hS hc
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy =>
    exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy
  have hinj : Function.Injective fun u => W.valuation (ψ u : Ω) := injective_valuation_root h1
  have hLE : L ≤ L ⊔ adjoin k {θ} := le_sup_left
  obtain ⟨e, rfl⟩ := hJe
  have hGf : ∀ j, (hasseDeriv j (f.map (algebraMap (unionBase k W ψ) Ω))).eval θ₀ =
      aeval θ₀ (hasseDeriv j f) := fun j => by rw [hasseDeriv_map, eval_map_algebraMap]
  -- The greatest lower bound is not attained.
  have hlow : ∀ b ∈ unionBase k W ψ, W.valuation ϖ < W.valuation (θ₀ - b) := by
    intro b hb
    refine lt_of_le_of_ne (hglb.1 ⟨⟨b, hb⟩, rfl⟩) fun h => ?_
    have hne : θ₀ - b ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact hϖ0 ((W.valuation.zero_iff).1 h)
    obtain ⟨y₀, hy₀, hy⟩ := hC.value _ (sub_mem hC.mem (hBL hb)) hne
    have hy0 : y₀ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact hne ((W.valuation.zero_iff).1 hy)
    exact hoff y₀ hy₀ hy0 (by rw [← hy, ← h]; exact hglb)
  have hglb' : ∀ M, W.valuation ϖ < M → ∃ b ∈ unionBase k W ψ, W.valuation (θ₀ - b) < M := by
    intro M hM
    by_contra hno
    push Not at hno
    exact absurd (hglb.2 (by rintro _ ⟨b, rfl⟩; exact hno b b.2)) (not_le.2 hM)
  obtain ⟨b, hb, hbv⟩ := T1SubCaseTwoB.exists_valuation_eq_pow (k := k) (W := W) (φ := ψ)
    (p := p) (n := e + 1) harch hk hinj (fun c => IsAlgClosed.exists_pow_nat_eq c hp.pos)
    (fun y hy => exists_valuation_sub_lt_one_of_isT2Setting hS hy.le)
    (fun _ _ _ hm h => dvd_of_pow_eq_pow hp hm h) (E := L ⊔ adjoin k {θ})
    (hBL.trans hLE) (fun u hu hu0 => T2DefectStep.value_of_isDefectStep hC hD u hu hu0)
    (hLE hC.mem) (sub_mem (le_sup_right (a := L) (mem_adjoin_simple_self k θ)) (hLE hc)) hϖ0
    hlow hglb' (f.map (algebraMap (unionBase k W ψ) Ω))
    (fun b hb => by
      rw [eval_map_algebraMap, show b = algebraMap (unionBase k W ψ) Ω ⟨b, hb⟩ from rfl,
        aeval_algebraMap_apply_eq_algebraMap_eval]
      exact (f.eval ⟨b, hb⟩).2)
    (fun j => by rw [hGf]; exact hLE (T2DefectStep.aeval_mem_of_isCoordinateOver hC _))
    (by rw [eval_map_algebraMap]; exact hf) (by omega)
    (fun j hj => by rw [hGf]; exact hle j hj) (by rw [hGf]; exact heq)
    (fun j hj => by rw [hGf]; exact hlt j hj)
  exact ⟨b, hb, by rw [← hGf]; exact hbv⟩

end SubCaseTwoB

/-! ### The inputs of the tie theorem over the union base of `G'` -/

section Tie

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {φ ψ : V.ValueGroupˣ →* Ωˣ} {n₀ : ℕ}

/-- **The distance of the odd part over the union base of `G'`** (Volume 9, Theorem 5.7.15, part 1, of the handbook, over the base `h(k(ψ(G)))` with `ψ(u) ^ n₀ = φ(u)`). The hypotheses of `Singularity.T2TieOddDistance.tieOddDistance_of_dense` hold for the map `ψ`: the value group is archimedean, the nonzero elements of `k` have the value `1`, distinct monomials `ψ(u)` have distinct values (`eq_one_of_valuation_root_eq_one`), and `k` is algebraically closed. So `TieOddDistance` holds over the union base of `ψ` for each `θ ∈ Ω`. -/
theorem tieOddDistance_rootBase [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) (hψ : ∀ u, ψ u ^ n₀ = φ u) (θ : Ω) :
    TieOddDistance (unionBase k W ψ) W.valuation p θ := by
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact T2TieOddDistance.tieOddDistance_of_dense
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy)
    (fun _ hc => valuation_algebraMap_eq_one_of_isT2Setting hS hc)
    (injective_valuation_root fun _ hu => T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu)
    (fun c => IsAlgClosed.exists_pow_nat_eq c hp.pos) θ

/-- **Step 2 of Theorem 5.7.9 over the union base of `G'`** (Volume 9, Theorem 5.7.9, Step 2, and Theorem 5.7.15, part 1, of the handbook). Let `n₀ ≥ 1` be prime to `p` and let `ψ(u) ^ n₀ = φ(u)`. Then `TieOddPartObstruction` holds over the union base `B` of `ψ`, for each field `N` between `B` and `Ω` and each `θ ∈ Ω`. The three hypotheses of `Singularity.tieOddPartObstruction_of_oddDistance` hold here: `Ω` is algebraically closed, so it has the roots of `X ^ p - X - a`; `B` is algebraically maximal (`Singularity.T2DefectStep.rootBaseMaximal_holds`), so each element of `Ω` algebraic over `B` has a best approximation in `B`; and the residue field is `k ⊆ B`. -/
theorem tieOddPartObstruction_rootBase [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) (hn₀ : 0 < n₀)
    (hcop : n₀.Coprime p) (hψ : ∀ u, ψ u ^ n₀ = φ u) {N : Type*} [Field N]
    [Algebra (unionBase k W ψ) N] [Algebra N Ω] [IsScalarTower (unionBase k W ψ) N Ω] (θ : Ω) :
    TieOddPartObstruction (unionBase k W ψ) N W.valuation p θ := by
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hM := T2DefectStep.rootBaseMaximal_holds p r k K Ω V W hp hS g x φ n₀ ψ hd hφ hn₀ hcop hψ
  refine tieOddPartObstruction_of_oddDistance (N := N) W.valuation (fun a => ?_)
    (fun α hα => exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hM hα) (fun y hy => ?_)
    (tieOddDistance_rootBase hS hφ hψ θ)
  · have hdeg : (X ^ p - X : Polynomial Ω).natDegree = p :=
      FiniteField.X_pow_card_sub_X_natDegree_eq Ω hp.one_lt
    have hpos : 0 < (X ^ p - X : Polynomial Ω).degree := by
      rw [degree_eq_natDegree fun h => hp.ne_zero (by rw [← hdeg, h, natDegree_zero]), hdeg]
      exact_mod_cast hp.pos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ p - X - C (algebraMap (unionBase k W ψ) Ω a))
      (by rw [degree_sub_C hpos]; exact hpos.ne')
    refine ⟨α, ?_⟩
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα
    exact hα
  · obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS hy.le
    exact ⟨algebraMap k (unionBase k W ψ) e, he⟩

end Tie

/-! ### Case 2 off the values -/

section Main

variable {p r : ℕ}

/-- **Case 2 off the values holds over the union base of `G'`** (Volume 9, Theorem 5.3.8, the proof, Case 2 with Sub-cases 2a and 2b). The hypothesis `Singularity.T2DefectStep.CaseTwoOffValue p r` holds. The proof is `false_of_le_one` with the graded `p`-basis `gradedPBasis_unionBase`, the algebraic maximality `Singularity.T2DefectStep.rootBaseMaximal_holds`, the pseudo Cauchy sequence `exists_isTranscendentalPseudoLimit` and Sub-case 2b `exists_valuation_eq_pow_of_top`. -/
theorem caseTwoOffValue_holds (p r : ℕ) : T2DefectStep.CaseTwoOffValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hoff
    ϖ hϖ0 hglb c hc f hf hle _ _
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have hM := T2DefectStep.rootBaseMaximal_holds p r k K Ω V W hp hS g x φ n₀ ψ hd hφ hn₀ hcop hψ
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  obtain ⟨cs, hT⟩ := exists_isTranscendentalPseudoLimit hC hM
  exact false_of_le_one hC hD hM (fun v hv => gradedPBasis_unionBase hS hd h1 v hv) hT hoff hϖ0
    hglb (exists_valuation_eq_pow_of_top hS h1 hC hD hoff hϖ0 hglb) hc hf hle

/-- **The dominance off the values from Case 1** (Volume 9, Theorem 5.3.8, for `λ ∉ G'`). `CaseOneDichotomy p r` implies `Singularity.T2DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_caseOne (h₁ : T2DefectStep.CaseOneDichotomy.{u} p r) :
    T2DefectStep.DominanceOffValue.{u} p r :=
  T2DefectStep.dominanceOffValue_of_cases h₁ (caseTwoOffValue_holds p r)

/-- **Proposition 5.4.9 from two named hypotheses** (Volume 9 of the handbook). `DominanceAtValue p r` and `CaseOneDichotomy p r` imply `Singularity.T2Assembly.DefectStep p r`. Case 2 off the values is `caseTwoOffValue_holds`. Target T2 is not proved here. -/
theorem defectStep_of_caseOne_of_dominanceAtValue (hAt : T2DefectStep.DominanceAtValue.{u} p r)
    (h₁ : T2DefectStep.CaseOneDichotomy.{u} p r) : T2Assembly.DefectStep.{u} p r :=
  T2DefectStep.defectStep_of_cases hAt h₁ (caseTwoOffValue_holds p r)

end Main

end Singularity.T2Dominance
