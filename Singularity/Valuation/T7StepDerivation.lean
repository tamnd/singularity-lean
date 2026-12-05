/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7UnobstructedStep
import Singularity.Valuation.T3StepKernelRegular
import Singularity.Valuation.T7ClassClosure
import Singularity.Algebra.DerivationGradings
import Singularity.Valuation.T7RegularPBasis
import Singularity.Valuation.T2ChartStep

/-!
# The derivation of the step (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebra of Section 11.38 of Volume 9 of the handbook, "The derivation of the step and the leading line". The setting is a step `L = K[z]` with `z ^ p = a`, where `a ∈ K` is not a `p`-th power, and a valuation ring `W` of `L` over the valuation ring `V` of `K`.

## Main definitions

* `invFact p i`: a natural number that represents `1 / i!` modulo `p`.
* `taylorProj p D y s`: the Taylor projection `π(s) = ∑_{i < p} (-y) ^ i / i! * D ^ i (s)` of Lemma 11.38.2.
* `baseField k K L`: the field `K` as an intermediate field of `L` over `k`.
* `baseRing K S`: the ring `S ∩ K` as a subalgebra of `K`, and `baseEquiv K S`, its isomorphism with the kernel ring `kerRing S (baseField k K L)`.

## Main results

* `isPStep_of_adjoin_eq_top`, `exists_stepDerivation` and `finrank_derivation_eq_one`: the derivations of `L` over `K` form a vector space of dimension `1` over `L`. It is spanned by a derivation `D` with `D z = 1`, `D ^ p = 0` and the kernel `K`.
* `apply_taylorProj`, `taylorProj_sub_mem`, `taylorProj_eq_self` and `taylorProj_mul` (Lemma 11.38.2, part 2): if `D ^ p = 0` and `D y = 1`, then `D (π s) = 0` and `π s - s ∈ (y)`. The map `π` is the identity on the kernel of `D`, and it is linear over the kernel.
* `isUnobstructedStep_of_derivation` (Theorem 11.38.4, the direction from 2 to 1, and Proposition 11.38.3, part 2): let `S` be a regular local ring of `L` along `W`, with parameters `Y` whose last `m` values are independent, and with all parameters except `Y_{o₀}` in `K`. Let `E` be a derivation of `S` with `E ^ p = 0`, `E (Y_{o₀}) = 1` and the kernel `S ∩ K`. Then `S ∩ K` is a good ring of `K`, `Y_{o₀} ^ p` is a generator of type T on it, and the step is unobstructed.
* `bijective_algebraMap_residueField`: if the residue field of `V` is the algebraically closed field `k`, then each local ring of `L` over `k` inside `W` has the residue field `k`.
* `isUnobstructedStep_of_isGoodRing` (Corollary 11.38.5, part 1): if `S` is a good ring of `L` and `m` of its `m + 1` parameters lie in `K`, then the step is unobstructed.

## The proof

The derivation `D` comes from `T3StepDerivationAlgebra.stepDerivation`. For the Taylor projection, the derivative of the term of index `i + 1` is the difference of the terms `g (i + 1)` and `g i` of a telescoping sum, so `D (π s) = g (p - 1) = 0`. For Corollary 11.38.5, the parameters of a good ring are a `p`-basis of `S` (`regularParametersArePBasis`). The derivation `D` maps the `p`-th powers and the parameters into `S`, so it maps `S` into `S`. Its restriction to `S` satisfies the hypotheses of `isUnobstructedStep_of_derivation`. That theorem uses the kernel ring of `T3StepKernelRing` and `T3StepKernelRegular` for the ring `S ∩ K`.

## What is not proved

This module does not prove Definition 11.38.1, Lemma 11.38.2, parts 1 and 3, Proposition 11.38.3, part 1, the direction from 1 to 2 of Theorem 11.38.4, Corollary 11.38.5, part 2, or the results on the leading line (Lemma 11.38.6 to Problem 11.38.13). So box B7 stays open.

## References

* The handbook, Volume 9, Section 11.38.
* E. Kunz, *Characterizations of regular local rings of characteristic p*, Amer. J. Math. 91 (1969).
-/

open IsLocalRing Finset

namespace Singularity

namespace T7StepDerivation

open T3StepDerivationAlgebra

/-! ### The derivation of the step -/

section Step

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- **The step is a step of degree `p`.** Let `L = K[z]` with `z ^ p = a`, where `a ∈ K` is not a `p`-th power. Then `L ^ p ⊆ K` and `[L : K] = p`. -/
theorem isPStep_of_adjoin_eq_top {a : K} (ha : ∀ b : K, b ^ p ≠ a) {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) : IsPStep K L p := by
  have : ExpChar L p := ExpChar.prime hp.out
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL y
    rw [pow_one] at hc
    exact ⟨c, hc⟩
  · have hzint := T7UnobstructedStep.isIntegral_of_pow_eq hp.out.ne_zero hz
    have hztop : IntermediateField.adjoin K {z} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hzint.isAlgebraic).mpr hL
    rw [← IntermediateField.finrank_top', ← hztop]
    exact T7UnobstructedStep.finrank_adjoin_simple_eq hp.out ha hz

omit hp [CharP L p] in
/-- If `z ^ p = a` and `a` is not a `p`-th power in `K`, then `z ∉ K`. -/
theorem not_mem_range_of_pow_eq {a : K} (ha : ∀ b : K, b ^ p ≠ a) {z : L}
    (hz : z ^ p = algebraMap K L a) : z ∉ Set.range (algebraMap K L) := by
  rintro ⟨c, rfl⟩
  exact ha c ((algebraMap K L).injective (by rw [map_pow, hz]))

/-- **Lemma 11.38.1** (Lemma 6.7.1). Let `L = K[z]` with `z ^ p = a`, where `a ∈ K` is not a `p`-th power. There is a derivation `D` of `L` over `K` with `D z = 1` and `D ^ p = 0`. Its kernel is `K`, and each derivation of `L` over `K` is `D' z • D`. -/
theorem exists_stepDerivation {a : K} (ha : ∀ b : K, b ^ p ≠ a) {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) :
    ∃ D : Derivation K L L, D z = 1 ∧ D.toLinearMap ^ p = 0 ∧
      (∀ f : L, D f = 0 ↔ f ∈ Set.range (algebraMap K L)) ∧
      ∀ D' : Derivation K L L, D' = D' z • D := by
  have h := isPStep_of_adjoin_eq_top ha hz hL
  have hθ := not_mem_range_of_pow_eq ha hz
  exact ⟨stepDerivation h hθ, stepDerivation_self h hθ, stepDerivation_pow_eq_zero h hθ,
    fun _ => stepDerivation_apply_eq_zero_iff h hθ, eq_smul_stepDerivation h hθ⟩

/-- **Lemma 11.38.1, the dimension.** The derivations of `L` over `K` form a vector space of dimension `1` over `L`. -/
theorem finrank_derivation_eq_one {a : K} (ha : ∀ b : K, b ^ p ≠ a) {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) :
    Module.finrank L (Derivation K L L) = 1 := by
  obtain ⟨D, hD1, -, -, hD⟩ := exists_stepDerivation ha hz hL
  have hD0 : D ≠ 0 := fun h0 => by
    rw [h0, Derivation.zero_apply] at hD1
    exact zero_ne_one hD1
  exact (finrank_eq_one_iff_of_nonzero' D hD0).2 fun D' => ⟨D' z, (hD D').symm⟩

end Step

/-! ### The Taylor projection -/

section Taylor

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p] (D : Derivation k R R)

variable (p) in
/-- The natural number `(i!)⁻¹` modulo `p`. -/
def invFact (i : ℕ) : ℕ :=
  ((i.factorial : ZMod p)⁻¹).val

variable (p) in
/-- **The Taylor projection** (Volume 9, Lemma 11.38.2 of the handbook, and Lemma 4.4.13 with `s = 1`). For a derivation `D` with `D y = 1` and `D ^ p = 0`, the element `π(s) = ∑_{i < p} (-y) ^ i / i! D ^ i (s)`. -/
noncomputable def taylorProj (y s : R) : R :=
  ∑ i ∈ range p, (-y) ^ i * (invFact p i : R) * (D.toLinearMap ^ i) s

omit [CharP R p] in
theorem natCast_eq_zmod (n : ℕ) [CharP R p] :
    (n : R) = ZMod.castHom (dvd_refl p) R (n : ZMod p) := by
  rw [map_natCast]

theorem natCast_invFact_mul {i : ℕ} (hi : i + 1 < p) :
    ((i + 1 : ℕ) : R) * (invFact p (i + 1) : R) = (invFact p i : R) := by
  rw [natCast_eq_zmod (p := p) (i + 1), natCast_eq_zmod (p := p) (invFact p (i + 1)),
    natCast_eq_zmod (p := p) (invFact p i), ← map_mul]
  congr 1
  have hne : ((i.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  have hne1 : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (Nat.succ_pos i) h) (by omega)
  simp only [invFact, ZMod.natCast_val, ZMod.cast_id', id, Nat.factorial_succ, Nat.cast_mul]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]

omit [CharP R p] in
theorem invFact_zero : (invFact p 0 : R) = 1 := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  simp [invFact, ZMod.val_one]

theorem apply_pow_apply (n : ℕ) (s : R) :
    D ((D.toLinearMap ^ n) s) = (D.toLinearMap ^ (n + 1)) s := by
  rw [pow_succ', Module.End.mul_apply]
  rfl

omit [CharP R p] hp in
theorem apply_natCast_mul (n : ℕ) (x : R) : D ((n : R) * x) = (n : R) * D x := by
  rw [D.leibniz, D.map_natCast, smul_zero, add_zero, smul_eq_mul]

/-- **Lemma 11.38.2, part 1.** If `D y = 1` and `D ^ p = 0`, then `D (π(s)) = 0`. So `π(s)` lies in the kernel of `D`. -/
theorem apply_taylorProj (hD : D.toLinearMap ^ p = 0) {y : R} (hy : D y = 1) (s : R) :
    D (taylorProj p D y s) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  set g : ℕ → R := fun i => (-y) ^ i * (invFact p i : R) * (D.toLinearMap ^ (i + 1)) s
  have hneg : D (-y) = -1 := by rw [map_neg, hy]
  have hterm : ∀ i, i + 1 < p → D ((-y) ^ (i + 1) * (invFact p (i + 1) : R) *
      (D.toLinearMap ^ (i + 1)) s) = g (i + 1) - g i := by
    intro i hi
    have hc := natCast_invFact_mul (R := R) hi
    simp only [g]
    rw [mul_assoc, D.leibniz, D.leibniz_pow, apply_natCast_mul, apply_pow_apply, hneg,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, ← hc]
    push_cast
    ring
  have h0 : D ((-y) ^ 0 * (invFact p 0 : R) * (D.toLinearMap ^ 0) s) = g 0 := by
    simp only [g, pow_zero, one_mul, invFact_zero, zero_add, Module.End.one_apply, pow_one]
    rfl
  unfold taylorProj
  rw [map_sum, show range p = range (n + 1) by rw [hn], sum_range_succ', h0,
    sum_congr rfl fun i hi => hterm i (by rw [hn]; simpa using mem_range.1 hi), sum_range_sub]
  simp only [g, sub_add_cancel]
  rw [← hn, hD, LinearMap.zero_apply, mul_zero]

omit [CharP R p] in
/-- **Lemma 11.38.2, part 2.** `π(s) - s ∈ y R`. -/
theorem taylorProj_sub_mem (y s : R) : taylorProj p D y s - s ∈ Ideal.span {y} := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  unfold taylorProj
  rw [show range p = range (n + 1) by rw [hn], sum_range_succ', pow_zero, one_mul, invFact_zero, one_mul, pow_zero,
    Module.End.one_apply, add_sub_cancel_right]
  refine sum_mem fun i _ => ?_
  rw [pow_succ, mul_assoc, mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (neg_mem (Ideal.mem_span_singleton_self y)))

omit [CharP R p] in
/-- **Lemma 11.38.2, part 3.** If `D s = 0`, then `π(s) = s`. -/
theorem taylorProj_eq_self {s : R} (hs : D s = 0) (y : R) : taylorProj p D y s = s := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  unfold taylorProj
  rw [show range p = range (n + 1) by rw [hn], sum_range_succ', pow_zero, one_mul, invFact_zero, one_mul, pow_zero,
    Module.End.one_apply]
  have h : ∀ i, (D.toLinearMap ^ (i + 1)) s = 0 := fun i => by
    rw [pow_succ, Module.End.mul_apply]
    change (D.toLinearMap ^ i) (D s) = 0
    rw [hs, map_zero]
  simp [h]

omit [CharP R p] in
/-- **Lemma 11.38.2, part 4.** If `D c = 0`, then `π(c s) = c π(s)`. -/
theorem taylorProj_mul {c : R} (hc : D c = 0) (y s : R) :
    taylorProj p D y (c * s) = c * taylorProj p D y s := by
  unfold taylorProj
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm c s, derivation_pow_apply_mul_of_eq_zero D i s hc]
  ring

end Taylor

/-! ### Laurent monomials in powers -/

section Monomials

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι]

/-- A Laurent monomial in the powers `y_i ^ {n_i}` is a Laurent monomial in the `y_i`. -/
theorem laurentMonomial_pow (y : ι → L) (n : ι → ℕ) (c : ι → ℤ) :
    laurentMonomial (fun i => y i ^ n i) c = laurentMonomial y fun i => (n i : ℤ) * c i := by
  unfold laurentMonomial
  refine prod_congr rfl fun i _ => ?_
  rw [zpow_mul, zpow_natCast]

end Monomials

/-! ### The ring of the base field -/

section Base

variable (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

/-- The field `K`, as an intermediate field of `L` over `k`. -/
noncomputable def baseField : IntermediateField k L :=
  (IsScalarTower.toAlgHom k K L).fieldRange

variable {k K L}

theorem mem_baseField {x : L} : x ∈ baseField k K L ↔ x ∈ Set.range (algebraMap K L) := by
  rw [baseField, AlgHom.mem_fieldRange]
  rfl

variable (K)

/-- The ring `S ∩ K`, as a subalgebra of `K`. -/
def baseRing (S : Subalgebra k L) : Subalgebra k K :=
  S.comap (IsScalarTower.toAlgHom k K L)

theorem mem_baseRing {S : Subalgebra k L} {x : K} : x ∈ baseRing K S ↔ algebraMap K L x ∈ S :=
  Iff.rfl

/-- The ring `S ∩ K` of `K` is isomorphic to the ring `S ∩ K` of `L`. -/
noncomputable def baseEquiv (S : Subalgebra k L) :
    baseRing K S ≃ₐ[k] T3StepKernelRing.kerRing S (baseField k K L) :=
  AlgEquiv.ofBijective (((IsScalarTower.toAlgHom k K L).comp (baseRing K S).val).codRestrict _
    fun x => (T3StepKernelRing.mem_kerRing _ _).2 ⟨x.2, ⟨x, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨hS, c, hc⟩ := (T3StepKernelRing.mem_kerRing _ _).1 y.2
      refine ⟨⟨c, ?_⟩, Subtype.ext hc⟩
      change algebraMap K L c ∈ S
      rw [show algebraMap K L c = y from hc]
      exact hS⟩

variable {K}

@[simp]
theorem coe_baseEquiv (S : Subalgebra k L) (x : baseRing K S) :
    ((baseEquiv K S x : T3StepKernelRing.kerRing S (baseField k K L)) : L) =
      algebraMap K L x :=
  rfl

theorem algebraMap_baseEquiv_symm (S : Subalgebra k L)
    (w : T3StepKernelRing.kerRing S (baseField k K L)) :
    algebraMap K L ((baseEquiv K S).symm w : K) = w := by
  rw [← coe_baseEquiv, AlgEquiv.apply_symm_apply]

end Base

/-! ### The good ring of the base field -/

section Core

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
  [CharP L p]

open T3StepKernelRing T3StepKernelRegular T7UnobstructedStep T7RamifiedStep

omit [CharP K p] in
open scoped Classical in
/-- **Theorem 11.38.4, the assembly** (Volume 9 of the handbook). Let `L = K[z]` with `z ^ p = a`, and let `W` be a valuation ring of `L` over `V`. Let `S` be a local ring of `L` along `W`, essentially of finite type over the perfect field `k`, with fraction field `L` and dimension `m + 1`. Let `Y` be a family of `m + 1` generators of the maximal ideal of `S`, such that the values of `Y_1, ..., Y_m` are independent, and such that `Y_o ∈ K` for `o ≠ o₀`. Let `E` be a derivation of `S` over `k` with `E ^ p = 0`, `E (Y_{o₀}) = 1` and the kernel `S ∩ K`. Then the step is unobstructed. The ring `S ∩ K` is a good ring of `K` with the parameters `Y_o` for `o ≠ o₀` and `Y_{o₀} ^ p`, and the generator `Y_{o₀} ^ p` of the step is one of these parameters, so it is of type T. -/
theorem isUnobstructedStep_of_derivation {V : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = V) {a : K} {z : L} (hz : z ^ p = algebraMap K L a)
    (hL : Algebra.adjoin K {z} = ⊤) {m : ℕ} (S : Subalgebra k L) [IsLocalRing S]
    [Algebra.EssFiniteType k S] [IsFractionRing S L] (hSW : ∀ s : S, (s : L) ∈ W)
    (hSm : ∀ s : S, ¬ IsUnit s → W.valuation (s : L) < 1) (Y : Option (Fin m) → S)
    (hY : maximalIdeal S = Ideal.span (Set.range Y)) (hdim : ringKrullDim S = (m + 1 : ℕ))
    (hfree : ∀ c : Fin m → ℤ,
      W.valuation (laurentMonomial (fun i => (Y (some i) : L)) c) = 1 → c = 0)
    (o₀ : Option (Fin m)) (hYK : ∀ o, o ≠ o₀ → (Y o : L) ∈ Set.range (algebraMap K L))
    (E : Derivation k S S) (hE : E.toLinearMap ^ p = 0) (hE1 : E (Y o₀) = 1)
    (hker : ∀ f : S, E f = 0 ↔ (f : L) ∈ Set.range (algebraMap K L)) :
    IsUnobstructedStep k p m V a := by
  have : ExpChar L p := ExpChar.prime hp.out
  set F := baseField k K L
  set A := baseRing K S
  set e := baseEquiv K S
  have hF : ∀ x : L, x ^ p ∈ F := fun x => by
    rw [mem_baseField]
    have h := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL x
    rw [pow_one] at h
    exact h
  have hker' : ∀ f : S, E f = 0 ↔ (f : L) ∈ F := fun f => by rw [hker, mem_baseField]
  have hYF : ∀ o, o ≠ o₀ → (Y o : L) ∈ F := fun o ho => (mem_baseField).2 (hYK o ho)
  -- the parameters of `S ∩ K`
  let Z₀ : Option (Fin m) → kerRing S F := fun o =>
    if h : o = o₀ then powKer S F hF (Y o₀) else toKer S F (Y o) (hYF o h)
  let Z : Option (Fin m) → A := fun o => e.symm (Z₀ o)
  have hZ : ∀ o, algebraMap K L (Z o : K) = (Y o : L) ^ (if o = o₀ then p else 1) := by
    intro o
    simp only [Z, Z₀]
    split_ifs with h
    · rw [algebraMap_baseEquiv_symm, coe_powKer, h]
    · rw [algebraMap_baseEquiv_symm, coe_toKer, pow_one]
  -- the kernel ring
  have hmS : maximalIdeal S = Ideal.span (insert (Y o₀)
      (Set.range fun o : {o // o ≠ o₀} => Y o)) := by
    rw [hY]
    congr 1
    ext s
    simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists]
    constructor
    · rintro ⟨o, rfl⟩
      by_cases h : o = o₀
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨o, h, rfl⟩
    · rintro (rfl | ⟨o, -, rfl⟩)
      · exact ⟨o₀, rfl⟩
      · exact ⟨o, rfl⟩
  have hmK := maximalIdeal_kerRing_eq_span S F hF E hE hE1 hker'
    (fun o : {o // o ≠ o₀} => Y o) (fun o => hYF o o.2) hmS
  have : IsNoetherianRing (kerRing S F) := isNoetherianRing_kerRing S F hF
  have : IsLocalRing A := IsLocalRing.of_surjective' e.symm.toRingEquiv.toRingHom e.symm.surjective
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  have hdimA : ringKrullDim A = (m + 1 : ℕ) := by
    rw [← ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv, ringKrullDim_kerRing S F hF, hdim]
  have hmA : maximalIdeal A = Ideal.span (Set.range Z) := by
    rw [← map_ringEquiv_maximalIdeal e.symm.toRingEquiv, hmK, Ideal.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with rfl | ⟨o, rfl⟩
      · exact ⟨o₀, by simp [Z, Z₀]⟩
      · exact ⟨o, by simp [Z, Z₀, o.2]⟩
    · rintro ⟨o, rfl⟩
      by_cases h : o = o₀
      · subst h
        exact ⟨_, Set.mem_insert _ _, by simp [Z, Z₀]⟩
      · exact ⟨_, Set.mem_insert_of_mem _ ⟨⟨o, h⟩, rfl⟩, by simp [Z, Z₀, h]⟩
  set x' : Fin m → A := fun i => Z (some i)
  set t' : A := Z none
  have hspan : Ideal.span ((insert t' (univ.image x') : Finset A) : Set A) = maximalIdeal A := by
    rw [hmA, coe_insert_image_univ]
    congr 1
    ext w
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
    · rintro ⟨_ | i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
  have hcard := card_insert_image_univ_le t' x'
  rw [Fintype.card_fin] at hcard
  obtain ⟨hreg, hrsp, hcard'⟩ := isRegularLocalRing_of_span_eq _ hspan hcard hdimA
  obtain ⟨hinj, ht⟩ := injective_of_card_insert_image_univ (t := t') (ξ := x')
    (by rw [Fintype.card_fin, hcard'])
  -- the good ring
  have hAV : ∀ x : A, (x : K) ∈ V := fun x => by
    rw [← hW, ValuationSubring.mem_comap]
    exact hSW ⟨_, x.2⟩
  have hgood : IsGoodRing V A x' t' := by
    refine ⟨hreg, (Algebra.EssFiniteType.iff_of_algEquiv e).2 (essFiniteType_kerRing S F hF),
      ?_, hAV, ?_, hinj, ht, hrsp, ?_⟩
    · refine IsFractionRing.of_field A K fun y => ?_
      obtain ⟨b, hb, c, hc, -, hbc⟩ :=
        exists_eq_div_kerRing S F hF ((mem_baseField).2 ⟨y, rfl⟩)
      obtain ⟨hbS, b', rfl⟩ := (mem_kerRing S F).1 hb
      obtain ⟨hcS, c', rfl⟩ := (mem_kerRing S F).1 hc
      refine ⟨⟨b', hbS⟩, ⟨c', hcS⟩, (algebraMap K L).injective ?_⟩
      rw [hbc, map_div₀]
      rfl
    · intro x hx
      have h1 : ¬ IsUnit (e x) := fun h => hx (by simpa using h.map e.symm)
      rw [isUnit_kerRing_iff] at h1
      have h2 := hSm _ h1
      exact (valuation_map_lt_one_iff hW _).1 h2
    · intro c hc
      rw [← valuation_map_eq_one_iff hW, map_laurentMonomial] at hc
      simp only [x', hZ] at hc
      rw [laurentMonomial_pow] at hc
      have h0 := hfree _ hc
      funext i
      have h1 := congrFun h0 i
      have hn : ((if some i = o₀ then p else 1 : ℕ) : ℤ) ≠ 0 := by
        split_ifs
        · exact_mod_cast hp.out.ne_zero
        · exact one_ne_zero
      exact (mul_eq_zero.1 h1).resolve_left hn
  -- the generator
  have hθ : (Y o₀ : L) ∉ Set.range (algebraMap K L) := fun h => by
    have h1 := (hker _).2 h
    rw [hE1] at h1
    exact one_ne_zero h1
  have hg : algebraMap K L (Z o₀ : K) = (Y o₀ : L) ^ p := by rw [hZ]; simp
  refine ⟨A, x', t', hgood, (Z o₀ : K), memPthAdjoin_of_pow_eq hp.out.ne_zero hz hL hg.symm,
    T3StepDerivationAlgebra.not_pow_eq hθ hg, Or.inr ⟨x', t', hgood, ?_⟩⟩
  rcases o₀ with _ | i
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

end Core

/-! ### Corollary 11.38.5 -/

section Corollary

/-- A subsemiring that contains the `p`-th powers and a `p`-basis is the whole ring. -/
theorem mem_of_isRingPBasis {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] [CharP R p] {y : ι → R} (hB : IsRingPBasis p y) (P : Subsemiring R)
    (hpow : ∀ s : R, s ^ p ∈ P) (hy : ∀ l, y l ∈ P) (f : R) : f ∈ P := by
  obtain ⟨g, hg⟩ := hB.mem f
  rw [hg]
  refine sum_mem fun c _ => mul_mem (hpow _) ?_
  unfold taylorMonomial
  exact prod_mem fun l _ => pow_mem (hy l) _

variable {k K L : Type*} [Field k] [IsAlgClosed k] [Field K] [Field L] [Algebra k K]
  [Algebra K L] [Algebra k L] [IsScalarTower k K L] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  [CharP K p] [CharP L p]

open T3StepKernelRing T3StepKernelRegular T7UnobstructedStep T7RamifiedStep

omit [CharP k p] [CharP K p] in
/-- **The residue field of a ring along `W` is `k`.** Let `L = K[z]` with `z ^ p = a`, let `W` lie over `V`, and let the residue field of `V` be `k`. Then each local ring `S ⊆ W` of `L` over `k` has the residue field `k`. The residue of `s ^ p ∈ V` is a constant `d ^ p`, so `ν(s - d) < 1`. -/
theorem bijective_algebraMap_residueField {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) {a : K} {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) (S : Subalgebra k L)
    [IsLocalRing S] (hSW : ∀ s : S, (s : L) ∈ W) :
    Function.Bijective (algebraMap k (ResidueField S)) := by
  have : ExpChar L p := ExpChar.prime hp.out
  refine ⟨(algebraMap k (ResidueField S)).injective, fun r => ?_⟩
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨b, hb⟩ := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL (s : L)
  rw [pow_one] at hb
  have hbV : b ∈ V := by
    rw [← hW, ValuationSubring.mem_comap, hb]
    exact W.pow_mem (hSW s) p
  obtain ⟨c, hc⟩ := T2ChartStep.exists_valuation_sub_lt_one hres hbV
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have h1 : W.valuation ((s : L) - algebraMap k L d) < 1 := by
    have h2 : ((s : L) - algebraMap k L d) ^ p = algebraMap K L (b - algebraMap k K c) := by
      rw [sub_pow_char, map_sub, hb, ← hd, map_pow, map_pow, ← IsScalarTower.algebraMap_apply]
    have h3 : W.valuation (((s : L) - algebraMap k L d) ^ p) < 1 := by
      rw [h2]
      exact (valuation_map_lt_one_iff hW _).2 hc
    by_contra h4
    rw [not_lt] at h4
    rw [map_pow] at h3
    exact not_le.2 h3 (one_le_pow_of_one_le' h4 p)
  have h5 : algebraMap k S d - s ∈ maximalIdeal S := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h6 := valuation_mul_isUnit S W hSW hu.neg 1
    simp only [one_mul, map_one, neg_sub] at h6
    have h7 : ((s - algebraMap k S d : S) : L) = (s : L) - algebraMap k L d := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap]
    rw [← h7, h6] at h1
    exact lt_irrefl _ h1
  refine ⟨d, ?_⟩
  rw [IsScalarTower.algebraMap_apply k S (ResidueField S)]
  exact Ideal.Quotient.eq.2 h5

omit [CharP K p] in
open scoped Classical in
/-- **Corollary 11.38.5, part 1** (Volume 9 of the handbook). Let `k` be algebraically closed of characteristic `p`, let the residue field of `V` be `k`, let `L = K[z]` with `z ^ p = a`, where `a` is not a `p`-th power, and let `W` be a valuation ring of `L` over `V`. Let `S` be a good ring of `L` for `W` with the parameters `(X, T)`. If `m` of the `m + 1` parameters lie in `K`, then the step is unobstructed. The derivation `D` of `L` over `K` with `D θ = 1` for the last parameter `θ` maps `S` into `S`, because the parameters are a `p`-basis of `S` (Kunz). So Theorem 11.38.4 applies. -/
theorem isUnobstructedStep_of_isGoodRing {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) {a : K}
    (ha : ∀ b : K, b ^ p ≠ a) {z : L} (hz : z ^ p = algebraMap K L a)
    (hL : Algebra.adjoin K {z} = ⊤) {m : ℕ} {S : Subalgebra k L} {X : Fin m → S} {T : S}
    (hS : IsGoodRing W S X T) (o₀ : Option (Fin m))
    (hYK : ∀ o, o ≠ o₀ → ((o.elim T X : S) : L) ∈ Set.range (algebraMap K L)) :
    IsUnobstructedStep k p m V a := by
  obtain ⟨hreg, hess, hfr, hSW, hSm, hinj, hT, hrsp, hfree⟩ := hS
  have := hreg
  have := hess
  have := hfr
  have : ExpChar L p := ExpChar.prime hp.out
  have : CharP S p := charP_subalgebra S
  set F := baseField k K L
  have hF : ∀ x : L, x ^ p ∈ F := fun x => by
    rw [mem_baseField]
    have h := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL x
    rw [pow_one] at h
    exact h
  set Y : Option (Fin m) → S := fun o => o.elim T X
  have hrange : Set.range Y = insert T (Set.range X) := by
    ext s
    simp only [Set.mem_range, Set.mem_insert_iff, Option.exists, Y, Option.elim]
    exact or_congr eq_comm Iff.rfl
  have hY : maximalIdeal S = Ideal.span (Set.range Y) := by
    rw [hrange, ← hrsp.1, coe_insert_image_univ]
  have hTX : T ∉ univ.image X := fun h => by
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact hT ⟨i, hi⟩
  have hcard : (insert T (univ.image X)).card = m + 1 := by
    rw [card_insert_of_notMem hTX, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hdim : ringKrullDim S = (m + 1 : ℕ) := by
    rw [← hrsp.2, hcard]
  have hres' := bijective_algebraMap_residueField hres hW hz hL S hSW
  -- the parameters are a `p`-basis of `S`
  set y : Fin (m + 1) → S := Fin.cons T X
  have hyinj : Function.Injective y := Fin.cons_injective_iff.2 ⟨hT, hinj⟩
  have hyim : univ.image y = insert T (univ.image X) := by
    ext s
    simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, y, Fin.cons_zero,
      Fin.cons_succ]
    exact or_congr eq_comm Iff.rfl
  have hB : IsRingPBasis p y :=
    regularParametersArePBasis p k S hres' (m + 1) y hyinj (by rw [hyim]; exact hrsp)
  have hyY : ∀ l, ∃ o, y l = Y o := fun l => by
    refine Fin.cases ⟨none, ?_⟩ (fun i => ⟨some i, ?_⟩) l
    · simp [y, Y]
    · simp [y, Y]
  -- the last parameter is not in `K`
  have hθ : (Y o₀ : L) ∉ Set.range (algebraMap K L) := by
    intro hθ
    have hall : ∀ o, (Y o : L) ∈ F := fun o => by
      rw [mem_baseField]
      by_cases h : o = o₀
      · rw [h]
        exact hθ
      · exact hYK o h
    have hSF : ∀ s : S, (s : L) ∈ F := mem_of_isRingPBasis hB
      (F.toSubalgebra.comap S.val).toSubsemiring (fun s => hF _) fun l => by
        obtain ⟨o, ho⟩ := hyY l
        change ((y l : S) : L) ∈ F
        rw [ho]
        exact hall o
    obtain ⟨b, c, -, hbc⟩ := IsFractionRing.div_surjective (A := S) z
    have hzF : z ∈ F := by
      rw [← hbc]
      exact F.div_mem (hSF b) (hSF c)
    exact not_mem_range_of_pow_eq ha hz ((mem_baseField).1 hzF)
  -- the derivation of the step maps `S` into `S`
  have hstep := isPStep_of_adjoin_eq_top ha hz hL
  set δ := stepDerivation hstep hθ
  have hstab : ∀ f ∈ S, (δ.restrictScalars k) f ∈ S := by
    let P : Subsemiring S :=
      { carrier := {s | δ (s : L) ∈ S}
        mul_mem' := fun {u v} hu hv => by
          change δ ((u : L) * v) ∈ S
          rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
          exact S.add_mem (S.mul_mem u.2 hv) (S.mul_mem v.2 hu)
        one_mem' := by
          change δ ((1 : S) : L) ∈ S
          rw [Subalgebra.coe_one, Derivation.map_one_eq_zero]
          exact S.zero_mem
        add_mem' := fun {u v} hu hv => by
          change δ ((u : L) + v) ∈ S
          rw [map_add]
          exact S.add_mem hu hv
        zero_mem' := by
          change δ ((0 : S) : L) ∈ S
          rw [Subalgebra.coe_zero, map_zero]
          exact S.zero_mem }
    intro f hf
    have h := mem_of_isRingPBasis hB P (fun s => by
      change δ (((s ^ p : S)) : L) ∈ S
      rw [Subalgebra.coe_pow, T3StepKernelRegular.apply_pow_char_eq_zero δ]
      exact S.zero_mem) (fun l => by
        obtain ⟨o, ho⟩ := hyY l
        change δ ((y l : S) : L) ∈ S
        rw [ho]
        by_cases h : o = o₀
        · rw [h, stepDerivation_self]
          exact S.one_mem
        · rw [(stepDerivation_apply_eq_zero_iff hstep hθ).2 (hYK o h)]
          exact S.zero_mem) ⟨f, hf⟩
    exact h
  set E := restrictDerivation S (δ.restrictScalars k) hstab
  have hEpow : ∀ (n : ℕ) (f : S), ((E.toLinearMap ^ n) f : L) = (δ.toLinearMap ^ n) (f : L) := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  have hE : E.toLinearMap ^ p = 0 := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    rw [hEpow, stepDerivation_pow_eq_zero]
    rfl
  have hE1 : E (Y o₀) = 1 := Subtype.ext (stepDerivation_self hstep hθ)
  have hker : ∀ f : S, E f = 0 ↔ (f : L) ∈ Set.range (algebraMap K L) := fun f => by
    rw [← stepDerivation_apply_eq_zero_iff hstep hθ, ← Subalgebra.coe_eq_zero]
    rfl
  exact isUnobstructedStep_of_derivation hW hz hL S hSW hSm Y hY hdim hfree o₀ hYK E hE hE1 hker

end Corollary

end T7StepDerivation

end Singularity
