/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# The criterion of MacLane: separable extensions keep `p`-th powers free

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves the direction (1) ⇒ (2) of the criterion of MacLane (Stacks Tag 030W). Let `L | K` be an extension of fields of characteristic `p`. If `L | K` is separable in the sense of Mathlib (`Algebra.IsTranscendentalSeparable`: each finitely generated subextension has a separating transcendence basis), then the `p`-th powers of a finite family of elements of `L` that is linearly independent over `K` are linearly independent over `K`.

Mathlib proves the direction (2) ⇒ (1) in `Mathlib/FieldTheory/SeparablyGenerated.lean`. With this file, the two conditions are equivalent.

## Main definitions

* `Singularity.Algebra.MacLaneCriterion.PreservesPIndep p K L`: each finite subset of `K` that is linearly independent over `K^p` stays linearly independent over `L^p`. The coefficients in `K^p` and in `L^p` are written as `p`-th powers, so no subfield enters the statement.

## Main results

* `Singularity.Algebra.MacLaneCriterion.coeff_pow_smul`: in characteristic `p`, the coefficient of `X^(p α)` in `P ^ p` is the `p`-th power of the coefficient of `X^α` in `P`.
* `Singularity.Algebra.MacLaneCriterion.preservesPIndep_adjoin`: a purely transcendental extension `K(t) | K` has the property `PreservesPIndep`.
* `Singularity.Algebra.MacLaneCriterion.preservesPIndep_of_linearIndependent_pow`: if the `p`-th powers of free families stay free, then `PreservesPIndep` holds. With the result of Mathlib for separable algebraic extensions, a separable algebraic extension has the property `PreservesPIndep`.
* `Singularity.Algebra.MacLaneCriterion.PreservesPIndep.trans`: the property `PreservesPIndep` goes up a tower `K ⊆ E ⊆ L`.
* `Singularity.Algebra.MacLaneCriterion.linearIndependent_pow_of_preservesPIndep`: if `PreservesPIndep` holds, then the `p`-th powers of free families stay free.
* `Singularity.Algebra.MacLaneCriterion.linearIndependent_pow_of_isTranscendentalSeparable` and `Singularity.Algebra.MacLaneCriterion.linearIndepOn_pow_of_isTranscendentalSeparable`: the direction (1) ⇒ (2) of the criterion of MacLane.

## The proof

Let `s ⊆ L` be finite and free over `K`. The field `L' = K(s)` is finitely generated, so it has a separating transcendence basis `t`: `L'` is separable and algebraic over `E = K(t)`. The extension `E | K` has the property `PreservesPIndep`: a relation `∑ y_b ^ p b = 0` with `y_b ∈ K(t)` gives, after a common denominator, a relation between polynomials in `t`, and the coefficient of `t^(p α)` is `∑ (c_{b,α})^p b`. The extension `L' | E` has the property by the result of Mathlib `LinearIndependent.map_pow_expChar_pow_of_isSeparable`. So `L' | K` has the property. Last, let `∑ c_i s_i ^ p = 0` with `c_i ∈ K`, choose a subset `b` of the `c_i` that is a basis of their span over `K^p`, and write `c_i = ∑ a_{ib} ^ p b`. Then `∑_b (∑_i a_{ib} s_i) ^ p b = 0`, so `∑_i a_{ib} s_i = 0` for each `b`, so each `a_{ib}` is `0`.

## References

* The Stacks project, Tag 030W (the criterion of MacLane), (1) ⇒ (2).
* S. MacLane, Modular fields. I. Separating transcendence bases, Duke Math. J. 5 (1939).
-/

open Module

namespace Singularity.Algebra

namespace MacLaneCriterion

variable (p : ℕ) (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- **Linear independence over the `p`-th powers stays.** Each finite subset `B` of `K` that is linearly independent over `K^p` stays linearly independent over `L^p`. The coefficients in `K^p` and `L^p` are written as `p`-th powers. -/
def PreservesPIndep : Prop :=
  ∀ B : Finset K, (∀ a : K → K, ∑ b ∈ B, a b ^ p * b = 0 → ∀ b ∈ B, a b = 0) →
    ∀ y : K → L, ∑ b ∈ B, y b ^ p * algebraMap K L b = 0 → ∀ b ∈ B, y b = 0

variable {p K L} [hp : Fact p.Prime]

/-- **The coefficients of a `p`-th power.** In characteristic `p`, the coefficient of `X^(p α)` in `P ^ p` is the `p`-th power of the coefficient of `X^α` in `P`. -/
theorem coeff_pow_smul {σ R : Type*} [CommRing R] [CharP R p] (P : MvPolynomial σ R)
    (α : σ →₀ ℕ) : (P ^ p).coeff (p • α) = P.coeff α ^ p := by
  have h : frobenius (MvPolynomial σ R) p =
      (MvPolynomial.map (frobenius R p)).comp (MvPolynomial.expand p).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [frobenius_def])
      (fun i => by simp [frobenius_def])
  have h' := congrArg (fun f => f P) h
  simp only [frobenius_def, RingHom.coe_comp, Function.comp_apply] at h'
  rw [h', MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.coeff_expand_smul p hp.out.ne_zero, frobenius_def]

/-- **A free subset of a finite set.** Each finite subset `s` of a vector space contains a finite subset `c` that is linearly independent and spans the same subspace. -/
theorem exists_finset_linearIndependent (F : Type*) {V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (s : Finset V) :
    ∃ c : Finset V, c ⊆ s ∧ Submodule.span F (c : Set V) = Submodule.span F (s : Set V) ∧
      LinearIndependent F ((↑) : c → V) := by
  obtain ⟨c, hcs, hspan, hc⟩ := exists_linearIndependent F (s : Set V)
  lift c to Finset V using s.finite_toSet.subset hcs
  exact ⟨c, Finset.coe_subset.1 hcs, hspan, hc⟩

/-- **A common denominator.** Each element `x` of `K(S)` has a multiple `x s` in `K[S]` with `s ∈ K[S]` not zero. -/
theorem exists_mul_mem_adjoin {M : Type*} [Field M] [Algebra K M] {S : Set M}
    (x : IntermediateField.adjoin K S) :
    ∃ s ∈ Algebra.adjoin K S, s ≠ 0 ∧ (x : M) * s ∈ Algebra.adjoin K S := by
  obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
  by_cases h0 : s = 0
  · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [hx, h0, div_zero, zero_mul]
    exact Subalgebra.zero_mem _
  · refine ⟨s, hs, h0, ?_⟩
    rw [hx, div_mul_cancel₀ _ h0]
    exact hr

/-- **A purely transcendental extension keeps `p`-independence.** Let `S ⊆ M` be algebraically independent over `K`. Then each finite subset of `K` that is linearly independent over `K^p` stays linearly independent over `K(S)^p`. -/
theorem preservesPIndep_adjoin [CharP K p] {M : Type*} [Field M] [Algebra K M] {S : Set M}
    (hS : AlgebraicIndependent K ((↑) : S → M)) :
    PreservesPIndep p K (IntermediateField.adjoin K S) := by
  classical
  intro B hB y hy
  have hyM : ∑ b ∈ B, (y b : M) ^ p * algebraMap K M b = 0 := by
    have h := congrArg (algebraMap (IntermediateField.adjoin K S) M) hy
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl
  choose s hsmem hs0 hsx using fun b => exists_mul_mem_adjoin (y b)
  set D := ∏ b ∈ B, s b with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hs0 b
  have hmem : ∀ b ∈ B, (y b : M) * D ∈ Algebra.adjoin K S := fun b hb => by
    rw [hD, ← Finset.mul_prod_erase B s hb, ← mul_assoc]
    exact Subalgebra.mul_mem _ (hsx b) (Subalgebra.prod_mem _ fun c _ => hsmem c)
  have hrange : Algebra.adjoin K S = (MvPolynomial.aeval ((↑) : S → M)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe]
  have hP : ∀ b ∈ B, ∃ P : MvPolynomial S K, MvPolynomial.aeval ((↑) : S → M) P = y b * D :=
    fun b hb => by
      have h := hmem b hb
      rw [hrange] at h
      exact h
  choose! P hP using hP
  have hsum : ∑ b ∈ B, MvPolynomial.C b * P b ^ p = 0 := by
    refine hS.eq_zero_of_aeval_eq_zero _ ?_
    rw [map_sum]
    have : ∑ b ∈ B, MvPolynomial.aeval ((↑) : S → M) (MvPolynomial.C b * P b ^ p) =
        D ^ p * ∑ b ∈ B, (y b : M) ^ p * algebraMap K M b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [map_mul, map_pow, hP b hb, MvPolynomial.aeval_C]
      ring
    rw [this, hyM, mul_zero]
  have hcoeff : ∀ b ∈ B, P b = 0 := by
    intro b hb
    ext α
    have h := congrArg (fun Q : MvPolynomial S K => Q.coeff (p • α)) hsum
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_pow_smul,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    refine (hB (fun c => (P c).coeff α) ?_ b hb).trans ?_
    · rw [← h]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · simp
  intro b hb
  have h := hP b hb
  rw [hcoeff b hb, map_zero] at h
  have h' : (y b : M) = 0 := (mul_eq_zero.1 h.symm).resolve_right hD0
  exact Subtype.ext h'

/-- **Free `p`-th powers give `p`-independence that stays.** If the `p`-th powers of each finite subset of `L` that is free over `K` are free over `K`, then each finite subset of `K` that is linearly independent over `K^p` stays linearly independent over `L^p`. -/
theorem preservesPIndep_of_linearIndependent_pow [CharP L p]
    (H : ∀ (s : Finset L), LinearIndependent K ((↑) : s → L) →
      LinearIndependent K (fun x : s => (x : L) ^ p)) :
    PreservesPIndep p K L := by
  classical
  intro B hB y hy
  obtain ⟨c, -, hspan, hc⟩ := exists_finset_linearIndependent K (B.image y)
  have hcp := Fintype.linearIndependent_iff.1 (H c hc)
  have hmem : ∀ b ∈ B, ∃ a : L → K, a.support ⊆ c ∧ ∑ t ∈ c, a t • t = y b := fun b hb =>
    Submodule.mem_span_finset.1 (hspan ▸ Submodule.subset_span
      (Finset.mem_coe.2 (Finset.mem_image_of_mem y hb)))
  choose! a _ ha using hmem
  have hsum : ∑ t : c, (∑ b ∈ B, a b t ^ p * b) • ((t : L) ^ p) = 0 := by
    rw [Finset.sum_coe_sort c (fun t => (∑ b ∈ B, a b t ^ p * b) • (t ^ p)), ← hy]
    have : ∑ b ∈ B, y b ^ p * algebraMap K L b =
        ∑ b ∈ B, (∑ t ∈ c, a b t • t) ^ p * algebraMap K L b :=
      Finset.sum_congr rfl fun b hb => by rw [ha b hb]
    rw [this]
    simp only [Algebra.smul_def, sum_pow_char, mul_pow, Finset.sum_mul, map_sum, map_mul,
      map_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  intro b hb
  rw [← ha b hb]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [hB (fun b => a b t) (hcp _ hsum ⟨t, ht⟩) b hb, zero_smul]

omit hp in
/-- **A tower keeps `p`-independence.** If `E | K` and `L | E` have the property `PreservesPIndep`, then `L | K` has it. -/
theorem PreservesPIndep.trans {E : Type*} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (h1 : PreservesPIndep p K E) (h2 : PreservesPIndep p E L) :
    PreservesPIndep p K L := by
  classical
  intro B hB y hy
  have hinj := (algebraMap K E).injective
  have hB' : ∀ a : E → E, ∑ e ∈ B.image (algebraMap K E), a e ^ p * e = 0 →
      ∀ e ∈ B.image (algebraMap K E), a e = 0 := by
    intro a ha e he
    rw [Finset.sum_image fun x _ z _ h => hinj h] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    exact h1 B hB (fun b => a (algebraMap K E b)) ha b hb
  have hz := h2 _ hB' (fun e => y (Function.invFun (algebraMap K E) e)) (by
    rw [Finset.sum_image fun x _ z _ h => hinj h, ← hy]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Function.leftInverse_invFun hinj b, ← IsScalarTower.algebraMap_apply])
  intro b hb
  have := hz (algebraMap K E b) (Finset.mem_image_of_mem _ hb)
  rwa [Function.leftInverse_invFun hinj b] at this

/-- **`p`-independence that stays gives free `p`-th powers.** Let each finite subset of `K` that is linearly independent over `K^p` stay linearly independent over `L^p`. If a finite family `y` of `L` is linearly independent over `K`, then the family of the `p`-th powers `y_i ^ p` is linearly independent over `K`. -/
theorem linearIndependent_pow_of_preservesPIndep [CharP K p] [CharP L p]
    (hD : PreservesPIndep p K L) {κ : Type*} [Finite κ] {y : κ → L}
    (hy : LinearIndependent K y) : LinearIndependent K (fun i => y i ^ p) := by
  classical
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff] at hy ⊢
  intro g hg i
  let K0 : Subfield K := (frobenius K p).fieldRange
  have hK0 : ∀ x : K0, ∃ r : K, r ^ p = (x : K) := fun x => by
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.1 x.2
    exact ⟨r, hr⟩
  have hpow : ∀ r : K, r ^ p ∈ K0 := fun r => RingHom.mem_fieldRange.2 ⟨r, rfl⟩
  obtain ⟨C, -, hspan, hC⟩ := exists_finset_linearIndependent K0 (Finset.univ.image g)
  have hmem : ∀ j, ∃ a : K → K0, a.support ⊆ C ∧ ∑ t ∈ C, a t • t = g j := fun j =>
    Submodule.mem_span_finset.1 (hspan ▸ Submodule.subset_span
      (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_univ j))))
  choose a _ ha using hmem
  choose r hr using fun j t => hK0 (a j t)
  have e : ∀ j, g j = ∑ t ∈ C, r j t ^ p * t := fun j => by
    rw [← ha j]
    refine Finset.sum_congr rfl fun t _ => ?_
    show (a j t : K) * t = _
    rw [hr]
  have hCB : ∀ a' : K → K, ∑ b ∈ C, a' b ^ p * b = 0 → ∀ b ∈ C, a' b = 0 := by
    intro a' ha' b hb
    have hs : ∑ t : C, ((⟨a' t ^ p, hpow _⟩ : K0) • (t : K)) = ∑ t ∈ C, a' t ^ p * t :=
      Finset.sum_coe_sort C (fun t => a' t ^ p * t)
    have h := Fintype.linearIndependent_iff.1 hC _ (hs.trans ha') ⟨b, hb⟩
    exact (pow_eq_zero_iff hp.out.ne_zero).1 (congrArg Subtype.val h)
  have hsum : ∑ b ∈ C, (∑ j, r j b • y j) ^ p * algebraMap K L b = 0 := by
    rw [← hg]
    simp only [e, Algebra.smul_def, sum_pow_char, mul_pow, Finset.sum_mul, map_sum, map_mul,
      map_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have h0 := hD C hCB (fun b => ∑ j, r j b • y j) hsum
  rw [e i]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [hy (fun j => r j t) (h0 t ht) i, zero_pow hp.out.ne_zero, zero_mul]

/-- **The criterion of MacLane, (1) ⇒ (2), for families.** Stacks Tag 030W. Let `L | K` be separable in the sense of Mathlib: each finitely generated subextension has a separating transcendence basis. If a finite family `y` of elements of `L` is linearly independent over `K`, then the family of the `p`-th powers `y_i ^ p` is linearly independent over `K`. -/
theorem linearIndependent_pow_of_isTranscendentalSeparable [CharP K p]
    [Algebra.IsTranscendentalSeparable K L] {κ : Type*} [Finite κ] {y : κ → L}
    (hy : LinearIndependent K y) : LinearIndependent K (fun i => y i ^ p) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let L' := IntermediateField.adjoin K (Set.range y)
  have : CharP L' p := charP_of_injective_algebraMap (algebraMap K L').injective p
  have hfin : Algebra.EssFiniteType K L' := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range y))
  obtain ⟨t, ht, hsep⟩ :=
    (Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated (k := K) (K := L) L'
      hfin).isSeparable
  let E := IntermediateField.adjoin K t
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hKE : PreservesPIndep p K E := preservesPIndep_adjoin ht.1
  have hEL : PreservesPIndep p E L' := preservesPIndep_of_linearIndependent_pow fun s hs => by
    simpa only [pow_one] using hs.map_pow_expChar_pow_of_isSeparable p 1
  have hKL := hKE.trans hEL
  let y' : κ → L' := fun i => ⟨y i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hy' : LinearIndependent K y' := LinearIndependent.of_comp L'.val.toLinearMap hy
  have h := (linearIndependent_pow_of_preservesPIndep hKL hy').map' L'.val.toLinearMap
    (LinearMap.ker_eq_bot.2 L'.val.toRingHom.injective)
  simpa [y', Function.comp_def] using h

/-- **The criterion of MacLane, (1) ⇒ (2).** Stacks Tag 030W. Let `L | K` be separable in the sense of Mathlib. If a finite subset `s` of `L` is linearly independent over `K`, then the set of the `p`-th powers of its elements is linearly independent over `K`. This is the hypothesis `H` of `Mathlib/FieldTheory/SeparablyGenerated.lean`. -/
theorem linearIndepOn_pow_of_isTranscendentalSeparable [CharP K p]
    [Algebra.IsTranscendentalSeparable K L] (s : Finset L)
    (hs : LinearIndepOn K id (s : Set L)) : LinearIndepOn K (· ^ p) (s : Set L) :=
  linearIndependent_pow_of_isTranscendentalSeparable hs

end MacLaneCriterion

end Singularity.Algebra
