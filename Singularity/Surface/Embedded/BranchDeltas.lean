/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.BranchDeltaChart
import Singularity.Algebra.NormalLocus

/-!
# The multiset of the delta invariants of the singular branches

Handbook: Volume 4, Theorem 3.1.8, Steps 1 and 2, used in Volume 10, Appendix A.7.2(a).

Let `R` be a local ring and `I` the ideal of a curve germ. The branches of `V(I)` are the primes `P ⊇ I` other than `𝔪` (`Singularity.Algebra.branchPrimes`), and the singular ones are those with a positive delta invariant `δ(R/P)`. The multiset of these delta invariants (`Singularity.Algebra.branchDeltas`) is the first part of the invariant whose decrease ends Steps 1 and 2 of Volume 4, Theorem 3.1.8.

Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`, and `S` the local ring of the chart `R[𝔪/x]` at a maximal ideal `Q` that contains `x`. If the delta invariants of the branches of `I` are finite, then each element of the multiset of `IS` is less than some element of the multiset of `I` (`Singularity.Algebra.exists_lt_of_mem_branchDeltas_map`). This is `Singularity.Algebra.branchDelta_of_mem_branchPrimes_map`. So if the multiset of `I` is empty, then so is the multiset of `IS`, and otherwise replacing the multiset of `I` by the multisets at the points over `𝔪` goes down in the Dershowitz-Manna order.

The delta invariants are finite on a variety. A domain `A` essentially of finite type over a field has a finite normalization (`Singularity.Algebra.finite_integralClosure_of_essFiniteType`): `A` is a localization of a domain `D` of finite type, which has a finite normalization by Noether normalization, and an element integral over `A` has a multiple by a unit of `A` from `D` that is integral over `D`.

## Main results

* `Singularity.Algebra.finite_integralClosure_of_essFiniteType`: a domain essentially of finite type over a field has a finite normalization.
* `Singularity.Algebra.branchDelta_ne_top_of_mem_branchPrimes`: the branches of a curve germ on a local domain of dimension `2` essentially of finite type over a field have finite delta invariants.
* `Singularity.Algebra.branchDeltas`: the multiset of the positive delta invariants of the branches.
* `Singularity.Algebra.exists_lt_of_mem_branchDeltas_map`: each element of the multiset at a point of the exceptional curve is less than some element of the multiset below.

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Annals of Mathematics 107 (1978), 151 to 207.
* [CJS20] V. Cossart, U. Jannsen, S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, Springer, 2020, Theorem 0.3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open IsLocalRing Ideal

namespace Singularity.Algebra

/-! ### Finite normalization -/

section EssFiniteType

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.EssFiniteType k A]

include k

/-- A ring essentially of finite type over a field is Noetherian. -/
theorem isNoetherianRing_of_essFiniteType : IsNoetherianRing A :=
  IsLocalization.isNoetherianRing (Algebra.EssFiniteType.submonoid k A) A
    (Algebra.FiniteType.isNoetherianRing k (Algebra.EssFiniteType.subalgebra k A))

variable [IsDomain A] (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

/-- The field of fractions of a domain `A` essentially of finite type over `k` is a field of fractions of the subalgebra of finite type whose localization is `A`. -/
theorem isFractionRing_essFiniteType_subalgebra :
    IsFractionRing (Algebra.EssFiniteType.subalgebra k A) K := by
  set D := Algebra.EssFiniteType.subalgebra k A
  set M := Algebra.EssFiniteType.submonoid k A
  have hinj : Function.Injective (algebraMap D K) := by
    rw [IsScalarTower.algebraMap_eq D A K]
    exact (IsFractionRing.injective A K).comp Subtype.val_injective
  have : FaithfulSMul D K := (faithfulSMul_iff_algebraMap_injective D K).mpr hinj
  have hfrac : ∀ a : A, ∃ u v : D, algebraMap D K v ≠ 0 ∧
      algebraMap A K a * algebraMap D K v = algebraMap D K u := by
    intro a
    obtain ⟨⟨u, v⟩, h⟩ := IsLocalization.surj M a
    refine ⟨u, v, ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_apply D A K]
      exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
        (IsLocalization.map_units A v).ne_zero
    · rw [IsScalarTower.algebraMap_apply D A K, IsScalarTower.algebraMap_apply D A K, ← map_mul, h]
  refine IsFractionRing.of_field D K fun z => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hb0 : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero hb)
  obtain ⟨u, v, hv, ha⟩ := hfrac a
  obtain ⟨u', v', hv', hb'⟩ := hfrac b
  refine ⟨u * v', v * u', ?_⟩
  rw [map_mul, map_mul, ← ha, ← hb']
  field_simp

/-- **A domain essentially of finite type over a field has a finite normalization.** Let `A` be a domain essentially of finite type over a field `k`, with field of fractions `K`. Then the integral closure of `A` in `K` is a finite `A`-module. -/
theorem finite_integralClosure_of_essFiniteType : Module.Finite A (integralClosure A K) := by
  classical
  set D := Algebra.EssFiniteType.subalgebra k A
  set M := Algebra.EssFiniteType.submonoid k A
  have := isNoetherianRing_of_essFiniteType k A
  have := isFractionRing_essFiniteType_subalgebra k A K
  have hD := finite_integralClosure_of_isFractionRing k D K
  obtain ⟨T, hT⟩ := hD.fg_top
  let L : Submodule A K := Submodule.span A ((fun t : integralClosure D K => (t : K)) '' T)
  have hL : L.FG := Submodule.fg_span ((T.finite_toSet).image _)
  have hle : (integralClosure A K).toSubmodule ≤ L := by
    intro x hx
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
    have hmem : (⟨m • x, hm⟩ : integralClosure D K) ∈ Submodule.span D (T : Set _) := by
      rw [hT]
      exact Submodule.mem_top
    have hmL : ((⟨m • x, hm⟩ : integralClosure D K) : K) ∈ L := by
      refine Submodule.span_induction (p := fun (b : integralClosure D K) _ => (b : K) ∈ L) ?_ ?_ ?_ ?_ hmem
      · intro t ht
        exact Submodule.subset_span ⟨t, ht, rfl⟩
      · exact L.zero_mem
      · intro a b _ _ ha hb
        exact L.add_mem ha hb
      · intro d b _ hb
        change d • (b : K) ∈ L
        rw [← algebraMap_smul A d (b : K)]
        exact L.smul_mem _ hb
    obtain ⟨w, hw⟩ := (IsLocalization.map_units A m).exists_left_inv
    have hx : x = w • (m • x) := by
      rw [Submonoid.smul_def, Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply D A K, ← mul_assoc, ← map_mul, hw, map_one, one_mul]
    rw [hx]
    exact L.smul_mem w hmL
  have : IsNoetherian A L := isNoetherian_of_fg_of_noetherian L hL
  have := isNoetherian_of_le hle
  show Module.Finite A (integralClosure A K).toSubmodule
  infer_instance

end EssFiniteType

/-! ### Finite delta invariants -/

section Finite

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  [Algebra k R] [Algebra.EssFiniteType k R]

include k

/-- **The branches of a curve germ on a surface over a field have finite delta invariants.** Let `R` be a local domain of dimension `2` essentially of finite type over a field `k`, and let `I ≠ 0`. Then each branch `R/P` of `V(I)` has a finite delta invariant. -/
theorem branchDelta_ne_top_of_mem_branchPrimes (hd : ringKrullDim R = 2) {I : Ideal R}
    (hI : I ≠ ⊥) {P : Ideal R} (hP : P ∈ branchPrimes I) :
    branchDelta (R ⧸ P) (FractionRing (R ⧸ P)) ≠ ⊤ := by
  obtain ⟨hprime, hIP, -⟩ := hP
  have hP0 : P ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIP))
  have := krullDimLE_one_quotient hd hP0
  have := isNoetherianRing_of_essFiniteType k (R ⧸ P)
  have := finite_integralClosure_of_essFiniteType k (R ⧸ P) (FractionRing (R ⧸ P))
  exact branchDelta_ne_top _ _

end Finite

/-! ### The multiset of the delta invariants -/

section Multiset

variable {R : Type*} [CommRing R] [IsLocalRing R]

open Classical in
/-- The multiset of the positive delta invariants `δ(R/P)` of the branches `P` of `V(I)`, and `0` if there are infinitely many branches. -/
noncomputable def branchDeltas (I : Ideal R) : Multiset ℕ∞ :=
  if h : (branchPrimes I).Finite then
    (h.toFinset.val.map fun P => branchDelta (R ⧸ P) (FractionRing (R ⧸ P))).filter (· ≠ 0)
  else 0

theorem mem_branchDeltas {I : Ideal R} {z : ℕ∞} :
    z ∈ branchDeltas I ↔ (branchPrimes I).Finite ∧
      ∃ P ∈ branchPrimes I, branchDelta (R ⧸ P) (FractionRing (R ⧸ P)) = z ∧ z ≠ 0 := by
  unfold branchDeltas
  split_ifs with h
  · rw [Multiset.mem_filter, Multiset.mem_map]
    simp only [Finset.mem_val, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, hz⟩
      exact ⟨h, P, hP, rfl, hz⟩
    · rintro ⟨-, P, hP, rfl, hz⟩
      exact ⟨⟨P, hP, rfl⟩, hz⟩
  · simp only [Multiset.notMem_zero, false_iff, not_and]
    exact fun h' => absurd h' h

theorem branchDeltas_eq_zero_iff {I : Ideal R} (h : (branchPrimes I).Finite) :
    branchDeltas I = 0 ↔ ∀ P ∈ branchPrimes I, branchDelta (R ⧸ P) (FractionRing (R ⧸ P)) = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro H P hP
    by_contra h0
    exact H _ (mem_branchDeltas.mpr ⟨h, P, hP, rfl, h0⟩)
  · intro H z hz
    obtain ⟨-, P, hP, rfl, hz⟩ := mem_branchDeltas.mp hz
    exact hz (H P hP)

theorem branchPrimes_radical (I : Ideal R) : branchPrimes I.radical = branchPrimes I := by
  ext P
  refine ⟨fun ⟨hP, hle, hm⟩ => ⟨hP, le_radical.trans hle, hm⟩, fun ⟨hP, hle, hm⟩ => ?_⟩
  exact ⟨hP, hP.radical_le_iff.mpr hle, hm⟩

theorem branchDeltas_radical (I : Ideal R) : branchDeltas I.radical = branchDeltas I := by
  unfold branchDeltas
  have h := branchPrimes_radical I
  split_ifs with h1 h2 h2
  · have : h1.toFinset = h2.toFinset := by
      ext P
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, h]
    rw [this]
  · exact absurd (h ▸ h1) h2
  · exact absurd (h ▸ h2) h1
  · rfl

end Multiset

section Chart

variable {R : Type*} [CommRing R] [IsRegularLocalRing R] {x y : R}
  (Q : Ideal (blowupChart R x)) [Q.IsMaximal]
  {S : Type*} [CommRing S] [Algebra (blowupChart R x) S] [Algebra R S]
  [IsScalarTower R (blowupChart R x) S] [IsLocalization.AtPrime S Q] [IsLocalRing S]

include Q in
/-- **The singular branches go down under a point blowup.** Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`, let `S` be the local ring of the chart `R[𝔪/x]` at a maximal ideal `Q` that contains `x`, and let `I ≠ 0` be an ideal whose branches have finite delta invariants. Then each element of the multiset of the positive delta invariants of the branches of `IS` is less than some element of the multiset of `I`. -/
theorem exists_lt_of_mem_branchDeltas_map (hd : ringKrullDim R = 2)
    (hg : maximalIdeal R = span {x, y}) (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
    {I : Ideal R} (hI : I ≠ ⊥)
    (hfin : ∀ P ∈ branchPrimes I, branchDelta (R ⧸ P) (FractionRing (R ⧸ P)) ≠ ⊤) {z : ℕ∞}
    (hz : z ∈ branchDeltas (I.map (algebraMap R S))) : ∃ w ∈ branchDeltas I, z < w := by
  have := isDomain_of_isRegularLocalRing R
  obtain ⟨-, P', hP', rfl, hz0⟩ := mem_branchDeltas.mp hz
  rcases branchDelta_of_mem_branchPrimes_map Q hd hg hxQ hI hP' with h0 | ⟨-, hp, hle, hlt⟩
  · exact absurd h0 hz0
  · have hp0 : branchDelta (R ⧸ P'.under R) (FractionRing (R ⧸ P'.under R)) ≠ 0 :=
      fun h => hz0 (le_antisymm (h ▸ hle) bot_le)
    refine ⟨_, mem_branchDeltas.mpr ⟨finite_branchPrimes hd.le hI, _, hp, rfl, hp0⟩,
      hlt hp0 (hfin _ hp)⟩

end Chart

end Singularity.Algebra
