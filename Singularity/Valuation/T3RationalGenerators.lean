/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalHenselian

/-!
# Generators of the henselization when `d = m + 1`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree, on the completion and its `p`-degree. It proves Corollary 7.2.16, parts 1 and 3, of Volume 9 of the handbook (Corollary 6.8.13, parts 1 and 3), in the case `d = m + 1`.

Let `(K, V)` be in the setting of Target T3, inside an algebraically closed field `Ω` with a valuation subring `W` over `V`, and let `K^h` be the henselization of `K` in `Ω`. A generating family of `K^h` (`IsHenselianGeneratingFamily`) is a family `ζ = (ζ_0, ζ_1, ..., ζ_m)` in `Ω`, algebraically independent over `k`, with `h(k(ζ)) = K^h`, such that `ζ_1, ..., ζ_m` are not zero and have free values. These are the families of Corollary 7.2.16, part 1.

## Main definitions

* `Singularity.T3RationalGenerators.IsHenselianGeneratingFamily k K W ζ`: the family `ζ` is a generating family of `K^h` as in Corollary 7.2.16, part 1.

## Main results

* `Singularity.T3RationalGenerators.IsHenselianGeneratingFamily.mem_henselization`: each entry of a generating family lies in `K^h`.
* `Singularity.T3RationalGenerators.hasRationalHenselianSubfield_of_isHenselianGeneratingFamily`: Corollary 7.2.16, part 1, the claim HR(`K`). If `d = m + 1` and `K^h` has a generating family, then HR(`K`) holds.
* `Singularity.T3RationalGenerators.hasPropertyM_of_isHenselianGeneratingFamily`: Corollary 7.2.16, part 1, the claim M(`K`), with the named hypothesis `RationalM` for Proposition 3.50.7.
* `Singularity.T3RationalGenerators.exists_isHenselianGeneratingFamily`: the converse of part 3. If HR(`K`) holds with `x, t ∈ K`, then `ζ = (t, x_1, ..., x_m)` is a generating family of `K^h`.
* `Singularity.T3RationalGenerators.hasRationalHenselianSubfield_iff`: Corollary 7.2.16, part 3. If `d = m + 1`, then HR(`K`) holds if and only if `K^h` has a generating family.

## The proof

For part 1, put `t = ζ_0` and `x_i = ζ_i`. Each element of `K` lies in `K^h = h(k(ζ))`, so it is a limit of elements of `k(ζ) = k(x, t)` (`exists_valuation_sub_lt_of_mem_henselization`). This is the density condition of `hasRationalHenselianSubfield_of_dense_henselization` (Theorem 7.4.2, part 4, in `T3RationalHenselian`), and it gives HR(`K`).

For the converse, let HR(`K`) hold with `x, t ∈ K` and `K ⊆ E^h` for `E = k(x, t)`. Then `K/E` is separable (`isSeparable_of_le_henselization`), so `K` is algebraic over `E`. The field `K` has the transcendence degree `m + 1` over `k`, and `E` has `m + 1` generators, so `(t, x)` is a transcendence basis of `K` over `k` (`Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite`). Its image in `Ω` is algebraically independent. The field `E^h` is henselian and contains `K`, so it contains `K^h`. The field `K^h` is henselian and contains `E`, so it contains `E^h`. So `h(k(ζ)) = E^h = K^h`. The values of the `x_i` are free for `V`, so they are free for `W`, since `W` extends `V`.

The handbook proves part 1 with Theorem 7.2.15 and the perturbation of generators (Theorem 3.52.6). The proof here takes the other route of `T3RationalHenselian`: it embeds `K^h` in the completion of `K` and uses the automorphisms of Theorem 7.4.5. So it does not use Section 3.52.

## The scope

* The case `d = m + 1` is the hypothesis `IsAnalyticCompletion p r V`. The converse of part 3 holds with no condition on `d`.
* The claim M(`K`) of part 1 uses the named hypothesis `RationalM` (Theorem 3.47.2, part 3, in case (a), through Proposition 3.50.7), as in `T3Assembly`. The claim HR(`K`) does not use it.
* Theorem 7.2.15 and Section 3.52 are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: Corollary 7.2.16, parts 1 and 3, and Remark 7.2.17.
* The handbook, Volume 9, Section 6.8: Corollary 6.8.13, parts 1 and 3.
* The handbook, Volume 9, Section 7.4: Theorem 7.4.2, part 4.
-/

open IntermediateField

namespace Singularity

namespace T3RationalGenerators

open T1DescentAssembly T2Assembly T3Assembly T3RationalHenselian

universe u

section Defs

variable (k K : Type*) {Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] (W : ValuationSubring Ω)

/-- **A generating family of `K^h`** (Volume 9, Corollary 7.2.16, part 1, of the handbook). The family `ζ = (ζ_0, ..., ζ_m)` in `Ω` is algebraically independent over `k`, the henselization of `k(ζ)` in `Ω` is the henselization `K^h` of `K`, and `ζ_1, ..., ζ_m` are not zero and have free values. -/
def IsHenselianGeneratingFamily {r : ℕ} (ζ : Fin (r + 1) → Ω) : Prop :=
  AlgebraicIndependent k ζ ∧
    henselization W.valuation (adjoin k (Set.range ζ)) =
      henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ∧
    (∀ i : Fin r, ζ i.succ ≠ 0) ∧ HasFreeValues W fun i : Fin r => ζ i.succ

end Defs

section Generators

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {W : ValuationSubring Ω}

/-- The family `(ζ_0, ζ_1, ..., ζ_m)` has the entries `ζ_0` and `ζ_1, ..., ζ_m`. -/
theorem insert_range_succ {α : Type*} {r : ℕ} (ζ : Fin (r + 1) → α) :
    insert (ζ 0) (Set.range fun i : Fin r => ζ i.succ) = Set.range ζ := by
  ext a
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, rfl⟩

/-- Each entry of a generating family of `K^h` lies in `K^h`. -/
theorem IsHenselianGeneratingFamily.mem_henselization {r : ℕ} {ζ : Fin (r + 1) → Ω}
    (hζ : IsHenselianGeneratingFamily k K W ζ) (i : Fin (r + 1)) :
    ζ i ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange := by
  rw [← hζ.2.1]
  exact (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩)

end Generators

section HR

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] {W : ValuationSubring Ω}

/-- **Corollary 7.2.16, part 1, the claim HR.** Volume 9, Corollary 7.2.16, part 1, of the handbook (Corollary 6.8.13, part 1), in the case `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`, and let `ζ` be a generating family of the henselization `K^h` of `K` in `Ω`. Then HR(`K`) holds. -/
theorem hasRationalHenselianSubfield_of_isHenselianGeneratingFamily [Algebra.IsAlgebraic K Ω]
    (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V) {ζ : Fin (r + 1) → Ω}
    (hζ : IsHenselianGeneratingFamily k K W ζ) : HasRationalHenselianSubfield r k K V W := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy =>
    exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy
  refine hasRationalHenselianSubfield_of_dense_henselization hS hL (x := fun i => ζ i.succ)
    (t := ζ 0) (fun i => hζ.mem_henselization _) (hζ.mem_henselization 0) hζ.2.2.1 hζ.2.2.2
    (fun b y hy => ?_)
  have hb : algebraMap K Ω b ∈ henselization W.valuation (adjoin k (Set.range ζ)) := by
    rw [hζ.2.1]
    exact (isHenselizationIn_henselization W.valuation _).le ⟨b, rfl⟩
  rw [insert_range_succ]
  exact exists_valuation_sub_lt_of_mem_henselization W harch _ hb
    ((map_ne_zero (algebraMap K Ω)).mpr hy)

/-- **Corollary 7.2.16, part 1, the claim M.** Volume 9, Corollary 7.2.16, part 1, of the handbook (Corollary 6.8.13, part 1), in the case `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`, let the value group of `V` not be finitely generated, and let `ζ` be a generating family of `K^h`. Then `K` has the property M. The named hypothesis `RationalM` stands for Proposition 3.50.7, as in the handbook. -/
theorem hasPropertyM_of_isHenselianGeneratingFamily [Algebra.IsAlgebraic K Ω]
    [IsScalarTower k V K] (hM : RationalM.{u} p r) (hS : IsT2Setting r k K Ω V W)
    (hL : IsAnalyticCompletion p r V) (hfin : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ))
    {ζ : Fin (r + 1) → Ω} (hζ : IsHenselianGeneratingFamily k K W ζ) : HasPropertyM k V :=
  hasPropertyM_of_hasRationalHenselianSubfield hM hp.out hS hfin
    (hasRationalHenselianSubfield_of_isHenselianGeneratingFamily hS hL hζ)

omit [IsAlgClosed k] in
/-- **Corollary 7.2.16, part 3, the converse.** Volume 9, Corollary 7.2.16, part 3, of the handbook (Corollary 6.8.13, part 3). Let `(K, V)` be in the setting of Target T3, and let HR(`K`) hold with `x_1, ..., x_r, t ∈ K`. Then `(t, x_1, ..., x_r)` is a generating family of the henselization `K^h` of `K` in `Ω`. -/
theorem exists_isHenselianGeneratingFamily (hS : IsT2Setting r k K Ω V W)
    (hR : HasRationalHenselianSubfield r k K V W) :
    ∃ ζ : Fin (r + 1) → Ω, IsHenselianGeneratingFamily k K W ζ := by
  obtain ⟨x, t, hx, hfree, hle⟩ := hR
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set E : IntermediateField k K := adjoin k (insert t (Set.range x)) with hE
  set ζK : Fin (r + 1) → K := Fin.cons t x with hζK
  have hrangeK : Set.range ζK = insert t (Set.range x) := Fin.range_cons t x
  have hsucc : ∀ i : Fin r, ζK i.succ = x i := fun i => by simp [hζK]
  refine ⟨fun i => ι (ζK i), ?_, ?_, ?_, ?_⟩
  · have : Algebra.IsSeparable E K := isSeparable_of_le_henselization hle
    have halg : Algebra.IsAlgebraic (adjoin k (Set.range ζK)) K := by
      rw [hrangeK]
      infer_instance
    have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ζK)) K :=
      IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
    have hb : IsTranscendenceBasis k ζK :=
      Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k ζK
        (by rw [hS.data.trdeg, Cardinal.mk_fin]; simp)
    exact hb.1.map' (f := ι) ι.toRingHom.injective
  · have hF0 : adjoin k (Set.range fun i => ι (ζK i)) = E.map ι := by
      rw [hE, IntermediateField.adjoin_map, ← hrangeK, ← Set.range_comp]
      rfl
    rw [hF0]
    refine le_antisymm ?_ ?_
    · refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
        (isHenselizationIn_henselization W.valuation _).isHenselianIn ?_
      intro z hz
      obtain ⟨e, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
      exact (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨e, rfl⟩)
    · exact (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
        (isHenselizationIn_henselization W.valuation _).isHenselianIn hle
  · intro i
    simp only [hsucc]
    exact (map_ne_zero ι).mpr (hx i)
  · intro a ha
    refine hfree a ?_
    rw [valuation_eq_one_iff_of_comap_eq hS.comap_eq, map_laurentMonomial]
    simp only [hsucc] at ha
    exact ha

/-- **Corollary 7.2.16, part 3.** Volume 9, Corollary 7.2.16, part 3, of the handbook (Corollary 6.8.13, part 3), in the case `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`. Then HR(`K`) holds if and only if the henselization `K^h` of `K` in `Ω` has a generating family. -/
theorem hasRationalHenselianSubfield_iff [Algebra.IsAlgebraic K Ω] (hS : IsT2Setting r k K Ω V W)
    (hL : IsAnalyticCompletion p r V) :
    HasRationalHenselianSubfield r k K V W ↔
      ∃ ζ : Fin (r + 1) → Ω, IsHenselianGeneratingFamily k K W ζ :=
  ⟨exists_isHenselianGeneratingFamily hS, fun ⟨_, hζ⟩ =>
    hasRationalHenselianSubfield_of_isHenselianGeneratingFamily hS hL hζ⟩

end HR

end T3RationalGenerators

end Singularity
