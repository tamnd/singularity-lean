/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3QuotedInputs
import Singularity.Valuation.T3RationalSetting
import Singularity.Valuation.T1DominanceInputs

/-!
# Abhyankar subfields of the tower

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Lemma 7.4.17 of Volume 9 of the handbook (Lemma 6.9.7) from the theorem of Knaf and Kuhlmann, which is the named statement `Singularity.T3QuotedInputs.KnafKuhlmannTrivialBase`.

## Main results

* `Singularity.T3AbhyankarSubfield.exists_free_basis_henselization`: Lemma 7.4.17. Let `x ∈ Ω^m` have free values, let `u_i ^ p ^ n = x_i`, and let `l₀ ⊆ Ω` be a field that is finite over `K_n = k(u)`. Then there is `y ∈ l₀^m`, algebraically independent over `k`, with free values, such that `l₀ ⊆ h_Ω(k(y))`.
* `Singularity.T3AbhyankarSubfield.exists_free_basis_henselization_rankOne`: Lemma 7.4.17 for a valuation with an archimedean value group, from `KnafKuhlmannTrivialBaseRankOne`.
* `Singularity.T3AbhyankarSubfield.hasFreeValues_of_pow_eq`: the roots `u` of `x` have free values.
* `Singularity.T3AbhyankarSubfield.fg_restrictScalars`: the field `l₀` is finitely generated over `k`.
* `Singularity.T3AbhyankarSubfield.trdeg_restrictScalars`: `trdeg_k l₀ = m`.

## The proof

Let `a ∈ ℤ^m` with `ν(u^a) = 0`. Then `x^a = (u^a)^{p^n}` has the value `0`, so `a = 0`. So `u` has free values, and `u` is algebraically independent over `k`. Then `trdeg_k K_n = m`. The field `l₀` is finite over `K_n`, so it is algebraic over `K_n`, and `trdeg_k l₀ = m`. The field `K_n` is finitely generated over `k`, and `l₀` is finite over `K_n`, so `l₀` is finitely generated over `k`. The theorem of Knaf and Kuhlmann, applied to `l₀` with the elements `u` of free values, gives `y`.

## The scope

* The handbook says that `ν(y_1), ..., ν(y_m)` are linearly independent over `ℚ`. Here this is `HasFreeValues W y`, the independence over `ℤ`. The two are the same.
* The hypotheses on `Ω` are the hypotheses of `KnafKuhlmannTrivialBase`: the fields `k` and `Ω` are algebraically closed, the valuation is trivial on `k`, and the residue field of `Ω` is `k`. In the Setting of Definition 7.1.1 they hold for the field `Ω` of Section 7.2. The values of `x` are free by the Setting, since `K = k(x)`.
* The quoted theorem of Knaf and Kuhlmann is not proved. It is a hypothesis of the main theorem, by its name.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.14 and Lemma 7.4.17.
* The handbook, Volume 9, Section 6.9: Theorem 6.9.4 and Lemma 6.9.7.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Ann. Sci. École Norm. Sup. (4) 38 (2005), 833-846, Theorem 3.4.
-/

open IntermediateField

namespace Singularity

namespace T3AbhyankarSubfield

open T1DescentAssembly T3QuotedInputs

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-- **The roots have free values.** Let `u_i ^ N = x_i` for each `i`. If `x` has free values, then so has `u`. -/
theorem hasFreeValues_of_pow_eq (W : ValuationSubring Ω) {m N : ℕ} {x u : Fin m → Ω}
    (hu : ∀ i, u i ^ N = x i) (hx : HasFreeValues W x) : HasFreeValues W u := by
  intro a ha
  apply hx a
  have h : laurentMonomial x a = laurentMonomial u a ^ N := by
    unfold laurentMonomial
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hu i, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [h, map_pow, ha, one_pow]

variable {m : ℕ} {u : Fin m → Ω}

/-- **The field `l₀` is finitely generated.** A field that is finite over `k(u)` is finitely generated over `k`. -/
theorem fg_restrictScalars (l₀ : IntermediateField (adjoin k (Set.range u)) Ω)
    [FiniteDimensional (adjoin k (Set.range u)) l₀] : (l₀.restrictScalars k).FG := by
  have h1 : Algebra.EssFiniteType k (adjoin k (Set.range u)) :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range u))
  have h2 : Algebra.EssFiniteType k l₀ := .comp k (adjoin k (Set.range u)) l₀
  exact essFiniteType_iff.mp h2

/-- **The transcendence degree of `l₀`.** Let `u` be algebraically independent over `k`. A field that is finite over `k(u)` has the transcendence degree `m` over `k`. -/
theorem trdeg_restrictScalars (hu : AlgebraicIndependent k u)
    (l₀ : IntermediateField (adjoin k (Set.range u)) Ω)
    [FiniteDimensional (adjoin k (Set.range u)) l₀] :
    Algebra.trdeg k (l₀.restrictScalars k) = m := by
  have h1 := T3RationalSetting.trdeg_adjoin_range hu
  have h2 : Algebra.trdeg (adjoin k (Set.range u)) l₀ = 0 := trdeg_eq_zero
  have h3 := trdeg_add_eq (R := k) (S := adjoin k (Set.range u)) (A := l₀)
  rw [h1, h2, add_zero] at h3
  exact h3.symm

/-- **Abhyankar subfields** (Volume 9, Lemma 7.4.17 (Lemma 6.9.7) of the handbook). Assume the theorem of Knaf and Kuhlmann `KnafKuhlmannTrivialBase`. Let `k` and `Ω` be algebraically closed, let the valuation be trivial on `k`, and let the residue field of `Ω` be `k`. Let `x ∈ Ω^m` be nonzero with free values, let `p ≠ 0` and `u_i ^ p ^ n = x_i`, and let `l₀` be a field that is finite over `K_n = k(u)`. Then there is `y ∈ l₀^m`, algebraically independent over `k`, nonzero with free values, such that `l₀ ⊆ h_Ω(k(y))`. -/
theorem exists_free_basis_henselization (hKK : KnafKuhlmannTrivialBase.{u}) [IsAlgClosed k]
    [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {x : Fin m → Ω}
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues W x) {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    (hu : ∀ i, u i ^ p ^ n = x i) (l₀ : IntermediateField (adjoin k (Set.range u)) Ω)
    [FiniteDimensional (adjoin k (Set.range u)) l₀] :
    ∃ y : Fin m → Ω, (∀ i, y i ∈ l₀) ∧ AlgebraicIndependent k y ∧ (∀ i, y i ≠ 0) ∧
      HasFreeValues W y ∧ ∀ a ∈ l₀, a ∈ henselization W.valuation (adjoin k (Set.range y)) := by
  have hu0 : ∀ i, u i ≠ 0 := fun i => ne_zero_pow (pow_ne_zero n hp) (by rw [hu i]; exact hx0 i)
  have huf : HasFreeValues W u := hasFreeValues_of_pow_eq W hu hx
  have hind : AlgebraicIndependent k u :=
    T1DominanceInputs.algebraicIndependent_of_hasFreeValues hk hu0 huf
  have hmem : ∀ i, u i ∈ l₀.restrictScalars k := fun i =>
    l₀.algebraMap_mem ⟨u i, subset_adjoin k _ ⟨i, rfl⟩⟩
  obtain ⟨y, hyl, hyind, hy0, hyf, hyh⟩ := hKK k Ω W hk hres (l₀.restrictScalars k) m
    (fg_restrictScalars l₀) (trdeg_restrictScalars hind l₀) ⟨u, hmem, hu0, huf⟩
  exact ⟨y, hyl, hyind, hy0, hyf, fun a ha => hyh a ha⟩

/-- **Abhyankar subfields, in rank one** (Volume 9, Lemma 7.4.17 (Lemma 6.9.7) of the handbook). This is `exists_free_basis_henselization` for a valuation ring `W` with an archimedean value group, from the form `KnafKuhlmannTrivialBaseRankOne` of the theorem of Knaf and Kuhlmann. -/
theorem exists_free_basis_henselization_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u})
    [IsAlgClosed k] [IsAlgClosed Ω] (W : ValuationSubring Ω) [MulArchimedean W.ValueGroupˣ]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {x : Fin m → Ω}
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues W x) {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    (hu : ∀ i, u i ^ p ^ n = x i) (l₀ : IntermediateField (adjoin k (Set.range u)) Ω)
    [FiniteDimensional (adjoin k (Set.range u)) l₀] :
    ∃ y : Fin m → Ω, (∀ i, y i ∈ l₀) ∧ AlgebraicIndependent k y ∧ (∀ i, y i ≠ 0) ∧
      HasFreeValues W y ∧ ∀ a ∈ l₀, a ∈ henselization W.valuation (adjoin k (Set.range y)) := by
  have hu0 : ∀ i, u i ≠ 0 := fun i => ne_zero_pow (pow_ne_zero n hp) (by rw [hu i]; exact hx0 i)
  have huf : HasFreeValues W u := hasFreeValues_of_pow_eq W hu hx
  have hind : AlgebraicIndependent k u :=
    T1DominanceInputs.algebraicIndependent_of_hasFreeValues hk hu0 huf
  have hmem : ∀ i, u i ∈ l₀.restrictScalars k := fun i =>
    l₀.algebraMap_mem ⟨u i, subset_adjoin k _ ⟨i, rfl⟩⟩
  obtain ⟨y, hyl, hyind, hy0, hyf, hyh⟩ := hKK k Ω W inferInstance hk hres
    (l₀.restrictScalars k) m (fg_restrictScalars l₀) (trdeg_restrictScalars hind l₀)
    ⟨u, hmem, hu0, huf⟩
  exact ⟨y, hyl, hyind, hy0, hyf, fun a ha => hyh a ha⟩

end T3AbhyankarSubfield

end Singularity
