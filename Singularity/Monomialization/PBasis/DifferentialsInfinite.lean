/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Differentials
import Singularity.Monomialization.PBasis.Infinite

/-!
# `p`-bases and differentials, for an arbitrary `p`-basis

This file proves Theorem 3.3.4(a) and (b) of Volume 10 of the handbook for a field `K` of characteristic `p` with an arbitrary, possibly infinite, `p`-basis `B` (Definition 3.2.1, in the form `Singularity.IsPBasisSet`). The absolute differentials are `Ω_K = Ω[K⁄ℤ]`, and the absolute derivations into a `K`-vector space `M` are `Derivation ℤ K M`. The finite case is in `Singularity.Monomialization.PBasis.Differentials`.

## Main results

* `Singularity.exists_derivation_eq_one`: if `K^p ⊆ L`, `b ∉ L` and `K = L(b)`, there is a derivation `D : K → K` over `L` with `D b = 1` (Theorem 3.3.4, proof).
* `Singularity.IsPBasisSet.exists_derivation`: the derivation `∂_b` of a `p`-basis, with `∂_b b = 1` and `∂_b b' = 0` for the other `b' ∈ B`.
* `Singularity.IsPBasisSet.kaehlerBasis`: the differentials `db`, `b ∈ B`, are a basis of `Ω_K`, so `Ω_K = ⊕_{b ∈ B} K db` (part (a)).
* `Singularity.IsPBasisSet.derivationEquiv` and `Singularity.IsPBasisSet.existsUnique_derivation`: `D ↦ (D b)_b` is an isomorphism `Der(K, M) ≅ M^B` (part (a)).
* `Singularity.IsPBasisSet.rank_kaehlerDifferential` and `Singularity.IsPBasisSet.pDegree_eq_rank_kaehlerDifferential`: `dim_K Ω_K = |B| = pdeg K` (part (a)).
* `Singularity.isPIndependentSet_iff_linearIndependent_kaehlerD`: a set `S ⊆ K` is `p`-independent if and only if the `ds`, `s ∈ S`, are linearly independent (part (b)).
* `Singularity.isPBasisSet_iff_kaehlerD`: `S` is a `p`-basis if and only if the `ds` are a basis of `Ω_K` (part (b)).

## The proof

Let `b ∈ B` and `L = K^p(B ∖ {b})`. Then `b ∉ L` by `p`-independence, `K = L(b)`, and `b^p ∈ L`. The polynomial `X^p - b^p` is irreducible over `L`, since a `p`-th root of `b^p` in `L` would be `b`, so it is the minimal polynomial of `b`. Its derivative is `p X^{p-1} = 0`, so `g(b) ↦ g'(b)` is a well defined derivation `∂_b` of `K = L[X]/(X^p - b^p)` over `L`, with `∂_b b = 1` and `∂_b b' = 0` for `b' ∈ B ∖ {b}`. These derivations show that the `db` are linearly independent. They span `Ω_K`, since the elements whose differential lies in the span form a subfield containing `K^p` and `B` (`Singularity.kaehlerD_mem_span_of_mem_adjoin`). Part (b) follows by extending a `p`-independent set to a `p`-basis (Theorem 3.2.3(a)), and by using `∂_b` for an element `b` of that `p`-basis outside `S`.

## What is not here

Part (c) of Theorem 3.3.4 for an infinite `p`-basis.
-/

open Module Polynomial Cardinal Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The derivation of a purely inseparable step** (Theorem 3.3.4 of Volume 10 of the handbook, proof). Let `L → K` be a field extension with `K^p ⊆ L`, let `b ∈ K` lie outside `L`, and suppose `K = L(b)`. Then there is a derivation `D : K → K` over `L` with `D b = 1`. The minimal polynomial of `b` over `L` is `X^p - b^p`, since a `p`-th root of `b^p` in `L` would be `b`; its derivative vanishes, so `g(b) ↦ g'(b)` is well defined. -/
theorem exists_derivation_eq_one {L : Type*} [Field L] [Algebra L K] {b : K}
    (hpow : ∀ x : K, x ^ p ∈ (algebraMap L K).range) (hb : b ∉ (algebraMap L K).range)
    (hgen : ∀ x : K, x ∈ IntermediateField.adjoin L {b}) :
    ∃ D : Derivation L K K, D b = 1 := by
  obtain ⟨a, ha⟩ := hpow b
  set m : L[X] := X ^ p - C a with hm_def
  have hirr : Irreducible m := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun c hc => hb ⟨c, frobenius_inj K p ?_⟩
    rw [frobenius_def, frobenius_def, ← map_pow, hc, ha]
  have hm : aeval b m = 0 := by simp [m, ha]
  have hmonic : m.Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hmin : m = minpoly L b := minpoly.eq_of_irreducible_of_monic hirr hm hmonic
  have hint : IsIntegral L b := ⟨m, hmonic, by rwa [← aeval_def]⟩
  have hsurj : Function.Surjective (aeval (R := L) b) := by
    intro x
    have hx := hgen x
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hdm : aeval b (derivative m) = 0 := by
    simp [m, derivative_X_pow]
  have hd : ∀ g : L[X], aeval b g = 0 → aeval b (derivative' g) = 0 := by
    intro g hg
    obtain ⟨h, rfl⟩ := hmin ▸ minpoly.dvd L b hg
    simp [hm, hdm]
  refine ⟨Derivation.liftOfSurjective hsurj hd, ?_⟩
  have := Derivation.liftOfSurjective_apply hsurj hd X
  simpa using this

variable {B : Set K}

/-- **The derivation `∂_b` of a `p`-basis** (Theorem 3.3.4(a) of Volume 10 of the handbook, proof). Let `B` be a `p`-basis of `K` and `b ∈ B`. There is a derivation `∂_b : K → K` with `∂_b b = 1` and `∂_b b' = 0` for every other `b' ∈ B`. It is the derivation of `exists_derivation_eq_one` over `L = K^p(B ∖ {b})`. -/
theorem IsPBasisSet.exists_derivation (hB : IsPBasisSet (⊥ : Subfield K) p B) {b : K}
    (hb : b ∈ B) : ∃ D : Derivation ℤ K K, D b = 1 ∧ ∀ c ∈ B, c ≠ b → D c = 0 := by
  set F := pSubring (K := K) (⊥ : Subfield K) p
  set E := IntermediateField.adjoin F (B \ {b})
  have hpow : ∀ x : K, x ^ p ∈ (algebraMap E K).range := by
    intro x
    have hxF : x ^ p ∈ F := by
      show x ^ p ∈ pSubring (K := K) (⊥ : Subfield K) p
      rw [pSubring_bot]
      exact ⟨x, frobenius_def p x⟩
    exact ⟨⟨x ^ p, IntermediateField.algebraMap_mem E ⟨x ^ p, hxF⟩⟩, rfl⟩
  have hbE : b ∉ (algebraMap E K).range := by
    rintro ⟨e, he⟩
    have hbE : b ∈ E := by
      rw [← he]
      exact e.2
    exact isPIndependentSet_iff.mp hB.1 b hb hbE
  have hgen : ∀ x : K, x ∈ IntermediateField.adjoin E {b} := by
    intro x
    rw [← IntermediateField.mem_restrictScalars F, IntermediateField.adjoin_adjoin_left,
      Set.sdiff_union_self]
    refine IntermediateField.adjoin.mono F B _ Set.subset_union_left ?_
    rw [hB.2]
    exact IntermediateField.mem_top
  obtain ⟨D, hD⟩ := exists_derivation_eq_one hpow hbE hgen
  refine ⟨D.restrictScalars ℤ, hD, fun c hc hcb => ?_⟩
  have hcE : c ∈ E := IntermediateField.subset_adjoin F _ ⟨hc, hcb⟩
  show D (algebraMap E K ⟨c, hcE⟩) = 0
  exact D.map_algebraMap _

/-- The differentials `db`, `b ∈ B`, of a `p`-basis `B` are linearly independent in `Ω_K` (Theorem 3.3.4(a) of Volume 10 of the handbook). Apply the derivation `∂_b` to a linear relation. -/
theorem IsPBasisSet.linearIndependent_kaehlerD (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    LinearIndependent K fun b : B => KaehlerDifferential.D ℤ K (b : K) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨D, hD1, hD0⟩ := hB.exists_derivation i.2
  have h := congrArg D.liftKaehlerDifferential hg
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at h
  rw [Finset.sum_eq_single i (fun j _ hji => by
    rw [hD0 j j.2 fun h => hji (Subtype.ext h), smul_zero])
    (fun h => absurd hi h), hD1, smul_eq_mul, mul_one] at h
  exact h

/-- The differentials `db`, `b ∈ B`, of a `p`-basis `B` span `Ω_K` (Theorem 3.3.4(a) of Volume 10 of the handbook). Every `x ∈ K = K^p(B)` has `dx` in the span of the `db`. -/
theorem IsPBasisSet.top_le_span_kaehlerD (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    ⊤ ≤ Submodule.span K (Set.range fun b : B => KaehlerDifferential.D ℤ K (b : K)) := by
  rw [← KaehlerDifferential.span_range_derivation ℤ K, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B := by
    rw [hB.2]
    exact IntermediateField.mem_top
  have h := kaehlerD_mem_span_of_mem_adjoin hx
  rwa [Set.image_eq_range] at h

/-- **The basis of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a `p`-basis of the field `K`, finite or not. Then the differentials `db`, `b ∈ B`, are a basis of `Ω_K = Ω[K⁄ℤ]`: `Ω_K = ⊕_{b ∈ B} K db`. -/
noncomputable def IsPBasisSet.kaehlerBasis (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    Basis B K Ω[K⁄ℤ] :=
  Basis.mk hB.linearIndependent_kaehlerD hB.top_le_span_kaehlerD

/-- The basis vectors of `IsPBasisSet.kaehlerBasis` are the differentials `db` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasisSet.kaehlerBasis_apply (hB : IsPBasisSet (⊥ : Subfield K) p B) (b : B) :
    hB.kaehlerBasis b = KaehlerDifferential.D ℤ K b :=
  Basis.mk_apply _ _ b

/-- **Derivations and families** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a `p`-basis of `K` and `M` a `K`-vector space. Then `D ↦ (D b)_{b ∈ B}` is an isomorphism `Der(K, M) ≅ M^B`, the composite of `Der(K, M) ≅ Hom_K(Ω_K, M)` with the isomorphism `Hom_K(Ω_K, M) ≅ M^B` of the basis `db`. -/
noncomputable def IsPBasisSet.derivationEquiv (hB : IsPBasisSet (⊥ : Subfield K) p B)
    (M : Type*) [AddCommGroup M] [Module K M] : Derivation ℤ K M ≃ₗ[K] (B → M) :=
  (KaehlerDifferential.linearMapEquivDerivation ℤ K).symm ≪≫ₗ (hB.kaehlerBasis.constr K).symm

/-- The isomorphism `Der(K, M) ≅ M^B` sends `D` to `(D b)_b` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasisSet.derivationEquiv_apply (hB : IsPBasisSet (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (D : Derivation ℤ K M) (b : B) :
    hB.derivationEquiv M D b = D b := by
  change D.liftKaehlerDifferential (hB.kaehlerBasis b) = D b
  rw [IsPBasisSet.kaehlerBasis_apply, D.liftKaehlerDifferential_comp_D]

/-- **Derivations are free on a `p`-basis** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a `p`-basis of `K`, finite or not, and `M` a `K`-vector space. For every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b` for all `b ∈ B`. -/
theorem IsPBasisSet.existsUnique_derivation (hB : IsPBasisSet (⊥ : Subfield K) p B)
    {M : Type*} [AddCommGroup M] [Module K M] (c : B → M) :
    ∃! D : Derivation ℤ K M, ∀ b : B, D b = c b := by
  refine ⟨(hB.derivationEquiv M).symm c, fun b => ?_, fun D hD => ?_⟩
  · rw [← hB.derivationEquiv_apply, LinearEquiv.apply_symm_apply]
  · apply (hB.derivationEquiv M).injective
    rw [LinearEquiv.apply_symm_apply]
    funext b
    rw [hB.derivationEquiv_apply, hD]

/-- **The dimension of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook). For a `p`-basis `B` of `K`, finite or not, `dim_K Ω_K = |B|` as cardinals. -/
theorem IsPBasisSet.rank_kaehlerDifferential (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    Module.rank K Ω[K⁄ℤ] = #B :=
  hB.kaehlerBasis.mk_eq_rank''.symm

/-- **`dim_K Ω_K = pdeg K`** (Theorem 3.3.4(a) of Volume 10 of the handbook), in `ℕ∞`, for every field `K` of characteristic `p`. Both sides are `⊤` when `K` has an infinite `p`-basis. -/
theorem pDegree_eq_rank_kaehlerDifferential :
    pDegree K p = Cardinal.toENat (Module.rank K Ω[K⁄ℤ]) := by
  obtain ⟨B, hB⟩ := exists_isPBasisSet (⊥ : Subfield K) K p
  rw [hB.pDegree_eq, hB.rank_kaehlerDifferential]

/-- **`p`-independence gives independent differentials** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim, one direction), for an arbitrary set `S ⊆ K`. A `p`-independent set extends to a `p`-basis (Theorem 3.2.3(a)), whose differentials are a basis of `Ω_K` by part (a). -/
theorem IsPIndependentSet.linearIndependent_kaehlerD {S : Set K}
    (hS : IsPIndependentSet (⊥ : Subfield K) p S) :
    LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K) := by
  obtain ⟨B, hSB, hB⟩ := hS.exists_isPBasisSet_superset
  exact hB.linearIndependent_kaehlerD.comp (Set.inclusion hSB) (Set.inclusion_injective hSB)

/-- **Independent differentials give `p`-independence** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim, other direction), for an arbitrary set `S ⊆ K`. Each finite subset of `S` has independent differentials, so it is `p`-independent by the finite case. -/
theorem isPIndependentSet_of_linearIndependent_kaehlerD {S : Set K}
    (h : LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K)) :
    IsPIndependentSet (⊥ : Subfield K) p S := by
  classical
  intro F hF
  exact isPIndependent_of_linearIndependent_kaehlerD
    (h.comp (Set.inclusion hF) (Set.inclusion_injective hF))

/-- **`p`-independence and differentials** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim). A set `S ⊆ K`, finite or not, is `p`-independent if and only if the differentials `ds`, `s ∈ S`, are linearly independent in `Ω_K`. -/
theorem isPIndependentSet_iff_linearIndependent_kaehlerD (S : Set K) :
    IsPIndependentSet (⊥ : Subfield K) p S ↔
      LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K) :=
  ⟨IsPIndependentSet.linearIndependent_kaehlerD, isPIndependentSet_of_linearIndependent_kaehlerD⟩

/-- **`p`-bases and bases of `Ω_K`** (Theorem 3.3.4(b) of Volume 10 of the handbook, second claim). A set `S ⊆ K`, finite or not, is a `p`-basis if and only if the differentials `ds`, `s ∈ S`, are a basis of `Ω_K`, that is, linearly independent and spanning. For the converse, `S` is `p`-independent by the first claim and extends to a `p`-basis `B ⊇ S`. An element `b ∈ B ∖ S` would give the derivation `∂_b`, which kills every `ds` and hence all of `Ω_K`, against `∂_b b = 1`. -/
theorem isPBasisSet_iff_kaehlerD (S : Set K) :
    IsPBasisSet (⊥ : Subfield K) p S ↔
      LinearIndependent K (fun s : S => KaehlerDifferential.D ℤ K (s : K)) ∧
        ⊤ ≤ Submodule.span K (Set.range fun s : S => KaehlerDifferential.D ℤ K (s : K)) := by
  constructor
  · intro hS
    exact ⟨hS.linearIndependent_kaehlerD, hS.top_le_span_kaehlerD⟩
  · rintro ⟨hli, hsp⟩
    obtain ⟨B, hSB, hB⟩ :=
      (isPIndependentSet_of_linearIndependent_kaehlerD (p := p) hli).exists_isPBasisSet_superset
    suffices hBS : B ⊆ S by rwa [Set.Subset.antisymm hSB hBS]
    intro b hbB
    by_contra hbS
    obtain ⟨D, hD1, hD0⟩ := hB.exists_derivation hbB
    have hle : Submodule.span K (Set.range fun s : S => KaehlerDifferential.D ℤ K (s : K)) ≤
        LinearMap.ker D.liftKaehlerDifferential := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
      exact hD0 s (hSB s.2) fun h => hbS (h ▸ s.2)
    have h := hle (hsp (Submodule.mem_top (x := KaehlerDifferential.D ℤ K b)))
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D, hD1] at h
    exact one_ne_zero h

end Singularity
