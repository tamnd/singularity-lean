/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Kunz
import Singularity.Monomialization.PBasis.Taylor

/-!
# `p`-bases and differentials

This file proves Theorem 3.3.4(a) and (b) of Volume 10 of the handbook for a field with a finite `p`-basis. Let `K` be a field of characteristic `p` with a finite `p`-basis `B` (Definition 3.2.1). The absolute differentials are `Ω_K = Ω[K⁄ℤ]`, the differentials over the prime field, and the absolute derivations into a `K`-vector space `M` are `Derivation ℤ K M`.

## Main results

* `Singularity.IsPBasis.kaehlerBasis`: the differentials `db`, `b ∈ B`, are a basis of `Ω_K`, so `Ω_K = ⊕_{b ∈ B} K db`.
* `Singularity.IsPBasis.derivationEquiv`: `D ↦ (D b)_b` is an isomorphism `Der(K, M) ≅ M^B` of `K`-vector spaces.
* `Singularity.IsPBasis.existsUnique_derivation`: for every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b`.
* `Singularity.IsPBasis.finrank_kaehlerDifferential` and `Singularity.IsPBasis.pDegree_eq_finrank_kaehlerDifferential`: `dim_K Ω_K = |B| = pdeg K`.
* `Singularity.isPIndependent_iff_linearIndependent_kaehlerD`: a finite set `S` is `p`-independent if and only if the `ds`, `s ∈ S`, are linearly independent in `Ω_K` (part (b)). The direction from independent differentials is `Singularity.isPIndependent_of_linearIndependent_kaehlerD` and needs no `p`-basis.
* `Singularity.isPBasis_iff_kaehlerD`: `S` is a `p`-basis if and only if the `ds` are a basis of `Ω_K` (part (b)).

## The proof

A finite `p`-basis of the field `K` is a `p`-basis of the ring `K` (`Singularity.IsPBasis.isRingPBasis`), and for a `p`-basis of a ring the differentials are a basis of `Ω` (`Singularity.IsRingPBasis.kaehlerBasis`, proved for Theorem 3.4.4). They span, since every element is `∑_α f_α^p b^α` and a derivation kills `p`-th powers; they are independent, since the derivations `∂_b` of the `p`-basis have `∂_b b' = δ_{b b'}`. The isomorphism `Der(K, M) ≅ Hom_K(Ω_K, M) ≅ M^B` then comes from the universal property of `Ω_K` and the basis.

## Related files

Part (c) of Theorem 3.3.4 is in `Singularity.Monomialization.PBasis.DifferentialsSeparable`. Parts (a), (b) and (c) for `p`-bases of any cardinality and infinite sets `S` are in `Singularity.Monomialization.PBasis.DifferentialsInfinite`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Module Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [DecidableEq K]
  {B : Finset K}

/-- **The basis of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a finite `p`-basis of the field `K`. Then the differentials `db`, `b ∈ B`, are a basis of the absolute differentials `Ω_K = Ω[K⁄ℤ]`: `Ω_K = ⊕_{b ∈ B} K db`. -/
noncomputable def IsPBasis.kaehlerBasis (hB : IsPBasis (⊥ : Subfield K) p B) :
    Basis B K Ω[K⁄ℤ] :=
  (IsPBasis.isRingPBasis hB).kaehlerBasis

/-- The basis vectors of `IsPBasis.kaehlerBasis` are the differentials `db` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasis.kaehlerBasis_apply (hB : IsPBasis (⊥ : Subfield K) p B) (b : B) :
    IsPBasis.kaehlerBasis hB b = KaehlerDifferential.D ℤ K b :=
  (IsPBasis.isRingPBasis hB).kaehlerBasis_apply b

/-- **Derivations and families** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a finite `p`-basis of `K` and `M` a `K`-vector space. Then `D ↦ (D b)_{b ∈ B}` is an isomorphism `Der(K, M) ≅ M^B`. It is the composite of the universal property `Der(K, M) ≅ Hom_K(Ω_K, M)` with the isomorphism `Hom_K(Ω_K, M) ≅ M^B` of the basis `db`. -/
noncomputable def IsPBasis.derivationEquiv (hB : IsPBasis (⊥ : Subfield K) p B) (M : Type*)
    [AddCommGroup M] [Module K M] : Derivation ℤ K M ≃ₗ[K] (B → M) :=
  (KaehlerDifferential.linearMapEquivDerivation ℤ K).symm ≪≫ₗ
    ((IsPBasis.kaehlerBasis hB).constr K).symm

/-- The isomorphism `Der(K, M) ≅ M^B` sends `D` to `(D b)_b` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasis.derivationEquiv_apply (hB : IsPBasis (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (D : Derivation ℤ K M) (b : B) :
    IsPBasis.derivationEquiv hB M D b = D b := by
  change D.liftKaehlerDifferential (IsPBasis.kaehlerBasis hB b) = D b
  rw [IsPBasis.kaehlerBasis_apply, D.liftKaehlerDifferential_comp_D]

/-- **Derivations are free on a `p`-basis** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a finite `p`-basis of `K` and `M` a `K`-vector space. For every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b` for all `b ∈ B`. -/
theorem IsPBasis.existsUnique_derivation (hB : IsPBasis (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (c : B → M) :
    ∃! D : Derivation ℤ K M, ∀ b : B, D b = c b := by
  refine ⟨(IsPBasis.derivationEquiv hB M).symm c, fun b => ?_, fun D hD => ?_⟩
  · rw [← IsPBasis.derivationEquiv_apply hB, LinearEquiv.apply_symm_apply]
  · apply (IsPBasis.derivationEquiv hB M).injective
    rw [LinearEquiv.apply_symm_apply]
    funext b
    rw [IsPBasis.derivationEquiv_apply, hD]

/-- **The dimension of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook). For a finite `p`-basis `B` of `K`, `dim_K Ω_K = |B|`. -/
theorem IsPBasis.finrank_kaehlerDifferential (hB : IsPBasis (⊥ : Subfield K) p B) :
    finrank K Ω[K⁄ℤ] = B.card := by
  rw [finrank_eq_card_basis (IsPBasis.kaehlerBasis hB), Fintype.card_coe]

/-- **`dim_K Ω_K = pdeg K`** (Theorem 3.3.4(a) of Volume 10 of the handbook), for a field `K` with a finite `p`-basis `B`. -/
theorem IsPBasis.pDegree_eq_finrank_kaehlerDifferential (hB : IsPBasis (⊥ : Subfield K) p B) :
    pDegree K p = finrank K Ω[K⁄ℤ] := by
  rw [IsPBasis.pDegree_eq hB, IsPBasis.finrank_kaehlerDifferential hB]

omit [DecidableEq K] in
/-- If `x` lies in `K^p(T)`, then `dx` lies in the `K`-span of the `dt`, `t ∈ T` (Theorem 3.3.4(b) of Volume 10 of the handbook, proof). The elements whose differential lies in this span form a subfield of `K`, by the Leibniz rule and `d(x⁻¹) = -x⁻² dx`. It contains `K^p`, since `d(a^p) = 0`, and it contains `T`. -/
theorem kaehlerD_mem_span_of_mem_adjoin {T : Set K} {x : K}
    (hx : x ∈ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) T) :
    KaehlerDifferential.D ℤ K x ∈ Submodule.span K (KaehlerDifferential.D ℤ K '' T) := by
  set N := Submodule.span K (KaehlerDifferential.D ℤ K '' T)
  let F : Subfield K :=
    { carrier := {x | KaehlerDifferential.D ℤ K x ∈ N}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Derivation.leibniz]
        exact add_mem (N.smul_mem a hb) (N.smul_mem b ha)
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add]
        exact add_mem ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg]
        exact neg_mem ha
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv]
        exact N.smul_mem _ ha }
  have hle :
      (IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) T).toSubfield ≤ F := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr
      (Set.union_subset ?_ fun t ht => Submodule.subset_span ⟨t, ht, rfl⟩)
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, ha⟩ : (y : K) ∈ (frobenius K p).range := by
      rw [← pSubring_bot (K := K) p]
      exact y.2
    show KaehlerDifferential.D ℤ K (y : K) ∈ N
    rw [← ha, frobenius_def, Derivation.map_pow_char]
    exact zero_mem N
  exact hle hx

/-- **Independent differentials give `p`-independence** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim, one direction). If the differentials `ds`, `s ∈ S`, are linearly independent in `Ω_K`, then the finite set `S` is `p`-independent. Otherwise some `s ∈ S` lies in `K^p(S ∖ {s})`, and `ds` lies in the span of the other `ds'`. -/
theorem isPIndependent_of_linearIndependent_kaehlerD {S : Finset K}
    (h : LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K)) :
    IsPIndependent (⊥ : Subfield K) p S := by
  rw [isPIndependent_iff]
  intro s hs hmem
  have himg : (fun t : S => KaehlerDifferential.D ℤ K (t : K)) '' {t | t ≠ ⟨s, hs⟩} =
      KaehlerDifferential.D ℤ K '' ((S.erase s : Finset K) : Set K) := by
    ext ω
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, Finset.mem_erase.mpr ⟨fun h => ht (Subtype.ext h), t.2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxs, hxS⟩ := Finset.mem_erase.mp hx
      exact ⟨⟨x, hxS⟩, fun h => hxs (congrArg Subtype.val h), rfl⟩
  exact h.notMem_span_image (x := ⟨s, hs⟩) (s := {t | t ≠ ⟨s, hs⟩}) (fun h => h rfl)
    (himg ▸ kaehlerD_mem_span_of_mem_adjoin hmem)

/-- **`p`-independence gives independent differentials** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim, other direction), for a field `K` with a finite `p`-basis `B`. If the finite set `S` is `p`-independent, it extends to a `p`-basis `B'` (Theorem 3.2.3(a)), and the `db`, `b ∈ B'`, are a basis of `Ω_K` by part (a). -/
theorem IsPIndependent.linearIndependent_kaehlerD (hB : IsPBasis (⊥ : Subfield K) p B)
    {S : Finset K} (hS : IsPIndependent (⊥ : Subfield K) p S) :
    LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K) := by
  have : Module.Finite (pSubring (K := K) (⊥ : Subfield K) p) K :=
    Module.Finite.of_basis (Basis.mk hB.1 hB.2)
  obtain ⟨B', hSB', hB'⟩ := hS.exists_isPBasis_superset
  have h : LinearIndependent K fun b : B' => KaehlerDifferential.D ℤ K (b : K) := by
    convert (IsPBasis.kaehlerBasis hB').linearIndependent using 1
    funext b
    exact (IsPBasis.kaehlerBasis_apply hB' b).symm
  exact h.comp (fun s : S => (⟨s, hSB' s.2⟩ : B')) fun a b hab =>
    Subtype.ext (by simpa using congrArg Subtype.val hab)

/-- **`p`-independence and differentials** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim), for a field `K` with a finite `p`-basis `B`. A finite set `S ⊆ K` is `p`-independent if and only if the differentials `ds`, `s ∈ S`, are linearly independent in `Ω_K`. -/
theorem isPIndependent_iff_linearIndependent_kaehlerD (hB : IsPBasis (⊥ : Subfield K) p B)
    (S : Finset K) :
    IsPIndependent (⊥ : Subfield K) p S ↔
      LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K) :=
  ⟨IsPIndependent.linearIndependent_kaehlerD hB, isPIndependent_of_linearIndependent_kaehlerD⟩

/-- **`p`-bases and bases of `Ω_K`** (Theorem 3.3.4(b) of Volume 10 of the handbook, second claim), for a field `K` with a finite `p`-basis `B`. A finite set `S ⊆ K` is a `p`-basis if and only if the differentials `ds`, `s ∈ S`, are a basis of `Ω_K`, that is, linearly independent and spanning. For the converse, `S` is `p`-independent by the first claim and extends to a `p`-basis `B' ⊇ S`; then `|B'| = dim_K Ω_K = |S|` by part (a), so `S = B'`. -/
theorem isPBasis_iff_kaehlerD (hB : IsPBasis (⊥ : Subfield K) p B) (S : Finset K) :
    IsPBasis (⊥ : Subfield K) p S ↔
      LinearIndependent K (fun s : S => KaehlerDifferential.D ℤ K (s : K)) ∧
        ⊤ ≤ Submodule.span K (Set.range fun s : S => KaehlerDifferential.D ℤ K (s : K)) := by
  constructor
  · intro hS
    have hfun : (fun s : S => KaehlerDifferential.D ℤ K (s : K)) = IsPBasis.kaehlerBasis hS :=
      funext fun s => (IsPBasis.kaehlerBasis_apply hS s).symm
    rw [hfun]
    exact ⟨(IsPBasis.kaehlerBasis hS).linearIndependent, (IsPBasis.kaehlerBasis hS).span_eq.ge⟩
  · rintro ⟨hli, hsp⟩
    have hS : IsPIndependent (⊥ : Subfield K) p S :=
      isPIndependent_of_linearIndependent_kaehlerD hli
    have : Module.Finite (pSubring (K := K) (⊥ : Subfield K) p) K :=
      Module.Finite.of_basis (Basis.mk hB.1 hB.2)
    obtain ⟨B', hSB', hB'⟩ := hS.exists_isPBasis_superset
    have hcard : B'.card = S.card := by
      rw [← IsPBasis.finrank_kaehlerDifferential hB', finrank_eq_card_basis (Basis.mk hli hsp),
        Fintype.card_coe]
    rwa [Finset.eq_of_subset_of_card_le hSB' hcard.le]

end Singularity
