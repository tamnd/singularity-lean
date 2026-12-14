/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Regular
import Singularity.Algebra.SmoothRegular
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Regular algebras over a perfect field are smooth

This file proves the converse part of map node SG0000000F: over a perfect field `k`, a finitely generated `k`-algebra that is a regular ring is smooth ([Mat89, Theorem 30.3], [Har77, Theorem II.8.8]). Together with `Singularity.Algebra.isRegularRing_of_smooth` this gives that a finitely generated algebra over a perfect field is smooth if and only if it is a regular ring.

The proof is local. Let `p` be a prime of `S` with `S_p` regular. Write `S` as a quotient of `A = k[X_1, ..., X_n]`, let `Q` be the inverse image of `p`, and put `P = A_Q`, with maximal ideal `𝔪` and residue field `κ`. Let `I` be the kernel of `P → S_p`. The Jacobian criterion of Mathlib (`Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField`) says that `S_p` is formally smooth if and only if `κ ⊗ I → κ ⊗ Ω_{P/k}` is injective. Over a perfect field, `κ` is formally smooth over `k`, so the same criterion for `κ` shows that `κ ⊗ 𝔪 → κ ⊗ Ω_{P/k}` is injective. Thus it is sufficient that `I ∩ 𝔪² ⊆ 𝔪 I`. This holds because `P` and `P / I` are regular (`inf_maximalIdeal_sq_le_mul`).

## Main results

* `Singularity.Algebra.eq_bot_of_le_maximalIdeal_sq`: if `P` is a regular local ring, `I ⊆ 𝔪²` and `P / I` is regular, then `I = 0`.
* `Singularity.Algebra.inf_maximalIdeal_sq_le_mul`: if `P` is a regular local ring and `P / I` is regular, then `I ∩ 𝔪² ⊆ 𝔪 I`.
* `Singularity.Algebra.formallySmooth_of_isRegularLocalRing`: a regular local quotient `S` of a regular local, formally smooth algebra `P` with finite free differentials is formally smooth, if the residue field of `S` is formally smooth.
* `Singularity.Algebra.isSmoothAt_of_isRegularLocalRing`: over a perfect field, a finitely generated algebra is smooth at each prime where it is regular.
* `Singularity.Algebra.smooth_of_isRegularRing`: over a perfect field, a finitely generated algebra that is a regular ring is smooth.
* `Singularity.Algebra.smooth_iff_isRegularRing`: over a perfect field, a finitely generated algebra is smooth if and only if it is a regular ring.
* `Singularity.Algebra.regularLocus_subset_smoothLocus`: over a perfect field, the regular locus of a finitely generated algebra is in the smooth locus.

## References

* [Har77] R. Hartshorne, *Algebraic Geometry*, Springer, 1977.
* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open IsLocalRing Ideal TensorProduct KaehlerDifferential

namespace Singularity.Algebra

/-! ### 1. A regular quotient of a regular local ring -/

section Ideal

variable {P : Type u} [CommRing P]

/-- Let `P` be a regular local ring with maximal ideal `𝔪`, and let `I ⊆ 𝔪²` be an ideal such that `P / I` is a regular local ring. Then `I = 0`. The lifts of a minimal set of generators of the maximal ideal of `P / I` generate `𝔪` by Nakayama's lemma, so `dim P ≤ dim P / I`. If `I` has an element `x ≠ 0`, then `x` is a nonzerodivisor because `P` is a domain, and `dim P / I ≤ dim P / (x) < dim P`. -/
theorem eq_bot_of_le_maximalIdeal_sq [IsRegularLocalRing P] {I : Ideal P}
    (hI : I ≤ maximalIdeal P ^ 2) (hreg : IsRegularLocalRing (P ⧸ I)) : I = ⊥ := by
  classical
  by_contra hne
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := isDomain_of_isRegularLocalRing P
  have hIm : I ≤ maximalIdeal P := hI.trans (Ideal.pow_le_self two_ne_zero)
  have hxm : x ∈ maximalIdeal P := hIm hxI
  have : IsLocalRing (P ⧸ span {x}) :=
    isLocalRing_quotient_of_le_maximalIdeal ((span_singleton_le_iff_mem _).mpr hxm)
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx0) hxm
  have hle : ringKrullDim (P ⧸ I) ≤ ringKrullDim (P ⧸ span {x}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor ((span_singleton_le_iff_mem _).mpr hxI))
      (Ideal.Quotient.factor_surjective _)
  have := hreg
  obtain ⟨t, htcard, htspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (maximalIdeal (P ⧸ I)).fg_of_isNoetherianRing
  have htspan : span (t : Set (P ⧸ I)) = maximalIdeal (P ⧸ I) := htspan
  set mk := Ideal.Quotient.mk I with hmk
  set t' : Set P := Function.surjInv Ideal.Quotient.mk_surjective '' (t : Set (P ⧸ I)) with ht'
  have himg : mk '' t' = t := by
    rw [ht', ← Set.image_comp, Function.comp_surjInv, Set.image_id]
  have ht'fin : t'.Finite := t.finite_toSet.image _
  have ht'm : span t' ≤ maximalIdeal P := by
    rw [Ideal.span_le]
    rintro y ⟨q, hq, rfl⟩
    have hmkq : mk (Function.surjInv Ideal.Quotient.mk_surjective q) = q :=
      Function.surjInv_eq _ _
    by_contra hnot
    have hu : IsUnit (Function.surjInv Ideal.Quotient.mk_surjective q) :=
      IsLocalRing.notMem_maximalIdeal.mp hnot
    have hqm : q ∈ maximalIdeal (P ⧸ I) := htspan ▸ Ideal.subset_span hq
    exact IsLocalRing.notMem_maximalIdeal.mpr (hmkq ▸ hu.map mk) hqm
  have hsup : maximalIdeal P ≤ span t' ⊔ I := by
    intro y hy
    have hy' : mk y ∈ span (mk '' t') := by
      rw [himg, htspan, maximalIdeal_quotient_eq_map]
      exact Ideal.mem_map_of_mem _ hy
    rw [← Ideal.map_span, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy'
    obtain ⟨y', hy'mem, hyy'⟩ := hy'
    have hsub : y - y' ∈ I := Ideal.Quotient.eq.mp hyy'.symm
    rw [show y = y' + (y - y') by ring]
    exact Submodule.add_mem_sup hy'mem hsub
  have heq : maximalIdeal P = span t' := by
    refine le_antisymm ?_ ht'm
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal P)
      (maximalIdeal P).fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    refine hsup.trans (sup_le_sup_left ?_ _)
    rw [smul_eq_mul, ← pow_two]
    exact hI
  have hcount : (maximalIdeal P).spanFinrank ≤ (maximalIdeal (P ⧸ I)).spanFinrank := by
    rw [heq]
    calc (span t').spanFinrank ≤ t'.ncard := Submodule.spanFinrank_span_le_ncard_of_finite ht'fin
      _ ≤ (t : Set (P ⧸ I)).ncard := Set.ncard_image_le t.finite_toSet
      _ = t.card := Set.ncard_coe_finset t
      _ = _ := htcard
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast (P ⧸ span {x})
  have hP : ((maximalIdeal P).spanFinrank : WithBot ℕ∞) = ringKrullDim P :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := P)
  have hQ : ((maximalIdeal (P ⧸ I)).spanFinrank : WithBot ℕ∞) = ringKrullDim (P ⧸ I) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := P ⧸ I)
  rw [he, ← hP] at hdim
  rw [he, ← hQ] at hle
  have h1 : e + 1 = (maximalIdeal P).spanFinrank := by exact_mod_cast hdim
  have h2 : (maximalIdeal (P ⧸ I)).spanFinrank ≤ e := by exact_mod_cast hle
  omega

/-- The induction step for `inf_maximalIdeal_sq_le_mul`. Let `P` be a regular local ring with maximal ideal `𝔪`, let `I` be an ideal, and let `x ∈ I` with `x ∉ 𝔪²`. Write `P' = P / (x)` with maximal ideal `𝔪'`. If `I P' ∩ 𝔪'² ⊆ 𝔪' I P'`, then `I ∩ 𝔪² ⊆ 𝔪 I`. -/
theorem inf_maximalIdeal_sq_le_mul_of_quotient [IsLocalRing P] {I : Ideal P} {x : P}
    (hxI : x ∈ I) (hx2 : x ∉ maximalIdeal P ^ 2) (hIm : I ≤ maximalIdeal P)
    [IsLocalRing (P ⧸ span {x})]
    (h : I.map (Ideal.Quotient.mk (span {x})) ⊓ maximalIdeal (P ⧸ span {x}) ^ 2 ≤
      maximalIdeal (P ⧸ span {x}) * I.map (Ideal.Quotient.mk (span {x}))) :
    I ⊓ maximalIdeal P ^ 2 ≤ maximalIdeal P * I := by
  intro z hz
  set mk := Ideal.Quotient.mk (span {x})
  have h1 : mk z ∈ I.map mk ⊓ maximalIdeal (P ⧸ span {x}) ^ 2 := by
    refine ⟨Ideal.mem_map_of_mem _ hz.1, ?_⟩
    rw [maximalIdeal_quotient_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hz.2
  have h2 := h h1
  rw [maximalIdeal_quotient_eq_map, ← Ideal.map_mul] at h2
  have h3 : z ∈ maximalIdeal P * I ⊔ span {x} := by
    have := Ideal.mem_comap.mpr h2
    rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at this
  obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp h3
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  by_cases hc : c ∈ maximalIdeal P
  · exact Ideal.add_mem _ hw (Ideal.mul_mem_mul hc hxI)
  · exfalso
    apply hx2
    have hu : IsUnit c := IsLocalRing.notMem_maximalIdeal.mp hc
    have hw2 : w ∈ maximalIdeal P ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mono_right hIm hw
    have hcx : c * x ∈ maximalIdeal P ^ 2 := by
      have := Ideal.sub_mem _ hz.2 hw2
      rwa [add_sub_cancel_left] at this
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hcx

/-- The statement of `inf_maximalIdeal_sq_le_mul` for regular local rings of dimension `n`. It is proved by strong induction on `n`. -/
theorem inf_maximalIdeal_sq_le_mul_of_ringKrullDim_eq (n : ℕ) :
    ∀ (P : Type u) [CommRing P] [IsRegularLocalRing P], ringKrullDim P = n →
      ∀ (I : Ideal P), IsRegularLocalRing (P ⧸ I) →
        I ⊓ maximalIdeal P ^ 2 ≤ maximalIdeal P * I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ hd I hreg
  have hIm : I ≤ maximalIdeal P := by
    have := hreg
    exact IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  by_cases h : I ≤ maximalIdeal P ^ 2
  · rw [eq_bot_of_le_maximalIdeal_sq h hreg, bot_inf_eq]
    exact bot_le
  · obtain ⟨x, hxI, hx2⟩ := Set.not_subset.mp h
    obtain ⟨hreg', hdim'⟩ := quotient_span_singleton (hIm hxI) hx2
    have := hreg'
    obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast (P ⧸ span {x})
    rw [he, hd] at hdim'
    have hen : e + 1 = n := by exact_mod_cast hdim'
    have hxspan : span {x} ≤ I := (span_singleton_le_iff_mem _).mpr hxI
    have hreg'' : IsRegularLocalRing ((P ⧸ span {x}) ⧸ I.map (Ideal.Quotient.mk (span {x}))) := by
      have := hreg
      exact IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hxspan).symm
    exact inf_maximalIdeal_sq_le_mul_of_quotient hxI hx2 hIm
      (ih e (by omega) (P ⧸ span {x}) he _ hreg'')

/-- Let `P` be a regular local ring with maximal ideal `𝔪`, and let `I` be an ideal such that `P / I` is a regular local ring. Then `I ∩ 𝔪² ⊆ 𝔪 I`. Thus a minimal set of generators of `I` is part of a regular system of parameters of `P` ([Mat89, Theorem 14.2]). -/
theorem inf_maximalIdeal_sq_le_mul [IsRegularLocalRing P] (I : Ideal P)
    (hreg : IsRegularLocalRing (P ⧸ I)) : I ⊓ maximalIdeal P ^ 2 ≤ maximalIdeal P * I := by
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast P
  exact inf_maximalIdeal_sq_le_mul_of_ringKrullDim_eq n P hn I hreg

end Ideal

/-! ### 2. Two facts on `K ⊗ I` -/

section Tensor

variable {P K : Type*} [CommRing P] [CommRing K] [Algebra P K]

/-- Let `K` be a quotient ring of `P` with kernel `J`, and let `z ∈ J`. If `1 ⊗ z = 0` in `K ⊗_P J`, then `z ∈ J²`. The reason is that `K ⊗_P J` is `J / J²`. -/
theorem mem_ker_sq_of_one_tmul_eq_zero (hK : Function.Surjective (algebraMap P K))
    (z : RingHom.ker (algebraMap P K)) (h : (1 : K) ⊗ₜ[P] z = 0) :
    (z : P) ∈ RingHom.ker (algebraMap P K) ^ 2 := by
  let J := RingHom.ker (algebraMap P K)
  let e : (P ⧸ RingHom.ker (Algebra.ofId P K)) ≃ₐ[P] K :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId P K) hK
  let φ : K ⊗[P] J ≃ₗ[P] J ⧸ (RingHom.ker (Algebra.ofId P K) • (⊤ : Submodule P J)) :=
    (e.symm.toLinearEquiv.rTensor J).trans (quotTensorEquivQuotSMul J _)
  have h1 : φ ((1 : K) ⊗ₜ[P] z) = Submodule.Quotient.mk z := by
    simp only [φ, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply,
      map_one]
    rw [← map_one (Ideal.Quotient.mk (RingHom.ker (Algebra.ofId P K))),
      quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rw [h, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff,
    smul_eq_mul] at h1
  rw [pow_two]
  exact h1

/-- Let `J` and `I` be ideals of `P` such that `J` maps to zero in the `P`-algebra `K`. If `z ∈ J I`, then `1 ⊗ z = 0` in `K ⊗_P I`. -/
theorem one_tmul_eq_zero_of_mem_mul {I J : Ideal P} (hJ : J ≤ RingHom.ker (algebraMap P K))
    (z : I) (hz : (z : P) ∈ J * I) : (1 : K) ⊗ₜ[P] z = 0 := by
  have hz' : z ∈ J • (⊤ : Submodule P I) := by
    rwa [Submodule.mem_smul_top_iff, smul_eq_mul]
  refine Submodule.smul_induction_on hz' ?_ ?_
  · intro r hr n _
    rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, RingHom.mem_ker.mp (hJ hr),
      TensorProduct.zero_tmul]
  · intro a b ha hb
    rw [TensorProduct.tmul_add, ha, hb, add_zero]

end Tensor

/-! ### 3. Regular local algebras are formally smooth -/

section Local

/-- Let `R` be a ring, and let `S` be a local `R`-algebra whose residue field is formally smooth over `R`. Let `P → S` be a surjective map of `R`-algebras, where `P` is formally smooth over `R` and `Ω_{P/R}` is finite free. Assume that `P` and `S` are regular local rings. Then `S` is formally smooth over `R`. By the Jacobian criterion `Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField`, it suffices that `κ ⊗ I → κ ⊗ Ω_{P/R}` is injective, where `I` is the kernel of `P → S` and `κ` is the residue field. The same criterion for `κ` shows that `κ ⊗ 𝔪 → κ ⊗ Ω_{P/R}` is injective, where `𝔪` is the maximal ideal of `P`. Then `inf_maximalIdeal_sq_le_mul` gives the result. -/
theorem formallySmooth_of_isRegularLocalRing {R S P : Type*} [CommRing R] [CommRing S]
    [CommRing P] [Algebra R S] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [IsRegularLocalRing P] [IsRegularLocalRing S]
    [Algebra.FormallySmooth R P] [Module.Free P Ω[P⁄R]] [Module.Finite P Ω[P⁄R]]
    [Algebra.FormallySmooth R (ResidueField S)]
    (hsurj : Function.Surjective (algebraMap P S)) : Algebra.FormallySmooth R S := by
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P hsurj
    (RingHom.ker (algebraMap P S)).fg_of_isNoetherianRing]
  have hκ : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S), RingHom.coe_comp]
    exact (IsLocalRing.residue_surjective (R := S)).comp hsurj
  have hker : RingHom.ker (algebraMap P (ResidueField S)) = maximalIdeal P := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S), ← RingHom.comap_ker]
    have : RingHom.ker (algebraMap S (ResidueField S)) = maximalIdeal S := IsLocalRing.ker_residue
    rw [this]
    exact IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hsurj)
  have : IsScalarTower R P (ResidueField S) := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R S (ResidueField S),
      IsScalarTower.algebraMap_eq P S (ResidueField S), IsScalarTower.algebraMap_eq R P S,
      RingHom.comp_assoc])
  have hg := (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange
    (R := R) (S := ResidueField S) P (ResidueField S) hκ
    (RingHom.ker (algebraMap P (ResidueField S))).fg_of_isNoetherianRing
    (by rw [IsLocalRing.maximalIdeal_eq_bot]; exact bot_le)).mp inferInstance
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := TensorProduct.mk_surjective P (RingHom.ker (algebraMap P S))
    (ResidueField S) hκ x
  rw [TensorProduct.mk_apply] at hx ⊢
  have hzκ : (z : P) ∈ RingHom.ker (algebraMap P (ResidueField S)) := by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply P S (ResidueField S),
      RingHom.mem_ker.mp z.2, map_zero]
  have h1 : cotangentComplexBaseChange R (ResidueField S) P (ResidueField S)
      ((1 : ResidueField S) ⊗ₜ[P] (⟨z, hzκ⟩ : RingHom.ker (algebraMap P (ResidueField S)))) =
        0 := by
    rw [cotangentComplexBaseChange_tmul]
    rw [cotangentComplexBaseChange_tmul] at hx
    exact hx
  have h2 : (1 : ResidueField S) ⊗ₜ[P]
      (⟨z, hzκ⟩ : RingHom.ker (algebraMap P (ResidueField S))) = 0 :=
    hg (by rw [h1, map_zero])
  have h3 : (z : P) ∈ maximalIdeal P ^ 2 := by
    have : (z : P) ∈ RingHom.ker (algebraMap P (ResidueField S)) ^ 2 :=
      mem_ker_sq_of_one_tmul_eq_zero hκ _ h2
    rwa [hker] at this
  have hregI : IsRegularLocalRing (P ⧸ RingHom.ker (algebraMap P S)) :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
  exact one_tmul_eq_zero_of_mem_mul hker.ge z
    (inf_maximalIdeal_sq_le_mul (RingHom.ker (algebraMap P S)) hregI ⟨z.2, h3⟩)

end Local

/-! ### 4. Finitely generated algebras over a perfect field -/

section Perfect

variable {k : Type*} [Field k] [PerfectField k] {S : Type*} [CommRing S] [Algebra k S]
  [Algebra.FiniteType k S]

/-- Let `k` be a perfect field, let `S` be a finitely generated `k`-algebra, and let `p` be a prime of `S` such that `S_p` is a regular local ring. Then `S` is smooth over `k` at `p`. Write `S` as a quotient of `A = k[X_1, ..., X_n]` and let `Q` be the inverse image of `p` in `A`. Then `A_Q → S_p` is surjective, `A_Q` is regular and formally smooth with free differentials, and the residue field of `S_p` is formally smooth over `k` because `k` is perfect. Thus `formallySmooth_of_isRegularLocalRing` applies. -/
theorem isSmoothAt_of_isRegularLocalRing (p : Ideal S) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] : Algebra.IsSmoothAt k p := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  let Q : Ideal (MvPolynomial (Fin n) k) := p.comap (f : MvPolynomial (Fin n) k →+* S)
  let φ : Localization.AtPrime Q →+* Localization.AtPrime p :=
    Localization.localRingHom Q p (f : MvPolynomial (Fin n) k →+* S) rfl
  let : Algebra (Localization.AtPrime Q) (Localization.AtPrime p) := φ.toAlgebra
  have : IsScalarTower k (Localization.AtPrime Q) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change _ = φ _
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Localization.AtPrime Q),
        Localization.localRingHom_to_map, RingHom.coe_coe, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
  have hsurj : Function.Surjective (algebraMap (Localization.AtPrime Q) (Localization.AtPrime p)) :=
    (RingHom.surjectiveOnStalks_of_surjective (f := (f : MvPolynomial (Fin n) k →+* S))
      hf).localRingHom_surjective Q p rfl
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularRing.isRegularLocalRing_localization Q
  have : Module.Free (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄k] :=
    Module.Free.of_equiv
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k)
        (Localization.AtPrime Q))
  have : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime p)) :=
    Algebra.EssFiniteType.of_surjective
      (IsScalarTower.toAlgHom k (Localization.AtPrime p) (ResidueField (Localization.AtPrime p)))
      IsLocalRing.residue_surjective
  exact formallySmooth_of_isRegularLocalRing hsurj

/-- Let `k` be a perfect field and let `S` be a finitely generated `k`-algebra that is a regular ring. Then `S` is smooth over `k`. This is the converse part of map node SG0000000F ([Mat89, Theorem 30.3], [Har77, Theorem II.8.8]). -/
theorem smooth_of_isRegularRing [IsRegularRing S] : Algebra.Smooth k S := by
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun q => ?_), ‹_›⟩
  have := IsRegularRing.isRegularLocalRing_localization q.asIdeal
  exact isSmoothAt_of_isRegularLocalRing q.asIdeal

/-- Let `k` be a perfect field and let `S` be a finitely generated `k`-algebra. Then `S` is smooth over `k` if and only if `S` is a regular ring (map node SG0000000F, affine case). -/
theorem smooth_iff_isRegularRing : Algebra.Smooth k S ↔ IsRegularRing S :=
  ⟨fun _ => isRegularRing_of_smooth (k := k), fun _ => smooth_of_isRegularRing⟩

/-- Let `k` be a perfect field and let `S` be a finitely generated `k`-algebra. Then the regular locus of `S` is contained in the smooth locus of `S` over `k`. -/
theorem regularLocus_subset_smoothLocus : regularLocus S ⊆ Algebra.smoothLocus k S := by
  intro q hq
  have : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := mem_regularLocus.mp hq
  exact isSmoothAt_of_isRegularLocalRing q.asIdeal

end Perfect

end Singularity.Algebra
