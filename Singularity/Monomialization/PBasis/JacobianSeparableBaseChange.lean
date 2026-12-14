/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Monomialization.PBasis.JacobianSingularBaseChange
import Singularity.Monomialization.PBasis.Kunz
import Singularity.Monomialization.PBasis.MacLaneInfinite
import Singularity.Monomialization.PBasis.Taylor

/-!
# Separable base change of the Jacobian ideal

This file proves Proposition 3.3.7 of Volume 10 of the handbook in the form of the book, for a separable extension `k'/k` of F-finite fields. The files `Singularity/Monomialization/PBasis/JacobianSingularBaseChange.lean` and `Singularity/Monomialization/PBasis/JacobianBaseChange.lean` take a `p`-basis of `k'` extending that of `k` as a hypothesis. Here it is built from separability, as in the first line of the proof in the book.

## Main results

* `Singularity.isAbsolutePBasis_iff_isPBasisSet_range`: an injective finite family is a `p`-basis if and only if its range is a `p`-basis in the sense of Definition 3.2.1.
* `Singularity.IsRingPBasis.exists_sumElim`: the first line of the proof of Proposition 3.3.7. If `k'/k` is separable and `k'` is F-finite, a finite `p`-basis `b` of `k` extends to a finite `p`-basis `b'` of `k'` indexed by `ι ⊕ ι'`, with `b' (Sum.inl m)` the image of `b m`.
* `Singularity.IsRingPBasis.fittingIdeal_kaehlerDifferential_baseChange_of_separable`: `Fitt_{n+δ'}(Ω_{A'}) = Fitt_{n+δ}(Ω_A) A'` with `δ = pdeg k` and `δ' = pdeg k'`.
* `Singularity.IsRingPBasis.absoluteJacobianIdeal_baseChange_of_separable`: if `X` and `X_{k'}` are integral of dimension `n`, then `Jac(A') = Jac(A) A'`, for any finite `p`-basis of `k'`.
* `Singularity.IsRingPBasis.compl_regularLocus_baseChange_of_separable`: if `X` and `X_{k'}` are integral of dimension `n`, then `Sing(X_{k'})` is the preimage of `Sing(X)`.

## The proof

By Theorem 3.2.7 (`Singularity.exists_isPBasisSet_superset_image`), the image of the `p`-basis of `k` lies in a `p`-basis `S` of `k'`. It is finite, since `k'` has a finite `p`-basis and any two `p`-bases have the same cardinality (`Singularity.IsPBasisSet.cardinalMk_eq`). The new members, those of `S` outside the image, index `ι'`, and `Singularity.IsRingPBasis.comp_equiv` moves the `p`-basis `S` to the index `ι ⊕ ι'`. The rest is `Singularity.IsRingPBasis.fittingIdeal_kaehlerDifferential_baseChange_add_card` and `Singularity.IsRingPBasis.compl_regularLocus_baseChange`.
-/

open Ideal MvPolynomial Cardinal Singularity.Algebra

universe u

namespace Singularity

section Range

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]

/-- An injective finite family `τ` is a `p`-basis of `K` if and only if its range is a `p`-basis in the sense of Definition 3.2.1. -/
theorem isAbsolutePBasis_iff_isPBasisSet_range {τ : ι → K} (hτ : Function.Injective τ) :
    IsAbsolutePBasis p τ ↔ IsPBasisSet (⊥ : Subfield K) p (Set.range τ) := by
  classical
  let B := Finset.univ.image τ
  let e : ι ≃ B := Equiv.ofBijective (fun i => ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩)
    ⟨fun i j h => hτ (congrArg Subtype.val h), fun y => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp y.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hB : (B : Set K) = Set.range τ := by simp [B]
  rw [← hB, isPBasisSet_coe_iff, ← isAbsolutePBasis_iff_isPBasis]
  refine ⟨fun h => ?_, fun h => h.comp_equiv e⟩
  have h' := h.comp_equiv e.symm
  convert h' using 1
  funext y
  exact (congrArg Subtype.val (e.apply_symm_apply y)).symm

end Range

section Extend

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] {p : ℕ} [Fact p.Prime] [CharP k p]
  [CharP k' p] {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → k}

/-- A finite `p`-basis of the ring `k` is a `p`-basis of the field `k`. -/
theorem IsRingPBasis.isAbsolutePBasis (hb : IsRingPBasis p b) : IsAbsolutePBasis p b := by
  have : IsFractionRing k k := IsLocalization.self fun _ hx => (nonZeroDivisors.ne_zero hx).isUnit
  simpa using hb.isAbsolutePBasis_algebraMap k

/-- **Theorem 3.2.7 for finite `p`-bases, in the form used in Proposition 3.3.7.** Let `k'/k` be separable with `k'` F-finite, and let `b` be a finite `p`-basis of `k`. Then there are a finite type `ι'` and a `p`-basis `b'` of `k'` indexed by `ι ⊕ ι'` with `b' (Sum.inl m)` the image of `b m`. -/
theorem IsRingPBasis.exists_sumElim [Algebra.IsTranscendentalSeparable k k']
    (hk' : IsFFiniteField k' p) (hb : IsRingPBasis p b) :
    ∃ (ι' : Type u) (_ : Fintype ι') (_ : DecidableEq ι') (b' : ι ⊕ ι' → k'),
      IsRingPBasis p b' ∧ ∀ m, b' (Sum.inl m) = algebraMap k k' (b m) := by
  classical
  have hbA := hb.isAbsolutePBasis
  obtain ⟨S, hbS, hS⟩ := exists_isPBasisSet_superset_image (K := k')
    ((isAbsolutePBasis_iff_isPBasisSet_range hbA.injective).mp hbA).1
  obtain ⟨F, hF⟩ := (isFFiniteField_iff_hasPBasis (p := p)).mp hk'
  have hSfin : S.Finite := by
    rw [← lt_aleph0_iff_set_finite, hS.cardinalMk_eq ((isPBasisSet_coe_iff F).mpr hF)]
    exact lt_aleph0_iff_set_finite.mpr F.finite_toSet
  let T := hSfin.toFinset
  have hT : IsPBasis (⊥ : Subfield k') p T :=
    (isPBasisSet_coe_iff T).mp (by rwa [hSfin.coe_toFinset])
  have hmem : ∀ m, algebraMap k k' (b m) ∈ T := fun m =>
    hSfin.mem_toFinset.mpr (hbS ⟨b m, ⟨m, rfl⟩, rfl⟩)
  let f : ι ⊕ {x : T // x.1 ∉ Set.range fun m => algebraMap k k' (b m)} → T :=
    Sum.elim (fun m => ⟨_, hmem m⟩) Subtype.val
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · rcases x with m | x <;> rcases y with m' | y
      · exact congrArg Sum.inl
          (hbA.injective ((algebraMap k k').injective (congrArg Subtype.val h)))
      · exact absurd ⟨m, congrArg Subtype.val h⟩ y.2
      · exact absurd ⟨m', (congrArg Subtype.val h).symm⟩ x.2
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases hy : y.1 ∈ Set.range fun m => algebraMap k k' (b m)
      · obtain ⟨m, hm⟩ := hy
        exact ⟨Sum.inl m, Subtype.ext hm⟩
      · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  exact ⟨_, inferInstance, inferInstance, Subtype.val ∘ Equiv.ofBijective f hf,
    (IsPBasis.isRingPBasis hT).comp_equiv (Equiv.ofBijective f hf), fun m => rfl⟩

/-- **Proposition 3.3.7, the Fitting ideals, for a separable extension.** Let `k'/k` be a separable extension with `k'` F-finite, let `b` be a finite `p`-basis of `k`, let `I = (g_1, ..., g_r)`, `A = k[T]/I` and `A' = k'[T]/I k'[T]`. Then `Fitt_{n+δ'}(Ω_{A'}) = Fitt_{n+δ}(Ω_A) A'` for every `n`, where `δ = pdeg k` and `δ' = pdeg k'`. -/
theorem IsRingPBasis.fittingIdeal_kaehlerDifferential_baseChange_of_separable
    [Algebra.IsTranscendentalSeparable k k'] (hk' : IsFFiniteField k' p) (hb : IsRingPBasis p b)
    {σ : Type u} [Fintype σ] {r : ℕ} (g : Fin r → MvPolynomial σ k) (n : ℕ) :
    fittingIdeal (MvPolynomial σ k' ⧸ span (Set.range fun a => map (algebraMap k k') (g a)))
        Ω[(MvPolynomial σ k' ⧸ span (Set.range fun a => map (algebraMap k k') (g a)))⁄ℤ]
        (n + (pDegree k' p).toNat) =
      (fittingIdeal (MvPolynomial σ k ⧸ span (Set.range g))
        Ω[(MvPolynomial σ k ⧸ span (Set.range g))⁄ℤ] (n + (pDegree k p).toNat)).map
        (quotientMapBaseChange g) := by
  obtain ⟨ι', _, _, b', hb', hbb⟩ := hb.exists_sumElim hk'
  rw [pDegree_eq_of_isAbsolutePBasis hb'.isAbsolutePBasis,
    pDegree_eq_of_isAbsolutePBasis hb.isAbsolutePBasis, ENat.toNat_natCast, ENat.toNat_natCast]
  exact hb.fittingIdeal_kaehlerDifferential_baseChange_add_card hb' hbb g n

/-- **Proposition 3.3.7, the Jacobian ideal, for a separable extension.** Let `k'/k` be a separable extension with `k'` F-finite, and let `b` and `c` be finite `p`-bases of `k` and `k'`, with `c` arbitrary. Let `I = (g_1, ..., g_r)` be a prime of `k[T]` such that `I k'[T]` is prime, and let `A = k[T]/I` and `A' = k'[T]/I k'[T]` both have dimension `n`. Then `Jac(A') = Jac(A) A'`, with the Jacobian ideals taken to be ideals of minors. -/
theorem IsRingPBasis.absoluteJacobianIdeal_baseChange_of_separable
    [Algebra.IsTranscendentalSeparable k k'] (hk' : IsFFiniteField k' p) (hb : IsRingPBasis p b)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c : κ → k'} (hc : IsRingPBasis p c)
    {σ : Type u} [Fintype σ] {r : ℕ} (g : Fin r → MvPolynomial σ k)
    [(span (Set.range g)).IsPrime]
    [(span (Set.range fun a => map (algebraMap k k') (g a))).IsPrime] {n : ℕ}
    (hn : ringKrullDim (MvPolynomial σ k ⧸ span (Set.range g)) = n)
    (hn' : ringKrullDim (MvPolynomial σ k' ⧸
      span (Set.range fun a => map (algebraMap k k') (g a))) = n) :
    hc.absoluteJacobianIdeal (fun a => map (algebraMap k k') (g a)) =
      (hb.absoluteJacobianIdeal g).map (quotientMapBaseChange g) := by
  have hκ : Fintype.card κ = (pDegree k' p).toNat := by
    rw [pDegree_eq_of_isAbsolutePBasis hc.isAbsolutePBasis, ENat.toNat_natCast]
  have hι : Fintype.card ι = (pDegree k p).toNat := by
    rw [pDegree_eq_of_isAbsolutePBasis hb.isAbsolutePBasis, ENat.toNat_natCast]
  rw [hc.absoluteJacobianIdeal_eq_fittingIdeal _ hn', hb.absoluteJacobianIdeal_eq_fittingIdeal g hn,
    hκ, hι]
  exact hb.fittingIdeal_kaehlerDifferential_baseChange_of_separable hk' g n

/-- **Proposition 3.3.7, the singular locus, for a separable extension.** Let `k'/k` be a separable extension with `k'` F-finite, and let `k` have a finite `p`-basis. Let `I = (g_1, ..., g_r)` be a prime of `k[T]` such that `I k'[T]` is prime, and let `A = k[T]/I` and `A' = k'[T]/I k'[T]` both have dimension `n`. Then `Sing(Spec A')` is the preimage of `Sing(Spec A)`. -/
theorem IsRingPBasis.compl_regularLocus_baseChange_of_separable
    [Algebra.IsTranscendentalSeparable k k'] (hk' : IsFFiniteField k' p) (hb : IsRingPBasis p b)
    {σ : Type u} [Fintype σ] {r : ℕ} (g : Fin r → MvPolynomial σ k)
    [(span (Set.range g)).IsPrime]
    [(span (Set.range fun a => map (algebraMap k k') (g a))).IsPrime] {n : ℕ}
    (hn : ringKrullDim (MvPolynomial σ k ⧸ span (Set.range g)) = n)
    (hn' : ringKrullDim (MvPolynomial σ k' ⧸
      span (Set.range fun a => map (algebraMap k k') (g a))) = n) :
    (Algebra.regularLocus (MvPolynomial σ k' ⧸
        span (Set.range fun a => map (algebraMap k k') (g a))))ᶜ =
      PrimeSpectrum.comap (quotientMapBaseChange g) ⁻¹'
        (Algebra.regularLocus (MvPolynomial σ k ⧸ span (Set.range g)))ᶜ := by
  obtain ⟨ι', _, _, b', hb', hbb⟩ := hb.exists_sumElim hk'
  exact hb.compl_regularLocus_baseChange hb' hbb g hn hn'

end Extend

end Singularity
