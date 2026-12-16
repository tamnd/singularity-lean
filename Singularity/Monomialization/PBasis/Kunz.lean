/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Singularity.Monomialization.PBasis.Basic
import Singularity.Algebra.RegularPBasis

/-!
# The freeness theorem of Kunz

This file proves Theorem 3.4.4 of Volume 10 of the handbook. Theorem 3.4.5, the excellence theorem of Kunz, is the named input `Singularity.Algebra.KunzExcellence` of `Singularity/Algebra/KunzExcellence.lean`. That file is outside the main line, because the definition of an excellent ring (`Singularity/Algebra/ExcellenceCores.lean`) is.

## Main results

* `Singularity.isRingPBasis_sumElim_of_isFFinite`: Theorem 3.4.4. Let `(R, 𝔫, κ)` be an F-finite regular local ring of characteristic `p`, let `u_1, ..., u_N` be a regular system of parameters, and let `b̃_1, ..., b̃_ε ∈ R` lift a `p`-basis of `κ`. Then the family `u, b̃` is a `p`-basis of `R` (`IsRingPBasis`): the monomials `u^α b̃^β` with exponents below `p` are a basis of `R` over `R^p`.
* `Singularity.flat_frobeniusPushforward_of_isFFinite`, `Singularity.finrank_frobenius_fieldRange_eq_of_isFFinite` and `Singularity.exists_kaehlerBasis_of_isFFinite`: the consequences in Theorem 3.4.4. The Frobenius `F_R` is flat, `[Frac R : (Frac R)^p] = p^(N + ε)`, and `Ω_R` is a free `R`-module with basis `du_1, ..., du_N, db̃_1, ..., db̃_ε`.

They follow from three facts on a `p`-basis `x` of a ring `R` of characteristic `p`.

* `Singularity.IsRingPBasis.frobeniusBasis`: if `R` is reduced, the monomials `x^c` with exponents below `p` are a basis of `F_* R` over `R`.
* `Singularity.IsRingPBasis.isAbsolutePBasis_algebraMap`: if `R` is a domain, the image of `x` is a `p`-basis of the fraction field. As in the book, a fraction `a / s` is `a s^(p-1) / s^p`, and a relation over `(Frac R)^p` becomes a relation over `R^p` after multiplication by a `p`-th power.
* `Singularity.IsRingPBasis.kaehlerBasis`: the differentials `dx_i` are a basis of `Ω_R = Ω[R⁄ℤ]`. They span, since every derivation kills the `p`-th powers, and they are independent, since the derivations `∂_i` of the `p`-basis have `∂_i x_j = δ_ij`. The book uses [Mat, Theorem 25.2] instead.

## The proof

The monomials generate `F_* R` by Nakayama's lemma, as in the book. Each element of `R` is in `R^p[b̃]` modulo `𝔫`, because the residues of the `b̃_j` are a `p`-basis of `κ`. So each element is in `R^p[u, b̃]` modulo `𝔫^N` for each `N`, hence modulo `(u_1^p, ..., u_N^p)`.

For the independence, the book passes to the completion and a coefficient field through the `b̃_j`. Here we use instead the first theorem of Kunz, Theorem 3.4.3, which is proved (`Singularity.Algebra.isRegularRing_iff_flat_frobenius`). The module `F_* R` is flat, so it is enough that the monomials are independent modulo `𝔫 F_* R = (u_1^p, ..., u_N^p)` over `κ`. This is proved by induction on `N`, dividing by `u_1` in `R / (u_2^p, ..., u_N^p)`. The general algebra is `Singularity.Algebra.isRingPBasis_sumElim` of `Singularity/Algebra/RegularPBasis.lean`.

## References

* [Kunz69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).
* [Mat] H. Matsumura, Commutative Ring Theory, Cambridge University Press (1986).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open IsLocalRing Finset

namespace Singularity

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem 3.4.4 (Kunz, freeness for regular local rings).** Let `R` be an F-finite regular local ring of characteristic `p`. Let `u_1, ..., u_N` generate the maximal ideal, with `N = dim R`, and let `b̃_1, ..., b̃_ε ∈ R` be such that their residues are a `p`-basis of the residue field. Then `u_1, ..., u_N, b̃_1, ..., b̃_ε` is a `p`-basis of `R`: each element of `R` is a sum `∑ g_c ^ p u^α b̃^β` over exponents below `p`, with unique coefficients `g_c ^ p`. The characteristic of the residue field is an instance argument, so that `IsRingPBasis` applies to it. -/
theorem isRingPBasis_sumElim_of_isFFinite {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [CharP R p] [CharP (ResidueField R) p] (hF : IsFFinite R p) {N ε : ℕ} (x : Fin N → R)
    (b : Fin ε → R) (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = N)
    (hb : IsRingPBasis p fun j => residue R (b j)) : IsRingPBasis p (Sum.elim x b) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : Module.Finite R (Algebra.FrobeniusPushforward R p) := hF
  refine Algebra.isRingPBasis_sumElim x hx hd b (fun g hg β => ?_) fun f => ?_
  · -- The `b̃_j` are independent modulo `𝔫`, since their residues are a `p`-basis.
    have e : ∑ β, residue R (g β) ^ p * taylorMonomial (fun j => residue R (b j))
        (fun l => (β l : ℕ)) = ∑ β, (0 : (Fin ε → Fin p) → ResidueField R) β ^ p *
          taylorMonomial (fun j => residue R (b j)) fun l => (β l : ℕ) := by
      simp only [Pi.zero_apply, zero_pow hp, zero_mul, sum_const_zero]
      rw [← residue_eq_zero_iff] at hg
      rw [← hg]
      simp only [map_sum, map_mul, map_pow, taylorMonomial, map_prod]
    have h := hb.unique (fun β => residue R (g β)) 0 e β
    rw [Pi.zero_apply, zero_pow hp, pow_eq_zero_iff hp] at h
    rwa [← residue_eq_zero_iff]
  · -- Each element is in `R^p[b̃]` modulo `𝔫`, since the residues of the `b̃_j` span `κ`.
    obtain ⟨g, hg⟩ := mem_frobeniusAdjoin.mp (hb.mem (residue R f))
    choose g' hg' using fun c => residue_surjective (R := R) (g c)
    refine ⟨∑ c, g' c ^ p * taylorMonomial b fun l => (c l : ℕ), mem_frobeniusAdjoin.mpr ⟨g', rfl⟩,
      ?_⟩
    rw [← residue_eq_zero_iff, map_sub, hg, map_sum, sub_eq_zero]
    refine sum_congr rfl fun c _ => ?_
    simp only [map_mul, map_pow, taylorMonomial, map_prod, hg']

section Consequences

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [CharP R p] {x : ι → R}

namespace IsRingPBasis

open Algebra.FrobeniusPushforward in
/-- **The basis of `F_* R`.** Let `x` be a `p`-basis of a reduced ring `R`. Then the monomials `x^c` with exponents below `p` are a basis of `F_* R` over `R`. -/
noncomputable def frobeniusBasis [IsReduced R] (hB : IsRingPBasis p x) :
    Module.Basis (ι → Fin p) R (Algebra.FrobeniusPushforward R p) :=
  Module.Basis.mk (v := fun c => of R p (taylorMonomial x fun l => (c l : ℕ)))
    (Fintype.linearIndependent_iff.mpr fun g hg c => by
      have hp := (Fact.out : p.Prime).ne_zero
      have e := congrArg (of R p).symm hg
      simp only [map_sum, symm_smul, RingEquiv.symm_apply_apply, map_zero] at e
      have h := hB.unique g 0 (by simpa [zero_pow hp] using e) c
      rw [Pi.zero_apply, zero_pow hp] at h
      exact IsReduced.eq_zero _ ⟨p, h⟩)
    fun y _ => by
      obtain ⟨g, hg⟩ := mem_frobeniusAdjoin.mp (hB.mem ((of R p).symm y))
      refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨g, (of R p).symm.injective ?_⟩
      simp only [map_sum, symm_smul, RingEquiv.symm_apply_apply]
      exact hg.symm

omit [DecidableEq ι] [CharP R p] [Fact p.Prime] in
/-- The image in `K` of a monomial in a family `x` of `R` is the monomial in the images. -/
theorem prod_algebraMap_pow (K : Type*) [CommRing K] [Algebra R K] (c : ι → Fin p) :
    ∏ i, algebraMap R K (x i) ^ (c i : ℕ) = algebraMap R K (taylorMonomial x fun l => (c l : ℕ)) := by
  simp only [taylorMonomial, map_prod, map_pow]

/-- **The `p`-basis of the fraction field.** Let `x` be a `p`-basis of a domain `R` with fraction field `K`. Then the images of the `x_i` are a `p`-basis of `K`: the monomials in them with exponents below `p` are a basis of `K` over `K^p`. -/
theorem isAbsolutePBasis_algebraMap [IsDomain R] (hB : IsRingPBasis p x) (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] [CharP K p] :
    IsAbsolutePBasis p fun i => algebraMap R K (x i) := by
  have hp := (Fact.out : p.Prime).ne_zero
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg c => ?_, eq_top_iff.mpr fun z _ => ?_⟩
  · -- Clear the denominators of the `p`-th roots of the coefficients.
    choose a ha using fun c => RingHom.mem_fieldRange.mp (g c).2
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ a
    choose r hr using fun c => hb c (Finset.mem_univ c)
    have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hsum : ∑ c, r c ^ p * taylorMonomial x (fun l => (c l : ℕ)) =
        ∑ c, (0 : (ι → Fin p) → R) c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
      simp only [Pi.zero_apply, zero_pow hp, zero_mul, Finset.sum_const_zero]
      apply IsFractionRing.injective R K
      have e := congrArg (fun z => algebraMap R K b ^ p * z) hg
      simp only [Finset.mul_sum, mul_zero] at e
      rw [map_zero, map_sum, ← e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_pow, hr c, ← prod_algebraMap_pow, Subfield.smul_def, smul_eq_mul, ← ha c,
        frobenius_def, Algebra.smul_def, mul_pow]
      ring
    have h := hB.unique r 0 hsum c
    rw [Pi.zero_apply, zero_pow hp, pow_eq_zero_iff hp] at h
    have hac : a c = 0 := by
      have e := hr c
      rw [h, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at e
      exact e.resolve_left hb0
    exact Subtype.ext (by rw [← ha c, hac, map_zero]; rfl)
  · -- `n / d = n d^(p-1) / d^p`.
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective R z
    have hd0 : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    obtain ⟨g, hg⟩ := mem_frobeniusAdjoin.mp (hB.mem (n * d ^ (p - 1)))
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨fun c => ⟨_, RingHom.mem_fieldRange_self (frobenius K p)
        (algebraMap R K (g c) / algebraMap R K d)⟩, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hs : ∑ c, (algebraMap R K (g c) / algebraMap R K d) ^ p *
        algebraMap R K (taylorMonomial x fun l => (c l : ℕ)) =
          algebraMap R K (n * d ^ (p - 1)) / algebraMap R K d ^ p := by
      rw [hg, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_pow, div_pow]
      ring
    simp only [Subfield.smul_def, smul_eq_mul, frobenius_def, prod_algebraMap_pow]
    rw [hs, map_mul, map_pow, hq, Nat.add_sub_cancel, pow_succ]
    field_simp

/-- For a `p`-basis `x` of a domain `R` with fraction field `K`, `[K : K^p] = p^|ι|`. -/
theorem finrank_frobenius_fieldRange_eq_pow_card [IsDomain R] (hB : IsRingPBasis p x)
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p] :
    Module.finrank (frobenius K p).fieldRange K = p ^ Fintype.card ι := by
  have h := hB.isAbsolutePBasis_algebraMap K
  rw [Module.finrank_eq_card_basis (Module.Basis.mk h.1 h.2.ge), Fintype.card_fun,
    Fintype.card_fin]

/-- **The basis of `Ω_R`.** Let `x` be a `p`-basis of `R`. Then the differentials `dx_i` are a basis of the absolute differentials `Ω_R = Ω[R⁄ℤ]`. They span, since `f = ∑_c g_c^p x^c` and every derivation kills `p`-th powers. They are independent, since the derivations `∂_i` of the `p`-basis have `∂_i x_j = δ_ij`. -/
noncomputable def kaehlerBasis (hB : IsRingPBasis p x) : Module.Basis ι R Ω[R⁄ℤ] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D ℤ R (x i))
    (Fintype.linearIndependent_iff.mpr fun g hg j => by
      have hk : ∀ a : ℤ, ∃ b : R, b ^ p = algebraMap ℤ R a :=
        fun a => ⟨a, by rw [← frobenius_def, map_intCast, eq_intCast]⟩
      have e := congrArg (hB.derivation hk j).liftKaehlerDifferential hg
      simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D,
        hB.derivation_coord, smul_eq_mul, mul_ite, mul_one, mul_zero, map_zero] at e
      simpa [eq_comm] using e)
    (by
      set N := Submodule.span R (Set.range fun i => KaehlerDifferential.D ℤ R (x i))
      let S : Subring R :=
        { carrier := {f | KaehlerDifferential.D ℤ R f ∈ N}
          mul_mem' := fun {f f'} hf hf' => by
            simp only [Set.mem_ofPred_eq, Derivation.leibniz]
            exact N.add_mem (N.smul_mem _ hf') (N.smul_mem _ hf)
          one_mem' := by simp [Set.mem_ofPred_eq, Derivation.map_one_eq_zero, N.zero_mem]
          add_mem' := fun {f f'} hf hf' => by
            simp only [Set.mem_ofPred_eq, map_add]
            exact N.add_mem hf hf'
          zero_mem' := by simp [N.zero_mem]
          neg_mem' := fun {f} hf => by
            simp only [Set.mem_ofPred_eq, map_neg]
            exact N.neg_mem hf }
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, rfl⟩ := mem_frobeniusAdjoin.mp (hB.mem f)
      refine S.sum_mem fun c _ => S.mul_mem ?_ (S.prod_mem fun l _ => S.pow_mem ?_ _)
      · change KaehlerDifferential.D ℤ R (g c ^ p) ∈ N
        rw [Derivation.map_pow_char _ p]
        exact N.zero_mem
      · exact Submodule.subset_span ⟨l, rfl⟩)

/-- The basis vectors of `kaehlerBasis` are the differentials `dx_i`. -/
theorem kaehlerBasis_apply (hB : IsRingPBasis p x) (i : ι) :
    hB.kaehlerBasis i = KaehlerDifferential.D ℤ R (x i) :=
  Module.Basis.mk_apply _ _ i

end IsRingPBasis

end Consequences

section Kunz

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [CharP R p] [CharP (ResidueField R) p]
  {N ε : ℕ} (x : Fin N → R) (b : Fin ε → R)

/-- **Theorem 3.4.4, flatness.** Under the hypotheses of `isRingPBasis_sumElim_of_isFFinite`, the Frobenius `F_R` of `R` is flat: `F_* R` is a free `R`-module, with the monomials `u^α b̃^β` as a basis. -/
theorem flat_frobeniusPushforward_of_isFFinite (hF : IsFFinite R p)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = N)
    (hb : IsRingPBasis p fun j => residue R (b j)) :
    Module.Flat R (Algebra.FrobeniusPushforward R p) := by
  have := Algebra.isDomain_of_isRegularLocalRing R
  have := Module.Free.of_basis (isRingPBasis_sumElim_of_isFFinite hF x b hx hd hb).frobeniusBasis
  infer_instance

/-- **Theorem 3.4.4, the degree of the fraction field.** Under the hypotheses of `isRingPBasis_sumElim_of_isFFinite`, the fraction field `K` of `R` has `[K : K^p] = p^(N + ε)`. -/
theorem finrank_frobenius_fieldRange_eq_of_isFFinite (hF : IsFFinite R p)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = N)
    (hb : IsRingPBasis p fun j => residue R (b j)) (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [CharP K p] :
    Module.finrank (frobenius K p).fieldRange K = p ^ (N + ε) := by
  have := Algebra.isDomain_of_isRegularLocalRing R
  rw [(isRingPBasis_sumElim_of_isFFinite hF x b hx hd hb).finrank_frobenius_fieldRange_eq_pow_card K,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- **Theorem 3.4.4, the differentials.** Under the hypotheses of `isRingPBasis_sumElim_of_isFFinite`, the module `Ω_R = Ω[R⁄ℤ]` is a free `R`-module with basis `du_1, ..., du_N, db̃_1, ..., db̃_ε`. -/
theorem exists_kaehlerBasis_of_isFFinite (hF : IsFFinite R p)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = N)
    (hb : IsRingPBasis p fun j => residue R (b j)) :
    ∃ B : Module.Basis (Fin N ⊕ Fin ε) R Ω[R⁄ℤ],
      ∀ i, B i = KaehlerDifferential.D ℤ R (Sum.elim x b i) :=
  ⟨_, (isRingPBasis_sumElim_of_isFFinite hF x b hx hd hb).kaehlerBasis_apply⟩

end Kunz

end Singularity
