/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.KummerPolynomial
import Singularity.Algebra.NagataRing
import Singularity.Algebra.GRingPermanence
import Singularity.Algebra.GenericFormalFibre

/-!
# The completion and the generic formal fibre of the ring of Nagata

This file proves the rest of Volume 1, Example 5.3.7 of the handbook. Let `k` be a field of characteristic `p`, and let `R = k^p[[x]][k]` be the ring of Nagata of `Singularity.Algebra.nagataRing`, a discrete valuation ring inside `k[[x]]`. We show that the completion of `R` is `k[[x]]`, and that `R` is not a G-ring when `k` is not a finite extension of `k ^ p`.

The proof follows the handbook. The inclusion `R → k[[x]]` sends the maximal ideal `x R` into `x k[[x]]`, and `k[[x]]` is `x`-adically complete. So it gives a ring map `R̂ → k[[x]]`. An element `a` of `R` is divisible by `x ^ n` in `R` if and only if it is divisible by `x ^ n` in `k[[x]]`. Thus each map `R / x^n R → k[[x]] / (x ^ n)` is injective, and the map `R̂ → k[[x]]` is injective. The truncations of a power series `f` are polynomials, so they are in `R`, and they form a Cauchy sequence in `R` with limit `f`. Thus the map `R̂ → k[[x]]` is surjective.

Let `K` be the field of fractions of `R`, and let `F = K ⊗_R R̂` be the generic formal fibre. Let `f` be a power series that is not in `R`, and let `c = f ^ p`. Then `c` is in `R`, it has no `p`-th root in `K`, and it has a `p`-th root `g` in `R̂`. So `T ^ p - c` is irreducible over `K`, and `K' = K[T]/(T ^ p - c)` is a field extension of `K` of degree `p`. In `F ⊗_K K'` the element `g ⊗ 1 - 1 ⊗ T` is nilpotent, because its `p`-th power is `c ⊗ 1 - 1 ⊗ c = 0`. It is not `0`: in the basis `1, T, ..., T ^ (p - 1)` of `F ⊗_K K'` over `F`, its coefficient at `T` is `-1`, and `F` is not the zero ring. So `F ⊗_K K'` is not reduced, and it is not a regular ring. Thus `F` is not geometrically regular over `K`, the map `R → R̂` is not regular, and `R` is not a G-ring.

## Main results

* `Singularity.Algebra.nagataRingAdicCompletionEquiv`: the ring isomorphism `R̂ ≃ k[[x]]`. The lemma `Singularity.Algebra.nagataRingAdicCompletionEquiv_algebraMap` says that it is compatible with the maps from `R`.
* `Singularity.Algebra.not_isGeometricallyRegular_of_pow_eq`: let `K` be a field of characteristic `p` and let `B` be a nonzero `K`-algebra. If an element `c` of `K` has no `p`-th root in `K` but has a `p`-th root in `B`, then `B` is not geometrically regular over `K`.
* `Singularity.Algebra.nagataRing_pow_ne_of_not_mem`: if `f` is not in `R`, then `f ^ p` has no `p`-th root in the field of fractions of `R`.
* `Singularity.Algebra.nagataRing_not_isGeometricallyRegular`: if `f` is not in `R`, then the generic formal fibre `κ(0) ⊗_R R̂` is not geometrically regular over `κ(0)`.
* `Singularity.Algebra.nagataRing_not_isRegularAlgebra`, `Singularity.Algebra.nagataRing_not_isGRing`, `Singularity.Algebra.nagataRing_not_isQuasiExcellent`: if `k` is not a finite extension of `k ^ p`, then `R → R̂` is not regular, `R` is not a G-ring, and `R` is not quasi-excellent.

## What is not proved

* This file does not identify the generic formal fibre `K ⊗_R R̂` with the field `k((x))`. The proof only needs that this ring is not `0`, which `Singularity.Algebra.isField_residueField_bot_tensorProduct_adicCompletion` gives. The file `Singularity/Algebra/NagataRingGenericFibre.lean` proves that the fibre is `k((x))`.

## References

* [Nag62] M. Nagata, Local rings.
* [Mat] H. Matsumura, Commutative ring theory.
-/

open IsLocalRing PowerSeries TensorProduct

namespace Singularity.Algebra

/-! ### A criterion for a ring that is not geometrically regular -/

/-- Let `K` be a field of characteristic `p` and let `B` be a nonzero `K`-algebra. Let `c` be an element of `K` with no `p`-th root in `K`, and let `b` be an element of `B` with `b ^ p = c`. Then `B` is not geometrically regular over `K`. The polynomial `T ^ p - c` is irreducible, so `K' = K[T]/(T ^ p - c)` is a field of degree `p` over `K`. In `B ⊗_K K'` the element `b ⊗ 1 - 1 ⊗ T` is nilpotent. Its coefficient at `T` in the basis `1, T, ..., T ^ (p - 1)` over `B` is `-1`, so it is not `0`. So `B ⊗_K K'` is not reduced, and it is not regular. -/
theorem not_isGeometricallyRegular_of_pow_eq {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    [Nontrivial B] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {c : K} (hc : ∀ y : K, y ^ p ≠ c)
    {b : B} (hb : b ^ p = algebraMap K B c) : ¬ IsGeometricallyRegular K B := by
  intro h
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C c) :=
    X_pow_sub_C_irreducible_of_prime hp.out hc
  have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C c)) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : Module.Finite K (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) := pb.finite
  have hreg := h (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))
  have := isReduced_of_isRegularRing (B ⊗[K] AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))
  have hroot : AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C c) ^ p =
      algebraMap K (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) c := by
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ p - Polynomial.C c)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h0
    rw [h0, AdjoinRoot.algebraMap_eq]
  have heq := tmul_eq_tmul_of_isReduced p b _ c hb hroot
  have hdim : 1 < pb.dim := by
    change 1 < (Polynomial.X ^ p - Polynomial.C c).natDegree
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact hp.out.one_lt
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, hdim⟩
  have hi : i0 ≠ i1 := by
    intro h'
    exact absurd (congrArg Fin.val h') (by simp [i0, i1])
  have r0 : pb.basis.repr 1 = Finsupp.single i0 1 := by
    rw [← pb.basis.repr_self i0, pb.coe_basis]
    simp [i0]
  have r1 : pb.basis.repr (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C c)) =
      Finsupp.single i1 1 := by
    rw [← pb.basis.repr_self i1, pb.coe_basis]
    simp [i1, pb]
  have h1 := congrArg (fun z => (Algebra.TensorProduct.basis B pb.basis).repr z i1) heq
  simp only [Algebra.TensorProduct.basis_repr_tmul, r0, r1] at h1
  simp [hi] at h1

section Nagata

variable (k : Type*) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-! ### The completion of the ring of Nagata -/

/-- The maximal ideal `x R` of the ring of Nagata generates the ideal `x k[[x]]` of `k[[x]]`. -/
theorem nagataRing_map_maximalIdeal :
    (maximalIdeal (nagataRing k p)).map (nagataRing k p).subtype = Ideal.span {X} := by
  rw [nagataRing_maximalIdeal, Ideal.map_span, Set.image_singleton]
  rfl

/-- Let `a` be an element of the ring of Nagata `R` that is divisible by `x ^ n` in `k[[x]]`. Then `a` is in `𝔪 ^ n`, where `𝔪` is the maximal ideal of `R`. -/
theorem nagataRing_mem_maximalIdeal_pow {a : nagataRing k p} {n : ℕ}
    (h : X ^ n ∣ (a : PowerSeries k)) : a ∈ maximalIdeal (nagataRing k p) ^ n := by
  rw [nagataRing_maximalIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (nagataRingX_pow_dvd_iff k p).2 h

omit hp [CharP k p] in
/-- A power series `f` minus its truncation at `n` is divisible by `x ^ n`. -/
theorem nagataRing_X_pow_dvd_sub_trunc (f : PowerSeries k) (n : ℕ) :
    X ^ n ∣ f - (trunc n f : PowerSeries k) := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc]
  simp [hm]

/-- The truncations of a power series `f`, as an adic Cauchy sequence in the ring of Nagata. -/
noncomputable def nagataRingTruncSeq (f : PowerSeries k) :
    AdicCompletion.AdicCauchySequence (maximalIdeal (nagataRing k p)) (nagataRing k p) :=
  AdicCompletion.AdicCauchySequence.mk _ (nagataRing k p)
    (fun n => ⟨trunc n f, nagataRing_coe_polynomial_mem k p _⟩) (fun n => by
      have hI : ((maximalIdeal (nagataRing k p)) ^ n • ⊤ :
          Submodule (nagataRing k p) (nagataRing k p)) = maximalIdeal (nagataRing k p) ^ n := by
        ext x
        simp
      rw [SModEq.sub_mem, hI]
      apply nagataRing_mem_maximalIdeal_pow
      change X ^ n ∣ (trunc n f : PowerSeries k) - (trunc (n + 1) f : PowerSeries k)
      have h2 := dvd_sub ((pow_dvd_pow X n.le_succ).trans (nagataRing_X_pow_dvd_sub_trunc k f (n + 1)))
        (nagataRing_X_pow_dvd_sub_trunc k f n)
      rwa [sub_sub_sub_cancel_left] at h2)

/-- The ring map `R̂ → k[[x]]` from the completion of the ring of Nagata `R`. It is induced by the inclusion `R → k[[x]]`, because `k[[x]]` is `x`-adically complete. -/
noncomputable def nagataRingCompletionToPowerSeries :
    AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p) →+* PowerSeries k :=
  ((AdicCompletion.ofAlgEquiv (Ideal.span {X} : Ideal (PowerSeries k))).symm :
      AdicCompletion (Ideal.span {X} : Ideal (PowerSeries k)) (PowerSeries k) →+* PowerSeries k).comp
    (adicCompletionRingHom _ _ (nagataRing k p).subtype (nagataRing_map_maximalIdeal k p).le)

/-- Let `y` be an element of `R̂` whose image in `R / 𝔪 ^ n` is the class of `a`. Then the image of `y` in `k[[x]]` is congruent to `a` modulo `x ^ n`. -/
theorem nagataRingCompletionToPowerSeries_mk
    (y : AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) (n : ℕ)
    (a : nagataRing k p) (ha : AdicCompletion.evalₐ _ n y = Ideal.Quotient.mk _ a) :
    Ideal.Quotient.mk (Ideal.span {X} ^ n) (nagataRingCompletionToPowerSeries k p y) =
      Ideal.Quotient.mk _ (a : PowerSeries k) := by
  rw [nagataRingCompletionToPowerSeries, RingHom.comp_apply, RingHom.coe_coe,
    AdicCompletion.mk_ofAlgEquiv_symm, evalₐ_adicCompletionRingHom, ha, Ideal.quotientMap_mk]
  rfl

/-- The map `R̂ → k[[x]]` is compatible with the maps from `R`. -/
theorem nagataRingCompletionToPowerSeries_algebraMap (a : nagataRing k p) :
    nagataRingCompletionToPowerSeries k p (algebraMap _ _ a) = (a : PowerSeries k) := by
  rw [nagataRingCompletionToPowerSeries, RingHom.comp_apply, adicCompletionRingHom_algebraMap,
    RingHom.coe_coe, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.ofAlgEquiv_symm_of]
  rfl

/-- The map `R̂ → k[[x]]` is injective. If the image of `y` is `0`, then for each `n` the image `a` of `y` in `R / 𝔪 ^ n` is divisible by `x ^ n` in `k[[x]]`. So `a` is divisible by `x ^ n` in `R`, and `a = 0` in `R / 𝔪 ^ n`. -/
theorem nagataRingCompletionToPowerSeries_injective :
    Function.Injective (nagataRingCompletionToPowerSeries k p) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n y)
  have h := nagataRingCompletionToPowerSeries_mk k p y n a ha.symm
  rw [hy, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h
  rw [map_zero, ← ha, Ideal.Quotient.eq_zero_iff_mem]
  exact nagataRing_mem_maximalIdeal_pow k p h

/-- The image in `k[[x]]` of the class of the truncations of `f` is `f`. -/
theorem nagataRingCompletionToPowerSeries_mkₐ (f : PowerSeries k) :
    nagataRingCompletionToPowerSeries k p
      (AdicCompletion.mkₐ _ (nagataRingTruncSeq k p f)) = f := by
  rw [nagataRingCompletionToPowerSeries, RingHom.comp_apply, RingHom.coe_coe,
    AlgEquiv.symm_apply_eq]
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_adicCompletionRingHom, AdicCompletion.ofAlgEquiv_apply, AdicCompletion.evalₐ_of,
    AdicCompletion.evalₐ_mkₐ, Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  change X ^ n ∣ (trunc n f : PowerSeries k) - f
  exact dvd_sub_comm.1 (nagataRing_X_pow_dvd_sub_trunc k f n)

/-- The map `R̂ → k[[x]]` is surjective. -/
theorem nagataRingCompletionToPowerSeries_surjective :
    Function.Surjective (nagataRingCompletionToPowerSeries k p) :=
  fun f => ⟨_, nagataRingCompletionToPowerSeries_mkₐ k p f⟩

/-- Volume 1, Example 5.3.7 of the handbook. The completion of the ring of Nagata `R` is `k[[x]]`: the map `R̂ → k[[x]]` induced by the inclusion `R → k[[x]]` is a ring isomorphism. -/
noncomputable def nagataRingAdicCompletionEquiv :
    AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p) ≃+* PowerSeries k :=
  RingEquiv.ofBijective (nagataRingCompletionToPowerSeries k p)
    ⟨nagataRingCompletionToPowerSeries_injective k p,
      nagataRingCompletionToPowerSeries_surjective k p⟩

/-- The isomorphism `R̂ ≃ k[[x]]` is compatible with the maps from `R`. -/
theorem nagataRingAdicCompletionEquiv_algebraMap (a : nagataRing k p) :
    nagataRingAdicCompletionEquiv k p (algebraMap _ _ a) = (a : PowerSeries k) :=
  nagataRingCompletionToPowerSeries_algebraMap k p a

/-! ### The generic formal fibre of the ring of Nagata -/

/-- Let `f` be a power series that is not in the ring of Nagata `R`. Then `f ^ p` has no `p`-th root in the field of fractions `K = κ(0)` of `R`. If `y = a / s` with `y ^ p = f ^ p`, then `a ^ p = (f s) ^ p` in `k[[x]]`, so `a = f s`. Then `f` is in `R` by `Singularity.Algebra.nagataRing_mem_of_mul_mem`. -/
theorem nagataRing_pow_ne_of_not_mem {f : PowerSeries k} (hfR : f ∉ nagataRing k p)
    (y : (⊥ : Ideal (nagataRing k p)).ResidueField) :
    y ^ p ≠ algebraMap (nagataRing k p) _ ⟨f ^ p, nagataRing_pow_mem k p f⟩ := by
  intro hy
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (nagataRing k p)) y
  have h1 := IsLocalization.mk'_spec ((⊥ : Ideal (nagataRing k p)).ResidueField) a s
  have h2 : algebraMap (nagataRing k p) (⊥ : Ideal (nagataRing k p)).ResidueField
      (⟨f ^ p, nagataRing_pow_mem k p f⟩ * (s : nagataRing k p) ^ p) =
      algebraMap (nagataRing k p) (⊥ : Ideal (nagataRing k p)).ResidueField (a ^ p) := by
    rw [map_mul, map_pow, map_pow, ← h1, ← hy, mul_pow]
  have h3 := congrArg Subtype.val (IsFractionRing.injective _ _ h2)
  rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, ← mul_pow] at h3
  have : CharP (PowerSeries k) p :=
    charP_of_injective_algebraMap (algebraMap k (PowerSeries k)).injective p
  have h4 : f * ((s : nagataRing k p) : PowerSeries k) = (a : PowerSeries k) :=
    frobenius_inj (PowerSeries k) p h3
  have hs : ((s : nagataRing k p) : PowerSeries k) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero s.2 (Subtype.ext h)
  refine hfR (nagataRing_mem_of_mul_mem k p (s : nagataRing k p).2 hs ?_)
  rw [mul_comm, h4]
  exact a.2

/-- Volume 1, Example 5.3.7 of the handbook. Let `f` be a power series that is not in the ring of Nagata `R`. Then the generic formal fibre `κ(0) ⊗_R R̂` of `R` is not geometrically regular over `κ(0)`. The element `c = f ^ p` of `R` has no `p`-th root in `κ(0)`, but it has a `p`-th root in `R̂`, and `κ(0) ⊗_R R̂` is a field. So `Singularity.Algebra.not_isGeometricallyRegular_of_pow_eq` applies. -/
theorem nagataRing_not_isGeometricallyRegular {f : PowerSeries k} (hfR : f ∉ nagataRing k p) :
    ¬ IsGeometricallyRegular (⊥ : Ideal (nagataRing k p)).ResidueField
      ((⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
        AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) := by
  have : CharP (⊥ : Ideal (nagataRing k p)).ResidueField p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (nagataRing k p) _) p
  have hF := isField_residueField_bot_tensorProduct_adicCompletion (nagataRing k p)
  have : Nontrivial ((⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
      AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) := ⟨hF.exists_pair_ne⟩
  obtain ⟨g, hg⟩ := nagataRing_exists_adicCompletion_pow_eq k p f
  refine not_isGeometricallyRegular_of_pow_eq p (nagataRing_pow_ne_of_not_mem k p hfR)
    (b := 1 ⊗ₜ g) ?_
  rw [Algebra.TensorProduct.tmul_pow, one_pow, hg, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Volume 1, Example 5.3.7 of the handbook. Let `f` be a power series that is not in the ring of Nagata `R`. Then the map `R → R̂` is not regular. -/
theorem nagataRing_not_isRegularAlgebra_of_not_mem {f : PowerSeries k}
    (hfR : f ∉ nagataRing k p) :
    ¬ IsRegularAlgebra (nagataRing k p)
      (AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) :=
  fun h => nagataRing_not_isGeometricallyRegular k p hfR (h.2 ⊥)

/-- Volume 1, Example 5.3.7 of the handbook. If `k` is not a finite extension of `k ^ p`, then the map `R → R̂` from the ring of Nagata to its completion is not regular. -/
theorem nagataRing_not_isRegularAlgebra (hk : ¬ Module.Finite (nagataRingPowField k p) k) :
    ¬ IsRegularAlgebra (nagataRing k p)
      (AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) := by
  obtain ⟨f, hf⟩ := nagataRing_exists_not_mem k p hk
  exact nagataRing_not_isRegularAlgebra_of_not_mem k p hf

/-- Volume 1, Example 5.3.7 of the handbook. If `k` is not a finite extension of `k ^ p`, then the ring of Nagata is not a G-ring. The ring is local, so a G-ring structure would make `R → R̂` regular. -/
theorem nagataRing_not_isGRing (hk : ¬ Module.Finite (nagataRingPowField k p) k) :
    ¬ IsGRing (nagataRing k p) :=
  fun h => nagataRing_not_isRegularAlgebra k p hk h.isRegularAlgebra_adicCompletion

/-- Volume 1, Example 5.3.7 of the handbook. If `k` is not a finite extension of `k ^ p`, then the ring of Nagata is not quasi-excellent, because it is not a G-ring. -/
theorem nagataRing_not_isQuasiExcellent (hk : ¬ Module.Finite (nagataRingPowField k p) k) :
    ¬ IsQuasiExcellent (nagataRing k p) :=
  fun h => nagataRing_not_isGRing k p hk h.isGRing

end Nagata

end Singularity.Algebra
