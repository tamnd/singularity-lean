/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7NormalForm
import Singularity.Algebra.PBasisRing
import Singularity.Algebra.MvPolynomialOrigin
import Singularity.Algebra.FrobeniusLocalization
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Families of coordinates for the normal form of Target T7

This file constructs families of coordinates (`Singularity.IsCoordinateFamily` of `Singularity/Valuation/T7NormalForm.lean`) for Level 3 of Target T7 (tamnd/singularity-lean#685, item B3.1). So the results of `T7NormalForm.lean` hold with no hypothesis on a family of coordinates for the polynomial ring over a perfect field, for each of its localizations (in particular its local ring at each prime) and for its local ring at the origin.

## Main results

* `Singularity.isCoordinateFamily_of_forall_mem` and `Singularity.isCoordinateFamily_iff`: the spanning criterion. `D` and `x` are a family of coordinates if and only if `D_i x_j = δ_{ij}` and each element is a sum `∑_c g_c ^ p x^c`.
* `Singularity.IsCoordinateFamily.isRingPBasis` and `Singularity.IsRingPBasis.isCoordinateFamily`: a family of coordinates is a `p`-basis of the ring, and a `p`-basis gives a family of coordinates (Volume 5, Lemma 4.4.1 of the handbook, for a ring).
* `Singularity.IsCoordinateFamily.exists_pow_eq_residue`: if the coordinates are in the maximal ideal of a local ring, then each residue class is a `p`-th power.
* `Singularity.isCoordinateFamily_mvPolynomial` and `Singularity.isCoordinateFamily_mvPolynomial_sub`: the partial derivatives and the elements `X_i - a_i` are a family of coordinates of `k[X_i : i ∈ σ]` for a perfect ring `k`.
* `Singularity.localizationDerivation` and `Singularity.IsCoordinateFamily.localization`: a family of coordinates extends to each localization.
* `Singularity.isCoordinateFamily_localization_mvPolynomial` and `Singularity.normalForm_localization_mvPolynomial`: the family of coordinates and Proposition 2.8.10 of Volume 9 of the handbook for each local localization of `k[x]` that is a domain.
* `Singularity.isCoordinateFamily_originLocalRing`, `Singularity.normalForm_originLocalRing` and `Singularity.isMonomialModPow_originLocalRing`: the family of coordinates, the forms (A) and (B), and the monomial form modulo `p`-th powers for the local ring of `k[x]` at the origin.

## The statement on regular parameters

`Singularity.RegularParametersArePBasis` states that a regular system of parameters of a regular local ring essentially of finite type over a perfect field `k`, with residue field `k`, is a `p`-basis. The proof uses the theorem of Kunz. It is `Singularity.regularParametersArePBasis` in `Singularity/Valuation/T7RegularPBasis.lean`. `Singularity.RegularParametersArePBasis.isMonomialModPow` gives the normal form from it.

## The proof

For the spanning criterion, the bracket `[D_l, D_j]` is a derivation that kills all the `x_i`, so it kills each sum `∑_c g_c ^ p x^c`. The power `D_l^p` kills each term `g_c ^ p x^c` because `c_l < p`. If all the `D_j` kill `a = ∑_c g_c ^ p x^c`, then the linear independence of the monomials over the common constants gives `a = g_0 ^ p`.

For the polynomial ring, each constant is a `p`-th power because `k` is perfect, and the sums are a subring that contains the variables. A localization `A` of `R` is formally étale over `R`, so `Ω[A/k] = A ⊗_R Ω[R/k]`, and each derivation of `R` extends to `A`. Each element of `A` is `r / s = r s^{p - 1} (1 / s)^p`, so the sums span `A` if they span `R`.

## References

* Volume 5, Section 4.4 of the handbook: Lemma 4.4.1 and the facts (F1).
* Volume 9, Section 2.8 of the handbook: Lemma 2.8.8 and Propositions 2.8.9 and 2.8.10.
* The textbook, Section 11.4: the normal form.
-/

universe u v

open IsLocalRing Finset

namespace Singularity

section Criterion

variable {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι]
  {D : ι → Derivation k R R} {x : ι → R} {p : ℕ} [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] [CharP R p] in
/-- `D_l^n (b x_l^i) = 0` for `n > i` if `D_l x_l = 1` and `D_l b = 0`. -/
theorem derivation_pow_apply_pow_mul_of_lt (δ : Derivation k R R) {y b : R} (hy : δ y = 1)
    (hb : δ b = 0) {i n : ℕ} (h : i < n) : (δ.toLinearMap ^ n) (y ^ i * b) = 0 := by
  rw [derivation_pow_apply_mul_of_eq_zero δ n _ hb, derivation_pow_apply_pow_of_lt δ hy h,
    zero_mul]

/-- **The spanning criterion for a family of coordinates.** Let `D_i x_j = δ_{ij}`, and let each element of `R` be a sum `∑_c g_c ^ p x^c`. Then `D` and `x` are a family of coordinates. The bracket `[D_l, D_j]` is a derivation that kills all the `x_i`, so it kills `R`. The power `D_l^p` kills each term `g_c ^ p x^c`, because `c_l < p`. An element that all the `D_j` kill is a `p`-th power, by the linear independence of the monomials `x^c` over the common constants. -/
theorem isCoordinateFamily_of_forall_mem (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : ∀ f, f ∈ frobeniusAdjoin p x) : IsCoordinateFamily p D x where
  dual := hD
  comm l j a := by
    have hb : ∀ m, ⁅D l, D j⁆ (x m) = 0 := fun m => by
      rw [Derivation.commutator_apply, hD, hD]
      split_ifs <;> simp
    have h := derivation_eq_zero_of_mem_frobeniusAdjoin p ⁅D l, D j⁆ hb (hx a)
    rw [Derivation.commutator_apply] at h
    exact sub_eq_zero.mp h
  pow_eq_zero l := by
    ext f
    obtain ⟨g, rfl⟩ := hx f
    rw [LinearMap.zero_apply, map_sum]
    refine sum_eq_zero fun c _ => ?_
    have hm := derivation_taylorMonomial_eq_zero D x hD (Function.update (fun i => (c i : ℕ)) l 0)
      l (Function.update_self l 0 _)
    rw [mul_comm, derivation_pow_apply_mul_of_eq_zero _ _ _ (derivation_pow_char (p := p) (D l) (g c)),
      taylorMonomial_eq_mul x _ l, derivation_pow_apply_pow_mul_of_lt (D l) (by simp [hD]) hm
        (c l).isLt, zero_mul]
  const a ha := by
    have hp := (Fact.out : p.Prime)
    let c₀ : ι → Fin p := fun _ => ⟨0, hp.pos⟩
    obtain ⟨g, hg⟩ := hx a
    have hli := linearIndependent_taylorMonomial D x p hD
    rw [Fintype.linearIndependent_iff] at hli
    let b : (ι → Fin p) → constants D := fun c =>
      ⟨g c ^ p - if c = c₀ then a else 0, fun l _ => by
        rw [map_sub, derivation_pow_char (D l) (g c)]
        split_ifs
        · rw [ha l, sub_zero]
        · rw [map_zero, sub_zero]⟩
    have hz0 : taylorMonomial x (fun l => (c₀ l : ℕ)) = 1 := by
      simp [taylorMonomial, c₀]
    have hsum : ∑ c, b c • taylorMonomial x (fun l => (c l : ℕ)) = 0 := by
      simp only [Subalgebra.smul_def, b, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, hz0, mul_one, ← hg, sub_self]
    have h0 : g c₀ ^ p - (if c₀ = c₀ then a else 0) = 0 := congrArg Subtype.val (hli b hsum c₀)
    rw [ite_eq_left rfl, sub_eq_zero] at h0
    exact ⟨g c₀, h0⟩

/-- A family of coordinates spans `R` over the `p`-th powers. -/
theorem IsCoordinateFamily.mem_frobeniusAdjoin (hc : IsCoordinateFamily p D x) (f : R) :
    f ∈ frobeniusAdjoin p x :=
  hc.exists_eq_sum_pow_mul f

/-- **The characterization of the families of coordinates.** `D` and `x` are a family of coordinates if and only if `D_i x_j = δ_{ij}` and each element of `R` is a sum `∑_c g_c ^ p x^c`. -/
theorem isCoordinateFamily_iff :
    IsCoordinateFamily p D x ↔
      (∀ i j, D i (x j) = if i = j then 1 else 0) ∧ ∀ f, f ∈ frobeniusAdjoin p x :=
  ⟨fun hc => ⟨hc.dual, hc.mem_frobeniusAdjoin⟩, fun h => isCoordinateFamily_of_forall_mem h.1 h.2⟩

omit [Fintype ι] [Fact p.Prime] [CharP R p] in
/-- **A change of the origin.** If the `D_i` kill each `a_j`, then `D` and `x - a` are again a family of coordinates. -/
theorem IsCoordinateFamily.sub_const (hc : IsCoordinateFamily p D x) (a : ι → R)
    (ha : ∀ i j, D i (a j) = 0) : IsCoordinateFamily p D fun i => x i - a i where
  dual i j := by rw [map_sub, ha, sub_zero, hc.dual]
  comm := hc.comm
  pow_eq_zero := hc.pow_eq_zero
  const := hc.const

/-- **The coefficients of a family of coordinates are unique up to the Frobenius map.** If `∑_c g_c ^ p x^c = ∑_c g'_c ^ p x^c`, then `g_c ^ p = g'_c ^ p` for each `c`. The ring need not be reduced. -/
theorem pow_eq_of_sum_pow_mul_eq (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    {g g' : (ι → Fin p) → R}
    (h : ∑ c, g c ^ p * taylorMonomial x (fun l => (c l : ℕ)) =
      ∑ c, g' c ^ p * taylorMonomial x (fun l => (c l : ℕ))) (c : ι → Fin p) :
    g c ^ p = g' c ^ p := by
  have hli := linearIndependent_taylorMonomial D x p hD
  rw [Fintype.linearIndependent_iff] at hli
  let a : (ι → Fin p) → constants D := fun c => ⟨g c ^ p - g' c ^ p, fun l _ => by
    rw [map_sub, derivation_pow_char (D l) (g c), derivation_pow_char (D l) (g' c), sub_zero]⟩
  have hsum : ∑ c, a c • taylorMonomial x (fun l => (c l : ℕ)) = 0 := by
    simp only [Subalgebra.smul_def, a, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (hli a hsum c))

/-- **A family of coordinates is a `p`-basis.** -/
theorem IsCoordinateFamily.isRingPBasis (hc : IsCoordinateFamily p D x) : IsRingPBasis p x :=
  ⟨hc.mem_frobeniusAdjoin, fun _ _ h => pow_eq_of_sum_pow_mul_eq hc.dual h⟩

/-- **A `p`-basis gives a family of coordinates** (Volume 5, Lemma 4.4.1 of the handbook, for a ring). Let `x` be a `p`-basis of `R`, and let each element of `k` map to a `p`-th power in `R`. Then the derivations `∂_i` of the `p`-basis and `x` are a family of coordinates. -/
theorem IsRingPBasis.isCoordinateFamily (hB : IsRingPBasis p x)
    (hk : ∀ a : k, ∃ b : R, b ^ p = algebraMap k R a) :
    IsCoordinateFamily p (hB.derivation hk) x :=
  isCoordinateFamily_of_forall_mem (hB.derivation_coord hk) hB.mem

/-- **The residue classes are `p`-th powers.** Let `R` be a local ring with a family of coordinates in the maximal ideal. Then each element of the residue field is a `p`-th power. Indeed `f = ∑_c g_c ^ p x^c`, and each term with `c ≠ 0` is in the maximal ideal, so the residue class of `f` is the `p`-th power of the class of `g_0`. -/
theorem IsCoordinateFamily.exists_pow_eq_residue [IsLocalRing R] (hc : IsCoordinateFamily p D x)
    (hx : ∀ i, x i ∈ maximalIdeal R) (e : ResidueField R) : ∃ b, b ^ p = e := by
  have hp := (Fact.out : p.Prime)
  let c₀ : ι → Fin p := fun _ => ⟨0, hp.pos⟩
  obtain ⟨f, rfl⟩ := residue_surjective e
  obtain ⟨g, hg⟩ := hc.exists_eq_sum_pow_mul f
  refine ⟨residue R (g c₀), ?_⟩
  rw [← map_pow, hg, map_sum, sum_eq_single c₀]
  · simp [taylorMonomial, c₀]
  · intro c _ hc0
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc0
    have hl' : (c l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
    rw [residue_eq_zero_iff]
    refine Ideal.mul_mem_left _ _ ?_
    rw [taylorMonomial_eq_mul x _ l]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hx l) _ (Nat.pos_of_ne_zero hl'))
  · intro h
    exact absurd (mem_univ c₀) h

end Criterion

section MvPolynomial

open MvPolynomial

variable (σ k : Type*) [Fintype σ] [DecidableEq σ] [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p]
  [PerfectRing k p]

/-- Over a perfect ring `k` of characteristic `p`, each polynomial is a sum `∑_c g_c ^ p X^c`. -/
theorem mem_frobeniusAdjoin_X (f : MvPolynomial σ k) :
    f ∈ frobeniusAdjoin p (X : σ → MvPolynomial σ k) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b, rfl⟩ := surjective_frobenius k p a
    rw [frobenius_def, map_pow]
    exact pow_mem_frobeniusAdjoin p _ _
  | add f g hf hg => exact add_mem hf hg
  | mul_X f i hf => exact mul_mem hf (coord_mem_frobeniusAdjoin p _ i)

/-- **The polynomial ring has a family of coordinates.** Over a perfect ring `k` of characteristic `p`, the partial derivatives `∂/∂X_i` and the variables `X_i` are a family of coordinates of `k[X_i : i ∈ σ]`. -/
theorem isCoordinateFamily_mvPolynomial :
    IsCoordinateFamily p (fun i => (pderiv i : Derivation k (MvPolynomial σ k) _))
      (X : σ → MvPolynomial σ k) :=
  isCoordinateFamily_of_forall_mem
    (fun i j => by rw [pderiv_X, Pi.single_apply]; exact if_congr eq_comm rfl rfl)
    (mem_frobeniusAdjoin_X σ k p)

/-- **The coordinates at a point.** The partial derivatives and the elements `X_i - a_i` are a family of coordinates of `k[X_i : i ∈ σ]`. -/
theorem isCoordinateFamily_mvPolynomial_sub (a : σ → k) :
    IsCoordinateFamily p (fun i => (pderiv i : Derivation k (MvPolynomial σ k) _))
      (fun i => X i - C (a i)) :=
  (isCoordinateFamily_mvPolynomial σ k p).sub_const _ fun _ _ => pderiv_C

/-- **The variables are a `p`-basis of the polynomial ring.** -/
theorem isRingPBasis_X : IsRingPBasis p (X : σ → MvPolynomial σ k) :=
  (isCoordinateFamily_mvPolynomial σ k p).isRingPBasis

end MvPolynomial

section Localization

variable {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  [Algebra R A] [IsScalarTower k R A] (M : Submonoid R) [IsLocalization M A]

/-- **The extension of a derivation to a localization.** A `k`-derivation `D` of `R` extends to a `k`-derivation of the localization `A = M⁻¹ R`. We use that `A` is formally étale over `R`, so that `Ω[A/k] = A ⊗_R Ω[R/k]`. -/
noncomputable def localizationDerivation (D : Derivation k R R) : Derivation k A A :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) M
  ((((Algebra.linearMap R A).compDer D).liftKaehlerDifferential.liftBaseChange A) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R A).symm.toLinearMap).compDer
    (KaehlerDifferential.D k A)

/-- The extension of `D` to the localization agrees with `D` on `R`. -/
theorem localizationDerivation_algebraMap (D : Derivation k R R) (r : R) :
    localizationDerivation M D (algebraMap R A r) = algebraMap R A (D r) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) M
  change (((Algebra.linearMap R A).compDer D).liftKaehlerDifferential.liftBaseChange A)
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R A).symm
        (KaehlerDifferential.D k A (algebraMap R A r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP R p] [CharP A p]

include M in
/-- The sums `∑_c g_c ^ p x^c` span the localization if they span `R`. Each element of `A` is `r / s = r s^{p - 1} (1 / s)^p`. -/
theorem mem_frobeniusAdjoin_of_isLocalization {x : ι → R} (hx : ∀ f, f ∈ frobeniusAdjoin p x)
    (a : A) : a ∈ frobeniusAdjoin p fun i => algebraMap R A (x i) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M a
  have hs : IsLocalization.mk' A (1 : R) s * algebraMap R A (s : R) = 1 := by
    rw [IsLocalization.mk'_spec, map_one]
  have h1 : IsLocalization.mk' A (1 : R) s ^ p =
      IsLocalization.mk' A (1 : R) s ^ (p - 1) * IsLocalization.mk' A (1 : R) s := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  have hm : IsLocalization.mk' A (1 : R) s =
      algebraMap R A ((s : R) ^ (p - 1)) * IsLocalization.mk' A (1 : R) s ^ p := by
    rw [map_pow, h1, ← mul_assoc, ← mul_pow, mul_comm (algebraMap R A (s : R)), hs, one_pow,
      one_mul]
  rw [IsLocalization.mk'_eq_mul_mk'_one, hm, ← mul_assoc, ← map_mul]
  exact mul_mem (map_mem_frobeniusAdjoin p (algebraMap R A) (hx _)) (pow_mem_frobeniusAdjoin p _ _)

/-- **A family of coordinates extends to a localization.** If `D` and `x` are a family of coordinates of `R`, then the extensions of the `D_i` and the images of the `x_i` are a family of coordinates of each localization `A` of `R`. -/
theorem IsCoordinateFamily.localization {D : ι → Derivation k R R} {x : ι → R}
    (hc : IsCoordinateFamily p D x) :
    IsCoordinateFamily p (fun i => localizationDerivation (A := A) M (D i))
      fun i => algebraMap R A (x i) :=
  isCoordinateFamily_of_forall_mem
    (fun i j => by rw [localizationDerivation_algebraMap, hc.dual]; split_ifs <;> simp)
    (mem_frobeniusAdjoin_of_isLocalization M hc.mem_frobeniusAdjoin)

end Localization

section Polynomial

open MvPolynomial

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [PerfectRing k p]

/-- **Proposition 2.8.9, part 1, for the polynomial ring** (Volume 9 of the handbook), with no hypothesis on a family of coordinates. Over a perfect field `k` of characteristic `p`, `J_∂(f) ⊆ x^α k[x]` if and only if `f = B^p + x^α v`. Here `∂_i = ∂/∂x_i`. -/
theorem derivLogJacobian_le_span_iff_mvPolynomial (Δ : Finset σ) (α : σ → ℕ)
    (f : MvPolynomial σ k) :
    derivLogJacobian (fun i => (pderiv i : Derivation k (MvPolynomial σ k) _)) X Δ f ≤
        Ideal.span {∏ i ∈ Δ, X i ^ α i} ↔
      ∃ B v : MvPolynomial σ k, f = B ^ p + (∏ i ∈ Δ, X i ^ α i) * v :=
  (isCoordinateFamily_mvPolynomial σ k p).derivLogJacobian_le_span_iff Δ α f

/-- **Proposition 2.8.9, part 3, for the polynomial ring** (Volume 9 of the handbook), with no hypothesis on a family of coordinates. -/
theorem derivLogJacobian_eq_span_iff_mvPolynomial (Δ : Finset σ) (α : σ → ℕ)
    (f : MvPolynomial σ k) :
    derivLogJacobian (fun i => (pderiv i : Derivation k (MvPolynomial σ k) _)) X Δ f =
        Ideal.span {∏ i ∈ Δ, X i ^ α i} ↔
      ∃ B v : MvPolynomial σ k, f = B ^ p + (∏ i ∈ Δ, X i ^ α i) * v ∧
        residualDerivLogJacobian (fun i => (pderiv i : Derivation k (MvPolynomial σ k) _)) X Δ α v
          = ⊤ :=
  (isCoordinateFamily_mvPolynomial σ k p).derivLogJacobian_eq_span_iff Δ α f

end Polynomial

section LocalizationPolynomial

open MvPolynomial

variable {σ k A : Type*} [Fintype σ] [DecidableEq σ] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [PerfectRing k p] [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]
  [IsScalarTower k (MvPolynomial σ k) A] (M : Submonoid (MvPolynomial σ k)) [IsLocalization M A]
  [CharP A p]

/-- The derivation `∂/∂x_i` of a localization `A` of `k[x]`. -/
noncomputable abbrev localizationPDeriv (i : σ) : Derivation k A A :=
  localizationDerivation M (pderiv i)

/-- **Each localization of the polynomial ring has a family of coordinates.** Let `k` be a perfect field of characteristic `p`, let `A` be a localization of `k[x_i : i ∈ σ]`, and let `a ∈ k^σ`. The derivations `∂/∂x_i` and the images of the `x_i - a_i` are a family of coordinates of `A`. -/
theorem isCoordinateFamily_localization_mvPolynomial (a : σ → k) :
    IsCoordinateFamily p (localizationPDeriv (A := A) M)
      fun i => algebraMap (MvPolynomial σ k) A (X i - C (a i)) :=
  (isCoordinateFamily_mvPolynomial_sub σ k p a).localization M

include M in
/-- **The residue field is perfect.** Let `A` be a local localization of `k[x]` whose maximal ideal contains the images of the `x_i - a_i`. Then each residue class is a `p`-th power. -/
theorem exists_pow_eq_residue_localization_mvPolynomial [IsLocalRing A] (a : σ → k)
    (hx : ∀ i, algebraMap (MvPolynomial σ k) A (X i - C (a i)) ∈ maximalIdeal A)
    (e : ResidueField A) : ∃ b, b ^ p = e :=
  (isCoordinateFamily_localization_mvPolynomial M a).exists_pow_eq_residue hx e

/-- **Proposition 2.8.10, the forms (A) and (B), with no hypothesis on a family of coordinates** (Volume 9 of the handbook). Let `k` be a perfect field of characteristic `p`, and let `A` be a localization of `k[x_i : i ∈ σ]` that is a local domain, with the images `y_i` of the `x_i - a_i` in the maximal ideal. Let `∂_i = ∂/∂x_i` and `J_∂(f) = y^α A`. Then one of these holds.

* (A) `f = B^p + u y^α` with a unit `u` and `p ∤ α_i` for some `i ∈ Δ`.
* (B) `f = B^p + (y^{α'})^p (t y^ρ)` with `α = p α' + ρ`, `0 ≤ ρ_i < p`, and an element `t` of the maximal ideal such that `∂_j t` is a unit for some `j ∉ Δ`. -/
theorem normalForm_localization_mvPolynomial [IsLocalRing A] [IsDomain A] (a : σ → k)
    (hx : ∀ i, algebraMap (MvPolynomial σ k) A (X i - C (a i)) ∈ maximalIdeal A)
    {Δ : Finset σ} {α : σ → ℕ} {f : A}
    (hJ : derivLogJacobian (localizationPDeriv M)
      (fun i => algebraMap (MvPolynomial σ k) A (X i - C (a i))) Δ f =
        Ideal.span {∏ i ∈ Δ, algebraMap (MvPolynomial σ k) A (X i - C (a i)) ^ α i}) :
    (∃ B u : A, IsUnit u ∧
        f = B ^ p + u * ∏ i ∈ Δ, algebraMap (MvPolynomial σ k) A (X i - C (a i)) ^ α i ∧
        ∃ i ∈ Δ, ¬ p ∣ α i) ∨
      ∃ (B t : A) (j : σ), j ∉ Δ ∧ t ∈ maximalIdeal A ∧ IsUnit (localizationPDeriv M j t) ∧
        f = B ^ p + (∏ i ∈ Δ, algebraMap (MvPolynomial σ k) A (X i - C (a i)) ^ (α i / p)) ^ p *
          (t * ∏ i ∈ Δ, algebraMap (MvPolynomial σ k) A (X i - C (a i)) ^ (α i % p)) :=
  (isCoordinateFamily_localization_mvPolynomial M a).normalForm
    (exists_pow_eq_residue_localization_mvPolynomial M a hx) hx hJ

end LocalizationPolynomial

section AtPrime

open MvPolynomial

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  [PerfectRing k p] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]

omit [Fintype σ] [DecidableEq σ] [Fact p.Prime] [PerfectRing k p] in
/-- The local ring of `k[x]` at a prime `P` has characteristic `p`. -/
theorem charP_atPrime_mvPolynomial : CharP (Localization.AtPrime P) p :=
  charP_of_injective_algebraMap
    (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors) p

/-- **The local ring of `k[x]` at a prime has a family of coordinates.** Let `k` be a perfect field of characteristic `p`, let `P` be a prime ideal of `k[x_i : i ∈ σ]`, and let `a ∈ k^σ`. The extensions of the derivations `∂/∂x_i` and the images of the `x_i - a_i` are a family of coordinates of the local ring `k[x]_P`. This is the setting of Section 11.4 of the textbook. -/
theorem isCoordinateFamily_atPrime_mvPolynomial (a : σ → k) :
    IsCoordinateFamily p (localizationPDeriv (A := Localization.AtPrime P) P.primeCompl)
      fun i => algebraMap (MvPolynomial σ k) (Localization.AtPrime P) (X i - C (a i)) :=
  haveI := charP_atPrime_mvPolynomial p P
  isCoordinateFamily_localization_mvPolynomial P.primeCompl a

/-- **The variables are a `p`-basis of the local ring of `k[x]` at a prime.** Each element of `k[x]_P` is `∑_c g_c ^ p x^c` over `c ∈ {0, …, p - 1}^σ`, with unique `g_c ^ p`. -/
theorem isRingPBasis_atPrime_mvPolynomial :
    haveI := charP_atPrime_mvPolynomial p P
    IsRingPBasis p fun i => algebraMap (MvPolynomial σ k) (Localization.AtPrime P) (X i) :=
  haveI := charP_atPrime_mvPolynomial p P
  ((isCoordinateFamily_mvPolynomial σ k p).localization P.primeCompl).isRingPBasis

end AtPrime

section Origin

open MvPolynomial Singularity.Algebra

variable (σ k : Type*) [Fintype σ] [DecidableEq σ] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  [PerfectRing k p]

/-- The derivation `∂/∂x_i` of the local ring `L` of `k[x]` at the origin. -/
noncomputable abbrev originPDeriv (i : σ) : Derivation k (OriginLocalRing σ k) (OriginLocalRing σ k) :=
  localizationDerivation (originIdeal σ k).primeCompl (pderiv i)

/-- The image `x_i` of the variable `X_i` in the local ring `L` of `k[x]` at the origin. -/
noncomputable abbrev originCoord (i : σ) : OriginLocalRing σ k :=
  algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X i)

/-- **The local ring at the origin has a family of coordinates.** -/
theorem isCoordinateFamily_originLocalRing :
    IsCoordinateFamily p (originPDeriv σ k) (originCoord σ k) :=
  (isCoordinateFamily_mvPolynomial σ k p).localization (originIdeal σ k).primeCompl

/-- **The variables are a `p`-basis of the local ring at the origin.** -/
theorem isRingPBasis_originCoord : IsRingPBasis p (originCoord σ k) :=
  (isCoordinateFamily_originLocalRing σ k p).isRingPBasis

omit [Fintype σ] [DecidableEq σ] in
/-- The images of the variables are in the maximal ideal of `L`. -/
theorem originCoord_mem_maximalIdeal (i : σ) : originCoord σ k i ∈ maximalIdeal (OriginLocalRing σ k) := by
  rw [maximalIdeal_originLocalRing]
  exact Ideal.subset_span ⟨i, rfl⟩

variable {σ k p}

/-- **Lemma 2.8.8, part 1, for the local ring at the origin** (Volume 9 of the handbook), with no hypothesis on a family of coordinates. Each `f ∈ L` is `∑_c g_c ^ p x^c` with unique `g_c`. -/
theorem existsUnique_eq_sum_pow_mul_originLocalRing (f : OriginLocalRing σ k) :
    ∃! g : (σ → Fin p) → OriginLocalRing σ k,
      f = ∑ c, g c ^ p * taylorMonomial (originCoord σ k) (fun l => (c l : ℕ)) :=
  (isCoordinateFamily_originLocalRing σ k p).existsUnique_eq_sum_pow_mul f

/-- **Proposition 2.8.9, part 1, for the local ring at the origin** (Volume 9 of the handbook), with no hypothesis on a family of coordinates. -/
theorem derivLogJacobian_le_span_iff_originLocalRing (Δ : Finset σ) (α : σ → ℕ)
    (f : OriginLocalRing σ k) :
    derivLogJacobian (originPDeriv σ k) (originCoord σ k) Δ f ≤
        Ideal.span {∏ i ∈ Δ, originCoord σ k i ^ α i} ↔
      ∃ B v : OriginLocalRing σ k, f = B ^ p + (∏ i ∈ Δ, originCoord σ k i ^ α i) * v :=
  (isCoordinateFamily_originLocalRing σ k p).derivLogJacobian_le_span_iff Δ α f

/-- **Proposition 2.8.9, part 3, for the local ring at the origin** (Volume 9 of the handbook), with no hypothesis on a family of coordinates. -/
theorem derivLogJacobian_eq_span_iff_originLocalRing (Δ : Finset σ) (α : σ → ℕ)
    (f : OriginLocalRing σ k) :
    derivLogJacobian (originPDeriv σ k) (originCoord σ k) Δ f =
        Ideal.span {∏ i ∈ Δ, originCoord σ k i ^ α i} ↔
      ∃ B v : OriginLocalRing σ k, f = B ^ p + (∏ i ∈ Δ, originCoord σ k i ^ α i) * v ∧
        residualDerivLogJacobian (originPDeriv σ k) (originCoord σ k) Δ α v = ⊤ :=
  (isCoordinateFamily_originLocalRing σ k p).derivLogJacobian_eq_span_iff Δ α f

/-- **Proposition 2.8.10, the forms (A) and (B), for the local ring at the origin** (Volume 9 of the handbook), with no hypothesis on a family of coordinates and on the residue field. -/
theorem normalForm_originLocalRing {Δ : Finset σ} {α : σ → ℕ} {f : OriginLocalRing σ k}
    (hJ : derivLogJacobian (originPDeriv σ k) (originCoord σ k) Δ f =
      Ideal.span {∏ i ∈ Δ, originCoord σ k i ^ α i}) :
    (∃ B u : OriginLocalRing σ k, IsUnit u ∧ f = B ^ p + u * ∏ i ∈ Δ, originCoord σ k i ^ α i ∧
        ∃ i ∈ Δ, ¬ p ∣ α i) ∨
      ∃ (B t : OriginLocalRing σ k) (j : σ), j ∉ Δ ∧ t ∈ maximalIdeal (OriginLocalRing σ k) ∧
        IsUnit (originPDeriv σ k j t) ∧
        f = B ^ p + (∏ i ∈ Δ, originCoord σ k i ^ (α i / p)) ^ p *
          (t * ∏ i ∈ Δ, originCoord σ k i ^ (α i % p)) := by
  have h := normalForm_localization_mvPolynomial (A := OriginLocalRing σ k) (p := p)
    (originIdeal σ k).primeCompl (0 : σ → k)
    (fun i => by
      simp only [Pi.zero_apply, map_zero, sub_zero]
      exact originCoord_mem_maximalIdeal σ k i) (Δ := Δ) (α := α) (f := f)
    (by simp only [Pi.zero_apply, map_zero, sub_zero]; exact hJ)
  simp only [Pi.zero_apply, map_zero, sub_zero] at h
  exact h

/-- **Proposition 2.8.10, the last claim, for the local ring at the origin** (Volume 9 of the handbook), with no hypothesis on a family of coordinates and on the residue field. If `J_∂(f) = x^α L`, then `f` is monomial modulo `p`-th powers. -/
theorem isMonomialModPow_originLocalRing [DecidableEq (OriginLocalRing σ k)] {Δ : Finset σ}
    {α : σ → ℕ} {f : OriginLocalRing σ k}
    (hJ : derivLogJacobian (originPDeriv σ k) (originCoord σ k) Δ f =
      Ideal.span {∏ i ∈ Δ, originCoord σ k i ^ α i}) :
    IsMonomialModPow p f :=
  (isCoordinateFamily_originLocalRing σ k p).isMonomialModPow_of_derivLogJacobian_eq_span
    ((isCoordinateFamily_originLocalRing σ k p).exists_pow_eq_residue
      (originCoord_mem_maximalIdeal σ k))
    (isRegularSystemOfParameters_X σ k) (algebraMap_X_injective σ k) hJ

end Origin

section RegularParameters

/-- **The regular parameters are a `p`-basis** (the statement). Let `k` be a perfect field of characteristic `p`, and let `R` be a regular local ring that is essentially of finite type over `k`, with residue field `k`. Then each regular system of parameters `z_1, …, z_n` of `R` is a `p`-basis of `R`. That is, each element of `R` is `∑_c g_c ^ p z^c` over `c ∈ {0, …, p - 1}^n`, with unique `g_c ^ p`.

The usual proof: `R` is finite over `R^p` because `k` is perfect and `R` is essentially of finite type, the monomials `z^c` generate `R` over `R^p` by Nakayama's lemma, and `R` is free of rank `p^n` over `R^p` by the theorem of Kunz. The statement is proved in `Singularity/Valuation/T7RegularPBasis.lean` (`Singularity.regularParametersArePBasis`), with the theorem of Kunz of `Singularity/Algebra/KunzRegular.lean`. With this statement, `RegularParametersArePBasis.exists_isCoordinateFamily` gives a family of coordinates and `RegularParametersArePBasis.isMonomialModPow` gives the normal form. For the local ring at the origin and its standard parameters, `isRingPBasis_originCoord` proves the conclusion. -/
def RegularParametersArePBasis (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] : Prop :=
  ∀ (R : Type v) [CommRing R] [IsRegularLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R]
    [CharP R p] [DecidableEq R],
    Function.Bijective (algebraMap k (ResidueField R)) →
      ∀ (n : ℕ) (z : Fin n → R), Function.Injective z →
        IsRegularSystemOfParameters (univ.image z) → IsRingPBasis p z

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {R : Type v} [CommRing R] [IsRegularLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R]
  [CharP R p] [DecidableEq R]

/-- **The regular parameters give a family of coordinates**, under the statement `RegularParametersArePBasis`. -/
theorem RegularParametersArePBasis.exists_isCoordinateFamily
    (h : RegularParametersArePBasis.{u, v} p k) (hres : Function.Bijective (algebraMap k (ResidueField R)))
    {n : ℕ} {z : Fin n → R} (hz : Function.Injective z)
    (hs : IsRegularSystemOfParameters (univ.image z)) :
    ∃ D : Fin n → Derivation k R R, IsCoordinateFamily p D z :=
  ⟨_, (h R hres n z hz hs).isCoordinateFamily (exists_pow_eq_algebraMap p)⟩

/-- **Proposition 2.8.10, the last claim, for a regular local ring** (Volume 9 of the handbook), under the statement `RegularParametersArePBasis`. Let `R` be a regular local domain that is essentially of finite type over a perfect field `k`, with residue field `k`, and let `z` be a regular system of parameters. Then there are derivations `D` such that `D` and `z` are a family of coordinates, and each `f` with `J_D(f) = z^α R` is monomial modulo `p`-th powers. -/
theorem RegularParametersArePBasis.isMonomialModPow [IsDomain R]
    (h : RegularParametersArePBasis.{u, v} p k) (hres : Function.Bijective (algebraMap k (ResidueField R)))
    {n : ℕ} {z : Fin n → R} (hz : Function.Injective z)
    (hs : IsRegularSystemOfParameters (univ.image z)) :
    ∃ D : Fin n → Derivation k R R, IsCoordinateFamily p D z ∧
      ∀ {Δ : Finset (Fin n)} {α : Fin n → ℕ} {f : R},
        derivLogJacobian D z Δ f = Ideal.span {∏ i ∈ Δ, z i ^ α i} → IsMonomialModPow p f := by
  obtain ⟨D, hc⟩ := h.exists_isCoordinateFamily hres hz hs
  have hx : ∀ i, z i ∈ maximalIdeal R := fun i => hs.1 ▸ Ideal.subset_span (by simp)
  exact ⟨D, hc, fun hJ =>
    hc.isMonomialModPow_of_derivLogJacobian_eq_span (hc.exists_pow_eq_residue hx) hs hz hJ⟩

end RegularParameters

end Singularity
