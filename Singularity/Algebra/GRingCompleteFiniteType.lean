/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Singularity.Algebra.CohenMacaulayRing
import Singularity.Algebra.GRingJacobianCompletion

/-!
# Finitely generated algebras over a complete local ring containing `ℚ` are G-rings

Let `A` be a Noetherian local ring, complete for the `𝔪`-adic topology, whose residue field has
characteristic `0`. This file shows that every finitely generated `A`-algebra is a G-ring. This is
stage G5 of the proof of [Mat89, Theorem 32.4] in characteristic `0`, and it gives the theorem for
complete local rings. The case of a Noetherian local G-ring `A` that is not complete reduces to this
one through the regular map from `A` to its completion, by stage G3
(`Singularity.Algebra.IsGRing.isRegularAlgebra_localization_polynomial_adicCompletion`); that
reduction is not done here.

The proof extends the Jacobian minors of `Singularity.Algebra.GRingJacobianMinors` from a ring `R`
to `R[X]`, in block triangular form. Let `Q` be a prime of `R[X]` over the prime `p` of `R`, and
take Jacobian minors at `p`: elements `f_j ∈ p`, an element `s ∉ p` with `s p ⊆ (f)` and
derivations `δ_l` with `det (δ_l f_j) ∉ p`. The derivations `δ_l` act on `R[X]` coefficientwise.

* Krull's height theorem gives `ht p ≤ r`, since `p` is minimal over `(f_0, ..., f_{r-1})`.
* If `Q = p R[X]`, then `ht Q ≤ ht p`, and the gradients of the `f_j` are linearly independent
  modulo `Q`.
* Otherwise `ht Q ≤ ht p + 1`. An element `g ∈ Q` whose image in `(R / p)[X]` is nonzero of least
  degree has `dg / dX ∉ Q`, since the derivative of a nonconstant polynomial over a domain of
  characteristic `0` is nonzero and of smaller degree
  (`Singularity.Algebra.exists_derivative_notMem`). The gradient of `g` for the derivations `δ_l`
  and `d / dX` is then independent of the gradients of the `f_j`, whose last entry is `0`.

In both cases the general height criterion
(`Singularity.Algebra.hasJacobianMinorsAt_of_height_le`) gives Jacobian minors at `Q`. By induction
the ring `K[[Y_1, ..., Y_n]][X_1, ..., X_m]` has Jacobian minors at every prime, so it is a G-ring
(`Singularity.Algebra.isGRing_of_hasJacobianMinorsAt`). A finitely generated algebra over `A` is a
quotient of such a ring, by the theorem of Cohen, and quotients of Noetherian G-rings are G-rings.

## Main results

* `Singularity.Algebra.HasJacobianMinorsAt.of_algEquiv`: Jacobian minors are transported along an
  isomorphism of algebras.
* `Singularity.Algebra.polynomialDerivation`: a derivation of `R` acting on the coefficients of a
  polynomial.
* `Singularity.Algebra.exists_derivative_notMem`: a prime `Q` of `R[X]` that is not `p R[X]`
  contains an element whose derivative is not in `Q`.
* `Singularity.Algebra.hasJacobianMinorsAt_polynomial`,
  `Singularity.Algebra.hasJacobianMinorsAt_mvPolynomial`: Jacobian minors pass from a regular ring
  `R` to `R[X]` and to `R[X_1, ..., X_m]`.
* `Singularity.Algebra.isGRing_mvPolynomial_mvPowerSeries_of_charZero`: the ring
  `K[[Y_1, ..., Y_n]][X_1, ..., X_m]` is a G-ring for a field `K` of characteristic `0`.
* `Singularity.Algebra.isGRing_of_finiteType_of_isAdicComplete_of_charZero`: a finitely generated
  algebra over a complete Noetherian local ring whose residue field has characteristic `0` is a
  G-ring.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

universe u

open IsLocalRing Ideal Polynomial

namespace Singularity.Algebra

section Transport

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The derivation `e ∘ D ∘ e⁻¹` of `S`, for a derivation `D` of `R` and an isomorphism
`e : R ≃ S` of `k`-algebras. -/
noncomputable def derivationOfAlgEquiv (e : R ≃ₐ[k] S) (D : Derivation k R R) :
    Derivation k S S :=
  Derivation.mk' (e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap) fun a b => by
    simp [Derivation.leibniz, smul_eq_mul]

/-- The derivation `derivationOfAlgEquiv e D` sends `e x` to `e (D x)`. -/
theorem derivationOfAlgEquiv_apply (e : R ≃ₐ[k] S) (D : Derivation k R R) (x : R) :
    derivationOfAlgEquiv e D (e x) = e (D x) := by
  show e (D (e.symm (e x))) = e (D x)
  rw [AlgEquiv.symm_apply_apply]

/-- Jacobian minors are transported along an isomorphism `e : R ≃ S` of `k`-algebras: if `R` has
Jacobian minors at the preimage of a prime `P` of `S`, then `S` has Jacobian minors at `P`. -/
theorem HasJacobianMinorsAt.of_algEquiv (e : R ≃ₐ[k] S) {P : Ideal S} [P.IsPrime]
    (h : HasJacobianMinorsAt k (P.comap e)) : HasJacobianMinorsAt k P := by
  obtain ⟨r, f, δ, s, hf, hs, hsP, hdet⟩ := h
  refine ⟨r, fun j => e (f j), fun l => derivationOfAlgEquiv e (δ l), e s, fun j => hf j, hs,
    fun x hx => ?_, ?_⟩
  · have h1 := hsP (e.symm x) (by simpa [Ideal.mem_comap] using hx)
    have h2 : e (s * e.symm x) ∈ (span (Set.range f)).map e := Ideal.mem_map_of_mem e h1
    rwa [Ideal.map_span, ← Set.range_comp, map_mul, AlgEquiv.apply_symm_apply] at h2
  · have hM : derivationMatrix (fun l => derivationOfAlgEquiv e (δ l)) (fun j => e (f j)) =
        (e : R →+* S).mapMatrix (derivationMatrix δ f) := by
      ext i j
      simp [derivationMatrix, derivationOfAlgEquiv_apply]
    rw [hM, ← RingHom.map_det]
    exact hdet

end Transport

section Polynomial

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The derivation of `R[X]` that applies a derivation `δ` of `R` to the coefficients. -/
noncomputable def polynomialDerivation (δ : Derivation k R R) : Derivation k R[X] R[X] :=
  PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs

/-- The coefficients of `polynomialDerivation δ q` are the images under `δ` of those of `q`. -/
theorem polynomialDerivation_coeff (δ : Derivation k R R) (q : R[X]) (n : ℕ) :
    (polynomialDerivation δ q).coeff n = δ (q.coeff n) :=
  rfl

/-- The derivation `polynomialDerivation δ` extends `δ`. -/
theorem polynomialDerivation_C (δ : Derivation k R R) (a : R) :
    polynomialDerivation δ (C a) = C (δ a) := by
  ext n
  rw [polynomialDerivation_coeff, coeff_C, coeff_C]
  split_ifs <;> simp

/-- Let `k` be a field of characteristic `0`, let `R` be a `k`-algebra, let `p` be a prime of `R`
and let `Q` be a prime of `R[X]` over `p` with `Q ≠ p R[X]`. Then some `g ∈ Q` has `dg / dX ∉ Q`.
Take `g ∈ Q` whose image in `(R / p)[X]` is nonzero of least degree. This degree is not `0`, as
`Q` contains no constant outside `p`. So the image of `dg / dX` is nonzero of smaller degree, as
`R / p` has characteristic `0`, and `dg / dX ∉ Q`. -/
theorem exists_derivative_notMem (k : Type*) [Field k] [CharZero k] [Algebra k R] (p : Ideal R)
    [p.IsPrime] (Q : Ideal R[X]) [Q.IsPrime] (hQ : Q.comap C = p) (hne : Q ≠ p.map C) :
    ∃ g ∈ Q, derivative g ∉ Q := by
  classical
  have : CharZero (R ⧸ p) := charZero_of_injective_algebraMap (algebraMap k (R ⧸ p)).injective
  have hker : ∀ g : R[X], g.map (Ideal.Quotient.mk p) = 0 ↔ g ∈ p.map C := by
    intro g
    rw [← Polynomial.coe_mapRingHom, ← RingHom.mem_ker, Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hle : p.map C ≤ Q := Ideal.map_le_iff_le_comap.mpr hQ.ge
  have hex : ∃ n, ∃ g ∈ Q, g.map (Ideal.Quotient.mk p) ≠ 0 ∧
      (g.map (Ideal.Quotient.mk p)).natDegree = n := by
    obtain ⟨g, hgQ, hg⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
    exact ⟨_, g, hgQ, fun h => hg ((hker g).mp h), rfl⟩
  obtain ⟨g, hgQ, hg0, hgn⟩ := Nat.find_spec hex
  refine ⟨g, hgQ, fun hdg => ?_⟩
  have hn : (g.map (Ideal.Quotient.mk p)).natDegree ≠ 0 := by
    intro h0
    have hC : g.map (Ideal.Quotient.mk p) = C (Ideal.Quotient.mk p (g.coeff 0)) := by
      rw [eq_C_of_natDegree_eq_zero h0, coeff_map]
    have hsub : g - C (g.coeff 0) ∈ Q := by
      refine hle ((hker _).mp ?_)
      rw [Polynomial.map_sub, hC, Polynomial.map_C, sub_self]
    have hc : C (g.coeff 0) ∈ Q := by
      have := Q.sub_mem hgQ hsub
      rwa [sub_sub_cancel] at this
    have hc' : g.coeff 0 ∈ p := by
      rw [← hQ]
      exact hc
    exact hg0 (by rw [hC, Ideal.Quotient.eq_zero_iff_mem.mpr hc', map_zero])
  have hd : (derivative g).map (Ideal.Quotient.mk p) ≠ 0 := by
    rw [← Polynomial.derivative_map]
    exact Polynomial.derivative_ne_zero.mpr hn
  have hlt : ((derivative g).map (Ideal.Quotient.mk p)).natDegree < Nat.find hex := by
    rw [← hgn, ← Polynomial.derivative_map]
    exact natDegree_derivative_lt hn
  exact Nat.find_min hex hlt ⟨derivative g, hdg, hd, rfl⟩

/-- **Jacobian minors pass to a polynomial ring.** Let `k` be a field of characteristic `0`, let
`R` be a regular `k`-algebra with Jacobian minors at a prime `p`, and let `Q` be a prime of `R[X]`
over `p`. Then `R[X]` has Jacobian minors at `Q`, for the derivations `δ_l` acting on the
coefficients and `d / dX`. -/
theorem hasJacobianMinorsAt_polynomial (k : Type*) [Field k] [CharZero k] [Algebra k R]
    [IsRegularRing R] (p : Ideal R) [p.IsPrime] (hp : HasJacobianMinorsAt k p) (Q : Ideal R[X])
    [Q.IsPrime] (hQ : Q.comap C = p) : HasJacobianMinorsAt k Q := by
  classical
  obtain ⟨r, f, δ, s, hf, hs, hsp, hdet⟩ := hp
  -- Krull's height theorem: `ht p ≤ r`.
  have hpr : p.height ≤ r := by
    have hcoe : ((Finset.univ.image f : Finset R) : Set R) = Set.range f := by simp
    have hmin : p ∈ (span ((Finset.univ.image f : Finset R) : Set R)).minimalPrimes := by
      rw [hcoe]
      refine ⟨⟨inferInstance, span_le.mpr (Set.range_subset_iff.mpr hf)⟩, ?_⟩
      intro q hq hqp x hx
      exact (hq.1.mem_or_mem (hq.2 (hsp x hx))).resolve_left fun h => hs (hqp h)
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans ?_
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hQ' : Q.comap (algebraMap R R[X]) = p := by rwa [Polynomial.algebraMap_eq]
  have : Q.LiesOver p := ⟨hQ'.symm⟩
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularRing.isRegularLocalRing_localization Q
  let D : Option (Fin r) → Derivation k R[X] R[X] := fun o =>
    Option.elim o ((derivative' (R := R)).restrictScalars k) fun l => polynomialDerivation (δ l)
  refine hasJacobianMinorsAt_of_height_le D Q ?_
  set κ := Q.ResidueField
  let grad : R[X] → Option (Fin r) → κ := fun x i => algebraMap R[X] κ (D i x)
  set V := Submodule.span κ (Set.range fun x : Q => fun i => algebraMap R[X] κ (D i x))
  have hmem : ∀ x ∈ Q, grad x ∈ V := fun x hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hfQ : ∀ j, C (f j) ∈ Q := fun j => by
    rw [← Ideal.mem_comap, hQ]
    exact hf j
  -- The gradients of the `f_j` are linearly independent.
  let v : Fin r → Option (Fin r) → κ := fun j => grad (C (f j))
  have hv : LinearIndependent κ v := by
    let φ : R →+* κ := (algebraMap R[X] κ).comp C
    have hdet' : (φ.mapMatrix (derivationMatrix δ f)).det ≠ 0 := by
      rw [← RingHom.map_det]
      intro h
      exact hdet (by rw [← hQ, Ideal.mem_comap]; exact Ideal.algebraMap_residueField_eq_zero.mp h)
    refine LinearIndependent.of_comp (LinearMap.funLeft κ κ (some : Fin r → Option (Fin r))) ?_
    convert Matrix.linearIndependent_rows_of_det_ne_zero hdet' using 1
    ext j l
    simp [v, grad, D, φ, derivationMatrix, polynomialDerivation_C]
  have hvV : Submodule.span κ (Set.range v) ≤ V :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => hmem _ (hfQ j))
  by_cases hQp : Q = p.map (algebraMap R R[X])
  · have h := Submodule.finrank_mono hvV
    rw [finrank_span_eq_card hv, Fintype.card_fin] at h
    exact (height_le_height_of_eq_map_algebraMap p Q hQp).trans (hpr.trans (by exact_mod_cast h))
  · obtain ⟨g, hgQ, hg⟩ := exists_derivative_notMem k p Q hQ (by rwa [← Polynomial.algebraMap_eq])
    have hw : grad g ∉ Submodule.span κ (Set.range v) := by
      intro hw
      have hle : Submodule.span κ (Set.range v) ≤
          LinearMap.ker (LinearMap.proj (R := κ) (φ := fun _ : Option (Fin r) => κ) none) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        simp [v, grad, D]
      have h0 := hle hw
      simp only [LinearMap.mem_ker, LinearMap.proj_apply, grad, D, Option.elim_none,
        Derivation.restrictScalars_apply, derivative'_apply] at h0
      exact hg (Ideal.algebraMap_residueField_eq_zero.mp h0)
    have hli := hv.option hw
    have hle : Submodule.span κ (Set.range fun o => Option.casesOn' o (grad g) v) ≤ V := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨o, rfl⟩
      rcases o with _ | j
      · exact hmem g hgQ
      · exact hmem _ (hfQ j)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_fin] at h
    calc Q.height ≤ p.height + 1 := height_le_height_add_one_of_liesOver_polynomial p Q
      _ ≤ r + 1 := by gcongr
      _ ≤ _ := by exact_mod_cast h

/-- **Jacobian minors pass to polynomial rings.** Let `k` be a field of characteristic `0` and let
`R` be a regular `k`-algebra with Jacobian minors at every prime. Then `R[X_1, ..., X_m]` has
Jacobian minors at every prime. -/
theorem hasJacobianMinorsAt_mvPolynomial (k : Type*) [Field k] [CharZero k] [Algebra k R]
    [IsRegularRing R] (hR : ∀ (p : Ideal R) [p.IsPrime], HasJacobianMinorsAt k p) (m : ℕ) :
    ∀ (Q : Ideal (MvPolynomial (Fin m) R)) [Q.IsPrime], HasJacobianMinorsAt k Q := by
  induction m with
  | zero =>
    intro Q _
    exact HasJacobianMinorsAt.of_algEquiv
      ((MvPolynomial.isEmptyAlgEquiv R (Fin 0)).restrictScalars k).symm (hR _)
  | succ m ih =>
    intro Q _
    let e := ((MvPolynomial.finSuccEquiv R m).restrictScalars k).symm
    refine HasJacobianMinorsAt.of_algEquiv e ?_
    exact hasJacobianMinorsAt_polynomial k _ (ih _) _ rfl

end Polynomial

/-- **Polynomial rings over power series rings in characteristic `0` are G-rings.** Let `K` be a
field of characteristic `0`. Then `K[[Y_1, ..., Y_n]][X_1, ..., X_m]` is a G-ring. -/
theorem isGRing_mvPolynomial_mvPowerSeries_of_charZero (K : Type u) [Field K] [CharZero K]
    (n m : ℕ) : IsGRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) K)) := by
  have : IsRegularRing (MvPowerSeries (Fin n) K) :=
    isRegularRing_of_isRegularLocalRing (isRegularLocalRing_mvPowerSeries_of_field K n)
  exact isGRing_of_hasJacobianMinorsAt (k := K) fun Q _ =>
    hasJacobianMinorsAt_mvPolynomial K (fun p _ => hasJacobianMinorsAt_mvPowerSeries K n p) m Q

/-- **Finitely generated algebras over a complete local ring containing `ℚ` are G-rings**
(stage G5 of [Mat89, Theorem 32.4] in characteristic `0`). Let `A` be a Noetherian local ring,
complete for the `𝔪`-adic topology, whose residue field has characteristic `0`, and let `B` be a
finitely generated `A`-algebra. Then `B` is a G-ring. The ring `A` has a coefficient field `K`
and is a quotient of `K[[Y_1, ..., Y_n]]` by the theorem of Cohen, so `B` is a quotient of
`K[[Y_1, ..., Y_n]][X_1, ..., X_m]`.

This is the theorem for complete local rings. For a Noetherian local G-ring `A` that is not
complete, the statement reduces to this one through the regular map from `A` to its completion,
by stage G3. -/
theorem isGRing_of_finiteType_of_isAdicComplete_of_charZero (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [CharZero (ResidueField A)] (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    IsGRing B := by
  obtain ⟨K, _, _, hK⟩ := exists_field_algebra_of_charZero (R := A)
  obtain ⟨φ, hφ⟩ := exists_surjective_mvPowerSeries_of_coefficientField hK
  have : CharZero K := ((residue A).comp (algebraMap K A)).charZero
  obtain ⟨m, ψ, hψ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  exact (isGRing_mvPolynomial_mvPowerSeries_of_charZero K _ m).of_surjective
    (ψ.toRingHom.comp (MvPolynomial.map φ.toRingHom))
    (hψ.comp (MvPolynomial.map_surjective _ hφ))

end Singularity.Algebra
