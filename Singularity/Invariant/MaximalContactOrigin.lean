/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GenericRegularPerfect
import Singularity.Algebra.Regular
import Singularity.Invariant.MaximalContactBook
import Singularity.Scheme.StalkIdeal
import Singularity.Surface.Blowup.Regular

/-!
# Maximal contact: the conditions at the start of the sequence

This file proves the conditions of Definition 1.3.2 of Volume 10 of the handbook, except the condition on the sequences of blowups, for the hypersurface of Proposition 1.3.3. It is a step towards part (4) of Proposition 1.3.3, the named input `Singularity.MaximalContactCharZero` of `Singularity/Invariant/MaximalContactBook.lean`.

Let `k` be a field, `σ` finite, `z ∈ σ`, `f ∈ k[X_i : i ∈ σ]` with `d ≥ 1`, `h = ∂^d f/∂z^d` and `g = ∂^(d-1) f/∂z^(d-1)`. Let `U = Spec k[X]_h`, the open set `{h ≠ 0}`, and let `H = V(g) ⊆ U`. Parts (1) to (3) of Proposition 1.3.3 are proved in the local rings `k[X]_p` at the primes `p` of `k[X]` with `h ∉ p`. The local ring of `U` at the point `y` over `p` is `k[X]_p` (`Singularity.awayStalkEquiv`), so parts (1) to (3) give the conditions on `U`:

* `U` is a regular scheme, and it is locally Noetherian;
* the order of `f` at every point of `U` is at most `d`, since `h` is a unit on `U`;
* at each point `y` of `H`, the germ of `g` is in the maximal ideal and not in its square, since `∂g/∂z = h` is a unit. So `(g)` is a prime of the local ring and `H` is regular of codimension one;
* if `f` has order at least `d` at the origin, then `H` passes through the origin.

## Main results

* `Singularity.awayStalkEquiv`: the local ring of `Spec R_h` at `y` is the localization of `R` at the prime under `y`.
* `Singularity.mem_support_ofIdealTop_span_singleton_iff`: `y ∈ V(g)` if and only if the germ of `g` at `y` is in the maximal ideal.
* `Singularity.isRegularScheme_spec_away` and `Singularity.isLocallyNoetherian_spec_away`: `U` is regular and locally Noetherian.
* `Singularity.germ_iterate_pred_pderiv_notMem_sq` and `Singularity.isPrime_span_germ_iterate_pred_pderiv`: at a point of `H`, the germ of `g` is not in `𝔪²` and generates a prime.
* `Singularity.isRegularCodimOne_maximalContact`: `H` is regular of codimension one in `U`.
* `Singularity.isMaximalContact_of_contact`: `H` is a hypersurface of maximal contact for `f` at the origin once the condition on the sequences of blowups holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u

namespace Singularity

/-! ### The local rings of `Spec R_h` -/

/-- A point of `Spec A` is a prime ideal of `A`. -/
private theorem isPrime_asIdeal_spec_away {A : Type u} [CommRing A] (y : Spec (.of A)) :
    (y : PrimeSpectrum A).asIdeal.IsPrime :=
  PrimeSpectrum.isPrime _

attribute [local instance] isPrime_asIdeal_spec_away

section Stalk

variable {R : Type u} [CommRing R] (h : R)

/-- The local ring of `Spec R_h` at the point `y` is the localization of `R` at the prime `p` under `y`. -/
noncomputable def awayStalkEquiv (y : Spec (.of (Localization.Away h))) :
    (Spec (.of (Localization.Away h))).presheaf.stalk y ≃+*
      Localization.AtPrime (y.asIdeal.comap (algebraMap R (Localization.Away h))) :=
  (Spec.stalkIso (R := .of (Localization.Away h)) (x := y)).commRingCatIsoToRingEquiv.trans
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers h)
      (y.asIdeal : Ideal (Localization (Submonoid.powers h)))).symm.toRingEquiv

/-- `awayStalkEquiv` sends the germ of `r ∈ R` to the image of `r` in `R_p`. -/
theorem awayStalkEquiv_germ (y : Spec (.of (Localization.Away h))) (r : R) :
    awayStalkEquiv h y ((Spec (.of (Localization.Away h))).presheaf.germ ⊤ y trivial
      ((Scheme.ΓSpecIso (.of (Localization.Away h))).inv.hom (algebraMap _ _ r))) =
      algebraMap R _ r := by
  have e := congr($(Spec.algebraMap_stalkIso_inv (R := .of (Localization.Away h)) (x := y)).hom
    (algebraMap R (Localization.Away h) r))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e
  rw [awayStalkEquiv, RingEquiv.trans_apply, ← e]
  change (IsLocalization.localizationLocalizationAtPrimeIsoLocalization _ _).symm
    ((Spec.stalkIso (R := .of (Localization.Away h)) (x := y)).hom.hom
      ((Spec.stalkIso (R := .of (Localization.Away h)) (x := y)).inv.hom _)) = _
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply,
    ← IsScalarTower.algebraMap_apply]
  exact AlgEquiv.commutes _ r

/-- A ring isomorphism of local rings preserves the powers of the maximal ideal. -/
theorem mem_maximalIdeal_pow_iff_of_ringEquiv {S T : Type*} [CommRing S] [CommRing T]
    [IsLocalRing S] [IsLocalRing T] (e : S ≃+* T) (n : ℕ) (x : S) :
    e x ∈ maximalIdeal T ^ n ↔ x ∈ maximalIdeal S ^ n := by
  have h1 : (maximalIdeal S).map (e : S →+* T) = maximalIdeal T := by
    rw [Ideal.map_comap_of_equiv]
    exact IsLocalRing.maximalIdeal_comap (e.symm : T →+* S)
  rw [← h1, ← Ideal.map_pow, Ideal.map_comap_of_equiv, Ideal.mem_comap]
  simp

/-- The image of `h` is not in the prime under a point of `Spec R_h`. -/
theorem notMem_comap_of_spec_away (y : Spec (.of (Localization.Away h))) :
    h ∉ y.asIdeal.comap (algebraMap R (Localization.Away h)) := fun hy =>
  y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy (IsLocalization.Away.algebraMap_isUnit h))

/-- The germ of `r ∈ R` at `y ∈ Spec R_h` is in the `n`-th power of the maximal ideal if and only if the image of `r` in `R_p` is, for the prime `p` under `y`. -/
theorem germ_mem_maximalIdeal_pow_iff (y : Spec (.of (Localization.Away h))) (n : ℕ) (r : R) :
    (Spec (.of (Localization.Away h))).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso (.of (Localization.Away h))).inv.hom (algebraMap _ _ r)) ∈
        maximalIdeal ((Spec (.of (Localization.Away h))).presheaf.stalk y) ^ n ↔
      algebraMap R (Localization.AtPrime (y.asIdeal.comap (algebraMap R (Localization.Away h))))
        r ∈ maximalIdeal (Localization.AtPrime
          (y.asIdeal.comap (algebraMap R (Localization.Away h)))) ^ n := by
  rw [← mem_maximalIdeal_pow_iff_of_ringEquiv (awayStalkEquiv h y), awayStalkEquiv_germ]

end Stalk

/-! ### Closed subschemes cut out by one function -/

/-- A point `y` is in `V(g)` if and only if the germ of `g` at `y` is in the maximal ideal. -/
theorem mem_support_ofIdealTop_span_singleton_iff {X : Scheme.{u}} (g : Γ(X, ⊤)) (y : X) :
    y ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support ↔
      X.presheaf.germ ⊤ y trivial g ∈ maximalIdeal (X.presheaf.stalk y) := by
  obtain ⟨V, hy⟩ := exists_affineOpens_mem y
  rw [← stalkIdeal_ne_top_iff, stalkIdeal_eq_map_germ _ V hy,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, Ideal.map_span,
    Set.image_singleton, TopCat.Presheaf.germ_res_apply, Ne, Ideal.span_singleton_eq_top,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-! ### The open set `U = {h ≠ 0}` -/

section Polynomial

variable {k : Type u} [Field k] {σ : Type u} [Finite σ]

/-- `Spec k[X]_h` is a regular scheme. -/
theorem isRegularScheme_spec_away (h : MvPolynomial σ k) :
    IsRegularScheme (Spec (.of (Localization.Away h))) := by
  have : IsRegularRing (Localization.Away h) :=
    Algebra.isRegularRing_of_isLocalization (Submonoid.powers h)
  exact isRegularScheme_spec_of_isRegularRing _

/-- `Spec k[X]_h` is locally Noetherian. -/
theorem isLocallyNoetherian_spec_away (h : MvPolynomial σ k) :
    IsLocallyNoetherian (Spec (.of (Localization.Away h))) := by
  have : IsNoetherianRing (Localization.Away h) :=
    IsLocalization.isNoetherianRing (Submonoid.powers h) _ inferInstance
  infer_instance

variable (z : σ) {d : ℕ} {f : MvPolynomial σ k}

omit [Finite σ] in
/-- **The germ of `g` is not in `𝔪²` on `U`** (Proposition 1.3.3(2) of Volume 10). Let `d ≥ 1`, `h = ∂^d f/∂z^d` and `g = ∂^(d-1) f/∂z^(d-1)`. At each point `y` of `U = Spec k[X]_h`, the germ of `g` is not in the square of the maximal ideal, since `∂g/∂z = h` is a unit. -/
theorem germ_iterate_pred_pderiv_notMem_sq (hd : 1 ≤ d)
    (y : Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))) :
    (Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
          (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))) ∉
      maximalIdeal ((Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.stalk y) ^ 2 :=
  by
  rw [germ_mem_maximalIdeal_pow_iff]
  intro hg
  have h1 := derivation_mem_localization_pow_succ (pderiv z) _ 1 _ hg
  rw [pderiv_iterate_pred z d f hd, pow_one,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime _)
      (y.asIdeal.comap (algebraMap _ (Localization.Away ((⇑(pderiv z))^[d] f)))) _] at h1
  exact notMem_comap_of_spec_away _ y h1

omit [Finite σ] in
/-- On `U = Spec k[X]_h`, `y` is a point of `H = V(g)` if and only if the germ of `g` at `y` is in the maximal ideal. -/
theorem mem_support_maximalContact_iff
    (y : Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))) :
    y ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        {(Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
          (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))})).support ↔
      (Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.germ ⊤ y trivial
          ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
            (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))) ∈
        maximalIdeal ((Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.stalk y) :=
  mem_support_ofIdealTop_span_singleton_iff _ y

/-- **The germ of `g` generates a prime on `H`.** Let `d ≥ 1`. At each point `y` of `U = Spec k[X]_h` at which the germ of `g` is in the maximal ideal, the ideal of the local ring generated by `g` is prime: the quotient by `g` is a regular local ring, so a domain. -/
theorem isPrime_span_germ_iterate_pred_pderiv (hd : 1 ≤ d)
    (y : Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f))))
    (hy : (Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
          (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))) ∈
      maximalIdeal ((Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.stalk y)) :
    (Ideal.span {((Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
          (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))))}).IsPrime := by
  have := isRegularScheme_spec_away ((⇑(pderiv z))^[d] f) y
  have := (Algebra.quotient_span_singleton hy (germ_iterate_pred_pderiv_notMem_sq z hd y)).1
  exact (Ideal.Quotient.isDomain_iff_prime _).1 (Algebra.isDomain_of_isRegularLocalRing _)

/-- **`H` is regular of codimension one** (Proposition 1.3.3(2) of Volume 10). Let `d ≥ 1`. On `U = Spec k[X]_h`, the closed subscheme `H = V(g)` is regular of codimension one: at each point `y` of `H`, the local ring of `H` is regular of dimension `dim 𝒪_{U,y} - 1`. -/
theorem isRegularCodimOne_maximalContact (hd : 1 ≤ d) :
    IsRegularCodimOne (Scheme.IdealSheafData.ofIdealTop (Ideal.span
      {(Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
        (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))})) := by
  intro y hy
  obtain ⟨V, hyV⟩ := exists_affineOpens_mem y
  have := isRegularScheme_spec_away ((⇑(pderiv z))^[d] f) y
  rw [stalkIdeal_eq_map_germ _ V hyV, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton, TopCat.Presheaf.germ_res_apply]
  exact Algebra.quotient_span_singleton ((mem_support_maximalContact_iff z y).1 hy)
    (germ_iterate_pred_pderiv_notMem_sq z hd y)

/-- **Maximal contact from the condition on the blowups** (Definition 1.3.2 and Proposition 1.3.3 of Volume 10). Let `d ≥ 1`, let `f` have order at least `d` at the origin, and let `a` be the origin of `U = Spec k[X]_h`. Then all the conditions of `IsMaximalContact` for `f`, `a`, `d` and `H = V(g)` hold except the condition `contact` on the sequences of blowups, so `H` is a hypersurface of maximal contact once that condition holds. The order of `f` is at most `d` on `U` since `h` is a unit on `U`. -/
theorem isMaximalContact_of_contact (hd : 1 ≤ d) (hf : f ∈ pointIdeal (0 : σ → k) ^ d)
    (a : Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f))))
    (ha : a.asIdeal.comap (algebraMap _ _) = pointIdeal (0 : σ → k))
    (hc : ∀ {W : Scheme.{u}} (π : W ⟶ Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f))))
      (ε : ∀ y : W, Ideal (W.presheaf.stalk y)) (H' : W.IdealSheafData),
      IsOrderBlowupSequence
          ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
            (algebraMap _ _ f)) d
          (Scheme.IdealSheafData.ofIdealTop (Ideal.span
            {(Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
              (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))})) π ε H' →
        transformOrderLocus (π.appTop.hom
          ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
            (algebraMap _ _ f))) ε d ⊆ H'.support) :
    IsMaximalContact
      ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
        (algebraMap _ _ f)) a d
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        {(Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
          (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))})) where
  regular := isRegularScheme_spec_away _
  one_le := hd
  germ_mem := by
    rw [germ_mem_maximalIdeal_pow_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (ha ▸ hf)
  germ_notMem y := by
    rw [germ_mem_maximalIdeal_pow_iff]
    exact notMem_localization_pow_succ_of_iterate_pderiv_notMem z d f _
      (notMem_comap_of_spec_away _ y)
  hypersurface := isRegularCodimOne_maximalContact z hd
  mem_support := by
    rw [mem_support_maximalContact_iff, ← pow_one (maximalIdeal _), germ_mem_maximalIdeal_pow_iff,
      pow_one, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime _)
        (a.asIdeal.comap (algebraMap _ (Localization.Away ((⇑(pderiv z))^[d] f)))) _, ha]
    exact iterate_pred_pderiv_mem_of_mem_pow z d f hd hf
  contact := hc

end Polynomial

end Singularity
