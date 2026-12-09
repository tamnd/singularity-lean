/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.MaximalContactBlowup
import Singularity.Invariant.MaximalContactOrigin

/-!
# Maximal contact in characteristic zero

This file proves Proposition 1.3.3(4) of Volume 10 of the handbook, which the book cites from [Kol07, Chapter 3] and [Wlo05], and with it Proposition 1.3.3 in the form of the book. The conditions at the start of the sequence come from `Singularity/Invariant/MaximalContactOrigin.lean`. The condition on the sequences of blowups is Giraud's lemma (`Singularity/Invariant/MaximalContactGiraud.lean`, `Singularity/Invariant/MaximalContactBlowup.lean`), started on `U = Spec k[X]_h` with the derivation `∂/∂z`, the trivial exceptional ideal and `G = g`.

## Main results

* `Singularity.maximalContactCharZero`: Proposition 1.3.3(4), the proof of `Singularity.MaximalContactCharZero`.
* `Singularity.maximalContact_of_charZero`: Proposition 1.3.3 in the form of the book, parts (1) to (4), with no named input.
* `Singularity.Giraud.isGiraudInvariant_of_iterate`: on an affine regular scheme with a derivation `D` of the ring of functions, the invariant of Giraud's lemma holds for `F`, the trivial exceptional ideal and `H`, if `G = D^(d-1) F` cuts out a regular hypersurface inside `H`.
* `Singularity.Giraud.iterate_derivationAway`: the derivation `∂/∂z` of `k[X]_h`, carried to the ring of functions of `Spec k[X]_h`, sends `f` to `g = ∂^(d-1) f/∂z^(d-1)` in `d - 1` steps.

## References

* [Kol07] J. Kollár, *Lectures on resolution of singularities*, 2007.
* [Wlo05] J. Włodarczyk, *Simple Hironaka resolution in characteristic zero*, 2005.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u

namespace Singularity.Giraud

/-! ### Derivations along ring isomorphisms -/

section Transport

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The derivation `e ∘ D ∘ e⁻¹` of `B`, for a ring isomorphism `e : A ≃+* B`. -/
noncomputable def Der.ofRingEquiv (e : A ≃+* B) (D : Der A) : Der B :=
  Der.mk ((e : A →+* B).toAddMonoidHom.comp
    ((D : A →ₗ[ℤ] A).toAddMonoidHom.comp (e.symm : B →+* A).toAddMonoidHom)) fun a b => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, RingHom.coe_coe, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe,
      map_mul, der_mul, map_add, RingEquiv.apply_symm_apply]

theorem Der.ofRingEquiv_apply (e : A ≃+* B) (D : Der A) (b : B) :
    Der.ofRingEquiv e D b = e (D (e.symm b)) :=
  rfl

/-- The iterates of `e ∘ D ∘ e⁻¹` are `e ∘ D^n ∘ e⁻¹`. -/
theorem iterate_ofRingEquiv_apply (e : A ≃+* B) (D : Der A) (n : ℕ) (a : A) :
    (⇑(Der.ofRingEquiv e D))^[n] (e a) = e ((⇑D)^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Der.ofRingEquiv_apply,
      RingEquiv.symm_apply_apply, ← ih]

end Transport

/-! ### The invariant at the start -/

section Start

variable {W : Scheme.{u}}

/-- **The invariant of Giraud's lemma on `U`.** Let `W` be an affine regular scheme, `D` a derivation of `Γ(W, ⊤)`, `d ≥ 1` and `G = D^(d-1) F`. Assume that at every point `y` where `G` vanishes, `(G)` is prime in `𝒪_y`, `G ∉ 𝔪_y²` and `y` lies in `H`. Then the invariant of Giraud's lemma holds for `F`, the trivial exceptional ideal and `H`: at `y`, extend `D` to the localization `𝒪_y` of `Γ(W, ⊤)` and take `e = 1`. -/
theorem isGiraudInvariant_of_iterate [IsAffine W] [IsLocallyNoetherian W]
    (hW : IsRegularScheme W) {d : ℕ} (hd : 1 ≤ d) {H : W.IdealSheafData} (D : Der Γ(W, ⊤))
    {F G : Γ(W, ⊤)} (hDG : (⇑D)^[d - 1] F = G)
    (hG : ∀ y : W, W.presheaf.germ ⊤ y trivial G ∈ maximalIdeal (W.presheaf.stalk y) →
      (Ideal.span {W.presheaf.germ ⊤ y trivial G}).IsPrime ∧
        W.presheaf.germ ⊤ y trivial G ∉ maximalIdeal (W.presheaf.stalk y) ^ 2)
    (hH : ∀ y : W, W.presheaf.germ ⊤ y trivial G ∈ maximalIdeal (W.presheaf.stalk y) →
      y ∈ H.support) :
    IsGiraudInvariant F (fun _ => ⊤) d H where
  locallyNoetherian := inferInstance
  regular := hW
  map_specializes _ := (Ideal.map_top _).symm
  giraud y _ := by
    have hU := isAffineOpen_top W
    let := TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨y, trivial⟩ : (⊤ : W.Opens))
    have := hU.isLocalization_stalk ⟨y, trivial⟩
    let M := (hU.primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl
    have hg : ∀ r : Γ(W, ⊤),
        algebraMap Γ(W, ⊤) (W.presheaf.stalk y) r = W.presheaf.germ ⊤ y trivial r := fun _ => rfl
    refine ⟨extendDerivation (A := W.presheaf.stalk y) M D, 1, W.presheaf.germ ⊤ y trivial G,
      Ideal.span_singleton_one.symm, one_ne_zero, ?_, hG y, fun y' h hy' => hH y' ?_⟩
    · refine Submodule.subset_span ⟨⟨d - 1, by omega⟩, ?_⟩
      dsimp only
      rw [map_one, one_pow, div_one, iterate_extendDerivation_algebraMap, ← hg F,
        iterate_extendDerivation_algebraMap, hDG, hg]
    · rwa [stalkSpecializes_germ_top] at hy'

end Start

/-! ### The derivation `∂/∂z` on `Spec k[X]_h` -/

section Away

variable {k : Type u} [Field k] {σ : Type u} (z : σ) (h : MvPolynomial σ k)

/-- The derivation `∂/∂z` of `k[X]`, extended to `k[X]_h` and carried to the ring of functions of `Spec k[X]_h`. -/
noncomputable def derivationAway : Der Γ(Spec (.of (Localization.Away h)), ⊤) :=
  Der.ofRingEquiv (Scheme.ΓSpecIso (.of (Localization.Away h))).symm.commRingCatIsoToRingEquiv
    (extendDerivation (Submonoid.powers h) ((pderiv z).restrictScalars ℤ))

/-- The iterates of `derivationAway z h` on the image of a polynomial are the images of the iterated partial derivatives. -/
theorem iterate_derivationAway (n : ℕ) (f : MvPolynomial σ k) :
    (⇑(derivationAway z h))^[n]
        ((Scheme.ΓSpecIso (.of (Localization.Away h))).inv.hom (algebraMap _ _ f)) =
      (Scheme.ΓSpecIso (.of (Localization.Away h))).inv.hom
        (algebraMap _ _ ((⇑(pderiv z))^[n] f)) := by
  rw [derivationAway]
  refine (iterate_ofRingEquiv_apply
    (Scheme.ΓSpecIso (.of (Localization.Away h))).symm.commRingCatIsoToRingEquiv _ n _).trans ?_
  change (Scheme.ΓSpecIso (.of (Localization.Away h))).inv.hom _ = _
  rw [iterate_extendDerivation_algebraMap]
  rfl

end Away

end Singularity.Giraud

/-! ### Proposition 1.3.3(4) -/

namespace Singularity

/-- **Proposition 1.3.3(4), maximal contact exists in characteristic zero** ([Kol07, Chapter 3], [Wlo05]). Let `h = ∂^d f/∂z^d` with `h(0) ≠ 0`, `g = ∂^(d-1) f/∂z^(d-1)`, `U = Spec k[X]_h` and `H = V(g)`. The conditions of `IsMaximalContact` other than `contact` hold on `U` (`isMaximalContact_of_contact`). For `contact`, the invariant of Giraud's lemma holds on `U` with `D = ∂/∂z`, `e = 1` and `G = g = D^(d-1) f`, since `(g)` is prime and `g ∉ 𝔪²` at each point of `H` (`Giraud.isGiraudInvariant_of_iterate`). It passes along every sequence of blowups of Definition 1.3.2, so the points of order `d` of the transform lie in the strict transform of `H` (`IsOrderBlowupSequence.transformOrderLocus_subset`). -/
theorem maximalContactCharZero : MaximalContactCharZero.{u} := by
  intro k _ _ σ _ z d f hd hf _ _ a ha
  have := isLocallyNoetherian_spec_away ((⇑(pderiv z))^[d] f)
  refine isMaximalContact_of_contact z hd hf a ha fun π ε H' hπ =>
    hπ.transformOrderLocus_subset ?_
  exact Giraud.isGiraudInvariant_of_iterate (isRegularScheme_spec_away _) hd
    (Giraud.derivationAway z _) (Giraud.iterate_derivationAway z _ (d - 1) f)
    (fun y hy => ⟨isPrime_span_germ_iterate_pred_pderiv z hd y hy,
      germ_iterate_pred_pderiv_notMem_sq z hd y⟩)
    (fun y hy => (mem_support_maximalContact_iff z y).2 hy)

/-- **Proposition 1.3.3, maximal contact exists in characteristic zero.** Let `k` be a field of characteristic zero, `f ∈ k[X_i : i ∈ σ]` with order `d ≥ 1` at the origin, and assume that `h = ∂^d f/∂z^d` does not vanish at the origin. Let `U = {h ≠ 0}`, `g = ∂^(d-1) f/∂z^(d-1)` and `H = V(g) ∩ U`. Then:

1. the order of `f` at every point `p` of `U` is at most `d`;
2. `H` is a regular hypersurface through the origin: `g` vanishes at the origin, `g` is not a constant, and `V(g)` is regular at every point of `H`;
3. every point of `U` at which `f` has order `d` lies in `H` (this holds at every point);
4. `H` is a hypersurface of maximal contact for `f` at the origin, on `U = Spec k[X]_h`.

The order at a point is taken in its local ring. Part (4) is cited by the book and is proved here as `maximalContactCharZero`. -/
theorem maximalContact_of_charZero {k : Type u} [Field k] [CharZero k] {σ : Type u} [Fintype σ] (z : σ) {d : ℕ} {f : MvPolynomial σ k} (hd : 1 ≤ d)
    (hf : f ∈ pointIdeal (0 : σ → k) ^ d) (hf' : f ∉ pointIdeal (0 : σ → k) ^ (d + 1))
    (hh : eval 0 ((⇑(pderiv z))^[d] f) ≠ 0) :
    (∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime], (⇑(pderiv z))^[d] f ∉ p →
      algebraMap _ (Localization.AtPrime p) f ∉ maximalIdeal (Localization.AtPrime p) ^ (d + 1)) ∧
    (eval 0 ((⇑(pderiv z))^[d - 1] f) = 0 ∧ (∀ c : k, (⇑(pderiv z))^[d - 1] f ≠ C c) ∧
      ∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime], (⇑(pderiv z))^[d - 1] f ∈ p →
        (⇑(pderiv z))^[d] f ∉ p →
        IsRegularLocalRing (Localization.AtPrime p ⧸ Ideal.span
          {algebraMap _ (Localization.AtPrime p) ((⇑(pderiv z))^[d - 1] f)})) ∧
    (∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime],
      algebraMap _ (Localization.AtPrime p) f ∈ maximalIdeal (Localization.AtPrime p) ^ d →
        (⇑(pderiv z))^[d - 1] f ∈ p) ∧
    ∃ a : Spec (.of (Localization.Away ((⇑(pderiv z))^[d] f))),
      a.asIdeal.comap (algebraMap _ _) = pointIdeal (0 : σ → k) ∧
      IsMaximalContact
        ((Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
          (algebraMap _ _ f)) a d
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span
          {(Scheme.ΓSpecIso (.of (Localization.Away ((⇑(pderiv z))^[d] f)))).inv.hom
            (algebraMap _ _ ((⇑(pderiv z))^[d - 1] f))})) := by
  have hh0 : (⇑(pderiv z))^[d] f ≠ 0 := fun h0 => hh (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := exists_comap_eq_pointIdeal _ hh
  refine ⟨fun p _ hp => notMem_localization_pow_succ_of_iterate_pderiv_notMem z d f p hp,
    ⟨eval_iterate_pred_pderiv_eq_zero z d f hd 0 hf, iterate_pred_pderiv_ne_C z d f hd hh0,
      fun p _ hg hp => isRegularLocalRing_maximalContact z hd p hg hp⟩,
    fun p _ hp => iterate_pred_pderiv_mem_of_mem_localization_pow z d f hd p hp,
    a, ha, maximalContactCharZero k σ z d f hd hf hf' hh a ha⟩

end Singularity
