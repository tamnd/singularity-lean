/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowupMain
import Singularity.Scheme.StalkIdeal

/-!
# Monomial generators along an snc divisor

Lemma 8.1.2(2) of Volume 10 of the handbook. Let `W` be a regular scheme, `D ⊆ W` closed and `x ∈ W` a point at which `D` is snc, with a regular system of parameters `z_1, ..., z_d` of `𝒪_{W,x}` and `𝓘_{D,x} = (z_1 ⋯ z_r)`. Let `𝔤 ⊆ 𝒪_W` be an ideal that is invertible at `x` with `V(𝔤) ⊆ D` near `x`. Then `𝔤_x = (z_1^{e_1} ⋯ z_r^{e_r})` for unique integers `e_1, ..., e_r ≥ 0`.

## The proof

The existence is Lemma 12.3.3 (`Singularity.OneBlowup.exists_span_eq_prod_pow`): `𝒪_{W,x}` is factorial by the theorem of Auslander and Buchsbaum, the `z_i` are prime, and `z_1 ⋯ z_r` lies in the radical of `𝔤_x`. The last point is local: on an affine open `V ∋ x` on which `V(𝔤) ⊆ D`, the zero locus of `𝔤(V)` in `Spec Γ(V)` lies in that of `D(V)`, so `D(V) ⊆ √𝔤(V)`, and this passes to the stalk.

For the uniqueness, two members of a regular system of parameters do not divide each other (`Singularity.IsRegularSystemOfParameters.not_dvd_of_ne`). So the multiplicity of the prime `z_i` in `z_1^{e_1} ⋯ z_r^{e_r}` is `e_i`, and associated elements have the same multiplicities.

## Main results

* `Singularity.IsRegularSystemOfParameters.eq_of_span_prod_pow_eq`: the exponents of a monomial generator are unique.
* `Singularity.stalkIdeal_le_radical_of_support_inter_subset`: if `V(𝔤) ⊆ V(D)` near `x`, then `D_x ⊆ √𝔤_x`.
* `Singularity.existsUnique_span_prod_pow_of_isSncAt`: Lemma 8.1.2(2).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace IsRegularSystemOfParameters

variable {R : Type*} [CommRing R] {s : Finset R}

/-- The exponents of a monomial generator are unique. Let `t` be a subset of a regular system of parameters of a regular local ring. If `∏ x ^ e(x)` and `∏ x ^ e'(x)` over `t` generate the same ideal, then `e` and `e'` agree on `t`: the multiplicity of the prime `x ∈ t` in either product is its exponent, since `x` divides no other member of `t`. -/
theorem eq_of_span_prod_pow_eq [IsRegularLocalRing R] (hs : IsRegularSystemOfParameters s)
    {t : Finset R} (hts : t ⊆ s) {e e' : R → ℕ}
    (h : Ideal.span {∏ x ∈ t, x ^ e x} = Ideal.span {∏ x ∈ t, x ^ e' x}) :
    ∀ x ∈ t, e x = e' x := by
  classical
  have := Algebra.isDomain_of_isRegularLocalRing R
  have hmul : ∀ f : R → ℕ, ∀ z ∈ t, emultiplicity z (∏ x ∈ t, x ^ f x) = f z := by
    intro f z hz
    have hzp := hs.prime (hts hz)
    rw [Finset.emultiplicity_prod hzp, Finset.sum_eq_single z, emultiplicity_pow_self_of_prime hzp]
    · intro x hx hxz
      exact emultiplicity_eq_zero.2 fun hdvd =>
        hs.not_dvd_of_ne (hts hz) (hts hx) (Ne.symm hxz) (hzp.dvd_of_dvd_pow hdvd)
    · exact fun h => absurd hz h
  intro z hz
  have ha := (Ideal.span_singleton_eq_span_singleton.1 h)
  have := (hmul e z hz).symm.trans ((emultiplicity_eq_of_associated_right ha).trans (hmul e' z hz))
  exact_mod_cast this

end IsRegularSystemOfParameters

section Scheme

variable {W : Scheme.{u}}

/-- If `V(𝔤) ⊆ V(D)` near `x`, then the stalk of `D` at `x` lies in the radical of the stalk of `𝔤`. On an affine open `V ∋ x` inside the given neighbourhood, the zero locus of `𝔤(V)` in `Spec Γ(V)` lies in that of `D(V)`, so `D(V) ⊆ √𝔤(V)`. -/
theorem stalkIdeal_le_radical_of_support_inter_subset {D 𝔤 : W.IdealSheafData} {x : W}
    {U : W.Opens} (hxU : x ∈ U) (hU : (𝔤.support : Set W) ∩ U ⊆ D.support) :
    stalkIdeal D x ≤ (stalkIdeal 𝔤 x).radical := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hxU U.2
  replace hV : IsAffineOpen V := hV
  let V' : W.affineOpens := ⟨V, hV⟩
  have h1 : W.zeroLocus (U := V) (𝔤.ideal V') ∩ V ⊆ W.zeroLocus (U := V) (D.ideal V') ∩ V := by
    rw [← Scheme.IdealSheafData.coe_support_inter, ← Scheme.IdealSheafData.coe_support_inter]
    exact fun z hz => ⟨hU ⟨hz.1, hVU hz.2⟩, hz.2⟩
  rw [← hV.fromSpec_image_zeroLocus, ← hV.fromSpec_image_zeroLocus] at h1
  have h2 : PrimeSpectrum.zeroLocus (𝔤.ideal V' : Set Γ(W, V)) ⊆
      PrimeSpectrum.zeroLocus (D.ideal V' : Set Γ(W, V)) :=
    (Set.image_subset_image_iff hV.fromSpec.isOpenEmbedding.injective).1 h1
  replace h2 : D.ideal V' ≤ (𝔤.ideal V').radical :=
    (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).1 h2
  rw [stalkIdeal_eq_map_germ D V' hxV]
  exact (Ideal.map_mono h2).trans ((Ideal.map_radical_le _).trans
    (Ideal.radical_mono (map_ideal_le_stalkIdeal 𝔤 V' hxV)))

/-- **Lemma 8.1.2(2).** Let `W` be a locally Noetherian scheme and `x ∈ W` a point at which the ideal sheaf `D` is snc: `s` is a regular system of parameters of `𝒪_{W,x}`, `t ⊆ s` and `D_x = (∏_{z ∈ t} z)`. Let `𝔤` be an ideal sheaf that is invertible at `x` and satisfies `V(𝔤) ⊆ V(D)` on a neighbourhood `U` of `x`. Then `𝔤_x = (∏_{z ∈ t} z ^ e(z))` for exponents `e(z)` that are unique on `t`. -/
theorem existsUnique_span_prod_pow_of_isSncAt [IsLocallyNoetherian W] {D 𝔤 : W.IdealSheafData}
    {x : W} {s : Finset (W.presheaf.stalk x)} (hs : IsRegularSystemOfParameters s)
    {t : Finset (W.presheaf.stalk x)} (hts : t ⊆ s) (hD : stalkIdeal D x = Ideal.span {∏ z ∈ t, z})
    (h𝔤 : OneBlowup.IsPrincipalRegular (stalkIdeal 𝔤 x)) {U : W.Opens} (hxU : x ∈ U)
    (hU : (𝔤.support : Set W) ∩ U ⊆ D.support) :
    ∃ e : W.presheaf.stalk x → ℕ, stalkIdeal 𝔤 x = Ideal.span {∏ z ∈ t, z ^ e z} ∧
      ∀ e' : W.presheaf.stalk x → ℕ, stalkIdeal 𝔤 x = Ideal.span {∏ z ∈ t, z ^ e' z} →
        ∀ z ∈ t, e' z = e z := by
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (W.presheaf.stalk x)
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing (W.presheaf.stalk x)
  obtain ⟨a, ha, h𝔤a⟩ := h𝔤
  have hle := stalkIdeal_le_radical_of_support_inter_subset hxU hU
  rw [hD, h𝔤a] at hle
  obtain ⟨e, he⟩ := OneBlowup.exists_span_eq_prod_pow (fun z hz => hs.prime (hts hz))
    (nonZeroDivisors.ne_zero ha) hle
  refine ⟨e, h𝔤a.trans he, fun e' he' => ?_⟩
  exact hs.eq_of_span_prod_pow_eq hts ((he'.symm.trans h𝔤a).trans he)

end Scheme

end Singularity
