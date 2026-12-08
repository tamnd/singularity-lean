/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.LocallyPrincipal
import Singularity.Surface.Blowup.UniversalChart
import Singularity.Surface.Blowup.UniversalLocal

/-!
# Proposition 6.2.11(1) and (2): finite birational extensions and normalization are blowups

Proposition 6.2.11(1) of Volume 10 says: let `R ⊆ A ⊆ Q(R)` with `A` a finite `R`-module, and let
`g ∈ R` be a nonzerodivisor with `g A ⊆ R`. Then `𝔞 = g A` is an ideal of `R` and
`Spec A ⟶ Spec R` is the blowup of `Spec R` along `𝔞`.

We prove this for any ring `R` and an `R`-algebra `A` with `R ⟶ A` injective, for an element `g`
of `R` that is a nonzerodivisor of `A` with `g A ⊆ R`. The ideal `𝔞` is the set of `r ∈ R` whose
image lies in `g A`, which is `g A` itself, and `𝔞^n = g^n A` for `n ≥ 1`. We do not ask that `A`
is finite over `R` or that `A` lies in `Q(R)`; in the setting of the book `g` is a nonzerodivisor
of `A` since `A ⊆ Q(R)`. For a general ring `R` the conclusion is that the blowup
`Bl = Proj (⊕ 𝔞^n t^n)` is isomorphic to `Spec A` over `Spec R`. The predicate
`Singularity.IsBlowup` is a notion for locally Noetherian schemes, and for a Noetherian ring `R` we
also conclude that `Spec A ⟶ Spec R` is the blowup along `𝔞` in that sense.

The proof is the one of the book, on the charts of the blowup `Bl = Proj (⊕ 𝔞^n t^n)`.

* The chart `R[𝔞/g]` is `A`. The algebra map `R[𝔞/g] ⟶ A` of `Singularity.idealChartLift` (which
  exists since `𝔞 A = g A`) sends `r/g` to the element `a` with `g a = r`. It is onto since
  `g A ⊆ R`, and it is injective since `R ⟶ A` is.
* The chart `D₊(g t)` is all of `Bl`. A point of `Bl` lies in a chart `Spec R[𝔞/x]` with `x ∈ 𝔞`.
  Write `x = g a` with `a ∈ A`, and `r = g a^2`, which is in `𝔞` since `g A ⊆ R`. Then
  `g r = x^2` in `R`, so `g/x` is a unit of `R[𝔞/x]` with inverse `r/x`, and the point lies in
  `D₊(g t)`.

So `Spec A ⟶ Bl` is the chart `Spec R[𝔞/g] ⟶ Bl`, an open immersion that is onto, hence an
isomorphism over `Spec R`. A morphism isomorphic over `X` to a blowup is a blowup
(`Singularity.IsBlowup.iso_hom_comp`).

Proposition 6.2.11(2) says: let `R` be a reduced Noetherian ring whose normalization `R'`, the
integral closure of `R` in `Q(R)`, is a finite `R`-module, and let `𝔠` be the conductor. Then `𝔠`
contains a nonzerodivisor of `R`, and for each nonzerodivisor `g ∈ 𝔠` the normalization
`Spec R' ⟶ Spec R` is the blowup along `g R'`, with `V(g R') ⊇ V(𝔠)`. We write `g ∈ 𝔠` as
`g b ∈ R` for all `b ∈ R'`. The nonzerodivisor is a common denominator of finitely many
generators of `R'`, and part 1 applies to `A = R'`. We do not need `R` reduced. The last claim of
part 2, that `V(𝔠)` is the non-normal locus, is proved for a domain `R`: `R_𝔭` is integrally closed
if and only if `𝔭 ⊉ 𝔠`.

## Main results

* `Singularity.IsBlowup.iso_hom_comp`: a blowup composed with an isomorphism is a blowup.
* `Singularity.map_comap_span_singleton_eq`: `𝔞 A = g A`.
* `Singularity.comap_span_singleton_pow`: `𝔞^n = g^n A` for `n ≥ 1`.
* `Singularity.exists_iso_blowupScheme_of_mul_mem_range`: Proposition 6.2.11(1), for any ring.
* `Singularity.isBlowup_spec_of_mul_mem_range`: Proposition 6.2.11(1), for a Noetherian ring, as
  an `IsBlowup`.
* `Singularity.subalgebra_mul_mem_range`: a subalgebra of `Q(R)` meets the hypotheses.
* `Singularity.exists_iso_blowupScheme_subalgebra`: Proposition 6.2.11(1) for a subalgebra of
  `Q(R)`, for any ring, in the form of the book.
* `Singularity.isBlowup_spec_subalgebra`: the same for a Noetherian ring, as an `IsBlowup`.
* `Singularity.exists_mem_nonZeroDivisors_isInteger_smul`: a subalgebra of `Q(R)` that is a finite
  `R`-module has a nonzerodivisor of `R` in its conductor.
* `Singularity.isInteger_smul_of_mem_comap_span`: the ideal `g A` lies in the conductor.
* `Singularity.isBlowup_spec_integralClosure`: Proposition 6.2.11(2).
* `Singularity.isIntegrallyClosed_localization_iff`: Proposition 6.2.11(2), `V(𝔠)` is the
  non-normal locus, for a domain.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- A blowup composed with an isomorphism is a blowup: if `f : Y ⟶ X` is the blowup of `X` along
`D` and `e : Y' ≅ Y`, then `e.hom ≫ f` is the blowup of `X` along `D`. -/
theorem IsBlowup.iso_hom_comp {X Y Y' : Scheme.{u}} (e : Y' ≅ Y) {f : Y ⟶ X}
    {D : X.IdealSheafData} (hf : IsBlowup f D) : IsBlowup (e.hom ≫ f) D := by
  have := hf.locallyNoetherian
  refine ⟨isLocallyNoetherian_of_isOpenImmersion e.hom,
    hf.invertible.comp_of_isOpenImmersion e.hom, fun T _ g hg => ?_,
    (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom f).2 hf.isProper⟩
  obtain ⟨h, hh, hu⟩ := hf.universal T g hg
  refine ⟨h ≫ e.inv, ?_, fun k hk => ?_⟩
  · show (h ≫ e.inv) ≫ e.hom ≫ f = g
    rw [Category.assoc, e.inv_hom_id_assoc, hh]
  have hk' : (k ≫ e.hom) ≫ f = g := by
    rw [Category.assoc]
    exact hk
  rw [← hu (k ≫ e.hom) hk', Category.assoc, e.hom_inv_id, Category.comp_id]

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Let `g ∈ R` and let `𝔞` be the set of `r ∈ R` whose image in `A` lies in `g A`. Then
`𝔞 A = g A`. -/
theorem map_comap_span_singleton_eq (g : R) :
    ((Ideal.span {algebraMap R A g}).comap (algebraMap R A)).map (algebraMap R A) =
      Ideal.span {algebraMap R A g} :=
  le_antisymm Ideal.map_comap_le ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _))))

/-- Proposition 6.2.11(1) of Volume 10, the powers of `𝔞`. Let `R ⟶ A` be injective and `g ∈ R`
with `g A ⊆ R`, and let `𝔞` be the set of `r ∈ R` whose image lies in `g A`, that is, `𝔞 = g A`.
Then `𝔞^n = g^n A` for `n ≥ 1`: an element `g^n a` of `g^n A` is `g^(n-1) (g a)` with `g ∈ 𝔞` and
`g a ∈ 𝔞`. -/
theorem comap_span_singleton_pow (hinj : Function.Injective (algebraMap R A)) {g : R}
    (hgA : ∀ a : A, ∃ r : R, algebraMap R A r = algebraMap R A g * a) {n : ℕ} (hn : n ≠ 0) :
    ((Ideal.span {algebraMap R A g}).comap (algebraMap R A)) ^ n =
      (Ideal.span {algebraMap R A g ^ n}).comap (algebraMap R A) := by
  have hmem : ∀ {r : R} (a : A), algebraMap R A r = algebraMap R A g * a →
      r ∈ (Ideal.span {algebraMap R A g}).comap (algebraMap R A) :=
    fun a ha => Ideal.mem_comap.2 (Ideal.mem_span_singleton'.2 ⟨a, by rw [ha, mul_comm]⟩)
  refine le_antisymm ((Ideal.le_comap_pow _ n).trans_eq (by rw [Ideal.span_singleton_pow]))
    fun r hr => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)).symm⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hr)
  obtain ⟨s, hs⟩ := hgA a
  have hr' : r = g ^ m * s := hinj (by rw [map_mul, map_pow, hs, ← ha]; ring)
  rw [hr', pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hmem 1 (mul_one _).symm) m) (hmem a hs)

/-- **Proposition 6.2.11(1) of Volume 10.** Let `R` be a ring and `A` an `R`-algebra with
`R ⟶ A` injective. Let `g ∈ R` be a nonzerodivisor of `A` with `g A ⊆ R`, and let `𝔞` be the set
of `r ∈ R` whose image lies in `g A`, that is, `𝔞 = g A`. Then the blowup
`Bl = Proj (⊕ 𝔞^n t^n)` of `Spec R` along `𝔞` is isomorphic to `Spec A` over `Spec R`. No
Noetherian hypothesis is needed. -/
theorem exists_iso_blowupScheme_of_mul_mem_range
    (hinj : Function.Injective (algebraMap R A)) {g : R}
    (hg : algebraMap R A g ∈ nonZeroDivisors A)
    (hgA : ∀ a : A, ∃ r : R, algebraMap R A r = algebraMap R A g * a) :
    ∃ e : Spec (CommRingCat.of A) ≅
        Algebra.blowupScheme ((Ideal.span {algebraMap R A g}).comap (algebraMap R A)),
      e.hom ≫ Algebra.blowupSchemeToSpec _ = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  set I := (Ideal.span {algebraMap R A g}).comap (algebraMap R A) with hI_def
  have hmem : ∀ {r : R} (a : A), algebraMap R A r = algebraMap R A g * a → r ∈ I :=
    fun a ha => Ideal.mem_comap.2 (Ideal.mem_span_singleton'.2 ⟨a, by rw [ha, mul_comm]⟩)
  have hgI : g ∈ I := hmem 1 (mul_one _).symm
  have hIA : I.map (algebraMap R A) ≤ Ideal.span {algebraMap R A g} := Ideal.map_comap_le
  set ψ := idealChartLift hIA hg
  -- The value of an algebra map `R[𝔞/g] ⟶ A` at `r/g`.
  have hψdiv : ∀ {r : R} (hr : r ∈ I), algebraMap R A g * ψ (Algebra.idealChartDiv hr g) =
      algebraMap R A r := fun hr => by
    have h := congrArg ψ (Algebra.algebraMap_eq_mul_idealChartDiv hr (x := g))
    rwa [map_mul, AlgHom.commutes, AlgHom.commutes, eq_comm] at h
  have hsurj : Function.Surjective ψ := fun a => by
    obtain ⟨r, hr⟩ := hgA a
    refine ⟨Algebra.idealChartDiv (hmem a hr) g, ?_⟩
    refine (mul_cancel_left_mem_nonZeroDivisors hg).1 ?_
    rw [hψdiv, hr]
  have hinj' : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun y hy => ?_
    obtain ⟨⟨s, m⟩, hs⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers g) (y : Localization.Away g)
    replace hs : IsLocalization.mk' (Localization.Away g) s m = (y : Localization.Away g) := hs
    have hys : algebraMap R (idealChart I g) (m : R) * y = algebraMap R (idealChart I g) s := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ← hs,
        mul_comm]
      exact IsLocalization.mk'_spec (Localization.Away g) s m
    have h0 := congrArg ψ hys
    rw [map_mul, hy, mul_zero, AlgHom.commutes, eq_comm, ← map_zero (algebraMap R A)] at h0
    have hs0 : s = 0 := hinj h0
    apply Subtype.ext
    rw [← hs, hs0, IsLocalization.mk'_zero]
    rfl
  -- The chart `Spec R[𝔞/g] ⟶ Bl` is onto.
  have hcover : Function.Surjective (Algebra.blowupSchemeChartι hgI) := fun p => by
    obtain ⟨x, hx, hp⟩ := Algebra.exists_mem_blowupSchemeChartOpen_of_ideal p
    obtain ⟨P, rfl⟩ := Algebra.exists_blowupSchemeChartι_eq_of_mem hx hp
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hx)
    obtain ⟨r, hr⟩ := hgA (a ^ 2)
    have hrI : r ∈ I := hmem _ hr
    have hgr : g * r = x * x := hinj (by rw [map_mul, map_mul, hr, ← ha]; ring)
    have hu : IsUnit (Algebra.idealChartDiv hgI x) := by
      refine IsUnit.of_mul_eq_one (Algebra.idealChartDiv hrI x) (Subtype.ext ?_)
      rw [Subalgebra.coe_mul, Algebra.coe_idealChartDiv, Algebra.coe_idealChartDiv,
        Subalgebra.coe_one]
      have hxinv := IsLocalization.Away.mul_invSelf (S := Localization.Away x) x
      have hgr' := congrArg (algebraMap R (Localization.Away x)) hgr
      rw [map_mul, map_mul] at hgr'
      linear_combination (IsLocalization.Away.invSelf x) ^ 2 * hgr' +
        (algebraMap R (Localization.Away x) x * IsLocalization.Away.invSelf x + 1) * hxinv
    have hP : Algebra.blowupSchemeChartι hx P ∈ Algebra.blowupSchemeChartOpen hgI :=
      (Algebra.blowupSchemeChartι_mem_chartOpen_iff hgI hx P).2 fun h =>
        P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
    exact Algebra.exists_blowupSchemeChartι_eq_of_mem hgI hP
  have : IsIso (Algebra.blowupSchemeChartι hgI) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨hcover⟩⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (ψ : idealChart I g →+* A))) :=
    isIso_SpecMap_iff.2 ⟨hinj', hsurj⟩
  have : IsIso (Algebra.blowupSchemeLift hgI hIA hg) := by
    rw [Algebra.blowupSchemeLift]
    infer_instance
  exact ⟨asIso (Algebra.blowupSchemeLift hgI hIA hg), Algebra.blowupSchemeLift_toSpec hgI hIA hg⟩

/-- **Proposition 6.2.11(1) of Volume 10**, as a blowup in the sense of `Singularity.IsBlowup`,
which is a notion for locally Noetherian schemes. Let `R` be a Noetherian ring and `A` an
`R`-algebra with `R ⟶ A` injective. Let `g ∈ R` be a nonzerodivisor of `A` with `g A ⊆ R`, and let
`𝔞` be the set of `r ∈ R` whose image lies in `g A`, that is, `𝔞 = g A`. Then `Spec A ⟶ Spec R`
is the blowup of `Spec R` along `𝔞`. -/
theorem isBlowup_spec_of_mul_mem_range [IsNoetherianRing R]
    (hinj : Function.Injective (algebraMap R A)) {g : R}
    (hg : algebraMap R A g ∈ nonZeroDivisors A)
    (hgA : ∀ a : A, ∃ r : R, algebraMap R A r = algebraMap R A g * a) :
    IsBlowup (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Algebra.specIdealSheaf ((Ideal.span {algebraMap R A g}).comap (algebraMap R A))) := by
  obtain ⟨e, he⟩ := exists_iso_blowupScheme_of_mul_mem_range hinj hg hgA
  rw [← he]
  exact (Algebra.isBlowup_blowupSchemeToSpec _).iso_hom_comp e

variable (R) in
/-- Proposition 6.2.11(2) of Volume 10, the conductor. Let `K` be the total ring of fractions of
`R` and `B` an `R`-subalgebra of `K` that is a finite `R`-module. Then some nonzerodivisor `g` of
`R` lies in the conductor of `R` in `B`: `g b ∈ R` for every `b ∈ B`. Clear the denominators of a
finite set of generators. -/
theorem exists_mem_nonZeroDivisors_isInteger_smul {K : Type u} [CommRing K] [Algebra R K]
    [IsLocalization (nonZeroDivisors R) K] (B : Subalgebra R K) [Module.Finite R B] :
    ∃ g ∈ nonZeroDivisors R, ∀ a ∈ B, IsLocalization.IsInteger R (g • a) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B)
  obtain ⟨⟨g, hg⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (s.image Subtype.val)
  have key : ∀ x : B, x ∈ Submodule.span R (s : Set B) →
      IsLocalization.IsInteger R (g • (x : K)) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hb _ (Finset.mem_image_of_mem _ hx)
    | zero =>
      rw [ZeroMemClass.coe_zero, smul_zero]
      exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
      rw [AddMemClass.coe_add, smul_add]
      exact IsLocalization.isInteger_add hx hy
    | smul r x _ hx =>
      rw [SetLike.val_smul, smul_comm]
      exact IsLocalization.isInteger_smul hx
  exact ⟨g, hg, fun a ha => key ⟨a, ha⟩ (hs ▸ Submodule.mem_top)⟩

/-- The hypotheses of `Singularity.exists_iso_blowupScheme_of_mul_mem_range` for an
`R`-subalgebra `B` of the total ring of fractions `K` of `R` and a nonzerodivisor `g` of `R` with
`g B ⊆ R`. -/
theorem subalgebra_mul_mem_range {K : Type u} [CommRing K] [Algebra R K]
    [IsLocalization (nonZeroDivisors R) K] (B : Subalgebra R K) {g : R}
    (hg : g ∈ nonZeroDivisors R) (hgA : ∀ a ∈ B, IsLocalization.IsInteger R (g • a)) :
    Function.Injective (algebraMap R B) ∧ algebraMap R B g ∈ nonZeroDivisors B ∧
      ∀ a : B, ∃ r : R, algebraMap R B r = algebraMap R B g * a := by
  have hK : Function.Injective (algebraMap R K) := IsLocalization.injective K le_rfl
  have hu : IsUnit (algebraMap R K g) := IsLocalization.map_units K ⟨g, hg⟩
  refine ⟨fun x y h => hK ?_, ?_, fun a => ?_⟩
  · simpa only [Subalgebra.coe_algebraMap] using congrArg Subtype.val h
  · rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    apply Subtype.ext
    have h := congrArg Subtype.val ha
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h
    rw [ZeroMemClass.coe_zero]
    exact (hu.mul_left_eq_zero).1 h
  · obtain ⟨r, hr⟩ := hgA a a.2
    refine ⟨r, Subtype.ext ?_⟩
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hr,
      Algebra.smul_def]

/-- **Proposition 6.2.11(1) of Volume 10, in the form of the book.** Let `K` be the total ring of
fractions of a ring `R`, let `B` be an `R`-subalgebra of `K`, and let `g` be a nonzerodivisor of
`R` with `g B ⊆ R`. Then `𝔞 = g B` is an ideal of `R` with `𝔞^n = g^n B` for `n ≥ 1`, and the
blowup `Proj (⊕ 𝔞^n t^n)` of `Spec R` along `𝔞` is isomorphic to `Spec B` over `Spec R`. The book
also asks that `B` is a finite `R`-module; this follows from `g B ⊆ R` when `R` is Noetherian, and
is not needed. -/
theorem exists_iso_blowupScheme_subalgebra {K : Type u} [CommRing K] [Algebra R K]
    [IsLocalization (nonZeroDivisors R) K] (B : Subalgebra R K) {g : R}
    (hg : g ∈ nonZeroDivisors R) (hgA : ∀ a ∈ B, IsLocalization.IsInteger R (g • a)) :
    (∀ n ≠ 0, ((Ideal.span {algebraMap R B g}).comap (algebraMap R B)) ^ n =
      (Ideal.span {algebraMap R B g ^ n}).comap (algebraMap R B)) ∧
    ∃ e : Spec (CommRingCat.of B) ≅
        Algebra.blowupScheme ((Ideal.span {algebraMap R B g}).comap (algebraMap R B)),
      e.hom ≫ Algebra.blowupSchemeToSpec _ = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  obtain ⟨hinj, hgB, hgA'⟩ := subalgebra_mul_mem_range B hg hgA
  exact ⟨fun _ hn => comap_span_singleton_pow hinj hgA' hn,
    exists_iso_blowupScheme_of_mul_mem_range hinj hgB hgA'⟩

/-- **Proposition 6.2.11(1) of Volume 10, in the form of the book**, as a blowup in the sense of
`Singularity.IsBlowup`. Let `K` be the total ring of fractions of a Noetherian ring `R`, let `B` be
an `R`-subalgebra of `K`, and let `g` be a nonzerodivisor of `R` with `g B ⊆ R`. Then
`Spec B ⟶ Spec R` is the blowup of `Spec R` along `𝔞 = g B`. -/
theorem isBlowup_spec_subalgebra [IsNoetherianRing R] {K : Type u} [CommRing K] [Algebra R K]
    [IsLocalization (nonZeroDivisors R) K] (B : Subalgebra R K) {g : R}
    (hg : g ∈ nonZeroDivisors R) (hgA : ∀ a ∈ B, IsLocalization.IsInteger R (g • a)) :
    IsBlowup (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Algebra.specIdealSheaf ((Ideal.span {algebraMap R B g}).comap (algebraMap R B))) := by
  obtain ⟨hinj, hgB, hgA'⟩ := subalgebra_mul_mem_range B hg hgA
  exact isBlowup_spec_of_mul_mem_range hinj hgB hgA'

/-- Proposition 6.2.11(2) of Volume 10, the centre lies in the conductor. Let `B` be an
`R`-subalgebra of `K` and `g ∈ R` with `g B ⊆ R`. Each `r ∈ R` whose image lies in `g B` satisfies
`r B ⊆ R`. So the ideal `𝔞 = g B` lies in the conductor `𝔠`, and `V(g B) ⊇ V(𝔠)`. -/
theorem isInteger_smul_of_mem_comap_span {K : Type u} [CommRing K] [Algebra R K]
    (B : Subalgebra R K) {g : R} (hgB : ∀ b ∈ B, IsLocalization.IsInteger R (g • b)) {r : R}
    (hr : r ∈ (Ideal.span {algebraMap R B g}).comap (algebraMap R B)) {b : K} (hb : b ∈ B) :
    IsLocalization.IsInteger R (r • b) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hr)
  have h := congrArg Subtype.val ha
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap] at h
  rw [Algebra.smul_def, ← h, mul_comm (a : K), mul_assoc, ← Algebra.smul_def]
  exact hgB _ (B.mul_mem a.2 hb)

/-- **Proposition 6.2.11(2) of Volume 10.** Let `R` be a Noetherian ring with total ring of
fractions `K` whose normalization `R'`, the integral closure of `R` in `K`, is a finite
`R`-module. Then the conductor of `R` in `R'` contains a nonzerodivisor of `R`, and for each
nonzerodivisor `g` of `R` in the conductor, the normalization `Spec R' ⟶ Spec R` is the blowup of
`Spec R` along `g R'`. -/
theorem isBlowup_spec_integralClosure [IsNoetherianRing R] {K : Type u} [CommRing K]
    [Algebra R K] [IsLocalization (nonZeroDivisors R) K] [Module.Finite R (integralClosure R K)] :
    (∃ g ∈ nonZeroDivisors R, ∀ a ∈ integralClosure R K, IsLocalization.IsInteger R (g • a)) ∧
      ∀ g ∈ nonZeroDivisors R, (∀ a ∈ integralClosure R K, IsLocalization.IsInteger R (g • a)) →
        IsBlowup (Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R K))))
          (Algebra.specIdealSheaf ((Ideal.span {algebraMap R (integralClosure R K) g}).comap
            (algebraMap R (integralClosure R K)))) :=
  ⟨exists_mem_nonZeroDivisors_isInteger_smul R _, fun _ hg hgA =>
    isBlowup_spec_subalgebra _ hg hgA⟩

/-- Proposition 6.2.11(2) of Volume 10, the non-normal locus. Let `R` be a domain whose
normalization `R'`, the integral closure of `R` in its fraction field, is a finite `R`-module, and
let `𝔭` be a prime of `R`. Then `R_𝔭` is integrally closed if and only if `𝔭` does not contain the
conductor `𝔠`, that is, some `s ∉ 𝔭` has `s R' ⊆ R`. So `V(𝔠)` is the non-normal locus of
`Spec R`. If `s ∉ 𝔭` lies in `𝔠` and `x` is integral over `R_𝔭`, then `m x ∈ R'` for some `m ∉ 𝔭`,
so `x = (s m x) / (s m) ∈ R_𝔭`. Conversely, if `R_𝔭` is integrally closed, each of finitely many
generators `b` of `R'` lies in `R_𝔭`, so `t b ∈ R` for some `t ∉ 𝔭`, and the product of these `t`
lies in `𝔠`. -/
theorem isIntegrallyClosed_localization_iff [IsDomain R]
    [Module.Finite R (integralClosure R (FractionRing R))] (p : Ideal R) [p.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime p) ↔ ∃ s ∉ p,
      ∀ b ∈ integralClosure R (FractionRing R), IsLocalization.IsInteger R (s • b) := by
  classical
  set K := FractionRing R
  set Rp := Localization.AtPrime p
  constructor
  · intro hRp
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := integralClosure R K)
    have h1 : ∀ b : integralClosure R K, ∃ t ∉ p, IsLocalization.IsInteger R (t • (b : K)) :=
      fun b => by
        have hb : IsIntegral Rp (b : K) := (b.2 : IsIntegral R (b : K)).tower_top
        obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).1 hRp hb
        obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.mk'_surjective p.primeCompl y
        replace hrt : IsLocalization.mk' Rp r t = y := hrt
        refine ⟨t, t.2, r, ?_⟩
        rw [Algebra.smul_def, ← hy, ← hrt, IsScalarTower.algebraMap_apply R Rp K,
          IsScalarTower.algebraMap_apply R Rp K (t : R), ← map_mul, IsLocalization.mk'_spec']
    choose t ht hti using h1
    have key : ∀ x : integralClosure R K, x ∈ Submodule.span R (T : Set (integralClosure R K)) →
        IsLocalization.IsInteger R ((∏ b ∈ T, t b) • (x : K)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t hx
        rw [hc, mul_comm, mul_smul]
        exact IsLocalization.isInteger_smul (hti x)
      | zero =>
        rw [ZeroMemClass.coe_zero, smul_zero]
        exact IsLocalization.isInteger_zero
      | add x y _ _ hx hy =>
        rw [AddMemClass.coe_add, smul_add]
        exact IsLocalization.isInteger_add hx hy
      | smul r x _ hx =>
        rw [SetLike.val_smul, smul_comm]
        exact IsLocalization.isInteger_smul hx
    refine ⟨∏ b ∈ T, t b, ?_, fun b hb => key ⟨b, hb⟩ (hT ▸ Submodule.mem_top)⟩
    show _ ∈ p.primeCompl
    exact Submonoid.prod_mem _ fun b _ => ht b
  · rintro ⟨s, hs, hsc⟩
    refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
    obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
    rw [Submonoid.smul_def] at hmx
    obtain ⟨r, hr⟩ := hsc _ hmx
    let u : p.primeCompl := ⟨s * m, p.primeCompl.mul_mem hs hm⟩
    have hu : algebraMap R K (u : R) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero fun h => u.2 (h ▸ p.zero_mem))
    refine ⟨IsLocalization.mk' Rp r u, mul_left_cancel₀ hu ?_⟩
    rw [IsScalarTower.algebraMap_apply R Rp K (u : R), ← map_mul, IsLocalization.mk'_spec',
      ← IsScalarTower.algebraMap_apply, hr, smul_smul, Algebra.smul_def]
    exact congrArg (· * x) (IsScalarTower.algebraMap_apply R Rp K (u : R))

end Singularity
