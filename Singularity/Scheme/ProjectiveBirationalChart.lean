/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GradedAwayGenerators
import Singularity.Scheme.FiniteBirationalBlowup
import Singularity.Scheme.ProjBaseChange
import Singularity.Scheme.Reduction
import Singularity.Scheme.UniversalBlowup
import Singularity.Surface.Blowup.IdealChartUniversal

/-!
# A closed integral subscheme of `Proj` that is birational over `Spec B` is a blowup

This file proves the affine case of Volume 10, Proposition 6.1.9 of the handbook (Hartshorne,
Theorem II.7.17): a projective birational morphism is a blowup. Let `B` be a domain and let
`A = ⊕ 𝒜 n` be a graded `B`-algebra, generated over `𝒜 0` by finitely many elements `s_k` of
degree `1`, with `B → 𝒜 0` surjective. Let `Y` be an integral scheme with a closed immersion
`i : Y ⟶ Proj A`, and let `f : Y ⟶ Spec B` be `i` followed by the structure map. Suppose that `f`
is an isomorphism over a nonempty open set `V` of `Spec B`. Then `Y` is isomorphic over `Spec B`
to the blowup of `Spec B` along a nonzero finitely generated ideal `J`.

## The proof

The proof is the one of Hartshorne. Let `K` be the function field of `Y` and let `η` be its
generic point. Since `f` is an isomorphism over `V`, the map `B → K` is injective and each element
of `K` is a fraction of two elements of `B`. Fix `k₀` with `η` in the chart `D₊(s_k₀)`. The value
`w_j` in `K` of the section `s_j / s_k₀` is `g_j / a` with `a ≠ 0` and `g_j ∈ B`, and
`J = (g_j)`, where `j` runs over the indices with `η ∈ D₊(s_j)`. On the chart
`U_k = i⁻¹ D₊(s_k)` the ring of sections is generated over `B` by the sections `s_j / s_k`, and
`s_j / s_k = g_j / g_k` in `K`. This identifies the ring of sections of `U_k` with the chart
`B[J / g_k]` of the blowup (`Singularity.ProjectiveBirational.exists_ringEquiv_idealChart`). The
charts glue: two morphisms to a separated scheme over `Spec B` agree on an open subscheme of an
integral affine scheme over `Spec B` when they agree over `V`
(`Singularity.ProjectiveBirational.eq_of_isOpenImmersion_spec`).

## Main results

* `Singularity.ProjectiveBirational.exists_iso_blowupScheme`: `Y` is isomorphic over `Spec B` to
  the blowup `Proj (⊕ J^n)` of `Spec B` along a nonzero finitely generated ideal `J`.
* `Singularity.ProjectiveBirational.exists_isBlowup`: for `B` Noetherian, `f` is the blowup of
  `Spec B` along the ideal sheaf of `J`, in the sense of `Singularity.IsBlowup`.
* `Singularity.ProjectiveBirational.exists_iso_blowupScheme_of_mul_eq`,
  `Singularity.ProjectiveBirational.isBlowup_of_mul_eq`: the same with a prescribed ideal. If
  `a ≠ 0` and `g_j` in `B` satisfy `a w_j = g_j` for every `j`, then `J = (g_j)` works. This is
  the form that glues over a non affine base.

## References

* [Har77] R. Hartshorne, *Algebraic Geometry*, Theorem II.7.17.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Singularity.ProjectiveBirational

open Singularity.Algebra.GradedAway

/-! ### The charts of the blowup -/

section Chart

variable {B C : Type*} [CommRing B] [CommRing C] [IsDomain C]

/-- **A ring of fractions is a chart of the blowup.** Let `ρ : B → C` be an injective map to a
domain, let `x_j` be elements of `B` with `x_k ≠ 0`, and let `c_j ∈ C` with `x_j = x_k c_j`.
Suppose that `C` is generated as a ring by the image of `B` and the elements `c_j`. Then `C` is
isomorphic over `B` to the chart `B[J / x_k]` of the blowup along `J = (x_j)`. -/
theorem exists_ringEquiv_idealChart (ρ : B →+* C) (hρ : Function.Injective ρ) {ι : Type*}
    (x : ι → B) (k : ι) (hk : x k ≠ 0) (c : ι → C) (hc : ∀ j, ρ (x j) = ρ (x k) * c j)
    (hgen : Subring.closure (Set.range ρ ∪ Set.range c) = ⊤) :
    ∃ σ : idealChart (Ideal.span (Set.range x)) (x k) ≃+* C,
      ∀ b, σ (algebraMap B _ b) = ρ b := by
  let : Algebra B C := ρ.toAlgebra
  have hρk : algebraMap B C (x k) ≠ 0 := fun h => hk (hρ (h.trans (map_zero ρ).symm))
  have hI : (Ideal.span (Set.range x)).map (algebraMap B C) ≤
      Ideal.span {algebraMap B C (x k)} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton'.2 ⟨c j, by rw [mul_comm]; exact (hc j).symm⟩
  have hf : algebraMap B C (x k) ∈ nonZeroDivisors C := mem_nonZeroDivisors_of_ne_zero hρk
  set L := idealChartLift hI hf
  have hL : ∀ j, L ⟨_, div_mem_idealChart
      (Ideal.subset_span ⟨j, rfl⟩ : x j ∈ Ideal.span (Set.range x))⟩ = c j := by
    intro j
    have h : L ⟨_, div_mem_idealChart
        (Ideal.subset_span ⟨j, rfl⟩ : x j ∈ Ideal.span (Set.range x))⟩ *
          algebraMap B C (x k) = algebraMap B C (x j) := by
      rw [← L.commutes (x k), ← map_mul, ← L.commutes (x j)]
      congr 1
      apply Subtype.val_injective
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (x k)),
        IsLocalization.Away.mul_invSelf, mul_one]
    apply mul_right_cancel₀ hρk
    rw [h, mul_comm]
    exact hc j
  have hsurj : Function.Surjective L := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    intro z _
    have hz : z ∈ Subring.closure (Set.range ρ ∪ Set.range c) := by
      rw [hgen]
      exact Subring.mem_top z
    have hle : Subring.closure (Set.range ρ ∪ Set.range c) ≤ L.range.toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩)
      · exact (AlgHom.mem_range L).2 ⟨algebraMap B _ b, L.commutes b⟩
      · exact (AlgHom.mem_range L).2 ⟨_, hL j⟩
    exact hle hz
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, n⟩, hp⟩ :=
      IsLocalization.surj (Submonoid.powers (x k)) (z : Localization.Away (x k))
    have h1 : (z : Localization.Away (x k)) * algebraMap B _ (n : B) = algebraMap B _ a := hp
    have h1' : z * algebraMap B (idealChart (Ideal.span (Set.range x)) (x k)) (n : B) =
        algebraMap B _ a := by
      apply Subtype.val_injective
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact h1
    have h2 := congrArg L h1'
    rw [map_mul, hz, zero_mul, L.commutes] at h2
    have ha : a = 0 := hρ (h2.symm.trans (map_zero ρ).symm)
    rw [ha, map_zero] at h1
    exact Subtype.val_injective
      ((IsLocalization.map_units (Localization.Away (x k)) n).mul_left_eq_zero.1 h1)
  exact ⟨RingEquiv.ofBijective L ⟨hinj, hsurj⟩, fun b => L.commutes b⟩

/-- The chart `B[J / t]` of the blowup of a domain `B` is a domain for `t ≠ 0`. -/
theorem isDomain_idealChart [IsDomain B] (I : Ideal B) {t : B} (ht : t ≠ 0) :
    IsDomain (idealChart I t) := by
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  infer_instance

/-- The map from a domain `B` to the chart `B[J / t]` is injective for `t ≠ 0`. -/
theorem injective_algebraMap_idealChart [IsDomain B] (I : Ideal B) {t : B} (ht : t ≠ 0) :
    Function.Injective (algebraMap B (idealChart I t)) := fun _ _ h =>
  IsLocalization.injective (Localization.Away t) (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
    (congrArg Subtype.val h)

end Chart

/-! ### Morphisms that agree over an open set -/

section Ext

/-- Let `p : Z ⟶ S` be an isomorphism over an open set `V` of `S`. Two morphisms `h₁, h₂` to `Z`
with `h₁ ≫ p = h₂ ≫ p` that land over `V` are equal. -/
theorem eq_of_comp_eq_of_isIso_restrict {W Z S : Scheme.{u}} (p : Z ⟶ S) (V : S.Opens)
    [IsIso (p ∣_ V)] {h₁ h₂ : W ⟶ Z} (h : h₁ ≫ p = h₂ ≫ p) (hV : ∀ w, p (h₁ w) ∈ V) :
    h₁ = h₂ := by
  have r₁ : Set.range h₁ ⊆ Set.range (p ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hV w
  have r₂ : Set.range h₂ ⊆ Set.range (p ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    show p (h₂ w) ∈ V
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
    exact hV w
  rw [← IsOpenImmersion.lift_fac (p ⁻¹ᵁ V).ι h₁ r₁, ← IsOpenImmersion.lift_fac (p ⁻¹ᵁ V).ι h₂ r₂]
  congr 1
  rw [← cancel_mono (p ∣_ V), ← cancel_mono V.ι, Category.assoc, Category.assoc,
    morphismRestrict_ι, ← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac,
    IsOpenImmersion.lift_fac, h]

variable {B D : Type u} [CommRing B] [CommRing D] [IsDomain D] [Algebra B D]

/-- Let `D` be a domain with `B → D` injective, and let `e : W ⟶ Spec D` be an open immersion.
If an open set `V` of `Spec B` contains the zero ideal, then its inverse image in `W` is dense. -/
theorem dense_preimage_of_isOpenImmersion (hinj : Function.Injective (algebraMap B D))
    {W : Scheme.{u}} (e : W ⟶ Spec (.of D)) [IsOpenImmersion e] (V : (Spec (.of B)).Opens)
    (hV : ∀ y : Spec (.of B), y.asIdeal = ⊥ → y ∈ V) :
    Dense (((e ≫ Spec.map (CommRingCat.ofHom (algebraMap B D))) ⁻¹ᵁ V : W.Opens) : Set W) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨w, hw⟩
  let P : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  have hP : P ⤳ e w :=
    (PrimeSpectrum.le_iff_specializes P (e w)).1 (show P.asIdeal ≤ (e w).asIdeal from bot_le)
  obtain ⟨w', hw'O, hw'⟩ := hP.mem_open (e.isOpenEmbedding.isOpenMap O hO) ⟨w, hw, rfl⟩
  refine ⟨w', hw'O, ?_⟩
  show (e ≫ Spec.map (CommRingCat.ofHom (algebraMap B D))) w' ∈ V
  rw [Scheme.Hom.comp_apply, hw']
  apply hV
  show Ideal.comap (algebraMap B D) ⊥ = ⊥
  rw [← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).1 hinj

/-- **Morphisms from an integral affine chart.** Let `D` be a domain with `B → D` injective, let
`e : W ⟶ Spec D` be an open immersion, and let `p : Z ⟶ Spec B` be separated and an isomorphism
over an open set `V` that contains the zero ideal. Two morphisms `W ⟶ Z` over `Spec B` are equal. -/
theorem eq_of_isOpenImmersion_spec (hinj : Function.Injective (algebraMap B D))
    {W Z : Scheme.{u}} (e : W ⟶ Spec (.of D)) [he : IsOpenImmersion e] (p : Z ⟶ Spec (.of B))
    [IsSeparated p] (V : (Spec (.of B)).Opens) [IsIso (p ∣_ V)]
    (hV : ∀ y : Spec (.of B), y.asIdeal = ⊥ → y ∈ V) {h₁ h₂ : W ⟶ Z}
    (h₁p : h₁ ≫ p = e ≫ Spec.map (CommRingCat.ofHom (algebraMap B D)))
    (h₂p : h₂ ≫ p = e ≫ Spec.map (CommRingCat.ofHom (algebraMap B D))) : h₁ = h₂ := by
  have : IsReduced W := isReduced_of_isOpenImmersion e
  let O := (e ≫ Spec.map (CommRingCat.ofHom (algebraMap B D))) ⁻¹ᵁ V
  have : IsDominant O.ι := ⟨show Dense (Set.range O.ι) by
    rw [Scheme.Opens.range_ι]
    exact dense_preimage_of_isOpenImmersion hinj e V hV⟩
  refine ext_of_isDominant_of_isSeparated p (h₁p.trans h₂p.symm) O.ι ?_
  refine eq_of_comp_eq_of_isIso_restrict p V ?_ fun w => ?_
  · rw [Category.assoc, Category.assoc, h₁p, h₂p]
  · rw [← Scheme.Hom.comp_apply, Category.assoc, h₁p, ← Category.assoc, Scheme.Hom.comp_apply]
    exact w.2

end Ext

/-! ### The generic point -/

section Generic

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} [IsIntegral Y]

/-- The generic point of an integral scheme is in each nonempty open set. -/
theorem genericPoint_mem_of_nonempty {U : Y.Opens} (h : (U : Set Y).Nonempty) :
    genericPoint Y ∈ U :=
  ((genericPoint_spec Y).mem_open_set_iff U.isOpen).2 (by simpa using h)

/-- The zero ideal of `B` is in each nonempty open set of `Spec B`. -/
theorem mem_of_asIdeal_eq_bot (V : (Spec (.of B)).Opens) (hV : (V : Set (Spec (.of B))).Nonempty)
    (y : Spec (.of B)) (hy : y.asIdeal = ⊥) : y ∈ V := by
  obtain ⟨v, hv⟩ := hV
  exact ((PrimeSpectrum.le_iff_specializes y v).1
    (show y.asIdeal ≤ v.asIdeal by rw [hy]; exact bot_le)).mem_open V.isOpen hv

variable (f : Y ⟶ Spec (.of B))

/-- If `f` is an isomorphism over a nonempty open set `V`, then the generic point maps into `V`. -/
theorem genericPoint_mem_of_isIso_restrict (V : (Spec (.of B)).Opens)
    (hV : (V : Set (Spec (.of B))).Nonempty) [IsIso (f ∣_ V)] : f (genericPoint Y) ∈ V := by
  obtain ⟨v, hv⟩ := hV
  obtain ⟨y, -⟩ := (f ∣_ V).surjective ⟨v, hv⟩
  exact genericPoint_mem_of_nonempty (U := f ⁻¹ᵁ V) ⟨y.1, y.2⟩

/-- The map `B → K` to the function field of `Y` given by `f : Y ⟶ Spec B`. -/
noncomputable def toFunctionField : B →+* Y.functionField :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).presheaf.germ ⊤ (f (genericPoint Y)) trivial ≫
    f.stalkMap (genericPoint Y)).hom

/-- The germ of `f^* a` at a point is the image of the germ of `a` under the stalk map. -/
theorem germ_appLE_apply {X Z : Scheme.{u}} (g : Z ⟶ X) (U : X.Opens) (W : Z.Opens)
    (e : W ≤ g ⁻¹ᵁ U) (z : Z) (hz : z ∈ W) (hgz : g z ∈ U) (a : Γ(X, U)) :
    Z.presheaf.germ W z hz (g.appLE U W e a) = g.stalkMap z (X.presheaf.germ U (g z) hgz a) := by
  rw [Scheme.Hom.germ_stalkMap_apply g U z hgz a, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

/-- Each open set lies in the inverse image of the whole scheme. -/
theorem le_preimage_top {X Z : Scheme.{u}} (g : Z ⟶ X) (W : Z.Opens) : W ≤ g ⁻¹ᵁ ⊤ := by
  simp

/-- The germ at the generic point of the image of `b ∈ B` in the sections of an open set is the
image of `b` in the function field. -/
theorem germ_appLE_top {W : Y.Opens} (hW : genericPoint Y ∈ W) (b : B) :
    Y.presheaf.germ W _ hW (f.appLE ⊤ W (le_preimage_top f W) ((Scheme.ΓSpecIso (.of B)).inv b)) =
      toFunctionField f b := by
  rw [germ_appLE_apply f ⊤ W _ _ hW trivial]
  rfl

/-- The map from a domain `B` to the stalk of `Spec B` at a point is injective. -/
theorem injective_germ_top [IsDomain B] (p : Spec (.of B)) :
    Function.Injective
      ((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).presheaf.germ ⊤ p trivial).hom := by
  have _ : p.asIdeal.IsPrime := p.isPrime
  let : Algebra B ((Spec (.of B)).presheaf.stalk p) := StructureSheaf.stalkAlgebra (R := B) p
  have : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B p
  have hle : p.asIdeal.primeCompl ≤ nonZeroDivisors B := fun b hb =>
    mem_nonZeroDivisors_of_ne_zero fun h => hb (by rw [h]; exact p.asIdeal.zero_mem)
  exact IsLocalization.injective (M := p.asIdeal.primeCompl) _ hle

/-- If the stalk map of `f` at the generic point is an isomorphism, then `B → K` is injective. -/
theorem toFunctionField_injective [IsDomain B] [IsIso (f.stalkMap (genericPoint Y))] :
    Function.Injective (toFunctionField f) :=
  (asIso (f.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv.injective.comp
    (injective_germ_top _)

/-- If the stalk map of `f` at the generic point is an isomorphism, then finitely many elements
`w_j` of `K` have a common denominator: `a w_j = g_j` with `a ≠ 0` and `g_j ∈ B`. -/
theorem exists_toFunctionField_mul_eq [IsDomain B] [IsIso (f.stalkMap (genericPoint Y))]
    {ι : Type*} [Finite ι] (w : ι → Y.functionField) :
    ∃ a : B, a ≠ 0 ∧ ∃ g : ι → B, ∀ j, toFunctionField f a * w j = toFunctionField f (g j) := by
  let σ := (asIso (f.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv
  have _ : (f (genericPoint Y)).asIdeal.IsPrime := (f (genericPoint Y)).isPrime
  let : Algebra B ((Spec (.of B)).presheaf.stalk (f (genericPoint Y))) :=
    StructureSheaf.stalkAlgebra (R := B) (f (genericPoint Y))
  have : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk (f (genericPoint Y)))
      (f (genericPoint Y)).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B (f (genericPoint Y))
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (f (genericPoint Y)).asIdeal.primeCompl (fun j => σ.symm (w j))
  have hb' : ∀ j, ∃ r : B, algebraMap B _ r = (b : B) • σ.symm (w j) := fun j => hb j
  choose g hg using hb'
  refine ⟨b, fun h => b.2 (by rw [h]; exact Ideal.zero_mem _), g, fun j => ?_⟩
  have := congrArg σ (hg j)
  rw [Algebra.smul_def, map_mul, RingEquiv.apply_symm_apply] at this
  exact this.symm

end Generic

/-! ### Fractions in the homogeneous localizations -/

section Graded

variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] {𝒜 : ℕ → Submodule B A}
  [GradedAlgebra 𝒜]

/-- For `f, g` of degree `1` outside a prime `P`, the identity `(q / f) (f / g) = q / g` holds in
`A_(P)`. -/
theorem mapId_mk_mul_mapId_mk {P : Ideal A} [P.IsPrime] {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hfP : Submonoid.powers f ≤ P.primeCompl) (hgP : Submonoid.powers g ≤ P.primeCompl) {q : A}
    (hq : q ∈ 𝒜 (1 • 1)) (hf' : f ∈ 𝒜 (1 • 1)) :
    mapId 𝒜 hfP (Away.mk 𝒜 hf 1 q hq) * mapId 𝒜 hgP (Away.mk 𝒜 hg 1 f hf') =
      mapId 𝒜 hgP (Away.mk 𝒜 hg 1 q hq) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_mapId_away_mk, val_mapId_away_mk, val_mapId_away_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- For `f` outside a prime `P`, the fraction `f / g` is a unit of `A_(P)`. -/
theorem isUnit_mapId_mk {P : Ideal A} [P.IsPrime] {f g : A} (hg : g ∈ 𝒜 1) (hf : f ∉ P)
    (hgP : Submonoid.powers g ≤ P.primeCompl) (hf' : f ∈ 𝒜 (1 • 1)) :
    IsUnit (mapId 𝒜 hgP (Away.mk 𝒜 hg 1 f hf')) := by
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, val_mapId_away_mk]
  exact isUnit_localization_mk hf _

/-- For `f` in a prime `P`, the fraction `f / g` is not a unit of `A_(P)`. -/
theorem not_isUnit_mapId_mk {P : Ideal A} [P.IsPrime] {f g : A} (hg : g ∈ 𝒜 1) (hf : f ∈ P)
    (hgP : Submonoid.powers g ≤ P.primeCompl) (hf' : f ∈ 𝒜 (1 • 1)) :
    ¬ IsUnit (mapId 𝒜 hgP (Away.mk 𝒜 hg 1 f hf')) := by
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, val_mapId_away_mk, Localization.mk_eq_mk']
  intro h
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (Localization P.primeCompl) P f _).1 h hf

/-- A monomial `∏ v_j ^ a_j / f ^ a` with `∑ a_j = a` is the product of the fractions
`(v_j / f) ^ a_j`. -/
theorem away_mk_prod_pow {f : A} (hf : f ∈ 𝒜 1) {ι : Type*} [Fintype ι] (v : ι → A)
    (hv : ∀ j, v j ∈ 𝒜 (1 • 1)) (a : ℕ) (ai : ι → ℕ) (hai : ∑ j, ai j • 1 = a • 1)
    (h : ∏ j, v j ^ ai j ∈ 𝒜 (a • 1)) :
    Away.mk 𝒜 hf a (∏ j, v j ^ ai j) h = ∏ j, Away.mk 𝒜 hf 1 (v j) (hv j) ^ ai j := by
  have hsum : ∑ j, ai j = a := by simpa using hai
  have hmem : ∀ n : ℕ, f ^ n ∈ Submonoid.powers f := fun n => ⟨n, rfl⟩
  have hL : ∀ (n : ℕ) (y : A), Localization.mk y (⟨f ^ n, hmem n⟩ : Submonoid.powers f) *
      algebraMap A (Localization.Away f) (f ^ n) = algebraMap A _ y := fun n y => by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec (Localization.Away f) y ⟨f ^ n, hmem n⟩
  apply HomogeneousLocalization.val_injective
  have hprod : (∏ j, Away.mk 𝒜 hf 1 (v j) (hv j) ^ ai j).val =
      ∏ j, (Away.mk 𝒜 hf 1 (v j) (hv j)).val ^ ai j := by
    simp only [← HomogeneousLocalization.algebraMap_apply, map_prod, map_pow]
  rw [hprod]
  simp only [HomogeneousLocalization.Away.val_mk]
  apply (IsLocalization.map_units (Localization.Away f)
    (⟨f ^ a, hmem a⟩ : Submonoid.powers f)).mul_right_cancel
  have hpow : algebraMap A (Localization.Away f) (f ^ a) =
      ∏ j, algebraMap A (Localization.Away f) (f ^ 1) ^ ai j := by
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← map_pow, ← pow_mul, one_mul]
  change _ * algebraMap A (Localization.Away f) (f ^ a) = _ * algebraMap A _ (f ^ a)
  rw [hL a, hpow, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← mul_pow, hL 1, map_pow]

end Graded

/-! ### The charts of `Y` -/

section Charts

variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] (𝒜 : ℕ → Submodule B A)
  [GradedAlgebra 𝒜] {Y : Scheme.{u}} (i : Y ⟶ Proj 𝒜)

/-- The prime of a point of the scheme `Proj A` is a prime ideal. -/
instance isPrime_asIdeal (x : Proj 𝒜) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- The germ of a section of `D₊(f)` given by `a ∈ A_(f)` is the image of `a` in `A_(P)`. -/
theorem germ_awayToSection {f : A} {x : Proj 𝒜} (hx : x ∈ Proj.basicOpen 𝒜 f) (a : Away 𝒜 f) :
    (Proj 𝒜).presheaf.germ _ x hx (Proj.awayToSection 𝒜 f a) =
      (Proj.stalkIso 𝒜 x).inv (mapId 𝒜 (Submonoid.powers_le.mpr hx) a) :=
  congrArg (fun φ => φ.hom a) (ProjectiveSpectrum.Proj.awayToSection_germ (𝒜 := 𝒜) f x hx)

/-- The map `Spec Γ(D₊(f)) ⟶ Proj A` is `awayι` after the isomorphism `A_(f) ≅ Γ(D₊(f))`. -/
theorem specMap_awayToSection_awayι {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f hf hm =
      (Proj.isAffineOpen_basicOpen 𝒜 f hf hm).fromSpec := by
  rw [← IsAffineOpen.isoSpec_inv_ι, Proj.awayι, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Iso.eq_inv_comp, IsAffineOpen.isoSpec_hom, Proj.basicOpenIsoSpec_hom]
  rfl

/-- The map `B → Γ(Y, i⁻¹ D₊(t))`. -/
noncomputable def chartBase (t : A) : B →+* Γ(Y, i ⁻¹ᵁ Proj.basicOpen 𝒜 t) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ (i ≫ projToSpec 𝒜).appLE ⊤ _ (le_preimage_top _ _)).hom

/-- The map `A_(t) → Γ(Y, i⁻¹ D₊(t))`. -/
noncomputable def chartSec (t : A) : Away 𝒜 t →+* Γ(Y, i ⁻¹ᵁ Proj.basicOpen 𝒜 t) :=
  (Proj.awayToSection 𝒜 t ≫ i.app _).hom

/-- For a closed immersion `i`, the map `A_(t) → Γ(Y, i⁻¹ D₊(t))` is surjective. -/
theorem chartSec_surjective [IsClosedImmersion i] {t : A} (ht : t ∈ 𝒜 1) :
    Function.Surjective (chartSec 𝒜 i t) :=
  (Scheme.Hom.app_surjective i _ (Proj.isAffineOpen_basicOpen 𝒜 t ht Nat.one_pos)).comp
    (Proj.basicOpenIsoAway 𝒜 t ht Nat.one_pos).commRingCatIsoToRingEquiv.surjective

/-- On the affine open set `i⁻¹ D₊(t)`, the map `Y ⟶ Spec B` is `Spec` of `B → Γ(Y, i⁻¹ D₊(t))`. -/
theorem fromSpec_comp_projToSpec [IsAffineHom i] {t : A} (ht : t ∈ 𝒜 1) :
    ((Proj.isAffineOpen_basicOpen 𝒜 t ht Nat.one_pos).preimage i).fromSpec ≫ i ≫ projToSpec 𝒜 =
      Spec.map (CommRingCat.ofHom (chartBase 𝒜 i t)) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec (i ≫ projToSpec 𝒜) (isAffineOpen_top _) _
    (fun _ _ => trivial), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The map `B → Γ(Y, i⁻¹ D₊(t))` factors through `B → 𝒜 0 → A_(t)`. -/
theorem chartBase_eq [IsAffineHom i] {t : A} (ht : t ∈ 𝒜 1) :
    chartBase 𝒜 i t =
      (chartSec 𝒜 i t).comp ((fromZeroRingHom 𝒜 _).comp (algebraMap B (𝒜 0))) := by
  have key : Spec.map (CommRingCat.ofHom (chartBase 𝒜 i t)) =
      Spec.map (CommRingCat.ofHom
        ((chartSec 𝒜 i t).comp ((fromZeroRingHom 𝒜 _).comp (algebraMap B (𝒜 0))))) := by
    rw [← fromSpec_comp_projToSpec 𝒜 i ht, ← Category.assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec i (Proj.isAffineOpen_basicOpen 𝒜 t ht Nat.one_pos) _
        le_rfl,
      ← specMap_awayToSection_awayι 𝒜 ht Nat.one_pos]
    simp only [Category.assoc]
    rw [awayι_projToSpec 𝒜 ht Nat.one_pos, ← Spec.map_comp, ← Spec.map_comp,
      ← Scheme.Hom.app_eq_appLE]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective key)

/-- The germ of the section of `i⁻¹ D₊(t)` given by `z ∈ A_(t)` at a point `y` is the image of
`z` in `A_(P)` under the stalk map, where `P` is the prime of `i y`. -/
theorem germ_chartSec {t : A} {y : Y} (hy : y ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 t) (z : Away 𝒜 t) :
    Y.presheaf.germ _ y hy (chartSec 𝒜 i t z) =
      i.stalkMap y ((Proj.stalkIso 𝒜 (i y)).inv (mapId 𝒜 (Submonoid.powers_le.mpr hy) z)) := by
  rw [← germ_awayToSection]
  exact (Scheme.Hom.germ_stalkMap_apply i _ y hy _).symm

/-- The germ at the generic point of the image of `b ∈ B` in `Γ(Y, i⁻¹ D₊(t))` is the image of
`b` in the function field. -/
theorem germ_chartBase [IsIntegral Y] {t : A} (ht : genericPoint Y ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 t)
    (b : B) :
    Y.presheaf.germ _ _ ht (chartBase 𝒜 i t b) = toFunctionField (i ≫ projToSpec 𝒜) b :=
  germ_appLE_top _ ht b

end Charts

/-! ### The main theorem -/

section Comp

/-- Rewriting `g ≫ p` inside `(a ≫ g) ≫ p`. -/
theorem comp_comp_eq {P U Z S : Scheme.{u}} (a : P ⟶ U) (g : U ⟶ Z) (p : Z ⟶ S) (t : U ⟶ S)
    (h : g ≫ p = t) : (a ≫ g) ≫ p = a ≫ t := by
  rw [Category.assoc, h]

/-- Rewriting `a ≫ g` inside `a ≫ g ≫ p`. -/
theorem comp_comp_eq' {P U Z S : Scheme.{u}} (a : P ⟶ U) (g : U ⟶ Z) (p : Z ⟶ S) (t : P ⟶ Z)
    (h : a ≫ g = t) : a ≫ g ≫ p = t ≫ p := by
  rw [← Category.assoc, h]

/-- The pullback square, followed by a map `h` with `f ≫ h = t`. -/
theorem snd_comp_comp_eq {X W Z S : Scheme.{u}} (f : X ⟶ Z) (g : W ⟶ Z) [HasPullback f g]
    (h : Z ⟶ S) (t : X ⟶ S) (ht : f ≫ h = t) : pullback.snd f g ≫ g ≫ h = pullback.fst f g ≫ t := by
  rw [← ht, pullback.condition_assoc]

end Comp

section Main

variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] (𝒜 : ℕ → Submodule B A)
  [GradedAlgebra 𝒜]

/-- The support of the ideal sheaf of `J` on `Spec B` is the zero locus of `J`. -/
theorem coe_support_specIdealSheaf (J : Ideal B) :
    ((Algebra.specIdealSheaf J).support : Set (Spec (CommRingCat.of B))) =
      PrimeSpectrum.zeroLocus J := by
  rw [Algebra.specIdealSheaf, Scheme.IdealSheafData.coe_support_ofIdealTop]
  simp only [Ideal.map, Scheme.zeroLocus_span]
  exact Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of B) (J : Set B)

/-- **Volume 10, Proposition 6.1.9 of the handbook, affine case, with a prescribed ideal.** Let
`B` be a domain and let `A = ⊕ 𝒜 n` be a graded `B`-algebra generated over `𝒜 0` by finitely many
elements `s_k` of degree `1`, with `B → 𝒜 0` surjective. Let `Y` be an integral scheme with a
closed immersion `i : Y ⟶ Proj A` such that `f = i ≫ (Proj A ⟶ Spec B)` is an isomorphism over a
nonempty open set `V`. Let the generic point of `Y` lie in the chart `i⁻¹ D₊(s_k₀)`, let `w_j` be
the value in the function field of the section `s_j / s_k₀`, and let `a ≠ 0` and `g_j` in `B`
satisfy `a w_j = g_j`. Then the ideal `J = (g_j)` is nonzero and `Y` is isomorphic over `Spec B`
to the blowup `Proj (⊕ J^n)` of `Spec B` along `J`. -/
theorem exists_iso_blowupScheme_of_mul_eq [IsDomain B] {ι : Type*} [Finite ι] (s : ι → A)
    (hs : ∀ k, s k ∈ 𝒜 1) (hgen : Algebra.adjoin (𝒜 0) (Set.range s) = ⊤)
    (h0 : Function.Surjective (algebraMap B (𝒜 0))) {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ Proj 𝒜) [IsClosedImmersion i] (V : (Spec (.of B)).Opens)
    (hV : (V : Set (Spec (.of B))).Nonempty) [IsIso ((i ≫ projToSpec 𝒜) ∣_ V)] {k₀ : ι}
    (hk₀ : genericPoint Y ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k₀)) {a : B} (ha : a ≠ 0) (g : ι → B)
    (hg : ∀ j, toFunctionField (i ≫ projToSpec 𝒜) a * Y.presheaf.germ _ _ hk₀
      (chartSec 𝒜 i (s k₀) (Away.mk 𝒜 (hs k₀) 1 (s j) (by simpa using hs j))) =
        toFunctionField (i ≫ projToSpec 𝒜) (g j)) :
    Ideal.span (Set.range g) ≠ ⊥ ∧ ∃ e : Y ≅ Algebra.blowupScheme (Ideal.span (Set.range g)),
      e.hom ≫ Algebra.blowupSchemeToSpec _ = i ≫ projToSpec 𝒜 := by
  classical
  have := Fintype.ofFinite ι
  have hηV := genericPoint_mem_of_isIso_restrict (i ≫ projToSpec 𝒜) V hV
  have : IsIso ((i ≫ projToSpec 𝒜).stalkMap (genericPoint Y)) :=
    Reduction.isIso_stalkMap_of_isIso_restrict (i ≫ projToSpec 𝒜) V (genericPoint Y) hηV
  have hs' : ∀ j, s j ∈ 𝒜 (1 • 1) := fun j => by rw [smul_eq_mul, mul_one]; exact hs j
  -- The values in the function field.
  let ev : AtPrime 𝒜 (i (genericPoint Y)).asHomogeneousIdeal.toIdeal →+* Y.functionField :=
    ((Proj.stalkIso 𝒜 (i (genericPoint Y))).inv ≫ i.stalkMap (genericPoint Y)).hom
  have hev0 : ∀ z, ¬ IsUnit z → ev z = 0 := by
    intro z hz
    by_contra h
    apply hz
    have h1 : IsUnit (i.stalkMap (genericPoint Y) ((Proj.stalkIso 𝒜 (i (genericPoint Y))).inv z)) :=
      isUnit_iff_ne_zero.2 h
    have h2 := (isUnit_of_map_unit (i.stalkMap (genericPoint Y)).hom _ h1).map
      (Proj.stalkIso 𝒜 (i (genericPoint Y))).hom.hom
    simpa using h2
  let W : ∀ k, i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k) → ι →
      AtPrime 𝒜 (i (genericPoint Y)).asHomogeneousIdeal.toIdeal := fun k hk j =>
    mapId 𝒜 (Submonoid.powers_le.mpr hk) (Away.mk 𝒜 (hs k) 1 (s j) (hs' j))
  have hi0 : i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k₀) := hk₀
  replace hg : ∀ j, toFunctionField (i ≫ projToSpec 𝒜) a * ev (W k₀ hi0 j) =
      toFunctionField (i ≫ projToSpec 𝒜) (g j) := by
    intro j
    have h := hg j
    rw [germ_chartSec] at h
    exact h
  have hrel : ∀ k (hk : i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k)) j,
      toFunctionField (i ≫ projToSpec 𝒜) (g k) * ev (W k hk j) =
        toFunctionField (i ≫ projToSpec 𝒜) (g j) := by
    intro k hk j
    have hW : W k₀ hi0 k * W k hk j = W k₀ hi0 j := by
      rw [mul_comm]
      exact mapId_mk_mul_mapId_mk (hs k) (hs k₀) _ _ (hs' j) (hs' k)
    rw [← hg j, ← hg k, mul_assoc, ← map_mul, hW]
  have hgk : ∀ k, i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k) → g k ≠ 0 := by
    intro k hk h
    have h1 := hg k
    rw [h, map_zero] at h1
    have h2 : toFunctionField (i ≫ projToSpec 𝒜) a ≠ 0 := fun h' =>
      ha (toFunctionField_injective _ (h'.trans (map_zero _).symm))
    have h3 : ev (W k₀ hi0 k) ≠ 0 :=
      ((isUnit_mapId_mk (hs k₀) hk _ (hs' k)).map ev).ne_zero
    exact mul_ne_zero h2 h3 h1
  -- The ideal `J`.
  let ι' := {k : ι // i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k)}
  let x : ι' → B := fun k => g k.1
  have hJfg : (Ideal.span (Set.range x)).FG := Submodule.fg_span (Set.finite_range x)
  have hJ : Ideal.span (Set.range x) ≠ ⊥ := by
    intro h
    have hmem : x ⟨k₀, hi0⟩ ∈ Ideal.span (Set.range x) := Ideal.subset_span ⟨_, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    exact hgk k₀ hi0 hmem
  -- The charts of `Y`.
  have hU : ∀ k, IsAffineOpen (i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k)) := fun k =>
    (Proj.isAffineOpen_basicOpen 𝒜 (s k) (hs k) Nat.one_pos).preimage i
  have hη : ∀ k : ι', genericPoint Y ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k.1) := fun k => k.2
  let u : ∀ k, ι → Γ(Y, i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k)) := fun k j =>
    chartSec 𝒜 i (s k) (Away.mk 𝒜 (hs k) 1 (s j) (hs' j))
  have hρinj : ∀ k : ι', Function.Injective (chartBase 𝒜 i (s k.1)) := fun k a b h =>
    toFunctionField_injective (i ≫ projToSpec 𝒜)
      (by rw [← germ_chartBase 𝒜 i (hη k), ← germ_chartBase 𝒜 i (hη k), h])
  have hu0 : ∀ (k : ι') (j : ι), i (genericPoint Y) ∉ Proj.basicOpen 𝒜 (s j) → u k.1 j = 0 := by
    intro k j hj
    apply germ_injective_of_isIntegral Y (genericPoint Y) (hη k)
    rw [map_zero, germ_chartSec 𝒜 i (hη k)]
    exact hev0 _ (not_isUnit_mapId_mk (hs k.1) (not_not.1 hj) _ (hs' j))
  have hc : ∀ k j : ι', chartBase 𝒜 i (s k.1) (x j) = chartBase 𝒜 i (s k.1) (x k) * u k.1 j.1 := by
    intro k j
    apply germ_injective_of_isIntegral Y (genericPoint Y) (hη k)
    rw [map_mul, germ_chartBase 𝒜 i (hη k), germ_chartBase 𝒜 i (hη k), germ_chartSec 𝒜 i (hη k)]
    exact (hrel k.1 k.2 j.1).symm
  have hgenk : ∀ k : ι', Subring.closure
      (Set.range (chartBase 𝒜 i (s k.1)) ∪ Set.range (fun j : ι' => u k.1 j.1)) = ⊤ := by
    intro k
    have hmem : ∀ j : ι, u k.1 j ∈ Subring.closure
        (Set.range (chartBase 𝒜 i (s k.1)) ∪ Set.range (fun j : ι' => u k.1 j.1)) := by
      intro j
      by_cases hj : i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s j)
      · exact Subring.subset_closure (Or.inr ⟨⟨j, hj⟩, rfl⟩)
      · rw [hu0 k j hj]
        exact zero_mem _
    rw [eq_top_iff]
    rintro c -
    obtain ⟨z, rfl⟩ := chartSec_surjective 𝒜 i (hs k.1) c
    have hz : z ∈ (⊤ : Subalgebra (𝒜 0) (Away 𝒜 (s k.1))) := trivial
    rw [← HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top (hs k.1) ι s hgen (fun _ => 1)
      hs] at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨n, ai, hai, -, rfl⟩ := hz
      rw [away_mk_prod_pow (hs k.1) s hs' n ai hai]
      simp only [map_prod, map_pow]
      exact prod_mem fun j _ => pow_mem (hmem j) _
    | algebraMap r =>
      obtain ⟨b, rfl⟩ := h0 r
      have hb : chartSec 𝒜 i (s k.1)
          (algebraMap (𝒜 0) (Away 𝒜 (s k.1)) (algebraMap B (𝒜 0) b)) = chartBase 𝒜 i (s k.1) b := by
        rw [chartBase_eq 𝒜 i (hs k.1)]
        rfl
      rw [hb]
      exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
    | add _ _ _ _ h1 h2 =>
      rw [map_add]
      exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 =>
      rw [map_mul]
      exact mul_mem h1 h2
  have hσ : ∀ k : ι', ∃ σ : idealChart (Ideal.span (Set.range x)) (x k) ≃+*
      Γ(Y, i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k.1)), ∀ b, σ (algebraMap B _ b) = chartBase 𝒜 i (s k.1) b := by
    intro k
    have : Nonempty (i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k.1)) := ⟨⟨genericPoint Y, k.2⟩⟩
    exact exists_ringEquiv_idealChart _ (hρinj k) x k (hgk k.1 k.2) (fun j => u k.1 j.1) (hc k)
      (hgenk k)
  choose σ hσ using hσ
  -- The charts as morphisms to `Y`.
  let χ : ∀ k : ι', Spec (.of (idealChart (Ideal.span (Set.range x)) (x k))) ⟶ Y := fun k =>
    Spec.map (σ k).symm.toCommRingCatIso.hom ≫ (hU k.1).fromSpec
  have hχ : ∀ k : ι', χ k ≫ i ≫ projToSpec 𝒜 =
      Spec.map (CommRingCat.ofHom (algebraMap B (idealChart (Ideal.span (Set.range x)) (x k)))) := by
    intro k
    simp only [χ]
    rw [Category.assoc, fromSpec_comp_projToSpec 𝒜 i (hs k.1), ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    change (σ k).symm (chartBase 𝒜 i (s k.1) b) = algebraMap B _ b
    rw [← hσ k b, RingEquiv.symm_apply_apply]
  have hcov : ∀ y : Y, ∃ (k : ι') (z : Spec (.of (idealChart (Ideal.span (Set.range x)) (x k)))),
      χ k z = y := by
    intro y
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((Proj.iSup_basicOpen_eq_top' 𝒜 s (fun k => ⟨1, hs k⟩) hgen).ge (Set.mem_univ (i y)))
    have hk' : i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k) :=
      genericPoint_mem_of_nonempty (U := i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k)) ⟨y, hk⟩
    obtain ⟨z', hz'⟩ : y ∈ Set.range (hU k).fromSpec := by
      rw [IsAffineOpen.range_fromSpec]
      exact hk
    obtain ⟨z, hz⟩ := (Spec.map (σ ⟨k, hk'⟩).symm.toCommRingCatIso.hom).surjective z'
    exact ⟨⟨k, hk'⟩, z, by simp only [χ, Scheme.Hom.comp_apply, hz, hz']⟩
  let 𝒱 : Y.OpenCover := Scheme.Cover.mkOfCovers ι'
    (fun k => Spec (.of (idealChart (Ideal.span (Set.range x)) (x k)))) χ hcov
    (fun k => by simp only [χ]; infer_instance)
  let 𝒰 := (Algebra.blowupSchemeChartCover x).openCover
  have e𝒰 : ∀ k : ι', 𝒰.f k ≫ Algebra.blowupSchemeToSpec (Ideal.span (Set.range x)) =
      Spec.map (CommRingCat.ofHom (algebraMap B (idealChart (Ideal.span (Set.range x)) (x k)))) :=
    fun k => Algebra.blowupSchemeChartι_toSpec _
  have e𝒱 : ∀ k : ι', 𝒱.f k ≫ i ≫ projToSpec 𝒜 =
      Spec.map (CommRingCat.ofHom (algebraMap B (idealChart (Ideal.span (Set.range x)) (x k)))) :=
    hχ
  have hbot : ∀ y : Spec (.of B), y.asIdeal = ⊥ →
      y ∈ supportCompl (Algebra.specIdealSheaf (Ideal.span (Set.range x))) := by
    intro y hy h
    have h' : (Ideal.span (Set.range x) : Set B) ⊆ y.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus (R := B) y _).1 (by rw [← coe_support_specIdealSheaf]; exact h)
    rw [hy] at h'
    exact hJ (le_bot_iff.1 h')
  have := (Algebra.isUniversalBlowup_blowupSchemeToSpec hJfg).isIso_restrict_supportCompl
  have : IsSeparated (Algebra.blowupSchemeToSpec (Ideal.span (Set.range x))) := by
    unfold Algebra.blowupSchemeToSpec
    infer_instance
  have : IsSeparated (i ≫ projToSpec 𝒜) := by
    unfold projToSpec
    infer_instance
  have hψ : ∀ k l : ι', pullback.fst (𝒰.f k) (𝒰.f l) ≫ χ k = pullback.snd (𝒰.f k) (𝒰.f l) ≫ χ l := by
    intro k l
    have := isDomain_idealChart (Ideal.span (Set.range x)) (hgk k.1 k.2)
    have : IsOpenImmersion (𝒰.f l) := 𝒰.map_prop l
    have hfst : IsOpenImmersion (pullback.fst (𝒰.f k) (𝒰.f l)) := inferInstance
    refine eq_of_isOpenImmersion_spec (B := B) (D := idealChart (Ideal.span (Set.range x)) (x k))
      (he := hfst)
      (injective_algebraMap_idealChart (Ideal.span (Set.range x)) (hgk k.1 k.2))
      (pullback.fst (𝒰.f k) (𝒰.f l)) (i ≫ projToSpec 𝒜) V
      (mem_of_asIdeal_eq_bot V hV) ?_ ?_
    · exact comp_comp_eq _ _ _ _ (hχ k)
    · exact (comp_comp_eq _ _ _ _ ((hχ l).trans (e𝒰 l).symm)).trans
        (snd_comp_comp_eq _ _ _ _ (e𝒰 k))
  have hφ : ∀ k l : ι', pullback.fst (𝒱.f k) (𝒱.f l) ≫ 𝒰.f k = pullback.snd (𝒱.f k) (𝒱.f l) ≫ 𝒰.f l := by
    intro k l
    have := isDomain_idealChart (Ideal.span (Set.range x)) (hgk k.1 k.2)
    have : IsOpenImmersion (𝒱.f l) := 𝒱.map_prop l
    have hfst : IsOpenImmersion (pullback.fst (𝒱.f k) (𝒱.f l)) := inferInstance
    refine eq_of_isOpenImmersion_spec (B := B) (D := idealChart (Ideal.span (Set.range x)) (x k))
      (he := hfst)
      (injective_algebraMap_idealChart (Ideal.span (Set.range x)) (hgk k.1 k.2))
      (pullback.fst (𝒱.f k) (𝒱.f l)) (Algebra.blowupSchemeToSpec (Ideal.span (Set.range x)))
      (supportCompl (Algebra.specIdealSheaf (Ideal.span (Set.range x)))) hbot ?_ ?_
    · exact comp_comp_eq _ _ _ _ (e𝒰 k)
    · exact (comp_comp_eq _ _ _ _ ((e𝒰 l).trans (e𝒱 l).symm)).trans
        (snd_comp_comp_eq _ _ _ _ (e𝒱 k))
  let φ : Y ⟶ Algebra.blowupScheme (Ideal.span (Set.range x)) :=
    𝒱.glueMorphisms (fun k => 𝒰.f k) hφ
  let ψ : Algebra.blowupScheme (Ideal.span (Set.range x)) ⟶ Y :=
    𝒰.glueMorphisms (fun k => χ k) hψ
  have hφk : ∀ k, 𝒱.f k ≫ φ = 𝒰.f k := fun k => Scheme.Cover.ι_glueMorphisms 𝒱 _ hφ k
  have hψk : ∀ k, 𝒰.f k ≫ ψ = χ k := fun k => Scheme.Cover.ι_glueMorphisms 𝒰 _ hψ k
  have hφψ : φ ≫ ψ = 𝟙 Y := by
    refine Scheme.Cover.hom_ext 𝒱 _ _ fun k => ?_
    exact (comp_comp_eq' _ _ _ _ (hφk k)).trans ((hψk k).trans (Category.comp_id _).symm)
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun k => ?_
    exact (comp_comp_eq' _ _ _ _ (hψk k)).trans ((hφk k).trans (Category.comp_id _).symm)
  have hcomp : φ ≫ Algebra.blowupSchemeToSpec (Ideal.span (Set.range x)) = i ≫ projToSpec 𝒜 := by
    refine Scheme.Cover.hom_ext 𝒱 _ _ fun k => ?_
    exact (comp_comp_eq' _ _ _ _ (hφk k)).trans ((e𝒰 k).trans (e𝒱 k).symm)
  -- The generators outside the charts of the generic point vanish.
  have hspan : Ideal.span (Set.range x) = Ideal.span (Set.range g) := by
    refine le_antisymm (Ideal.span_mono (Set.range_subset_iff.2 fun k => ⟨k.1, rfl⟩))
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    by_cases hj : i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s j)
    · exact Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩
    · have h1 := hg j
      rw [hev0 _ (not_isUnit_mapId_mk (hs k₀) (not_not.1 hj) _ (hs' j)), mul_zero] at h1
      rw [toFunctionField_injective _ (h1.symm.trans (map_zero _).symm)]
      exact zero_mem _
  rw [← hspan]
  exact ⟨hJ, ⟨φ, ψ, hφψ, hψφ⟩, hcomp⟩

/-- **Volume 10, Proposition 6.1.9 of the handbook, affine case (Hartshorne, Theorem II.7.17).**
Let `B` be a domain and let `A = ⊕ 𝒜 n` be a graded `B`-algebra generated over `𝒜 0` by finitely
many elements `s_k` of degree `1`, with `B → 𝒜 0` surjective. Let `Y` be an integral scheme with a
closed immersion `i : Y ⟶ Proj A` such that `f = i ≫ (Proj A ⟶ Spec B)` is an isomorphism over a
nonempty open set `V`. Then there is a nonzero finitely generated ideal `J` of `B` such that `Y` is
isomorphic over `Spec B` to the blowup `Proj (⊕ J^n)` of `Spec B` along `J`. -/
theorem exists_iso_blowupScheme [IsDomain B] {ι : Type*} [Finite ι] (s : ι → A)
    (hs : ∀ k, s k ∈ 𝒜 1) (hgen : Algebra.adjoin (𝒜 0) (Set.range s) = ⊤)
    (h0 : Function.Surjective (algebraMap B (𝒜 0))) {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ Proj 𝒜) [IsClosedImmersion i] (V : (Spec (.of B)).Opens)
    (hV : (V : Set (Spec (.of B))).Nonempty) [IsIso ((i ≫ projToSpec 𝒜) ∣_ V)] :
    ∃ J : Ideal B, J.FG ∧ J ≠ ⊥ ∧ ∃ e : Y ≅ Algebra.blowupScheme J,
      e.hom ≫ Algebra.blowupSchemeToSpec J = i ≫ projToSpec 𝒜 := by
  have hηV := genericPoint_mem_of_isIso_restrict (i ≫ projToSpec 𝒜) V hV
  have : IsIso ((i ≫ projToSpec 𝒜).stalkMap (genericPoint Y)) :=
    Reduction.isIso_stalkMap_of_isIso_restrict (i ≫ projToSpec 𝒜) V (genericPoint Y) hηV
  obtain ⟨k₀, hk₀⟩ : ∃ k, i (genericPoint Y) ∈ Proj.basicOpen 𝒜 (s k) :=
    TopologicalSpace.Opens.mem_iSup.mp
      ((Proj.iSup_basicOpen_eq_top' 𝒜 s (fun k => ⟨1, hs k⟩) hgen).ge
        (Set.mem_univ (i (genericPoint Y))))
  obtain ⟨a, ha, g, hg⟩ := exists_toFunctionField_mul_eq (i ≫ projToSpec 𝒜) (fun j =>
    Y.presheaf.germ (i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k₀)) _ hk₀
      (chartSec 𝒜 i (s k₀) (Away.mk 𝒜 (hs k₀) 1 (s j) (by simpa using hs j))))
  obtain ⟨hJ, e, he⟩ :=
    exists_iso_blowupScheme_of_mul_eq 𝒜 s hs hgen h0 i V hV hk₀ ha g hg
  exact ⟨_, Submodule.fg_span (Set.finite_range g), hJ, e, he⟩


/-- **Volume 10, Proposition 6.1.9 of the handbook, affine case, as a blowup.** In the setting of
`Singularity.ProjectiveBirational.exists_iso_blowupScheme` with `B` Noetherian, the morphism
`f : Y ⟶ Spec B` is the blowup of `Spec B` along the ideal sheaf of a nonzero ideal `J`. -/
theorem exists_isBlowup [IsDomain B] [IsNoetherianRing B] {ι : Type*} [Finite ι] (s : ι → A)
    (hs : ∀ k, s k ∈ 𝒜 1) (hgen : Algebra.adjoin (𝒜 0) (Set.range s) = ⊤)
    (h0 : Function.Surjective (algebraMap B (𝒜 0))) {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ Proj 𝒜) [IsClosedImmersion i] (V : (Spec (.of B)).Opens)
    (hV : (V : Set (Spec (.of B))).Nonempty) [IsIso ((i ≫ projToSpec 𝒜) ∣_ V)] :
    ∃ J : Ideal B, J ≠ ⊥ ∧ IsBlowup (i ≫ projToSpec 𝒜) (Algebra.specIdealSheaf J) := by
  obtain ⟨J, -, hJ, e, he⟩ := exists_iso_blowupScheme 𝒜 s hs hgen h0 i V hV
  refine ⟨J, hJ, ?_⟩
  rw [← he]
  exact (Algebra.isBlowup_blowupSchemeToSpec J).iso_hom_comp e

/-- **Volume 10, Proposition 6.1.9 of the handbook, affine case, as a blowup along a prescribed
ideal.** In the setting of `Singularity.ProjectiveBirational.exists_iso_blowupScheme_of_mul_eq`
with `B` Noetherian, the ideal `J = (g_j)` is nonzero and `f : Y ⟶ Spec B` is the blowup of
`Spec B` along the ideal sheaf of `J`. -/
theorem isBlowup_of_mul_eq [IsDomain B] [IsNoetherianRing B] {ι : Type*} [Finite ι] (s : ι → A)
    (hs : ∀ k, s k ∈ 𝒜 1) (hgen : Algebra.adjoin (𝒜 0) (Set.range s) = ⊤)
    (h0 : Function.Surjective (algebraMap B (𝒜 0))) {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ Proj 𝒜) [IsClosedImmersion i] (V : (Spec (.of B)).Opens)
    (hV : (V : Set (Spec (.of B))).Nonempty) [IsIso ((i ≫ projToSpec 𝒜) ∣_ V)] {k₀ : ι}
    (hk₀ : genericPoint Y ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (s k₀)) {a : B} (ha : a ≠ 0) (g : ι → B)
    (hg : ∀ j, toFunctionField (i ≫ projToSpec 𝒜) a * Y.presheaf.germ _ _ hk₀
      (chartSec 𝒜 i (s k₀) (Away.mk 𝒜 (hs k₀) 1 (s j) (by simpa using hs j))) =
        toFunctionField (i ≫ projToSpec 𝒜) (g j)) :
    Ideal.span (Set.range g) ≠ ⊥ ∧
      IsBlowup (i ≫ projToSpec 𝒜) (Algebra.specIdealSheaf (Ideal.span (Set.range g))) := by
  obtain ⟨hJ, e, he⟩ := exists_iso_blowupScheme_of_mul_eq 𝒜 s hs hgen h0 i V hV hk₀ ha g hg
  refine ⟨hJ, ?_⟩
  rw [← he]
  exact (Algebra.isBlowup_blowupSchemeToSpec _).iso_hom_comp e

end Main

end Singularity.ProjectiveBirational
