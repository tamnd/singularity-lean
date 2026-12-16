/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositeBound
import Singularity.Surface.Blowup.UniversalOpen
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.ENat.BigOperators
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Proposition 6.1.7(1): the charts of a blowup

Let `X` be a locally Noetherian scheme, let `p : X₁ ⟶ X` be the blowup of `X` along the ideal sheaf `J` and let `U = Spec A` be an affine open set of `X`. Choose generators `g_1, ..., g_m` of `J(U)`. The blowup of `U` is covered by the charts `Spec A[J/g_i]` (Volume 4, Lemma 1.1.3). This file checks that these charts have the properties collected in `Singularity.BlowupChartData`, so that Steps 2 and 3 of the proof of Proposition 6.1.7 of Volume 10 apply over `U`.

The properties of the chart `A[I/f]` for `f ∈ I` are:

* `I A[I/f] = f A[I/f]` and `f` is a nonzerodivisor (Volume 4, Lemma 1.1.3, part 3);
* every element of `A[I/f]` is `a / f^n` with `a ∈ I^n` (`Singularity.exists_pow_mul_eq_algebraMap_idealChart`), since `A[I/f]` is generated over `A` by the fractions `a / f` with `a ∈ I`;
* on the chart of `g_l`, the element `u = g_i / g_l` satisfies `g_l u = g_i`, and its basic open set lies in the chart of `g_i`.

The blowup `p` restricted to `p⁻¹ U` is isomorphic over `X` to the blowup `Proj (⊕ J(U)^n)` of `Spec A` (`Singularity.isBlowupOver_blowupScheme`), which moves these properties to `X₁`.

## Main results

* `Singularity.exists_pow_mul_eq_algebraMap_idealChart`: the elements of `A[I/f]` are `a / f^n` with `a ∈ I^n`.
* `Singularity.IsBlowup.exists_blowupChartData_of_span`: the charts of a blowup over an affine open set, for given generators.
* `Singularity.IsBlowup.nonempty_blowupChartData`: the charts of a blowup over an affine open set.
* `Singularity.IsBlowup.exists_comap_compositeIdeal_eq`: Proposition 6.1.7(1), `K_d 𝒪_{X₁} = J^d J'` for `d ≥ d₀`, on a Noetherian scheme.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

section Chart

variable {R : Type*} [CommRing R] {I : Ideal R} {f : R}

/-- Every element `c` of the chart `R[I/f]`, for `f ∈ I`, has the form `a / f^n` with `a ∈ I^n`:
`f^n c = a`. -/
theorem exists_pow_mul_eq_algebraMap_idealChart (hf : f ∈ I) (c : idealChart I f) :
    ∃ n : ℕ, ∃ a ∈ I ^ n,
      algebraMap R (idealChart I f) f ^ n * c = algebraMap R (idealChart I f) a := by
  suffices h : ∀ x ∈ idealChart I f, ∃ n : ℕ, ∃ a ∈ I ^ n,
      algebraMap R (Localization.Away f) f ^ n * x = algebraMap R (Localization.Away f) a by
    obtain ⟨n, a, ha, h⟩ := h c c.2
    exact ⟨n, a, ha, Subtype.ext (by simpa using h)⟩
  intro x hx
  unfold idealChart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨1, a, by rwa [pow_one], ?_⟩
    rw [pow_one, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  | algebraMap r => exact ⟨0, r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨n + m, f ^ m * a + f ^ n * b, Ideal.add_mem _ ?_ ?_, ?_⟩
    · rw [add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf m) ha
    · rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf n) hb
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hx, ← hy]
      ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨n + m, a * b, ?_, ?_⟩
    · rw [pow_add]
      exact Ideal.mul_mem_mul ha hb
    · rw [map_mul, ← hx, ← hy]
      ring

end Chart

variable {X Y : Scheme.{u}}

/-- Let `k : Spec C ⟶ X` be `Spec` of a ring map `f : Γ(X, U) ⟶ C` followed by the open set `U`
of `X`. Then the pull back of sections along `k`, followed by `Γ(Spec C) ≅ C`, is `f`. -/
theorem appLE_ΓSpecIso_hom_of_eq {U : X.Opens} (hU : IsAffineOpen U) {C : CommRingCat.{u}}
    (f : Γ(X, U) ⟶ C) (k : Spec C ⟶ X) (hk : k = Spec.map f ≫ hU.fromSpec) (h : ⊤ ≤ k ⁻¹ᵁ U) :
    k.appLE U ⊤ h ≫ (Scheme.ΓSpecIso C).hom = f := by
  subst hk
  have h1 : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have h2 : (⊤ : (Spec C).Opens) ≤ Spec.map f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ h1 h2]
  have k1 : hU.fromSpec.appLE U ⊤ h1 = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, U)).hom, Iso.hom_inv_id, Scheme.Hom.appLE,
      ← Category.assoc, IsAffineOpen.ΓSpecIso_hom_fromSpec_app, ← Functor.map_comp]
    exact (congrArg (Spec Γ(X, U)).presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
      ((Spec Γ(X, U)).presheaf.map_id _)
  have k2 : (Spec.map f).appLE ⊤ ⊤ h2 = (Spec.map f).appTop := (Spec.map f).appLE_eq_app (U := ⊤)
  rw [k1, k2, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- Transport of the chart properties along a ring isomorphism. -/
theorem map_eq_span_of_ringEquiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (ρ : A →+* B) (σ : A →+* C) (ψ : B ≃+* C) (hψ : ∀ a, ψ (ρ a) = σ a) {I : Ideal A} {x : A}
    (h : I.map σ = Ideal.span {σ x}) : I.map ρ = Ideal.span {ρ x} := by
  have hρ : ρ = (ψ.symm : C →+* B).comp σ := RingHom.ext fun a => by
    rw [RingHom.comp_apply, ← hψ]
    exact (ψ.symm_apply_apply _).symm
  rw [hρ, ← Ideal.map_map, h, Ideal.map_span, Set.image_singleton]
  rfl

variable [IsLocallyNoetherian X] {p : Y ⟶ X} {J : X.IdealSheafData}

/-- Proposition 6.1.7 of Volume 10, the charts. Let `X` be locally Noetherian and let `p` be the
blowup of `X` along `J`. Over each affine open set `U` of `X`, the charts `Spec Γ(X, U)[J/g_i]`
of `p⁻¹ U`, for generators `g_i` of `J(U)`, have the properties of
`Singularity.BlowupChartData`. Here the generators may be any finite set `s` spanning `J(U)`. -/
theorem IsBlowup.exists_blowupChartData_of_span (hp : IsBlowup p J) (U : X.affineOpens)
    (s : Finset Γ(X, U)) (hs : Ideal.span (s : Set Γ(X, U)) = J.ideal U) :
    ∃ C : BlowupChartData p J U, ∀ i, C.g i ∈ s := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have hU : IsAffineOpen U.1 := U.2
  have hB : IsBlowupOver (Algebra.blowupSchemeToSpec (J.ideal U) ≫ hU.fromSpec) J U.1 :=
    isBlowupOver_blowupScheme J hU
  obtain ⟨e, he⟩ := (hp.restrict U.1).exists_iso hB
  have hg : ∀ i : s, (i : Γ(X, U)) ∈ (J.ideal U) := fun i => hs ▸ Ideal.subset_span i.2
  let φ : ∀ i : s, Spec (CommRingCat.of (idealChart (J.ideal U) i)) ⟶ Y := fun i =>
    Algebra.blowupSchemeChartι (hg i) ≫ e.inv ≫ (p ⁻¹ᵁ U.1).ι
  let V : s → Y.affineOpens := fun i =>
    ⟨φ i ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion (φ i)⟩
  have hmemV : ∀ i y, y ∈ (V i).1 ↔ ∃ P, φ i P = y := fun i y => by
    change y ∈ φ i ''ᵁ ⊤ ↔ _
    rw [Scheme.Hom.image_top_eq_opensRange]
    rfl
  have hφp : ∀ i, φ i ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (idealChart (J.ideal U) i))) ≫ hU.fromSpec :=
    fun i => by
      simp only [φ, Category.assoc]
      rw [← he, Iso.inv_hom_id_assoc, ← Category.assoc, Algebra.blowupSchemeChartι_toSpec]
  have hle : ∀ i, (V i).1 ≤ p ⁻¹ᵁ U.1 := fun i y hy => by
    obtain ⟨P, rfl⟩ := (hmemV i y).mp hy
    change (φ i ≫ p) P ∈ U.1
    rw [hφp]
    exact hU.range_fromSpec.subset ⟨_, rfl⟩
  -- The ring isomorphism `Γ(X₁, V_i) ≅ Γ(X, U)[J/g_i]`.
  let ψ : ∀ i, Γ(Y, (V i).1) ≃+* idealChart (J.ideal U) i := fun i =>
    ((φ i).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  have hψ : ∀ i a, ψ i ((p.appLE U (V i) (hle i)).hom a) = algebraMap Γ(X, U) (idealChart (J.ideal U) i) a :=
    fun i a => by
      have key : p.appLE U (V i) (hle i) ≫ ((φ i).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).hom =
          CommRingCat.ofHom (algebraMap Γ(X, U) (idealChart (J.ideal U) i)) := by
        rw [Iso.trans_hom, Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE_assoc]
        exact appLE_ΓSpecIso_hom_of_eq hU _ _ (hφp i) _
      exact congrArg (fun k => k.hom a) key
  have hs' : Ideal.span (Set.range fun z : s => (z : Γ(X, U))) = (J.ideal U) := by
    rw [show Set.range (fun z : s => (z : Γ(X, U))) = (s : Set Γ(X, U)) from
      Subtype.range_coe]
    exact hs
  refine ⟨{
    ι := s
    finite := inferInstance
    V := V
    le_preimage := hle
    cover := fun y hy => ?_
    g := fun i => i
    g_mem := hg
    span_g := hs'
    map_eq_span := fun i => map_eq_span_of_ringEquiv _ _ (ψ i) (hψ i)
      (map_idealChart_eq_span (hg i))
    mem_nonZeroDivisors := fun i => ?_
    exists_pow_mul_eq := fun i c => ?_
    overlap := fun i l => ?_
    chartEquiv := ψ
    chartEquiv_appLE := hψ }, fun i => i.2⟩
  · -- The charts cover `p⁻¹ U`.
    have hy' : y ∈ Set.range (p ⁻¹ᵁ U.1).ι := by
      rw [Scheme.Opens.range_ι]
      exact hy
    obtain ⟨y', rfl⟩ := hy'
    obtain ⟨i, hi, hmem⟩ := Algebra.exists_mem_blowupSchemeChartOpen _ hs' (e.hom y')
    obtain ⟨P, hP⟩ := Algebra.exists_blowupSchemeChartι_eq_of_mem hi hmem
    refine ⟨i, (hmemV i _).mpr ⟨P, ?_⟩⟩
    have he' : e.inv (e.hom y') = y' := by
      change (e.hom ≫ e.inv) y' = y'
      rw [e.hom_inv_id]
      rfl
    change (p ⁻¹ᵁ U.1).ι (e.inv (Algebra.blowupSchemeChartι (hg i) P)) = _
    rw [hP, he']
  · -- `ρ_i(g_i)` is a nonzerodivisor.
    rw [mem_nonZeroDivisors_iff_left]
    intro z hz
    have h1 : algebraMap Γ(X, U) (idealChart (J.ideal U) i) i * ψ i z = 0 := by
      rw [← hψ, ← map_mul, hz, map_zero]
    have h2 := mem_nonZeroDivisors_iff_left.mp
      (algebraMap_mem_nonZeroDivisors_idealChart (J.ideal U) (i : Γ(X, U))) _ h1
    exact (ψ i).injective (h2.trans (map_zero _).symm)
  · -- Every section on `V_i` is `a / g_i^n` with `a ∈ J(U)^n`.
    obtain ⟨n, a, ha, h⟩ := exists_pow_mul_eq_algebraMap_idealChart (hg i) (ψ i c)
    refine ⟨n, a, ha, (ψ i).injective ?_⟩
    rw [map_mul, map_pow, hψ, hψ, h]
  · -- The element `u = g_i / g_l` on the chart `V_l`.
    let d := Algebra.idealChartDiv (hg i) (l : Γ(X, U))
    refine ⟨(ψ l).symm d, ?_, ?_⟩
    · apply (ψ l).injective
      rw [map_mul, hψ, hψ, RingEquiv.apply_symm_apply,
        ← Algebra.algebraMap_eq_mul_idealChartDiv]
    · have hu : Y.basicOpen ((ψ l).symm d) =
          φ l ''ᵁ (Spec (CommRingCat.of (idealChart (J.ideal U) l))).basicOpen
            ((Scheme.ΓSpecIso (CommRingCat.of (idealChart (J.ideal U) l))).inv d) :=
        (Scheme.image_basicOpen (φ l) _).symm
      intro y hy
      rw [hu] at hy
      obtain ⟨P, hP, rfl⟩ := hy
      rw [basicOpen_eq_of_affine] at hP
      have h1 : Algebra.blowupSchemeChartι (hg l) P ∈ Algebra.blowupSchemeChartOpen (hg i) :=
        (Algebra.blowupSchemeChartι_mem_chartOpen_iff (hg i) (hg l) P).mpr hP
      obtain ⟨Q, hQ⟩ := Algebra.exists_blowupSchemeChartι_eq_of_mem (hg i) h1
      refine (hmemV i _).mpr ⟨Q, ?_⟩
      change (p ⁻¹ᵁ U.1).ι (e.inv (Algebra.blowupSchemeChartι (hg i) Q)) =
        (p ⁻¹ᵁ U.1).ι (e.inv (Algebra.blowupSchemeChartι (hg l) P))
      rw [hQ]

/-- Proposition 6.1.7 of Volume 10, the charts. Let `X` be locally Noetherian and let `p` be the blowup of `X` along `J`. Over each affine open set `U` of `X` there are charts with the properties of `Singularity.BlowupChartData`, for any finite set of generators of `J(U)`. -/
theorem IsBlowup.nonempty_blowupChartData (hp : IsBlowup p J) (U : X.affineOpens) :
    Nonempty (BlowupChartData p J U) := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (J.ideal U) : (J.ideal U).FG)
  exact ⟨(hp.exists_blowupChartData_of_span U s hs).choose⟩

/-- Proposition 6.1.7(1) of Volume 10. Let `X` be a Noetherian scheme, let `p : X₁ ⟶ X` be the
blowup of `X` along `J` and let `J'` be an ideal sheaf on `X₁`. Then there is `d₀` such that
`K_d 𝒪_{X₁} = J^d J'` for all `d ≥ d₀`. -/
theorem IsBlowup.exists_comap_compositeIdeal_eq [CompactSpace X] (hp : IsBlowup p J)
    (J' : Y.IdealSheafData) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (compositeIdeal p J J' d).comap p = J.comap p ^ d * J' := by
  have := hp.isProper
  have := hp.locallyNoetherian
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.isOpen) fun x _ => by
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
        ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨U, hU⟩
  let C : ∀ U : X.affineOpens, BlowupChartData p J U := fun U =>
    (hp.nonempty_blowupChartData U).some
  choose d₀ hd₀ using fun U => (C U).exists_le_comap_compositeIdeal J'
    fun i => IsLocallyNoetherian.component_noetherian ((C U).V i)
  refine ⟨∑ U ∈ t, d₀ U, fun d hd => le_antisymm (comap_compositeIdeal_le p J J' d) ?_⟩
  refine le_of_iSup_eq_top (fun j : Σ U : t, (C U).ι => (C j.1).V j.2) ?_ fun ⟨U, i⟩ => ?_
  · refine eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ?_
    obtain ⟨U, hU, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (p y)))
    obtain ⟨i, hi⟩ := (C U).cover y hy
    exact ⟨⟨⟨U, hU⟩, i⟩, hi⟩
  · exact hd₀ U d ((Finset.single_le_sum (fun V _ => Nat.zero_le (d₀ V)) U.2).trans hd) i

end Singularity
