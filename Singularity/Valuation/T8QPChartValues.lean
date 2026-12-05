/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GradedAwayGenerators
import Singularity.Statements.PrincipalizationQP
import Singularity.Valuation.T8BridgeScheme
import Singularity.Valuation.T8Compactness
import Singularity.Valuation.T8SchemeCharts

/-!
# The values in `K` of the charts of `Proj`

This file is a part of the Lean work on Target T8. It is the second part of step B6 of the plan for the projective bridge (milestone S16, issue #686). Let `W` be an integral scheme with function field `K`, and let `i : W ⟶ Proj A` be a map that is surjective on the stalks (for example an immersion) over a field `k`, where `A = ⊕ 𝒜 n` is a graded `k`-algebra of finite type. The file shows that the local rings of `W`, as subrings of `K`, are the local rings of the charts `k[T' / t]` of the projective closure of `Spec k[T']` for one finite set `T' ⊆ K` with `1 ∈ T'`.

## Main results

* `pointValue`: the map `A_(P) → K` of a point `w` of `W`, with `P` the prime of `i w`. Its range is the local ring of `W` at `w` (`range_pointValue`).
* `pointValue_mapId`: on a chart `D₊(f)` that contains `i w`, this map is the value of the sections of `D₊(f)`. Thus it does not depend on `w` (`pointValue_mapId_eq`).
* `pointValue_algebraMap`: the values are compatible with `k`, if `i` is a map over `k`.
* `exists_finset_localRings`: there is a finite set `T' ⊆ K` with `1 ∈ T'` such that for each point `w` there is a nonzero `t ∈ T'` whose chart `k[T' / t]` is in the local ring `L` of `W` at `w`, and each element of `L` is a fraction `a / b` with `a, b ∈ k[T' / t]` and `b` a unit of `L`.

## The choices

The plan asked for a lemma of Veronese type. It is replaced by the finite data of `Singularity.Algebra.GradedAway`: a cover of `Proj A` by sets `D₊(f)` with `f` in one degree `m`, and a finite set `Q` of elements of one degree `B m` such that the fractions `q / f ^ B` generate each `A_(f)`. Fix one `s₀` with `i η ∈ D₊(s₀)`, for the generic point `η`. The set `T'` is the set of the values of `q / s₀ ^ B` for `q ∈ Q`. The chart of `t = f ^ B / s₀ ^ B` is then the image of `A_(f)` in `K`, since `q / f ^ B = (q / s₀ ^ B) / (f ^ B / s₀ ^ B)`.

The compatibility with `k` comes from the identity `Spec(ψ) ≫ awayι f = genericMap ≫ i` of maps `Spec K ⟶ Proj A`, where `ψ` is the value map of `A_(f)`.

## References

* [EGA II] A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), Section 2.
* The handbook, Volume 9, Section 12.7.
-/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

namespace Singularity.T8QPChartValues

open T8TraceIdeal T8BridgeScheme T8SchemeCharts T8Compactness Algebra.GradedAway

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {A : Type u} [CommRing A] [Algebra k A] {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]

/-- The prime of a point of the scheme `Proj A` is a prime ideal. Mathlib states this instance for the points of `ProjectiveSpectrum`, and instance search does not see it for the points of the scheme. -/
instance isPrime_proj (x : Proj 𝒜) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-! ### The charts of `Proj` -/

section Proj

/-- A point of `D₊(f)` gives the inclusion of the powers of `f` in the complement of its prime. -/
theorem powers_le_of_mem_basicOpen {x : Proj 𝒜} {f : A} (hx : x ∈ Proj.basicOpen 𝒜 f) :
    Submonoid.powers f ≤ x.asHomogeneousIdeal.toIdeal.primeCompl :=
  Submonoid.powers_le.mpr hx

/-- The germ at `x` of the section of `D₊(f)` of an element of `A_(f)` is its image in `A_(P)`. -/
theorem germ_awayToSection {f : A} {x : Proj 𝒜} (hx : x ∈ Proj.basicOpen 𝒜 f) (a : Away 𝒜 f) :
    (Proj 𝒜).presheaf.germ _ x hx (Proj.awayToSection 𝒜 f a) =
      (Proj.stalkIso 𝒜 x).inv (mapId 𝒜 (powers_le_of_mem_basicOpen hx) a) :=
  congrArg (fun φ => φ.hom a) (ProjectiveSpectrum.Proj.awayToSection_germ (𝒜 := 𝒜) f x hx)

/-- The map `Spec Γ(D₊(f)) ⟶ Proj A` of the affine open set `D₊(f)` is the map `awayι` after the isomorphism `A_(f) ≅ Γ(D₊(f))`. -/
theorem specMap_awayToSection_awayι {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f hf hm =
      (Proj.isAffineOpen_basicOpen 𝒜 f hf hm).fromSpec := by
  rw [← IsAffineOpen.isoSpec_inv_ι, Proj.awayι, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Iso.eq_inv_comp, IsAffineOpen.isoSpec_hom, Proj.basicOpenIsoSpec_hom]
  rfl

end Proj

/-! ### The values of the points -/

section Values

variable {W : Scheme.{u}} [IsIntegral W] (eW : W.functionField ≃+* K) (i : W ⟶ Proj 𝒜)

/-- The value map `A_(P) → K` of a point `w` of `W`, where `P` is the prime of `i w`: the stalk map of `i` at `w`, followed by the value map of the stalk of `W` at `w`. -/
noncomputable def pointValue (w : W) : AtPrime 𝒜 (i w).asHomogeneousIdeal.toIdeal →+* K :=
  (stalkValue eW w).comp ((i.stalkMap w).hom.comp (Proj.stalkIso 𝒜 (i w)).inv.hom)

omit [Algebra k K] in
/-- The values of a point are in the local ring of `W` at this point. -/
theorem pointValue_mem_range (w : W) (y : AtPrime 𝒜 (i w).asHomogeneousIdeal.toIdeal) :
    pointValue eW i w y ∈ Set.range (stalkValue eW w) :=
  ⟨_, rfl⟩

omit [Algebra k K] in
/-- **The values of a point give the local ring.** If `i` is surjective on the stalks, then the range of the value map of `w` is the local ring of `W` at `w`. -/
theorem range_pointValue [SurjectiveOnStalks i] (w : W) :
    Set.range (pointValue eW i w) = Set.range (stalkValue eW w) := by
  refine (Set.range_subset_iff.mpr (pointValue_mem_range eW i w)).antisymm ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, rfl⟩ := i.stalkMap_surjective w s
  refine ⟨(Proj.stalkIso 𝒜 (i w)).hom t, ?_⟩
  change stalkValue eW w (i.stalkMap w ((Proj.stalkIso 𝒜 (i w)).inv
    ((Proj.stalkIso 𝒜 (i w)).hom t))) = _
  rw [Iso.hom_inv_id_apply]

omit [Algebra k K] in
/-- **The values on a chart.** If `i w ∈ D₊(f)`, then the value of the image in `A_(P)` of an element `a` of `A_(f)` is the value of the section of `a` over `i⁻¹ D₊(f)`. -/
theorem pointValue_mapId (w : W) {f : A} (hw : i w ∈ Proj.basicOpen 𝒜 f) (a : Away 𝒜 f) :
    pointValue eW i w (mapId 𝒜 (powers_le_of_mem_basicOpen hw) a) =
      sectionValue eW (i ⁻¹ᵁ Proj.basicOpen 𝒜 f)
        (genericPoint_mem (show w ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 f from hw))
        (i.app _ (Proj.awayToSection 𝒜 f a)) := by
  have h₁ := congrArg (fun z => stalkValue eW w (i.stalkMap w z)) (germ_awayToSection hw a)
  have h₂ := congrArg (stalkValue eW w)
    (Scheme.Hom.germ_stalkMap_apply i _ w hw (Proj.awayToSection 𝒜 f a))
  have h₃ := RingHom.congr_fun
    (stalkValue_germ eW _ (show w ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 f from hw))
    (i.app _ (Proj.awayToSection 𝒜 f a))
  exact h₁.symm.trans (h₂.trans h₃)

/-- The generic point of `W` is in `i⁻¹ D₊(f)` if some point is. -/
theorem mem_basicOpen_genericPoint {w : W} {f : A} (hw : i w ∈ Proj.basicOpen 𝒜 f) :
    i (genericPoint W) ∈ Proj.basicOpen 𝒜 f :=
  genericPoint_mem (show w ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 f from hw)

omit [Algebra k K] in
/-- The values on a chart do not depend on the point. -/
theorem pointValue_mapId_eq {w w' : W} {f : A} (hw : i w ∈ Proj.basicOpen 𝒜 f)
    (hw' : i w' ∈ Proj.basicOpen 𝒜 f) (a : Away 𝒜 f) :
    pointValue eW i w (mapId 𝒜 (powers_le_of_mem_basicOpen hw) a) =
      pointValue eW i w' (mapId 𝒜 (powers_le_of_mem_basicOpen hw') a) := by
  rw [pointValue_mapId eW i w hw, pointValue_mapId eW i w' hw']

variable {eW i}

/-- **The values are compatible with `k`.** Let `i` be a map over `k` that is compatible with `eW`, and let `f ∈ 𝒜 m` with `m > 0` and `i η ∈ D₊(f)`, for the generic point `η`. Then the value of the image of `c ∈ k` in `A_(f)` is `algebraMap k K c`. The proof compares the maps `Spec K ⟶ Spec k` through `Spec A_(f)` and through `W`. -/
theorem pointValue_algebraMap (hk : IsCompatible (i ≫ projStructureMap k 𝒜) eW) {f : A} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hη : i (genericPoint W) ∈ Proj.basicOpen 𝒜 f) (c : k) :
    pointValue eW i (genericPoint W) (mapId 𝒜 (powers_le_of_mem_basicOpen hη)
      (fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) c))) = algebraMap k K c := by
  set Φ : Away 𝒜 f →+* K :=
    (pointValue eW i (genericPoint W)).comp (mapId 𝒜 (powers_le_of_mem_basicOpen hη))
  have hΦ : CommRingCat.ofHom Φ = Proj.awayToSection 𝒜 f ≫
      (Proj 𝒜).presheaf.germ _ (i (genericPoint W)) hη ≫ i.stalkMap (genericPoint W) ≫
        CommRingCat.ofHom eW.toRingHom := by
    ext a
    change pointValue eW i (genericPoint W) _ =
      eW (i.stalkMap (genericPoint W) ((Proj 𝒜).presheaf.germ _ (i (genericPoint W)) hη
        (Proj.awayToSection 𝒜 f a)))
    rw [germ_awayToSection, ← stalkValue_genericPoint eW]
    rfl
  have key : Spec.map (CommRingCat.ofHom Φ) ≫ Proj.awayι 𝒜 f hf hm = genericMap eW ≫ i := by
    rw [hΦ, genericMap, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk i,
      ← (Proj.isAffineOpen_basicOpen 𝒜 f hf hm).fromSpecStalk_eq_fromSpecStalk hη,
      IsAffineOpen.fromSpecStalk, ← specMap_awayToSection_awayι hf hm]
    simp only [Spec.map_comp, Category.assoc]
    rw [show Spec.map (i.stalkMap (genericPoint W) ≫ CommRingCat.ofHom eW.toRingHom) =
        Spec.map (CommRingCat.ofHom eW.toRingHom) ≫ Spec.map (i.stalkMap (genericPoint W)) from
      Spec.map_comp _ _, Category.assoc]
  have h₂ : Spec.map (CommRingCat.ofHom
      ((Φ.comp (fromZeroRingHom 𝒜 _)).comp (algebraMap k (𝒜 0)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← genericMap_comp hk, ← Category.assoc, ← key, Category.assoc, projStructureMap,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  exact congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of K => φ.hom c)
    (Spec.map_injective h₂)

end Values

/-! ### The local rings of `W` -/

section LocalRings

variable {W : Scheme.{u}} [IsIntegral W] {eW : W.functionField ≃+* K} {i : W ⟶ Proj 𝒜}

omit [Algebra k K] in
/-- The inverse of the value of a unit is a value. -/
theorem inv_pointValue_mem_range (w : W) {y : AtPrime 𝒜 (i w).asHomogeneousIdeal.toIdeal}
    (hy : IsUnit y) : (pointValue eW i w y)⁻¹ ∈ Set.range (stalkValue eW w) := by
  obtain ⟨u, rfl⟩ := hy
  rw [inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])]
  exact pointValue_mem_range eW i w _

/-- **The local rings of a scheme over `Proj`.** Let `i : W ⟶ Proj A` be surjective on the stalks and compatible with `k`, with `A` of finite type over `k`. Then there is a finite set `T' ⊆ K` with `1 ∈ T'` such that for each point `w` of `W` there is `t ∈ T'` with `t ≠ 0` with the two properties:
* the chart `k[T' / t]` is in the local ring `L` of `W` at `w`;
* each element of `L` is a fraction `a / b` with `a, b ∈ k[T' / t]`, `b ≠ 0` and `b⁻¹ ∈ L`.

So `L` is a localization of the chart `k[T' / t]`. -/
theorem exists_finset_localRings [Algebra.FiniteType k A] [SurjectiveOnStalks i]
    (hk : IsCompatible (i ≫ projStructureMap k 𝒜) eW) :
    ∃ T' : Finset K, (1 : K) ∈ T' ∧ ∀ w : W, ∃ t ∈ T', t ≠ 0 ∧
      (projectiveChart k T' t : Set K) ⊆ Set.range (stalkValue eW w) ∧
      ∀ z ∈ Set.range (stalkValue eW w), ∃ a ∈ projectiveChart k T' t,
        ∃ b ∈ projectiveChart k T' t, b ≠ 0 ∧ b⁻¹ ∈ Set.range (stalkValue eW w) ∧ z = a / b := by
  classical
  obtain ⟨m, hm, S, hS, hcov⟩ := exists_finset_cover 𝒜
  obtain ⟨B, Q, hQ, hSQ, hgen⟩ := exists_away_generators (k := k) (𝒜 := 𝒜) hS
  obtain ⟨s₀, hs₀, hη₀⟩ := hcov (i (genericPoint W))
  have hη₀' : i (genericPoint W) ∈ Proj.basicOpen 𝒜 s₀ := hη₀
  let v : Q → K := fun q => pointValue eW i (genericPoint W)
    (mapId 𝒜 (powers_le_of_mem_basicOpen hη₀') (Away.mk 𝒜 (hS s₀ hs₀) B q (hQ q q.2)))
  refine ⟨Q.attach.image v, ?_, fun w => ?_⟩
  · refine Finset.mem_image.mpr ⟨⟨s₀ ^ B, hSQ s₀ hs₀⟩, Finset.mem_attach _ _, ?_⟩
    simp only [v, away_mk_pow_self, map_one]
  obtain ⟨f, hf, hw⟩ := hcov (i w)
  have hw' : i w ∈ Proj.basicOpen 𝒜 f := hw
  have hηf := mem_basicOpen_genericPoint i hw'
  set Ψ : Away 𝒜 f →+* K :=
    (pointValue eW i (genericPoint W)).comp (mapId 𝒜 (powers_le_of_mem_basicOpen hηf))
  have hΨw : ∀ a, Ψ a = pointValue eW i w (mapId 𝒜 (powers_le_of_mem_basicOpen hw') a) :=
    fun a => pointValue_mapId_eq eW i hηf hw' a
  set t := v ⟨f ^ B, hSQ f hf⟩
  have hunit : IsUnit (mapId 𝒜 (powers_le_of_mem_basicOpen hη₀')
      (Away.mk 𝒜 (hS s₀ hs₀) B (f ^ B) (hQ _ (hSQ f hf)))) :=
    isUnit_mapId_away_mk_pow (hS s₀ hs₀) hηf _ B _
  have ht0 : t ≠ 0 := (hunit.map (pointValue eW i (genericPoint W))).ne_zero
  -- The change of chart: `v q = Ψ (q / f ^ B) * t`.
  have hv : ∀ q : Q, v q / t = Ψ (Away.mk 𝒜 (hS f hf) B q (hQ q q.2)) := by
    intro q
    rw [div_eq_iff ht0]
    simp only [v, t, Ψ, RingHom.comp_apply]
    rw [← map_mul, ← mapId_away_mk_eq_mul (hS f hf) (hS s₀ hs₀)]
  -- The values of `Ψ` are compatible with `k`.
  have hk' : ∀ c : k, Ψ (fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) c)) = algebraMap k K c :=
    pointValue_algebraMap hk (hS f hf) hm hηf
  -- The chart `k[T' / t]` is the image of `A_(f)`.
  have hchart : (projectiveChart k (Q.attach.image v) t : Set K) = Set.range Ψ := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · replace hz : z ∈ Algebra.adjoin k ((fun x => x / t) '' ((Q.attach.image v : Finset K) :
          Set K)) := hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact ⟨_, (hv q).symm⟩
      | algebraMap c => exact ⟨_, hk' c⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add Ψ a b⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a * b, map_mul Ψ a b⟩
    · rintro _ ⟨a, rfl⟩
      refine Algebra.adjoin_mono ?_ (hgen f hf K Ψ hk' a)
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨v ⟨q, hq⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        hv ⟨q, hq⟩⟩
  have hsub : (projectiveChart k (Q.attach.image v) t : Set K) ⊆
      Set.range (stalkValue eW w) := by
    rw [hchart]
    rintro _ ⟨a, rfl⟩
    rw [hΨw]
    exact pointValue_mem_range eW i w _
  refine ⟨t, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ht0, hsub, ?_⟩
  intro z hz
  rw [← range_pointValue eW i w] at hz
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨a, b, hb, hab⟩ := exists_mul_mapId_eq (hS f hf) hm (powers_le_of_mem_basicOpen hw') y
  have hbmem : Ψ b ∈ projectiveChart k (Q.attach.image v) t := by
    rw [← SetLike.mem_coe, hchart]
    exact ⟨b, rfl⟩
  have hamem : Ψ a ∈ projectiveChart k (Q.attach.image v) t := by
    rw [← SetLike.mem_coe, hchart]
    exact ⟨a, rfl⟩
  have hb0 : Ψ b ≠ 0 := by
    rw [hΨw]
    exact (hb.map (pointValue eW i w)).ne_zero
  refine ⟨Ψ a, hamem, Ψ b, hbmem, hb0, ?_, ?_⟩
  · rw [hΨw]
    exact inv_pointValue_mem_range w hb
  · rw [eq_div_iff hb0, hΨw, hΨw, ← map_mul, hab]

end LocalRings

end Singularity.T8QPChartValues
