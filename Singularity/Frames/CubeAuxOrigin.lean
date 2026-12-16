/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Control.LogChartPolynomialOrigin
import Singularity.Frames.CubeAuxChart
import Singularity.Frames.CubeGaussRestrict

/-!
# The chart at the origin over the lift of a Gauss point

Let `q : X_T ⟶ X_S` be a map of cube frames, `Y` the base change along `q` of a normalized blowup `Y₀` of `X_S`, and `ρ'` log radii on `T` that are `ρ` on `S`. The lift to `Y` of `γ(w, ρ')` has a centre `y` over the centre `y₀` of the lift of `γ(w, ρ)`, and every `t_u`, `u ∈ T \ S`, vanishes at `y`. So a log chart of `Y₀` at `y₀` gives the chart at the origin of `Y` at `y` (`LogChart.originChart`, item 7d.3 of Statement P): its monoid is `ℕ^(T \ S) × Q`, and a `p`-basis at `y₀` is one at `y`, since a polynomial is its constant term modulo the `t_u`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Singularity

section Residue

variable {R : Type*} [CommRing R] [IsLocalRing R] {n : Type*} {R' : Type*} [CommRing R']
  [IsLocalRing R'] [Algebra (MvPolynomial n R) R'] {𝔓 : Ideal (MvPolynomial n R)} [𝔓.IsPrime]
  [IsLocalization.AtPrime R' 𝔓]

/-- **The residue field of the origin.** Let `R'` be the localization of `R[X_v : v ∈ n]` at a prime `𝔓` that contains the `X_v` and lies over the maximal ideal of `R`. Then every element of the residue field of `R'` is the residue of an element of `R`: a polynomial is congruent to its constant term modulo `𝔓`. -/
theorem residue_surjective_of_isLocalization_mvPolynomial (hX : ∀ v, MvPolynomial.X v ∈ 𝔓)
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C x ∈ 𝔓) :
    Function.Surjective fun x : R =>
      residue R' (algebraMap (MvPolynomial n R) R' (MvPolynomial.C x)) := by
  have hsub (f : MvPolynomial n R) : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ 𝔓 :=
    Ideal.span_le.2 (by rintro _ ⟨v, rfl⟩; exact hX v) (LogChart.sub_C_constantCoeff_mem_span_X f)
  have hc (f : MvPolynomial n R) : residue R' (algebraMap _ R' f) = residue R'
      (algebraMap (MvPolynomial n R) R' (MvPolynomial.C (MvPolynomial.constantCoeff f))) := by
    refine Ideal.Quotient.eq.2 ?_
    rw [← map_sub, ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔓 R']
    exact Ideal.mem_map_of_mem _ (hsub f)
  intro y
  obtain ⟨y, rfl⟩ := residue_surjective y
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl y
  obtain ⟨u, hu⟩ : IsUnit (MvPolynomial.constantCoeff (s : MvPolynomial n R)) := by
    by_contra h
    exact s.2 (by simpa using 𝔓.add_mem (hsub s) (h𝔪 _ ((mem_maximalIdeal _).2 h)))
  have hs : residue R' (algebraMap (MvPolynomial n R) R' s) ≠ 0 :=
    ((IsLocalization.map_units R' s).map (residue R')).ne_zero
  refine ⟨MvPolynomial.constantCoeff f * ↑u⁻¹, mul_right_cancel₀ hs ?_⟩
  calc _ = residue R' (algebraMap _ R' (MvPolynomial.C (MvPolynomial.constantCoeff f * ↑u⁻¹ *
        MvPolynomial.constantCoeff (s : MvPolynomial n R)))) := by
          rw [hc (s : MvPolynomial n R), map_mul MvPolynomial.C, map_mul, map_mul]
    _ = residue R' (algebraMap _ R' f) := by rw [← hu, mul_assoc, Units.inv_mul, mul_one, hc f]
    _ = _ := by rw [← map_mul, IsLocalization.mk'_spec]

end Residue

open Classical in
/-- **The chart at the origin of a base change of an affine space.** In the setting of `exists_logChart_stalk_of_isPullback_equiv`, suppose that every `a^* t_v` vanishes at `w`. Then the local ring of `W` at `w` has a log chart `C'` for `P'` with the monoid `ℕ^n × Q` and the coordinates `Fin r ⊕ n`, `Q` the monoid of `C`, whose monomial at `(b, c)` is `e^c ∏_v (a^* t_v)^(b_v)`. It has no parameters if `C` has none, its standard basis vectors lie in its monoid if those of `C` do, and an absolute `p`-basis of the residue field at `p w` maps to one of the residue field at `w`. -/
theorem exists_originChart_stalk_of_isPullback {n : Type u} [Fintype n] {W V Z : Scheme.{u}}
    {a : W ⟶ 𝔸(n; Z)} {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) (w : W)
    [IsNoetherianRing (V.presheaf.stalk (p w))] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (V.presheaf.stalk (p w))] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (V.presheaf.stalk (p w))} (C : LogChart _ P) (P' : Ideal (W.presheaf.stalk w))
    (hP' : P'.radical = (P.map (p.stalkMap w).hom *
      Ideal.span {∏ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v))}).radical)
    (hX : ∀ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) ∈
      maximalIdeal (W.presheaf.stalk w)) :
    ∃ (C' : LogChart (W.presheaf.stalk w) P') (ψ : C'.monoid ≃+ (n →₀ ℕ) × C.monoid)
      (eR : Fin C.rank ⊕ n ≃ Fin C'.rank),
      (∀ c x, ((ψ.symm (c, x) : Fin C'.rank → ℤ) ∘ eR) =
        Sum.elim (x : Fin C.rank → ℤ) fun v => (c v : ℤ)) ∧
      (∀ x, C'.mono x = (p.stalkMap w).hom (C.mono (ψ x).2) *
        ∏ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) ^ (ψ x).1 v) ∧
      (C.dim = 0 → C'.dim = 0) ∧
      ((∀ i, (Pi.single i 1 : Fin C.rank → ℤ) ∈ C.monoid) →
        ∀ j, (Pi.single j 1 : Fin C'.rank → ℤ) ∈ C'.monoid) ∧
      ∀ {ℓ s : ℕ} (b : Fin s → V.presheaf.stalk (p w)),
        (∃ _ : ExpChar (ResidueField (V.presheaf.stalk (p w))) ℓ,
          IsAbsolutePBasis ℓ fun m => residue _ (b m)) →
        ∃ _ : ExpChar (ResidueField (W.presheaf.stalk w)) ℓ,
          IsAbsolutePBasis ℓ fun m => residue _ ((p.stalkMap w).hom (b m)) := by
  let := (pullbackStalkHom a p w).toAlgebra
  have := isLocalization_stalk_of_isPullback h w
  have hX' (v : n) : MvPolynomial.X v ∈ (maximalIdeal _).comap (pullbackStalkHom a p w) := by
    rw [Ideal.mem_comap, pullbackStalkHom_X]; exact hX v
  have h𝔪 (x) (hx : x ∈ maximalIdeal _) :
      MvPolynomial.C x ∈ (maximalIdeal _).comap (pullbackStalkHom a p w) := by
    rw [Ideal.mem_comap, pullbackStalkHom_C]; exact map_nonunit _ x hx
  have h1 : (algebraMap (MvPolynomial n _) (W.presheaf.stalk w)).comp MvPolynomial.C =
      (p.stalkMap w).hom :=
    RingHom.ext fun x => pullbackStalkHom_C a p w x
  have hP'' : P'.radical = (P.map ((algebraMap (MvPolynomial n (V.presheaf.stalk (p w)))
      (W.presheaf.stalk w)).comp MvPolynomial.C) * Ideal.span {(algebraMap (MvPolynomial n
        (V.presheaf.stalk (p w))) (W.presheaf.stalk w) (∏ v, MvPolynomial.X v))}).radical := by
    rw [h1, RingHom.algebraMap_toAlgebra, map_prod]
    simpa using hP'
  have hc (c : n →₀ ℕ) (x : C.monoid) : ((C.originMonoidEquiv n).symm (c, x) :
      Fin (C.rank + Fintype.card n) → ℤ) ∘ ((Equiv.sumCongr (Equiv.refl _)
        (Fintype.equivFin n)).trans finSumFinEquiv) =
      Sum.elim (x : Fin C.rank → ℤ) fun v => (c v : ℤ) := by
    funext i
    rcases i with l | v <;> simp [LogChart.originMonoidEquiv, prodOrthantEquiv_symm_apply_coe]
    · rfl
    · exact congrArg c ((Fintype.equivFin n).symm_apply_apply v)
  refine ⟨C.originChart 𝕜 hX' h𝔪 P' hP'', C.originMonoidEquiv n, _, hc, fun x => ?_,
    C.originChart_dim_eq_zero 𝕜 hX' h𝔪 P' hP'', fun hs => single_mem_prodOrthant hs,
    fun {ℓ s} b hb => ?_⟩
  · rw [LogChart.originChart_mono, map_mul, map_prod, RingHom.algebraMap_toAlgebra,
      pullbackStalkHom_C]
    simp only [map_pow, pullbackStalkHom_X]
    rfl
  · obtain ⟨_, hb⟩ := hb
    have hs := residue_surjective_of_isLocalization_mvPolynomial (R' := W.presheaf.stalk w) hX' h𝔪
    have hsurj : Function.Surjective (ResidueField.map (p.stalkMap w).hom) := fun y => by
      obtain ⟨y, rfl⟩ := residue_surjective y
      obtain ⟨x, hx⟩ := hs (residue _ y)
      exact ⟨residue _ x, by rw [ResidueField.map_residue, ← hx, ← h1]; rfl⟩
    let σ := RingEquiv.ofBijective _ ⟨(ResidueField.map (p.stalkMap w).hom).injective, hsurj⟩
    have := expChar_of_injective_ringHom (f := σ.toRingHom) σ.injective ℓ
    refine ⟨this, ?_⟩
    have h2 : (fun m => residue _ ((p.stalkMap w).hom (b m))) = σ ∘ fun m => residue _ (b m) :=
      funext fun m => (ResidueField.map_residue _ _).symm
    rw [h2]
    exact hb.map σ

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- **The chart at the origin at the lift of a Gauss point (item 7d.3).** Let `q : X_T ⟶ X_S` be a map of cube frames, `f₀ : Y₀ ⟶ X_S` a normalized blowup along a stable ideal, and `ρ'` log radii on `T` that are `ρ` on `S`. Then the lift of `γ(w, ρ')` to the base change `Y` of `Y₀` has a centre `y` over the centre `y₀` of the lift of `γ(w, ρ)`, and a log chart `Ch` of `Y₀` at `y₀` gives a log chart of `Y` at `y` as in `exists_originChart_stalk_of_isPullback`, with the monoid `ℕ^(T \ S) × Q` and the monomials `e^c ∏_u t_u^(b_u)`. -/
theorem Restricts.exists_originChart_gaussExtOf [Fact p.Prime] [CharP k p]
    (hq : C.Restricts C₀ q) {Ξ₀ : C₀.frame.X.IdealSheafData} (hΞ₀ : C₀.frame.IsStable Ξ₀)
    {Y₀ : Scheme.{u}} {f₀ : Y₀ ⟶ C₀.frame.X} (hf₀ : IsNormalizedBlowup f₀ Ξ₀) (w : A.Link)
    {ρ' ρ : Patching.Var → ℝ} (hρ' : ρ' ∈ cubeBox T) (hρ : ρ ∈ cubeBox S)
    (hρρ' : ∀ v ∈ S, ρ' v = ρ v) {y₀ : Y₀}
    (hy₀ : (LinkPoint.lift (C₀.frame.isModel_of_isStable hΞ₀ hf₀)
      (C₀.gaussExtOf w ρ hρ)).centre = y₀) :
    ∃ y : ↥(pullback f₀ q), (LinkPoint.lift (C.frame.isModel_of_isStable
        (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀) (isNormalizedBlowup_pullback_snd hq hf₀))
        (C.gaussExtOf w ρ' hρ')).centre = y ∧ pullback.fst f₀ q y = y₀ ∧
      ∀ Ch : LogChart (Y₀.presheaf.stalk (pullback.fst f₀ q y))
        (pullbackIdealAt f₀ C₀.cubeBoundary (pullback.fst f₀ q y)),
      ∃ (Ch' : LogChart ((pullback f₀ q).presheaf.stalk y)
          (pullbackIdealAt (pullback.snd f₀ q) C.cubeBoundary y))
        (ψ : Ch'.monoid ≃+ (ULift.{u} ↥(T \ S) →₀ ℕ) × Ch.monoid)
        (eR : Fin Ch.rank ⊕ ULift.{u} ↥(T \ S) ≃ Fin Ch'.rank),
        (∀ c x, ((ψ.symm (c, x) : Fin Ch'.rank → ℤ) ∘ eR) =
          Sum.elim (x : Fin Ch.rank → ℤ) fun v => (c v : ℤ)) ∧
        (∀ x, Ch'.mono x = ((pullback.fst f₀ q).stalkMap y).hom (Ch.mono (ψ x).2) *
          ∏ u : ULift.{u} ↥(T \ S), (pullback f₀ q).presheaf.germ ⊤ y trivial
            ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩)) ^
              (ψ x).1 u) ∧
        (Ch.dim = 0 → Ch'.dim = 0) ∧
        ((∀ i, (Pi.single i 1 : Fin Ch.rank → ℤ) ∈ Ch.monoid) →
          ∀ j, (Pi.single j 1 : Fin Ch'.rank → ℤ) ∈ Ch'.monoid) ∧
        ∀ {s : ℕ} (b : Fin s → Y₀.presheaf.stalk (pullback.fst f₀ q y)),
          (∃ _ : ExpChar (ResidueField (Y₀.presheaf.stalk (pullback.fst f₀ q y))) p,
            IsAbsolutePBasis p fun m => residue _ (b m)) →
          ∃ _ : ExpChar (ResidueField ((pullback f₀ q).presheaf.stalk y)) p,
            IsAbsolutePBasis p fun m => residue _ (((pullback.fst f₀ q).stalkMap y).hom (b m)) := by
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C₀.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C₀.frame.X := LocallyOfFiniteType.isLocallyNoetherian C₀.frame.toBase
  have := hf₀.isProper
  have := hf₀.isLocallyNoetherian
  set f' := pullback.snd f₀ q
  set g := pullback.fst f₀ q
  set gl := C.gaussExtOf w ρ' hρ'
  set hm := C.frame.isModel_of_isStable (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
    (isNormalizedBlowup_pullback_snd hq hf₀)
  set z := LinkPoint.lift hm gl
  have hz : z.toBethPoint.LiesOver f' gl.toBethPoint := by
    rw [← congrArg LinkPoint.toBethPoint (LinkPoint.comap_lift hm gl)]
    exact BethPoint.liesOver_comap _ _
  have hl : gl.toBethPoint.LiesOver q (C₀.gaussExtOf w ρ hρ).toBethPoint := by
    rw [← hq.restrictLink_gaussExtOf w hρ' hρ hρρ']
    exact BethPoint.liesOver_comap _ _
  have hx : (z.toBethPoint.comap g).LiesOver f₀ (C₀.gaussExtOf w ρ hρ).toBethPoint := by
    have h := hz.comp hl
    rw [← pullback.condition] at h
    exact h.comap_of_comp
  have hy : g z.centre = y₀ :=
    ((LinkPoint.mem_tubeOver_iff (C₀.frame.isModel_of_isStable hΞ₀ hf₀) (y := g z.centre)).1
      ⟨_, hx, rfl⟩).symm.trans hy₀
  refine ⟨z.centre, rfl, hy, fun Ch => ?_⟩
  have hsq : IsPullback (f' ≫ C.sdiffCoords S) g (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X)
      (f₀ ≫ C₀.proj) :=
    (IsPullback.of_hasPullback f₀ q).flip.paste_horiz hq.isPullback_sdiffCoords
  have hbd : pullbackIdealAt f' C.cubeBoundary z.centre =
      (pullbackIdealAt f₀ C₀.cubeBoundary (g z.centre)).map (g.stalkMap z.centre).hom *
        Ideal.span {(∏ j, (pullback f₀ q).presheaf.germ ⊤ z.centre trivial
          ((f' ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X j)))} := by
    rw [pullbackIdealAt, hq.stalkIdeal_cubeBoundary_sdiff, Ideal.map_mul, ← pullbackIdealAt_comp,
      ← pullback.condition, pullbackIdealAt_comp, Ideal.map_span, Set.image_singleton, map_prod]
    refine congrArg (fun a => _ * Ideal.span {a}) (Finset.prod_congr rfl fun j _ => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply f' ⊤ z.centre trivial _
  let φk : k →+* Y₀.presheaf.stalk (g z.centre) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (f₀ ≫ C₀.frame.toBase).appTop ≫ Y₀.presheaf.germ ⊤ (g z.centre) trivial).hom
  have : CharP (Y₀.presheaf.stalk (g z.centre)) p := charP_of_injective_ringHom φk.injective p
  let : Algebra (ZMod p) (Y₀.presheaf.stalk (g z.centre)) := ZMod.algebra _ _
  have hcoord (u : ULift.{u} ↥(T \ S)) : (f' ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X u) =
      f'.appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sdiffCoords,
      AffineSpace.homOfVector_appTop_coord]
  have hX (u : ULift.{u} ↥(T \ S)) : (pullback f₀ q).presheaf.germ ⊤ z.centre trivial
      ((f' ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X u)) ∈ maximalIdeal _ := by
    rw [hcoord]
    exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 ((BethPoint.seminorm_lt_one_iff
      z.toBethPoint _).1 ((hz.2 ⊤ trivial _).trans_lt ((C.coordNorm_gaussExt w _ _ _).trans_lt
        (Real.exp_lt_one_iff.2 (hρ' _ (Finset.mem_sdiff.1 u.down.2).1).2)))))
  obtain ⟨Ch', ψ, eR, hc, hψ, hd, hs, hb⟩ := exists_originChart_stalk_of_isPullback hsq z.centre
    (ZMod p) Ch _ (congrArg Ideal.radical hbd) hX
  exact ⟨Ch', ψ, eR, hc, fun x => by rw [hψ x]; simp only [hcoord]; rfl, hd, hs, hb⟩

end LinkFrame.CubeFrame

end Singularity
