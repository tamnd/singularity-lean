/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeControlBaseChange

/-!
# A choice of Gauss data with a product chart

Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `S ⊆ T` finite sets of variables, `q : X_T ⟶ X_S` a map of cube frames and `I` a stable ideal of `X_S` that is good at the restriction `p_{ST}(u)` of a point `u` of the cube `L_T`. This file builds a choice of data for the Gauss point of `I 𝒪_{X_T}` at `u` (`GaussChoice`) whose chart is a product: its monoid is `ℕ^V × Q`, with `Q` the monoid of a chart of the normalized blowup `Y` of `X_S` along `I`, and `V` the coordinates `t_v`, `v ∈ T \ S`, that vanish at the centre, and its monomial at `(b, c)` is `e^c ∏_{v ∈ V} t_v^(b_v)`. The point of the choice is nonzero on every monomial, and the chart has the lifting property. These are the hypotheses of `GaussChoice.dz_mem_unitDegrees` on its second choice of data, in the step (G) of the proof of Statement P of Volume 10 of the handbook.

## The proof

The normalized blowup of `X_T` along `I 𝒪_{X_T}` is the base change `Y'` of `Y`, as in `LinkFrame.cubeControlBaseChange`, and the rescaled point `û` lifts to a point `v` of `Y'`. The local ring of `Y'` at the centre `y'` of `v` is a localization of `𝒪_{Y,g(y')}[t_v : v ∈ T \ S]` (`isLocalization_stalk_of_isPullback`), and `LogChart.exists_logChart_localization_mvPolynomial_equiv` gives a chart of it with the monoid `ℕ^V × Q`. The value of the boundary at `v` is `e⁻¹ > 0`, so every monomial of a chart for the boundary has a positive value at `v` (`LogChart.seminorm_mono_pos`): a power of the boundary lies in `(e^{a₀})` for the interior element `a₀`, and `n a₀ - a ∈ Q` for every `a ∈ Q` and some `n`.

## Main results

* `Singularity.exists_logChart_stalk_of_isPullback_equiv`: Statement P(a2) for a base change of an affine space, with the monoid `ℕ^V × Q` of the chart.
* `Singularity.LogChart.seminorm_mono_pos`: a multiplicative seminorm `v ≤ 1` with `|P|_v > 0` is positive on the monomials of a log chart for `P`.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_gaussChoice_prod`: a choice of data for the Gauss point of `I 𝒪_{X_T}` at `u` with a product chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Singularity

open Classical in
/-- **Statement P(a2) for a base change of an affine space, with the monoid of the chart.** In the setting of `isLogRegular_stalk_of_isPullback`, let `V` be the set of `v ∈ n` with `a^* t_v` in the maximal ideal of the local ring of `W` at `w`. Then that local ring has a log chart for `P'` with the monoid `ℕ^V × Q`, `Q` the monoid of `C`, whose monomial at `(b, c)` is `e^c ∏_{v ∈ V} (a^* t_v)^(b_v)`. -/
theorem exists_logChart_stalk_of_isPullback_equiv {n : Type u} [Fintype n] {W V Z : Scheme.{u}}
    {a : W ⟶ 𝔸(n; Z)} {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) (w : W)
    [IsNoetherianRing (V.presheaf.stalk (p w))] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (V.presheaf.stalk (p w))] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (V.presheaf.stalk (p w))} (C : LogChart _ P) (P' : Ideal (W.presheaf.stalk w))
    (hP' : P'.radical = (P.map (p.stalkMap w).hom *
      Ideal.span {∏ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v))}).radical) :
    ∃ (C' : LogChart (W.presheaf.stalk w) P')
      (ψ : C'.monoid ≃+ ({v : n // W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) ∈
        maximalIdeal (W.presheaf.stalk w)} →₀ ℕ) × C.monoid), ∀ x : C'.monoid,
        C'.mono x = (p.stalkMap w).hom (C.mono (ψ x).2) *
          ∏ v : {v : n // W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) ∈
            maximalIdeal (W.presheaf.stalk w)},
            W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v.1)) ^ (ψ x).1 v := by
  let := (pullbackStalkHom a p w).toAlgebra
  have := isLocalization_stalk_of_isPullback h w
  obtain ⟨C', ψ, hψ⟩ := C.exists_logChart_localization_mvPolynomial_equiv 𝕜
    (𝔓 := (maximalIdeal _).comap (pullbackStalkHom a p w)) (fun x hx => by
      rw [Ideal.mem_comap, pullbackStalkHom_C]
      exact map_nonunit _ x hx) P' (by
      have h1 : (algebraMap (MvPolynomial n _) (W.presheaf.stalk w)).comp MvPolynomial.C =
          (p.stalkMap w).hom :=
        RingHom.ext fun x => pullbackStalkHom_C a p w x
      rw [h1, RingHom.algebraMap_toAlgebra, map_prod]
      simpa using hP')
  let σ := Equiv.subtypeEquivRight (p := fun v => MvPolynomial.X v ∈
      (maximalIdeal _).comap (pullbackStalkHom a p w))
    (q := fun v => W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) ∈
      maximalIdeal (W.presheaf.stalk w))
    fun v => by rw [Ideal.mem_comap, pullbackStalkHom_X]
  refine ⟨C', ψ.trans (AddEquiv.prodCongr (Finsupp.domCongr σ) (AddEquiv.refl _)), fun x => ?_⟩
  rw [hψ x, RingHom.algebraMap_toAlgebra, map_mul, map_prod, pullbackStalkHom_C]
  refine congrArg _ (Fintype.prod_equiv σ _ _ fun v => ?_)
  change _ = _ ^ (Finsupp.domCongr σ (ψ x).1) (σ v)
  simp [σ, pullbackStalkHom_X]

namespace LogChart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R}

/-- **The monomials of a log chart have positive values** at a multiplicative seminorm `v ≤ 1` with `|P|_v > 0`. A power of `P` lies in `(e^{a₀})` for the interior element `a₀` of the chart, since `√P = √(e^{a₀})` and `P` is finitely generated, so `|e^{a₀}|_v > 0`. For `a ∈ Q` some `n a₀ - a` lies in `Q`, so `|e^{a₀}|_v^n = |e^a|_v |e^{n a₀ - a}|_v ≤ |e^a|_v`. -/
theorem seminorm_mono_pos [IsNoetherianRing R] (C : LogChart R P) {v : MulRingSeminorm R}
    (hv : ∀ x, v x ≤ 1) (hP : 0 < seminormIdeal v P) (a : C.monoid) : 0 < v (C.mono a) := by
  obtain ⟨a₀, h, hrad⟩ := C.radical_eq
  have hm : 0 < v (C.mono ⟨a₀, h.1⟩) := by
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans hrad.le)
      (IsNoetherian.noetherian P)
    calc 0 < seminormIdeal v P ^ k := pow_pos hP k
      _ = seminormIdeal v (P ^ k) := (seminormIdeal_pow hv P k).symm
      _ ≤ seminormIdeal v (Ideal.span {C.mono ⟨a₀, h.1⟩}) := seminormIdeal_mono hv hk
      _ = v (C.mono ⟨a₀, h.1⟩) := seminormIdeal_span_singleton hv _
  obtain ⟨n, hn⟩ := h.2 a a.2
  have hnsmul (b : C.monoid) (n : ℕ) : C.mono (n • b) = C.mono b ^ n := by
    induction n with
    | zero => rw [zero_smul, pow_zero, C.mono_zero]
    | succ n ih => rw [succ_nsmul, C.mono_add, ih, pow_succ]
  have e : C.mono a * C.mono ⟨_, hn⟩ = C.mono ⟨a₀, h.1⟩ ^ n := by
    rw [← C.mono_add, ← hnsmul]
    exact congrArg C.mono (Subtype.ext (by simp))
  have hle : v (C.mono ⟨a₀, h.1⟩) ^ n ≤ v (C.mono a) := by
    rw [← map_pow, ← e, map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (hv _)
  exact (pow_pos hm n).trans_le hle

end LogChart

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

open Classical in
/-- **A choice of Gauss data with a product chart.** Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `q : X_T ⟶ X_S` a map of cube frames, `z` a point of the cube `L_T` and `I` a stable ideal of `X_S` that is good at `p_{ST}(z)`. Then there is a choice `c` of data for the Gauss point of `I 𝒪_{X_T}` at the rescaled point `ẑ`, on the base change `c.Y` along `q` of a normalized blowup `f₀ : Y₀ ⟶ X_S` along `I`, with projection `g : c.Y ⟶ Y₀`, such that:

* the chart of `c` has the lifting property, and the point of `c` is nonzero on its monomials;
* there are a chart `C₀` of `Y₀` at the image of the centre for the boundary of `X_S`, and an isomorphism `ψ` of the monoid of the chart of `c` with `ℕ^V × Q₀`, with `Q₀` the monoid of `C₀` and `V` the set of `v ∈ T \ S` with `t_v` in the maximal ideal at the centre, under which the monomial at `(b, c)` is `g^*(e^c) ∏_{v ∈ V} t_v^(b_v)`. -/
theorem Restricts.exists_gaussChoice_prod [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hq : C'.Restricts C q) {I : C.frame.X.IdealSheafData} (hI : C.frame.IsStable I)
    {z : C'.frame.Link} (hz : z ∈ C'.cubeLink) (hgood : C.IsGoodAt p I (restrictLink hq z)) :
    ∃ (c : GaussChoice p C'.cubeBoundary (I.comap q) (C'.rescale z)) (Y₀ : Scheme.{u})
      (f₀ : Y₀ ⟶ C.frame.X) (g : c.Y ⟶ Y₀),
      IsNormalizedBlowup f₀ I ∧ IsPullback g c.f f₀ q ∧ c.chart.HasLogLifting p c.b ∧
      (∀ a, 0 < c.point.seminorm (c.chart.mono a)) ∧
      ∃ (C₀ : LogChart (Y₀.presheaf.stalk (g c.point.centre))
          (pullbackIdealAt f₀ C.cubeBoundary (g c.point.centre)))
        (ψ : c.chart.monoid ≃+ ({v : ULift.{u} ↥(T \ S) // c.Y.presheaf.germ ⊤ c.point.centre
          trivial ((c.f ≫ C'.sdiffCoords S).appTop (AffineSpace.coord A.X v)) ∈
            maximalIdeal (c.Y.presheaf.stalk c.point.centre)} →₀ ℕ) × C₀.monoid),
        ∀ x : c.chart.monoid, c.chart.mono x =
          (g.stalkMap c.point.centre).hom (C₀.mono (ψ x).2) *
            ∏ v : {v : ULift.{u} ↥(T \ S) // c.Y.presheaf.germ ⊤ c.point.centre trivial
              ((c.f ≫ C'.sdiffCoords S).appTop (AffineSpace.coord A.X v)) ∈
                maximalIdeal (c.Y.presheaf.stalk c.point.centre)},
              c.Y.presheaf.germ ⊤ c.point.centre trivial
                ((c.f ≫ C'.sdiffCoords S).appTop (AffineSpace.coord A.X v.1)) ^ (ψ x).1 v := by
  have hz' := restrictLink_mem_cubeLink hq hz
  obtain ⟨Y, f, hf, w₁, hw₁, C₁, -, -, -, -, -, -⟩ := hgood
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : LocallyOfFiniteType C'.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C'.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C'.frame.X := LocallyOfFiniteType.isLocallyNoetherian C'.frame.toBase
  have := hf.isProper
  have := hf.isLocallyNoetherian
  have hf' := isNormalizedBlowup_pullback_snd hq hf
  have := hf'.isProper
  have := hf'.isLocallyNoetherian
  have := hf'.isIso_restrict_supportCompl C'.frame.isIntegrallyClosed
  have hIadm := C.isAdmissible_cubeBoundary_of_isStable hI
  have hI'adm := C'.isAdmissible_cubeBoundary_of_isStable (hq.isStable (stalkIdeal_comap I q) hI)
  set f' := pullback.snd f q
  set g := pullback.fst f q
  -- A point `v` of `Y'` over `ẑ`, and its image `x` in `Y`.
  obtain ⟨v, hv⟩ := LinkPoint.comap_surjective f' (U := supportCompl (I.comap q))
    (π := C'.cubeBoundary)
    (fun z hz => show z ∈ ((I.comap q).support : Set _)ᶜ from fun hzI => hz (hI'adm hzI))
    (C'.rescaleLink ⟨z, hz⟩)
  have hvz : v.toBethPoint.LiesOver f' (C'.rescale z) := by
    have h : v.toBethPoint.comap f' = C'.rescale z := congrArg LinkPoint.toBethPoint hv
    rw [← h]
    exact BethPoint.liesOver_comap _ _
  set y' := v.centre
  set x := v.toBethPoint.comap g
  have hx : x.LiesOver f ((C'.rescale z).comap q) := by
    have h := hvz.comp (BethPoint.liesOver_comap q (C'.rescale z))
    rw [← pullback.condition] at h
    exact h.comap_of_comp
  -- `w₁ = x^t`, so the chart `C₁` lives at `g(y')`.
  have ha := C'.one_add_shift_pos z
  have hb := C.one_add_shift_pos (restrictLink hq z)
  have ht : 0 < (1 / (1 + C.shift (restrictLink hq z))) / (1 / (1 + C'.shift z)) := by
    positivity
  have e : ((C'.rescale z).comap q).rpowPos _ ht = C.rescale (restrictLink hq z) :=
    BethPoint.rpowPos_comap_rpow q z.toBethPoint _ _ _ _ ht
  have hxw := hx.rpowPos ht
  rw [e] at hxw
  obtain rfl := BethPoint.eq_of_liesOver_of_isNormalizedBlowup C.frame.isIntegrallyClosed hIadm hf
    (w := C.rescaleLink ⟨_, hz'⟩) hw₁ hxw
  -- The product chart at `y'`.
  have hpb : IsPullback (C'.sdiffCoords S) q (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X) C.proj := by
    obtain ⟨h, hproj, hcoord, -⟩ := hq
    obtain rfl : q = restrictMap C' C h :=
      C.hom_ext (by simp [restrictMap, hproj]) fun v => by simp [restrictMap, hcoord]
    exact isPullback_restrictMap C' C h
  have hsq : IsPullback (f' ≫ C'.sdiffCoords S) g (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X)
      (f ≫ C.proj) :=
    (IsPullback.of_hasPullback f q).flip.paste_horiz hpb
  have hbd : pullbackIdealAt f' C'.cubeBoundary y' =
      (pullbackIdealAt f C.cubeBoundary (g y')).map (g.stalkMap y').hom * Ideal.span {(∏ v,
        (pullback f q).presheaf.germ ⊤ y' trivial
          ((f' ≫ C'.sdiffCoords S).appTop (AffineSpace.coord A.X v)))} := by
    rw [pullbackIdealAt, hq.stalkIdeal_cubeBoundary_sdiff, Ideal.map_mul, ← pullbackIdealAt_comp,
      ← pullback.condition, pullbackIdealAt_comp, Ideal.map_span, Set.image_singleton, map_prod]
    refine congrArg (fun a => _ * Ideal.span {a}) (Finset.prod_congr rfl fun v _ => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply f' ⊤ y' trivial _
  let φk : k →+* Y.presheaf.stalk (g y') := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (f ≫ C.frame.toBase).appTop ≫ Y.presheaf.germ ⊤ (g y') trivial).hom
  have : CharP (Y.presheaf.stalk (g y')) p := charP_of_injective_ringHom φk.injective p
  let : Algebra (ZMod p) (Y.presheaf.stalk (g y')) := ZMod.algebra _ _
  obtain ⟨C₂, ψ, hψ⟩ := exists_logChart_stalk_of_isPullback_equiv hsq y' (ZMod p) C₁ _
    (congrArg Ideal.radical hbd)
  -- The log Taylor map at `y'`.
  obtain ⟨n₂, b₂, hb₂⟩ := exists_isAbsolutePBasis_lift k hk (f' ≫ C'.frame.toBase) y'
  have hL₂ := hasLogLifting_comap k hk (f' ≫ C'.frame.toBase) (fun y => (hf'.isNormal y).1) f'
    C'.cubeBoundary y' C₂ b₂ hb₂
  obtain ⟨τ₂, hτ₂, -⟩ := C₂.existsUnique_isLogTaylorMap hL₂
    (natCast_eq_zero_stalk k (f' ≫ C'.frame.toBase) y')
  -- The boundary has value `e⁻¹ > 0` at `v`.
  have hpos : 0 < seminormIdeal v.seminorm (pullbackIdealAt f' C'.cubeBoundary y') := by
    have h := v.idealNorm_boundary
    rw [BethPoint.idealNorm, BethPoint.norm, stalkIdeal_comap] at h
    exact h ▸ Real.exp_pos _
  exact ⟨⟨pullback f q, f', hf', v.toBethPoint, hvz, C₂, n₂, b₂, hb₂, τ₂, hτ₂⟩, Y, f, g, hf,
    IsPullback.of_hasPullback f q, hL₂, C₂.seminorm_mono_pos v.le_one hpos, C₁, ψ, hψ⟩

end LinkFrame.CubeFrame

end Singularity
