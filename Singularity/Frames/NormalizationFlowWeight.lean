/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFlowWeight
import Singularity.Frames.FrameSliceStable
import Singularity.Frames.NormalizationBoundary

/-!
# The weights and the flows of a closure frame on the normalization

For Statement P (node SG0V10110G), leaf L6 of the closure frames, on issue #1432. Let `Z = V(I)` be an integral closed subscheme of the variety `X` of a link frame `A`, `ξ` the image in `X` of its generic point, and `ν : Ỹ ⟶ Z` a normalization with `Ỹ` integral. Write `f : Ỹ ⟶ X` for `ν` followed by the inclusion of `Z`. The weights of `Ỹ` are the weights `k(Z)_ℓ` carried to `K(Ỹ)`, and its flows are the flows `θ^Ỹ` induced by the flows `θ_i` of `A` (`LinkFrame.closureFlow`).

A germ at `ξ` whose image in `K(X)` lies in `K_ℓ` is a quotient of a homogeneous section of `U_ξ` by a homogeneous section that does not vanish on `Z`: the sections `b` of `U_ξ` that the germ multiplies into sections form a graded subgroup, and a denominator of the germ lies in it and does not vanish on `Z`. So its residue lies in `k(Z)_ℓ`. Every point of `Ỹ` lies over a specialization of `ξ`, so the same holds for the germs at the points of `Ỹ`; this is the weight clause of a closure frame.

The flow `θ^Ỹ` maps the residue of a germ `g` at `ξ` to the series of residues of the coefficients of `θ_i(g)`. If `g` has weight `ℓ`, these coefficients have weights `ℓ + m χ_i`, so the series is homogeneous. An element of `k(Z)_ℓ` is a quotient `ρ(a) / ρ(b)` of residues of homogeneous sections, and the inverse of a homogeneous series with nonzero constant term is homogeneous, so `θ^Ỹ` satisfies (C1) with the character `χ_i`.

Let `θ_i` be integral of level `N`, `y` a point of its domain and `a` a generator of `π` at `y`. The coefficients of `θ_i(b)` for a germ `b` at `y` are germs divided by powers of `a`, and `θ_i(a)` is a series over `S = 𝒪_{X,y}[1/a]` whose constant term `a` is a unit of `S`. So `θ_i(a⁻¹) = θ_i(a)⁻¹` and `θ_i(b / a^n) = θ_i(b) θ_i(a⁻¹)^n` are series over `S`. Let `y = f z` and `ρ : S → K(Ỹ)` extend the map of local rings. The two ring maps `θ^Ỹ ∘ ρ` and `ρ ∘ θ_i` from `S` to `K(Ỹ)⟦T⟧` agree on the germs at `y`, since an identity `r = a^(N m) θ_{i,m}(g)` between germs passes to `θ^Ỹ`, so they agree on `S`.

## Main results

* `Singularity.LinkFrame.stalkMap_closedPoint_mem_closedWeight`: a germ at `ξ` of weight `ℓ` has residue in `k(Z)_ℓ`.
* `Singularity.LinkFrame.stalkMap_mem_normalizationWeight`: a germ at `f z` of weight `ℓ` goes to the carried weight `ℓ` in `K(Ỹ)`.
* `Singularity.LinkFrame.toFunctionField_mem_normalizationWeight`: the constants have weight `0` in `K(Ỹ)`.
* `Singularity.LinkFrame.closureFlow_weight`: condition (C1) for `θ^Ỹ`, with the character of `θ_i`.
* `Singularity.LinkFrame.IsIntegralFlow.coeff_mem_awayOfField`: an integral flow maps `𝒪_{X,y}[1/a]` into `𝒪_{X,y}[1/a]⟦T⟧`.
* `Singularity.LinkFrame.coeff_closureFlow_awayOfField`: `θ^Ỹ` maps `ρ(s)` to the image under `ρ` of `θ_i(s)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **An integral flow keeps `𝒪_{X,y}[1/a]`.** Let `θ_i` be integral of level `N`, `y` a point of its domain and `a` a generator of `π` at `y`. Then every coefficient of `θ_i(s)`, `s ∈ S = 𝒪_{X,y}[1/a]`, lies in `S`: the coefficients of `θ_i(b)` for a germ `b` are germs divided by powers of `a`, the series `θ_i(a)` over `S` has the unit `a` of `S` as constant term, so its inverse `θ_i(a⁻¹)` is a series over `S`, and `θ_i(b / a^n) = θ_i(b) θ_i(a⁻¹)^n`. -/
theorem IsIntegralFlow.coeff_mem_awayOfField {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) {y : A.X} (hy : InDom A.flowDomain i y)
    {a : A.X.presheaf.stalk y} (ha0 : a ≠ 0) (ha : stalkIdeal A.boundary y = Ideal.span {a})
    {s : A.X.functionField} (hs : s ∈ awayOfField A.X.functionField a ha0) (m : ℕ) :
    coeff m (A.flow i s) ∈ awayOfField A.X.functionField a ha0 := by
  set S := awayOfField A.X.functionField a ha0
  have hK : algebraMap _ A.X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  -- the series over `S` form a subring of `K(X)⟦T⟧`, and it contains `θ_i(b)` for every germ `b`
  have hb (b : A.X.presheaf.stalk y) :
      A.flow i (algebraMap _ _ b) ∈ (PowerSeries.map (S.val : S →+* A.X.functionField)).range := by
    refine (mem_range_map_iff _ _).2 fun j => ?_
    obtain ⟨r, hr⟩ := hN.2 y hy a ha b j
    exact ⟨⟨_, mem_awayOfField.2 ⟨r, N * j,
      (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hK)).2 (by rw [hr]; exact mul_comm _ _)⟩⟩, rfl⟩
  -- `θ_i(a)` is the image of a unit series over `S`, so `θ_i(a⁻¹)` is a series over `S`
  obtain ⟨P, hP⟩ := hb a
  have hP0 : ((constantCoeff P : S) : A.X.functionField) = algebraMap _ _ a := by
    have h := congrArg constantCoeff hP
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      A.constantCoeff_flow] at h
  have hu : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.2 <| IsUnit.of_mul_eq_one
    ⟨_, inv_algebraMap_mem_awayOfField⟩ <| Subtype.val_injective <| by
      show ((constantCoeff P : S) : A.X.functionField) * (algebraMap _ _ a)⁻¹ = 1
      rw [hP0, mul_inv_cancel₀ hK]
  have hinv : A.flow i (algebraMap _ _ a)⁻¹ =
      PowerSeries.map (S.val : S →+* A.X.functionField) ↑hu.unit⁻¹ := by
    refine left_inv_eq_right_inv (a := A.flow i (algebraMap _ _ a)) ?_ ?_
    · rw [← map_mul, inv_mul_cancel₀ hK, map_one]
    · rw [← hP, ← map_mul, IsUnit.mul_val_inv, map_one]
  obtain ⟨b, n, rfl⟩ := mem_awayOfField.1 hs
  have hR : A.flow i (algebraMap _ _ b * (algebraMap _ _ a ^ n)⁻¹) ∈
      (PowerSeries.map (S.val : S →+* A.X.functionField)).range := by
    rw [← inv_pow, map_mul, map_pow, hinv]
    exact mul_mem (hb b) (pow_mem (RingHom.mem_range_self _ _) n)
  obtain ⟨x, hx⟩ := (mem_range_map_iff _ _).1 hR m
  rw [← hx]
  exact x.2

variable {I : A.X.IdealSheafData} [IsIntegral I.subscheme]

/-- **A germ at `ξ` of weight `ℓ` has residue of weight `ℓ`.** Write the germ `g` as `c / d` with `c`, `d` sections of `U_ξ` and `d` a unit at `ξ`. The sections `b` of `U_ξ` with `g b` a section form a graded subgroup, which contains `d`; as `d` does not vanish on `Z`, some homogeneous `b` in it does not, and the residue of `g` is the quotient of the residues of `g b` and `b`. -/
theorem stalkMap_closedPoint_mem_closedWeight {ℓ : Fin A.rank → ℤ}
    {g : A.X.presheaf.stalk (A.closedPoint I)}
    (hg : algebraMap _ A.X.functionField g ∈ A.weight ℓ) :
    (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom g ∈ A.closedWeight I ℓ := by
  have hU := A.mem_stableOpen (A.closedPoint I)
  let _ : Algebra Γ(A.X, A.stableOpen (A.closedPoint I)) (A.X.presheaf.stalk (A.closedPoint I)) :=
    TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨_, hU⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk (A.closedPoint I))
      ((A.stableOpen (A.closedPoint I)).2.primeIdealOf ⟨_, hU⟩).asIdeal :=
    (A.stableOpen (A.closedPoint I)).2.isLocalization_stalk ⟨_, hU⟩
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective
    ((A.stableOpen (A.closedPoint I)).2.primeIdealOf ⟨_, hU⟩).asIdeal.primeCompl g
  have hc : A.closedSections I c = algebraMap _ A.X.functionField g * A.closedSections I d := by
    have h0 : g * algebraMap _ _ d.1 = algebraMap _ _ c := by
      rw [← hcd]
      exact IsLocalization.mk'_spec _ c d
    have h := congrArg (algebraMap (A.X.presheaf.stalk (A.closedPoint I)) A.X.functionField) h0
    rw [map_mul] at h
    exact h.symm
  have hd : A.closedRestrict I d ≠ 0 :=
    ((IsLocalization.map_units (A.X.presheaf.stalk (A.closedPoint I)) d).map
      (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom).ne_zero
  -- the graded subgroup of the sections `b` with `g b` a section, and the sections that vanish on `Z`
  let R := (A.closedSections I).range.toAddSubgroup
  let G := R ⊓ R.comap (AddMonoidHom.mulLeft (algebraMap _ A.X.functionField g))
  have hG : G = ⨆ μ, G ⊓ A.weight μ :=
    isGradedBy_inf_comap A.independent (A.graded (A.closedPoint I)) (A.graded (A.closedPoint I))
      (AddMonoidHom.mulLeft _) (ℓ + ·) (add_right_injective ℓ)
      fun _ _ hx => A.isWeightFamily.mul_mem hg hx
  let Q := (I.ideal (A.stableOpen (A.closedPoint I))).toAddSubgroup.map
    (A.closedSections I).toAddMonoidHom
  have hQ (b) (hb : A.closedSections I b ∈ Q) : A.closedRestrict I b = 0 := by
    obtain ⟨w, hw, hwb⟩ := AddSubgroup.mem_map.1 hb
    rw [← A.closedSections_injective I hwb]
    exact (A.closedRestrict_eq_zero_iff I).2 hw
  obtain ⟨μ, t, ⟨⟨htR, htS⟩, htμ⟩, htQ⟩ : ∃ μ, ∃ t ∈ G ⊓ A.weight μ, t ∉ Q := by
    by_contra h
    push Not at h
    exact hd (hQ d (hG.le.trans (iSup_le fun μ t ht => h μ t ht) ⟨⟨d, rfl⟩, c, hc⟩))
  obtain ⟨b, rfl⟩ : ∃ b, A.closedSections I b = t := htR
  obtain ⟨c', hc'⟩ : ∃ c', A.closedSections I c' =
      algebraMap _ A.X.functionField g * A.closedSections I b := htS
  refine ⟨μ, c', b, ?_, htμ, fun h => htQ ⟨b, (A.closedRestrict_eq_zero_iff I).1 h, rfl⟩, ?_⟩
  · rw [hc']
    exact A.isWeightFamily.mul_mem hg htμ
  · have e : A.X.presheaf.germ _ _ hU c' = g * A.X.presheaf.germ _ _ hU b :=
      IsFractionRing.injective _ A.X.functionField (by rw [map_mul]; exact hc')
    show (I.subschemeι.stalkMap _).hom g * (I.subschemeι.stalkMap _).hom
      (A.X.presheaf.germ _ _ hU b) = (I.subschemeι.stalkMap _).hom (A.X.presheaf.germ _ _ hU c')
    rw [e, map_mul]

variable {Y : Scheme.{u}} [IsIntegral Y] {ν : Y ⟶ I.subscheme} (hν : IsNormalization ν)

/-- **The weight clause of a closure frame.** A germ at `f z` of weight `ℓ` goes to the carried weight `ℓ` in `K(Ỹ)`: it goes there through its germ at `ξ`, which has weight `ℓ`. -/
theorem stalkMap_mem_normalizationWeight (z : Y) {ℓ : Fin A.rank → ℤ}
    (g : A.X.presheaf.stalk ((ν ≫ I.subschemeι) z))
    (hg : algebraMap _ A.X.functionField g ∈ A.weight ℓ) :
    algebraMap _ Y.functionField (((ν ≫ I.subschemeι).stalkMap z).hom g) ∈
      A.normalizationWeight I hν ℓ := by
  rw [← closureResidue_stalkSpecializes hν]
  refine ⟨_, stalkMap_closedPoint_mem_closedWeight ?_, rfl⟩
  rwa [Singularity.LinkFrame.algebraMap_stalkSpecializes]

/-- The constants have weight `0` in `K(Ỹ)`. -/
theorem toFunctionField_mem_normalizationWeight (c : k) :
    toFunctionField (ν ≫ I.subschemeι ≫ A.toBase) c ∈ A.normalizationWeight I hν 0 :=
  ⟨_, A.toFunctionField_mem_closedWeight I c,
    functionFieldMap_toFunctionField (I.subschemeι ≫ A.toBase) hν.apply_genericPoint c⟩

variable (i : Fin A.chainLength)
  (htop : ∀ F : A.X.presheaf.stalk (A.closedPoint I),
    CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk (A.closedPoint I)))
      (A.flow i (algebraMap _ A.X.functionField F)))
  (hmax : ∀ F : A.X.presheaf.stalk (A.closedPoint I),
    F ∈ IsLocalRing.maximalIdeal (A.X.presheaf.stalk (A.closedPoint I)) →
      CoeffsIn (IsLocalRing.maximalIdeal (A.X.presheaf.stalk (A.closedPoint I)))
        (A.flow i (algebraMap _ A.X.functionField F)))

/-- **Condition (C1) for `θ^Ỹ`**, with the character `χ_i` of `θ_i`. For a section `c` of `U_ξ` of weight `p`, `θ^Ỹ` maps the residue of `c` to the series of residues of the coefficients of `θ_i(c)`, which is homogeneous of weight `p`. An element `y` of the carried weight `ℓ` is `ρ(a) ρ(b)⁻¹` for sections `a`, `b` of weights `ℓ + μ` and `μ` with `ρ(b) ≠ 0`, and `θ^Ỹ(ρ(b)⁻¹)` is the inverse of a homogeneous series of weight `μ` with constant term `ρ(b) ≠ 0`, so it is homogeneous of weight `-μ`. -/
theorem closureFlow_weight :
    ∃ χ : Fin A.rank → ℤ, ∀ (ℓ : Fin A.rank → ℤ) (y : Y.functionField) (m : ℕ),
      y ∈ A.normalizationWeight I hν ℓ →
        coeff m (closureFlow hν i htop hmax y) ∈ A.normalizationWeight I hν (ℓ + (m : ℤ) • χ) := by
  obtain ⟨χ, hχ⟩ := A.flow_weight i
  have hW := A.isWeightFamily_normalizationWeight I hν
  have hmul : ∀ p q (x x' : Y.functionField), x ∈ A.normalizationWeight I hν p →
      x' ∈ A.normalizationWeight I hν q → x * x' ∈ A.normalizationWeight I hν (p + q) :=
    fun _ _ _ _ => hW.mul_mem
  set θ := closureFlow hν i htop hmax
  set ρ : Γ(A.X, A.stableOpen (A.closedPoint I)) → Y.functionField := fun c =>
    closureResidue hν (A.X.presheaf.germ _ _ (A.mem_stableOpen (A.closedPoint I)) c)
  have hres (p) (c) (hc : A.closedSections I c ∈ A.weight p) :
      IsHomogeneousSeries (A.normalizationWeight I hν) χ p (θ (ρ c)) := fun m => by
    simp only [θ, ρ]
    rw [closureFlow, stalkFlow_apply, coeff_map]
    refine ⟨_, stalkMap_closedPoint_mem_closedWeight ?_, rfl⟩
    rw [algebraMap_coeff_stalkFlowLift]
    exact hχ p _ m hc
  refine ⟨χ, fun ℓ y m hy => ?_⟩
  obtain ⟨μ, a, b, ha, hb, hb0, hab⟩ := (A.mem_normalizationWeight I hν).1 hy
  have hρb : ρ b ≠ 0 := (map_ne_zero hν.functionFieldEquiv).2 hb0
  have hy' : y = ρ a * (ρ b)⁻¹ := by
    have h := congrArg hν.functionFieldEquiv hab
    rw [map_mul, RingEquiv.apply_symm_apply] at h
    exact (eq_mul_inv_iff_mul_eq₀ hρb).2 h
  have hQ := (hres μ b hb).of_mul_eq_one (Q := θ (ρ b)⁻¹) hmul (fun _ _ => hW.inv_mem) hW.one_mem
    (by rw [constantCoeff_closureFlow]; exact hρb) (by rw [← map_mul, mul_inv_cancel₀ hρb, map_one])
  have h := (hres (ℓ + μ) a ha).mul hmul hQ m
  rwa [add_neg_cancel_right, ← map_mul θ, ← hy'] at h

variable {i} {N : ℕ}

/-- **The flow clause of a closure frame.** Let `θ_i` be integral of level `N`, `f z` a point of its domain, `a` a generator of `π` at `f z`, and `ρ : S = 𝒪_{X, f z}[1/a] → K(Ỹ)` an extension of the map of local rings. Then `θ^Ỹ` maps `ρ(s)` to the image under `ρ` of `θ_i(s)`: the series `θ_i(s)` over `S` make `θ_i` a ring map `S → S⟦T⟧`, and the two ring maps `θ^Ỹ ∘ ρ` and `ρ ∘ θ_i` agree on the germs `g` at `f z`, since `a^(N m) θ_{i,m}(g)` is a germ and the identity passes to `θ^Ỹ`. -/
theorem coeff_closureFlow_awayOfField (hN : A.IsIntegralFlow i N) (z : Y)
    (hz : InDom A.flowDomain i ((ν ≫ I.subschemeι) z))
    {a : A.X.presheaf.stalk ((ν ≫ I.subschemeι) z)} (ha0 : a ≠ 0)
    (ha : stalkIdeal A.boundary ((ν ≫ I.subschemeι) z) = Ideal.span {a})
    (ρ : awayOfField A.X.functionField a ha0 →+* Y.functionField)
    (hρ : ∀ g, ρ (algebraMap _ _ g) =
      algebraMap _ Y.functionField (((ν ≫ I.subschemeι).stalkMap z).hom g))
    (s : awayOfField A.X.functionField a ha0) (m : ℕ) :
    coeff m (closureFlow hν i htop hmax (ρ s)) =
      ρ ⟨_, hN.coeff_mem_awayOfField hz ha0 ha s.2 m⟩ := by
  let S := awayOfField A.X.functionField a ha0
  have hK : algebraMap _ A.X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  -- `θ_i` as a ring map `S → S⟦T⟧`
  obtain ⟨θS, hθS⟩ : ∃ θS : S →+* PowerSeries S,
      ∀ s j, ((coeff j (θS s) : S) : A.X.functionField) = coeff j (A.flow i s) := by
    have hM : Function.Injective (PowerSeries.map (S.val : S →+* A.X.functionField)) :=
      fun P Q h => PowerSeries.ext fun j => by
        have h' := congrArg (coeff j) h
        rw [coeff_map, coeff_map] at h'
        exact Subtype.val_injective h'
    let L (s : S) : PowerSeries S := PowerSeries.mk fun j => ⟨_, hN.coeff_mem_awayOfField hz ha0 ha s.2 j⟩
    have hL (s : S) : PowerSeries.map (S.val : S →+* A.X.functionField) (L s) = A.flow i s :=
      PowerSeries.ext fun j => by rw [coeff_map, coeff_mk]; rfl
    refine ⟨{ toFun := L
              map_one' := hM ?_
              map_mul' := fun s t => hM ?_
              map_zero' := hM ?_
              map_add' := fun s t => hM ?_ }, fun s j => ?_⟩
    · rw [hL, map_one (PowerSeries.map (S.val : S →+* A.X.functionField))]
      exact map_one (A.flow i)
    · rw [hL, map_mul, hL, hL]
      exact map_mul (A.flow i) _ _
    · rw [hL, map_zero (PowerSeries.map (S.val : S →+* A.X.functionField))]
      exact map_zero (A.flow i)
    · rw [hL, map_add, hL, hL]
      exact map_add (A.flow i) _ _
    · show ((coeff j (L s) : S) : A.X.functionField) = _
      rw [coeff_mk]
  have hψ : algebraMap _ Y.functionField (((ν ≫ I.subschemeι).stalkMap z).hom a) ≠ 0 := by
    rw [← hρ]
    intro h0
    have h1 : algebraMap _ S a * ⟨_, inv_algebraMap_mem_awayOfField⟩ = 1 :=
      Subtype.val_injective (mul_inv_cancel₀ hK)
    have h2 := congrArg ρ h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  -- the two ring maps `S → K(Ỹ)⟦T⟧` agree on the germs at `f z`
  have key : (closureFlow hν i htop hmax).comp ρ = (PowerSeries.map ρ).comp θS := by
    refine IsLocalization.ringHom_ext (Submonoid.powers a)
      (RingHom.ext fun g => PowerSeries.ext fun j => ?_)
    simp only [RingHom.comp_apply, coeff_map, hρ]
    obtain ⟨r, hr⟩ := hN.2 _ hz a ha g j
    have e : coeff j (θS (algebraMap _ S g)) * algebraMap _ S a ^ (N * j) = algebraMap _ S r := by
      apply Subtype.val_injective
      show ((coeff j (θS (algebraMap _ S g)) : S) : A.X.functionField) *
        algebraMap _ A.X.functionField a ^ (N * j) = algebraMap _ A.X.functionField r
      rw [hθS, hr]
      exact mul_comm _ _
    have h := congrArg ρ e
    rw [map_mul, map_pow, hρ, hρ, coeff_closureFlow_of_eq hν i htop hmax z hr, mul_comm] at h
    exact (mul_left_cancel₀ (pow_ne_zero _ hψ) h).symm
  have h := congrArg (coeff m) (RingHom.congr_fun key s)
  simp only [RingHom.comp_apply, coeff_map] at h
  rw [h]
  exact congrArg ρ (Subtype.ext (hθS s m))

end LinkFrame

end Singularity
