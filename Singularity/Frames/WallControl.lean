/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.CubeControlBaseChange
import Singularity.Frames.WallResidue
import Singularity.Frames.WallTaylor
import Singularity.Frames.WallUnit

/-!
# The boundary and the Taylor coefficients of the wall descent

This file proves the ring-level part of the statement of (A') of the plan for P2
(`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue #1432, part (A'.4e1)). Let `D_y` be the graded
local ring at the centre `y` of the Gauss point `γ` on the normalized blowup of `X_T` along `Ξ`, and
`B₀` its degree `0` part, the local ring of the normalized blowup of `X_S` along `r₀(Ξ)`.

**The boundary.** With `π_T = q^*π_S t` and `t^N (b' 𝒪)^M = (a 𝒪)^M`, every prime containing `t`
contains `a 𝒪`, hence `π_S 𝒪` when `a` is admissible for `π_S`. So `√(π_T D_y) = √(π_S D_y)`, and
`√(π_T D_y ∩ B₀) = √(π_S B₀)`, since `B₀ → D_y` is injective on radicals.

**The Taylor coefficients.** Given a homogeneous chart of `D_y` for `π_T` whose free weights lie in
`H_y = eℤ`, the chart `zeroChart` of `B₀` serves for every ideal with the radical of `π_T D_y ∩ B₀`.
For lifts `b₀` of an absolute `p`-basis of `κ(B₀)` and any log Taylor map `τ'` of `D_y`, the lifting
property gives a log Taylor map `τ₀` of `B₀` with `Tc_{τ'}(J D_y) = Tc_{τ₀}(J) D_y` for every `J`:
the upstairs `p`-basis `(υ t^e, b₀)` (#3484), the comparison of #3472, and Lemma 9.1.6(1) for the
change of `τ'`.

## Main results

* `Singularity.LogChart.ofRadicalEq`: a log chart for `P` is a log chart for every ideal with the
  radical of `P`.
* `Singularity.LogChart.HasLogLifting.of_mapEquiv`: the lifting property descends along a ring
  isomorphism.
* `Singularity.WallQuotient.HomChart.exists_taylorCoeffIdeal_locMap_eq`: the ring-level descent,
  `Tc_{τ'}(J D_y) = Tc_{τ₀}(J) D_y`.
* `Singularity.LinkFrame.CubeFrame.Restricts.pullbackIdealAt_cubeBoundary`: `π_T = q^*π_S t_v` at a
  point over `X_T`, for `T = S ∪ {v}`.
* `Singularity.LinkFrame.CubeFrame.map_pullbackIdealAt_of_germ`: a map of local rings compatible
  with the germs of `X_S` maps `J 𝒪_{Y,z₀}` onto `J 𝒪_{Z,z}`.
* `Singularity.LinkFrame.CubeFrame.Restricts.radical_comap_pullbackIdealAt_cubeBoundary`: the
  radical identity `√(π_T 𝒪_{Z,z} ∩ 𝒪_{Y,z₀}) = √(π_S 𝒪_{Y,z₀})`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped LaurentPolynomial

universe u

namespace Singularity

section Chart

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  {P P' : Ideal R}

/-- The log chart `C` of `R` for `P`, as a log chart for an ideal `P'` with the radical of `P`: the
ideal enters a log chart only through its radical. -/
noncomputable def LogChart.ofRadicalEq (C : LogChart R P) (h : P.radical = P'.radical) :
    LogChart R P' :=
  { C with
    radical_eq := by
      obtain ⟨a₀, h₀, hr⟩ := C.radical_eq
      exact ⟨a₀, h₀, h ▸ hr⟩ }

/-- A log Taylor map for `C` is one for `C.ofRadicalEq h`. -/
theorem IsLogTaylorMap.ofRadicalEq {C : LogChart R P} (h : P.radical = P'.radical) {s : ℕ}
    {b : Fin s → R} {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R}
    (hτ : IsLogTaylorMap C b τ) : IsLogTaylorMap (C.ofRadicalEq h) b τ :=
  ⟨hτ.constantCoeff_eq, hτ.map_mono, hτ.map_param, hτ.map_pBasis⟩

/-- The lifting property for `C.ofRadicalEq h` is the lifting property for `C`. -/
theorem LogChart.hasLogLifting_ofRadicalEq {p : ℕ} {C : LogChart R P} (h : P.radical = P'.radical)
    {s : ℕ} {b : Fin s → R} : (C.ofRadicalEq h).HasLogLifting p b ↔ C.HasLogLifting p b :=
  Iff.rfl

/-- The lifting property descends along a ring isomorphism `ψ : R ≃+* R'`: if `R'` has it for the
transported chart and `ψ ∘ b`, then `R` has it for `C` and `b`. -/
theorem LogChart.HasLogLifting.of_mapEquiv {p : ℕ} {C : LogChart R P} {s : ℕ} {b : Fin s → R}
    (ψ : R ≃+* R') {Q : Ideal R'} (hP : P.map ψ = Q)
    (h : (C.mapEquiv ψ hP).HasLogLifting p fun m => ψ (b m)) : C.HasLogLifting p b := by
  intro S _ 𝔫 h𝔫 hpS u e y z he0 he hue huy huz
  let u' : R' →+* S ⧸ 𝔫 := u.comp (ψ.symm : R' →+* R)
  have hu' : ∀ x, u' (ψ x) = u x := fun x => congrArg u (ψ.symm_apply_apply x)
  obtain ⟨v, ⟨hv1, hv2, hv3, hv4⟩, huniq⟩ := h S 𝔫 h𝔫 hpS u' e y z he0 he
    (fun a => (hue a).trans (hu' _).symm) (fun l => (huy l).trans (hu' _).symm)
    (fun m => (huz m).trans (hu' _).symm)
  refine ⟨v.comp (ψ : R →+* R'), ⟨RingHom.ext fun x => ?_, hv2, hv3, hv4⟩, ?_⟩
  · rw [← hu' x]
    exact RingHom.congr_fun hv1 (ψ x)
  · rintro v' ⟨hw1, hw2, hw3, hw4⟩
    have hv' : v'.comp (ψ.symm : R' →+* R) = v := by
      refine huniq _ ⟨RingHom.ext fun x => ?_, fun a => ?_, fun l => ?_, fun m => ?_⟩
      · exact RingHom.congr_fun hw1 (ψ.symm x)
      · exact (congrArg v' (ψ.symm_apply_apply _)).trans (hw2 a)
      · exact (congrArg v' (ψ.symm_apply_apply _)).trans (hw3 l)
      · exact (congrArg v' (ψ.symm_apply_apply _)).trans (hw4 m)
    refine RingHom.ext fun x => ?_
    rw [← hv']
    exact (congrArg v' (ψ.symm_apply_apply x)).symm

end Chart

namespace WallQuotient.HomChart

variable {F : Type u} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {π : Ideal (Localization.AtPrime y)}

/-- **The ring-level descent** (step 3 of the paper proof of (A')). Let `D_y` have a homogeneous
chart for `π` with free weights in `H_y = eℤ`, `e ≥ 1`, `y` homogeneous, and let `P₀` be an ideal
of `B₀` with the radical of `π ∩ B₀`. Assume that `B₀` and `D_y` have the lifting property for
every log chart and lifts of an absolute `p`-basis. Then for lifts `b₀` of an absolute `p`-basis of
`κ(B₀)` there are a log chart `C₀` of `B₀` for `P₀` and a log Taylor map `τ₀` for `C₀` and `b₀`
with `Tc_{τ'}(J D_y) = Tc_{τ₀}(J) D_y` for every ideal `J` of `B₀` and every log Taylor map `τ'` of
`D_y` for `π` and lifts of an absolute `p`-basis. -/
theorem exists_taylorCoeffIdeal_locMap_eq [IsNoetherianRing D] {p : ℕ} [Fact p.Prime]
    (Ch : HomChart D y π) (hD : IsGraded D) (hy : IsHomogeneousPrime D y) {e : ℕ} [NeZero e]
    (he : unitDegrees D y = AddSubgroup.zmultiples (e : ℤ))
    (hW0 : ∀ k, Ch.dz k ∈ unitDegrees D y) {P₀ : Ideal (degZero D y)}
    (hP₀ : (π.comap (locMap D y)).radical = P₀.radical) (hp : (p : degZero D y) = 0)
    [ExpChar (ResidueField (degZero D y)) p] [ExpChar (ResidueField (Localization.AtPrime y)) p]
    (hL₀ : ∀ (C : LogChart (degZero D y) P₀) {s : ℕ} (b : Fin s → degZero D y),
      IsAbsolutePBasis p (fun m => residue _ (b m)) → C.HasLogLifting p b)
    (hL : ∀ (C : LogChart (Localization.AtPrime y) π) {s : ℕ}
      (b : Fin s → Localization.AtPrime y),
      IsAbsolutePBasis p (fun m => residue _ (b m)) → C.HasLogLifting p b)
    {s₀ : ℕ} {b₀ : Fin s₀ → degZero D y} (hb₀ : IsAbsolutePBasis p fun m => residue _ (b₀ m)) :
    ∃ (C₀ : LogChart (degZero D y) P₀)
      (τ₀ : degZero D y →+* MvPowerSeries (C₀.TaylorVars s₀) (degZero D y)),
      IsLogTaylorMap C₀ b₀ τ₀ ∧
        ∀ (C' : LogChart (Localization.AtPrime y) π) {s' : ℕ}
          {b' : Fin s' → Localization.AtPrime y}, IsAbsolutePBasis p (fun m => residue _ (b' m)) →
          ∀ {τ' : Localization.AtPrime y →+* MvPowerSeries (C'.TaylorVars s')
            (Localization.AtPrime y)}, IsLogTaylorMap C' b' τ' → ∀ J : Ideal (degZero D y),
            taylorCoeffIdeal τ' (J.map (locMap D y)) = (taylorCoeffIdeal τ₀ J).map (locMap D y) := by
  have hH : ∀ d ∈ unitDegrees D y, (e : ℤ) ∣ d := fun d hd ↦ by
    rw [he] at hd
    exact Int.mem_zmultiples_iff.mp hd
  have he' : (e : ℤ) ∈ unitDegrees D y := by
    rw [he]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨υ, hυ0, hυ, hυ'⟩ := mem_unitDegrees.mp he'
  have hW0' : ∀ k, (e : ℤ) ∣ Ch.dz k := fun k ↦ hH _ (hW0 k)
  -- The chart of `B₀` and its log Taylor map.
  let Z₀ := Ch.zeroChart e hD hυ hυ' hυ0 hH hW0'
  have hLZ : Z₀.HasLogLifting p b₀ := (LogChart.hasLogLifting_ofRadicalEq hP₀).1 (hL₀ _ b₀ hb₀)
  obtain ⟨τ₀, hτ₀, -⟩ := Z₀.existsUnique_isLogTaylorMap hLZ hp
  -- The upstairs `p`-basis `(υ t^e, b₀)` and the log Taylor map of `D_y`.
  have hp' : (p : Localization.AtPrime y) = 0 := by
    rw [← map_natCast (locMap D y), hp, map_zero]
  let B : Fin (s₀ + 1) → Localization.AtPrime y :=
    Fin.cons (frac D y υ e) fun m ↦ locMap D y (b₀ m)
  have hB : IsAbsolutePBasis p fun m ↦ residue _ (B m) :=
    isAbsolutePBasis_residue_cons hD hy hυ hυ' hυ0 hH hb₀
  have hLB := hL Ch.chart B hB
  obtain ⟨τ, hτ, -⟩ := Ch.chart.existsUnique_isLogTaylorMap hLB hp'
  refine ⟨Z₀.ofRadicalEq hP₀, τ₀, hτ₀.ofRadicalEq hP₀, fun C' s' b' hb' τ' hτ' J ↦ ?_⟩
  rw [taylorCoeffIdeal_eq_of_isLogTaylorMap (hL C' b' hb') hLB hp' hτ' hτ]
  exact taylorCoeffIdeal_locMap_eq hD hυ hυ' hυ0 hH hW0' hLZ hp hτ₀ hτ
    (ι' := Fin.succ) (Fin.succ_injective _) (fun _ ↦ rfl) (μ := 0)
    (fun m ↦ Fin.succ_ne_zero m) rfl J

end WallQuotient.HomChart

namespace WallQuotient

variable {F : Type u} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- The map `φ = e ∘ ι ∘ e₀` from a ring isomorphic to `B₀` to a ring isomorphic to `D_y` is
injective on radicals: `√(I R ∩ R₀) = √I`. -/
theorem radical_comap_map_wall (hD : IsGraded D) {R₀ R : Type*} [CommRing R₀] [CommRing R]
    (e₀ : R₀ ≃+* degZero D y) (e : Localization.AtPrime y ≃+* R) (I : Ideal R₀) :
    ((I.map (((e : Localization.AtPrime y →+* R).comp (locMap D y)).comp
      (e₀ : R₀ →+* degZero D y))).comap (((e : Localization.AtPrime y →+* R).comp
        (locMap D y)).comp (e₀ : R₀ →+* degZero D y))).radical = I.radical := by
  rw [← Ideal.map_map, ← Ideal.map_map, ← Ideal.comap_comap, ← Ideal.comap_comap,
    Ideal.comap_map_of_bijective (e : Localization.AtPrime y →+* R) e.bijective, ← Ideal.comap_radical, ← Ideal.comap_radical,
    radical_comap_map_locMap hD, Ideal.comap_radical, Ideal.comap_map_of_bijective (e₀ : R₀ →+* degZero D y) e₀.bijective]

end WallQuotient

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {Z : Scheme.{u}} {ρ : Z ⟶ C.frame.X} {z : Z}

/-- The boundary `π_T` of `A_T` at a point of `Z` is `π_S t_v`, for `T = S ∪ {v}`. -/
theorem Restricts.pullbackIdealAt_cubeBoundary (hq : C.Restricts C₀ q) {v : T}
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S) :
    pullbackIdealAt ρ C.cubeBoundary z = pullbackIdealAt (ρ ≫ q) C₀.cubeBoundary z *
      Ideal.span {ρ.stalkMap z (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v))} := by
  have hvT : (v : Patching.Var) ∈ T \ S := Finset.mem_sdiff.2 ⟨v.2, hv⟩
  have hone : ∀ v' : ULift.{u} ↥(T \ S), v' ≠ ULift.up ⟨v, hvT⟩ →
      C.frame.X.presheaf.germ ⊤ (ρ z) trivial
        ((C.sdiffCoords S).appTop (AffineSpace.coord A.X v')) = 1 := by
    rintro ⟨⟨v', hv'⟩⟩ hne
    refine (hne ?_).elim
    have h := Finset.mem_sdiff.1 hv'
    rw [hT, Finset.mem_insert] at h
    obtain ⟨h | h, h'⟩ := h
    · subst h
      rfl
    · exact (h' h).elim
  have hprod : (∏ v' : ULift.{u} ↥(T \ S), C.frame.X.presheaf.germ ⊤ (ρ z) trivial
      ((C.sdiffCoords S).appTop (AffineSpace.coord A.X v'))) =
      C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v) := by
    rw [Fintype.prod_eq_single _ hone]
    simp only [sdiffCoords, AffineSpace.homOfVector_appTop_coord]
  rw [pullbackIdealAt, hq.stalkIdeal_cubeBoundary_sdiff, Ideal.map_mul, Ideal.map_span,
    Set.image_singleton, hprod, pullbackIdealAt_comp]

/-- (H3) puts `a 𝒪` under every prime containing `t_v`: if `(t)^N c^M = a^M` with `N ≥ 1`, then
`a ⊆ √(t)`. -/
theorem le_radical_of_span_pow_mul_eq {R : Type*} [CommRing R] {t : R} {a c : Ideal R} {M N : ℕ}
    (hN : 0 < N) (h : Ideal.span {t} ^ N * c ^ M = a ^ M) : a ≤ (Ideal.span {t}).radical := by
  intro x hx
  refine ⟨M, ?_⟩
  have hx' : x ^ M ∈ a ^ M := Ideal.pow_mem_pow hx M
  rw [← h] at hx'
  have hle : Ideal.span {t} ^ N * c ^ M ≤ Ideal.span {t} ^ N :=
    Ideal.mul_le.2 fun r hr r' _ => Ideal.mul_mem_right r' _ hr
  exact Ideal.pow_le_self hN.ne' (hle hx')

/-- Let `φ` map the local ring of `Y` at `z₀` to that of `Z` at `z`, compatibly with
`ρ₀ : Y ⟶ X_S` and `q ∘ ρ` on the germs of `X_S`. Then `φ` maps `J 𝒪_{Y,z₀}` onto `J 𝒪_{Z,z}`
for every ideal `J` of `X_S`. -/
theorem map_pullbackIdealAt_of_germ {Y : Scheme.{u}} {ρ₀ : Y ⟶ C₀.frame.X} {z₀ : Y}
    (hz₀ : ρ₀ z₀ = q (ρ z)) (φ : Y.presheaf.stalk z₀ →+* Z.presheaf.stalk z)
    (hφ : ∀ (U : C₀.frame.X.Opens) (hU : q (ρ z) ∈ U) (f : Γ(C₀.frame.X, U)),
      φ (Y.presheaf.germ (ρ₀ ⁻¹ᵁ U) z₀ (show ρ₀ z₀ ∈ U by rw [hz₀]; exact hU) (ρ₀.app U f)) =
        Z.presheaf.germ (ρ ⁻¹ᵁ (q ⁻¹ᵁ U)) z hU (ρ.app _ (q.app U f)))
    (J : C₀.frame.X.IdealSheafData) :
    (pullbackIdealAt ρ₀ J z₀).map φ = pullbackIdealAt (ρ ≫ q) J z := by
  obtain ⟨U₀, hxU⟩ := exists_affineOpens_mem (q (ρ z))
  have hx₀ : ρ₀ z₀ ∈ U₀.1 := by
    rw [hz₀]
    exact hxU
  rw [pullbackIdealAt_comp, pullbackIdealAt, pullbackIdealAt, stalkIdeal_eq_map_germ _ U₀ hx₀,
    stalkIdeal_eq_map_germ _ U₀ hxU]
  simp only [Ideal.map_map]
  refine congrArg (Ideal.map · _) (RingHom.ext fun f => ?_)
  change φ (ρ₀.stalkMap z₀ (C₀.frame.X.presheaf.germ U₀.1 (ρ₀ z₀) hx₀ f)) =
    ρ.stalkMap z (q.stalkMap (ρ z) (C₀.frame.X.presheaf.germ U₀.1 (q (ρ z)) hxU f))
  rw [Scheme.Hom.germ_stalkMap_apply, hφ U₀.1 hxU f, Scheme.Hom.germ_stalkMap_apply]
  exact (Scheme.Hom.germ_stalkMap_apply ρ (q ⁻¹ᵁ U₀.1) z hxU _).symm

/-- **The radical identity** (item (A'.4e1) of the plan for P2). Let `φ` map the local ring of `Y`
at `z₀` to that of `Z` at `z`, compatibly with `ρ₀ : Y ⟶ X_S` and `q ∘ ρ` on the germs of `X_S`,
and injectively on radicals. Let `a` be admissible for `π_S` with `a 𝒪_{Z,z} ⊆ √(t_v)`, which
holds under (H3) (`le_radical_of_span_pow_mul_eq`). Then `√(π_T 𝒪_{Z,z} ∩ 𝒪_{Y,z₀}) =
√(π_S 𝒪_{Y,z₀})`. -/
theorem Restricts.radical_comap_pullbackIdealAt_cubeBoundary (hq : C.Restricts C₀ q) {v : T}
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {a : C₀.frame.X.IdealSheafData} (ha : IsAdmissible C₀.cubeBoundary a)
    (hat : pullbackIdealAt (ρ ≫ q) a z ≤ (Ideal.span
      {ρ.stalkMap z (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v))}).radical)
    {Y : Scheme.{u}} {ρ₀ : Y ⟶ C₀.frame.X} {z₀ : Y} (hz₀ : ρ₀ z₀ = q (ρ z))
    (φ : Y.presheaf.stalk z₀ →+* Z.presheaf.stalk z)
    (hφ : ∀ (U : C₀.frame.X.Opens) (hU : q (ρ z) ∈ U) (f : Γ(C₀.frame.X, U)),
      φ (Y.presheaf.germ (ρ₀ ⁻¹ᵁ U) z₀ (show ρ₀ z₀ ∈ U by rw [hz₀]; exact hU) (ρ₀.app U f)) =
        Z.presheaf.germ (ρ ⁻¹ᵁ (q ⁻¹ᵁ U)) z hU (ρ.app _ (q.app U f)))
    (hrad : ∀ I : Ideal (Y.presheaf.stalk z₀), ((I.map φ).comap φ).radical = I.radical) :
    ((pullbackIdealAt ρ C.cubeBoundary z).comap φ).radical =
      (pullbackIdealAt ρ₀ C₀.cubeBoundary z₀).radical := by
  obtain ⟨t, ht⟩ : ∃ t, ρ.stalkMap z (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v)) = t :=
    ⟨_, rfl⟩
  rw [ht] at hat
  rw [hq.pullbackIdealAt_cubeBoundary hv hT, ht]
  -- The image of `π_S 𝒪_{Y,z₀}` is `π_S 𝒪_{Z,z}`.
  have hmap := map_pullbackIdealAt_of_germ hz₀ φ hφ C₀.cubeBoundary
  -- `π_S 𝒪_{Z,z} ⊆ √(a 𝒪_{Z,z}) ⊆ √(t)`.
  have hSt : pullbackIdealAt (ρ ≫ q) C₀.cubeBoundary z ≤ (Ideal.span {t}).radical := by
    refine (Ideal.map_mono (ha.stalkIdeal_le_radical _)).trans
      ((Ideal.map_radical_le _).trans ?_)
    rw [← Ideal.radical_idem (Ideal.span {t})]
    exact Ideal.radical_mono hat
  obtain ⟨P, hP⟩ : ∃ P, pullbackIdealAt (ρ ≫ q) C₀.cubeBoundary z = P := ⟨_, rfl⟩
  rw [hP] at hmap hSt ⊢
  refine le_antisymm ?_ (Ideal.radical_le_radical_iff.2 fun x hx => ?_)
  · rw [← hrad (pullbackIdealAt ρ₀ C₀.cubeBoundary z₀), hmap]
    exact Ideal.radical_mono (Ideal.comap_mono (Ideal.mul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha))
  · have hx' : φ x ∈ P := hmap ▸ Ideal.mem_map_of_mem φ hx
    obtain ⟨n, hn⟩ := hSt hx'
    rw [← Ideal.comap_radical]
    rw [Ideal.mem_comap]
    exact ⟨n + 1, by rw [pow_succ']; exact Ideal.mul_mem_mul hx' hn⟩

end LinkFrame.CubeFrame

end Singularity
