/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealRegular
import Singularity.Surface.Blowup.StalkInvertible
import Singularity.Scheme.IdealComap

/-!
# The charts of the blowup `W` of Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `A = k[x, y, z]/(z^2 + x^3 + y^3)`, with `𝔪 = (x, y, z)` and `J = (z^2) + z 𝔪^2 + 𝔪^4`, and
let `w : W ⟶ X = Spec A` be the blowup along `𝔪 J`. This file covers `W` by open charts
`Spec C ⟶ W` whose rings `C` are the explicit rings of
`Singularity.Surface.Examples.DFourOneIdealCharts`, and it computes the stalks of an ideal sheaf
pulled back from `X` in such a chart. Claims (c) and (d) of Proposition 2.5.2 are about the ideal
sheaf `𝔪 𝒪_W`, and these charts reduce them to computations in polynomial rings.

## Main results

* `Singularity.DFourOneIdeal.map_stalkIdeal_comap_specIdealSheaf`: if `j : Spec C ⟶ W` lies over
  `Spec φ : Spec C ⟶ Spec R`, then the stalk of `I 𝒪_W` at `j p` is `I C_p`.
* `Singularity.DFourOneIdeal.exists_openImmersion_idealChart_of_isBlowup`: a blowup `Z ⟶ X` along
  `D` is covered, over an affine open `Spec B` of `X` with `D|_{Spec B} = Q`, by the charts
  `Spec B[Q/g_i]` for generators `g_i` of `Q`.
* `Singularity.DFourOneIdeal.exists_isOpenChartAt_of_isBlowup_mul_idealJ`: every point of `W` lies on an
  open chart `Spec C ⟶ W` over `X`, where `C` is `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`,
  `k[Y, W, W⁻¹]`, `k[Y, R]` or `k[X, Y, (X^3 + Y^3)⁻¹]`, and the map `A → C` is explicit.
* `Singularity.DFourOneIdeal.exists_isOpenChart_s`: `W` has open charts `Spec k[Y, R] ⟶ W` over
  `X`, one for each order of `x` and `y`.
* `Singularity.DFourOneIdeal.map_maxIdeal_eq_span_of_dvd`: on the first three kinds of chart,
  `𝔪 C` is principal.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Singularity.Algebra Ideal MvPolynomial

universe u

namespace Singularity.DFourOneIdeal

/-! ### Stalks of a pulled back ideal sheaf in an affine chart -/

/-- **Stalks in an affine chart.** Let `w : W ⟶ Spec R` and let `j : Spec C ⟶ W` lie over
`Spec φ`. For an ideal `I` of `R` and a prime `p` of `C`, the stalk of `I 𝒪_W` at `j p`, carried
to `C_p` by the stalk map of `j`, is `I C_p`. -/
theorem map_stalkIdeal_comap_specIdealSheaf {R C : Type u} [CommRing R] [CommRing C]
    {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)} {j : Spec (CommRingCat.of C) ⟶ W}
    {φ : R →+* C} (hj : j ≫ w = Spec.map (CommRingCat.ofHom φ)) (I : Ideal R)
    (p : PrimeSpectrum C) :
    (stalkIdeal ((specIdealSheaf I).comap w) (j p)).map
        (j.stalkMap p ≫ (Spec.stalkIso (CommRingCat.of C) p).hom).hom =
      I.map ((algebraMap C (Localization.AtPrime p.asIdeal)).comp φ) := by
  have h1 := stalkIdeal_comap ((specIdealSheaf I).comap w) j p
  have h2 := stalkIdeal_comap (specIdealSheaf I) (Spec.map (CommRingCat.ofHom φ)) p
  have h3 : ((specIdealSheaf I).comap w).comap j =
      (specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φ)) := by
    rw [← Scheme.IdealSheafData.comap_comp, hj]
  have key : (stalkIdeal ((specIdealSheaf I).comap w) (j p)).map (j.stalkMap p).hom =
      (I.map ((algebraMap C (Localization.AtPrime p.asIdeal)).comp φ)).map
        (Spec.stalkIso (CommRingCat.of C) p).inv.hom :=
    (h1.symm.trans ((congrArg (fun J => stalkIdeal J p) h3).trans h2)).trans
      (map_stalkIdeal_specIdealSheaf φ I p)
  rw [CommRingCat.hom_comp, ← Ideal.map_map, key, Ideal.map_map, ← CommRingCat.hom_comp,
    Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

/-! ### Charts of a blowup -/

/-- **The charts of a blowup over an affine open.** Let `q : Z ⟶ X` be the blowup along `D`, and
let `ι : Spec B ⟶ X` be an open immersion with `B` Noetherian and `D|_{Spec B}` the ideal sheaf of
`Q = (g_1, ..., g_n)`. Every point `P` of `Z` over `Spec B` lies on an open chart
`Spec B[Q/g_i] ⟶ Z` over `Spec B`. -/
theorem exists_openImmersion_idealChart_of_isBlowup {X Z : Scheme.{u}} {q : Z ⟶ X}
    {D : X.IdealSheafData} (hq : IsBlowup q D) {B : Type u} [CommRing B] [IsNoetherianRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ι] {Q : Ideal B}
    (hD : D.comap ι = specIdealSheaf Q) {n : ℕ} (g : Fin n → B) (hg : span (Set.range g) = Q)
    {P : Z} (hP : q P ∈ Set.range ι) :
    ∃ (i : Fin n) (_ : g i ∈ Q) (j : Spec (CommRingCat.of (idealChart Q (g i))) ⟶ Z),
      IsOpenImmersion j ∧ P ∈ Set.range j ∧
        j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap B _)) ≫ ι := by
  have hb := hq.pullback_snd ι
  rw [hD] at hb
  obtain ⟨e, he⟩ := hb.exists_iso (isBlowup_blowupSchemeToSpec Q)
  have hP' : P ∈ Set.range (pullback.fst q ι) := by
    rw [Scheme.Pullback.range_fst]
    exact hP
  obtain ⟨P', rfl⟩ := hP'
  obtain ⟨i, hi, hmem⟩ := exists_mem_blowupSchemeChartOpen g hg (e.hom P')
  obtain ⟨p, hp⟩ := exists_blowupSchemeChartι_eq_of_mem hi hmem
  refine ⟨i, hi, blowupSchemeChartι hi ≫ e.inv ≫ pullback.fst q ι, inferInstance, ⟨p, ?_⟩, ?_⟩
  · show pullback.fst q ι (e.inv (blowupSchemeChartι hi p)) = _
    rw [hp, Scheme.hom_inv_apply]
  · rw [Category.assoc, Category.assoc, pullback.condition, ← he, Category.assoc,
      Iso.inv_hom_id_assoc, ← Category.assoc, blowupSchemeChartι_toSpec]

/-- **A chart of a blowup over an affine open.** Let `q : Z ⟶ X` be the blowup along `D`, and let
`ι : Spec B ⟶ X` be an open immersion with `B` Noetherian and `D|_{Spec B}` the ideal sheaf of `Q`.
For `g ∈ Q` there is an open immersion `Spec B[Q/g] ⟶ Z` over `Spec B`. -/
theorem exists_openImmersion_idealChart_of_isBlowup_of_mem {X Z : Scheme.{u}} {q : Z ⟶ X}
    {D : X.IdealSheafData} (hq : IsBlowup q D) {B : Type u} [CommRing B] [IsNoetherianRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ι] {Q : Ideal B}
    (hD : D.comap ι = specIdealSheaf Q) {g : B} (hg : g ∈ Q) :
    ∃ j : Spec (CommRingCat.of (idealChart Q g)) ⟶ Z, IsOpenImmersion j ∧
      j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap B _)) ≫ ι := by
  have hb := hq.pullback_snd ι
  rw [hD] at hb
  obtain ⟨e, he⟩ := hb.exists_iso (isBlowup_blowupSchemeToSpec Q)
  refine ⟨blowupSchemeChartι hg ≫ e.inv ≫ pullback.fst q ι, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← he, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, blowupSchemeChartι_toSpec]

/-- The scheme `W` over `Spec R` has an open chart `j : Spec C ⟶ W` over `Spec φ`, that is, an
open immersion `j` with `j ≫ w = Spec φ`. -/
def IsOpenChart {R : Type u} [CommRing R] {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of R))
    (C : Type u) [CommRing C] (φ : R →+* C) : Prop :=
  ∃ j : Spec (CommRingCat.of C) ⟶ W, IsOpenImmersion j ∧ j ≫ w = Spec.map (CommRingCat.ofHom φ)

/-- An open chart `Spec C ⟶ W` over `Spec φ` gives an open chart `Spec T ⟶ W` over
`Spec (e ∘ φ)` for a ring isomorphism `e : C ≃ T`. -/
theorem IsOpenChart.ringEquiv {R C T : Type u} [CommRing R] [CommRing C] [CommRing T]
    {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)} {φ : R →+* C} (h : IsOpenChart w C φ)
    (e : C ≃+* T) : IsOpenChart w T ((e : C →+* T).comp φ) := by
  obtain ⟨j, hj, hjw⟩ := h
  refine ⟨Spec.map e.toCommRingCatIso.hom ≫ j, inferInstance, ?_⟩
  rw [Category.assoc, hjw, ← Spec.map_comp]
  rfl

/-- The point `P` of a scheme `W` over `Spec R` lies on an open chart `j : Spec C ⟶ W` over
`Spec φ`, that is, `j` is an open immersion with `P` in its image and `j ≫ w = Spec φ`. -/
def IsOpenChartAt {R : Type u} [CommRing R] {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of R))
    (P : W) (C : Type u) [CommRing C] (φ : R →+* C) : Prop :=
  ∃ j : Spec (CommRingCat.of C) ⟶ W, IsOpenImmersion j ∧ P ∈ Set.range j ∧
    j ≫ w = Spec.map (CommRingCat.ofHom φ)

/-- An open chart `Spec C ⟶ W` over `Spec φ` gives an open chart `Spec T ⟶ W` over
`Spec (e ∘ φ)` for a ring isomorphism `e : C ≃ T`. -/
theorem IsOpenChartAt.ringEquiv {R C T : Type u} [CommRing R] [CommRing C] [CommRing T]
    {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)} {P : W} {φ : R →+* C}
    (h : IsOpenChartAt w P C φ) (e : C ≃+* T) :
    IsOpenChartAt w P T ((e : C →+* T).comp φ) := by
  obtain ⟨j, hj, ⟨p, rfl⟩, hjw⟩ := h
  let E := e.toCommRingCatIso
  refine ⟨Spec.map E.hom ≫ j, inferInstance, ⟨(asIso (Spec.map E.hom)).inv p, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply]
    exact congrArg _ (Scheme.inv_hom_apply (asIso (Spec.map E.hom)) p)
  · rw [Category.assoc, hjw, ← Spec.map_comp]
    rfl

/-- If `b` and `c` are multiples of `a`, then `(a, b, c) = (a)`. -/
theorem map_maxIdeal_eq_span_of_dvd {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {a b c : R} {u v : S} (hb : ψ b = ψ a * u) (hc : ψ c = ψ a * v) :
    (maxIdeal a b c).map ψ = span {ψ a} := by
  rw [map_maxIdeal]
  refine le_antisymm (span_three_le dvd_rfl ⟨u, hb⟩ ⟨v, hc⟩) ?_
  rw [span_le, Set.singleton_subset_iff]
  exact mem_maxIdeal_x

/-- The values of `E ∘ g ∘ f` at `ι c`, `a`, `b` and `z`, for `f b = f a u` and `f z = f a v`. -/
theorem ringEquiv_comp_values {k A B C D : Type*} [Semiring k] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (ι : k →+* A) (f : A →+* B) (g : B →+* C) (E : C ≃+* D)
    {a b z : A} {u v : B} (hb : f b = f a * u) (hz : f z = f a * v) {T : k → D} {X Y Z : D}
    (hk : ∀ c, E (g ((f.comp ι) c)) = T c) (hX : E (g (f a)) = X) (hY : E (g u) = Y)
    (hZ : E (g v) = Z) :
    (∀ c, (E : C →+* D).comp (g.comp f) (ι c) = T c) ∧ (E : C →+* D).comp (g.comp f) a = X ∧
      (E : C →+* D).comp (g.comp f) b = X * Y ∧ (E : C →+* D).comp (g.comp f) z = X * Z := by
  refine ⟨hk, hX, ?_, ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, hb, map_mul, map_mul]
    exact congrArg₂ (· * ·) hX hY
  · rw [RingHom.comp_apply, RingHom.comp_apply, hz, map_mul, map_mul]
    exact congrArg₂ (· * ·) hX hZ

/-- A property of one of the three entries of `![u, v, s]` holds for `u`, for `v` or for `s`. -/
theorem exists_fin_three_or {B : Type*} {p : B → Prop} {u v s : B} (h : ∃ i, p (![u, v, s] i)) :
    p u ∨ p v ∨ p s := by
  obtain ⟨i, h⟩ := h
  fin_cases i
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-! ### The charts of `W` -/

section Cubic

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}

local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})
local notation "u₂" => algebraMap (MvPolynomial (Fin 2) k) (ChartTwo k)
local notation "u₀" => algebraMap (MvPolynomial (Fin 2) k) (ChartZ k)

/-- Let `e : W ≅ Z` identify `W` with the blowup `q : Z ⟶ X_1` along `I_Q`. A point of `W` over the
chart `Spec A[𝔪/a]` of `X_1`, where `I_Q = (g_1, ..., g_n)` there, lies on an open chart
`Spec A[𝔪/a][I_Q/g_i] ⟶ W` over `X`. -/
theorem exists_isOpenChartAt_of_mem_chartOpen [IsNoetherianRing A]
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) {W Z : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
    {q : Z ⟶ blowupScheme (maxIdeal x y z)} (hq : IsBlowup q (idealQ hf)) (e : W ≅ Z)
    (he : e.hom ≫ q ≫ blowupSchemeToSpec _ = w) {a : A} (ha : a ∈ maxIdeal x y z)
    {Q : Ideal (idealChart (maxIdeal x y z) a)}
    (hD : (idealQ hf).comap (blowupSchemeChartι ha) = specIdealSheaf Q) {n : ℕ}
    (g : Fin n → idealChart (maxIdeal x y z) a) (hg : span (Set.range g) = Q) {P : W}
    (hP : q (e.hom P) ∈ blowupSchemeChartOpen ha) :
    ∃ i, IsOpenChartAt w P (idealChart Q (g i))
      ((algebraMap (idealChart (maxIdeal x y z) a) (idealChart Q (g i))).comp
        (algebraMap A (idealChart (maxIdeal x y z) a))) := by
  have := isNoetherianRing_idealChart (maxIdeal x y z) a
  obtain ⟨i, -, j, hj, ⟨p, hp⟩, hjq⟩ := exists_openImmersion_idealChart_of_isBlowup hq _ hD g hg
    (exists_blowupSchemeChartι_eq_of_mem ha hP)
  refine ⟨i, j ≫ e.inv, inferInstance, ⟨p, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply, hp, Scheme.hom_inv_apply]
  · rw [← he, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hjq, Category.assoc,
      blowupSchemeChartι_toSpec, ← Spec.map_comp]
    rfl

/-- Let `e : W ≅ Z` identify `W` with the blowup `q : Z ⟶ X_1` along `I_Q`. For `g` in `I_Q` on the
chart `Spec A[𝔪/a]` of `X_1`, there is an open chart `Spec A[𝔪/a][I_Q/g] ⟶ W` over `X`. -/
theorem isOpenChart_of_mem [IsNoetherianRing A] (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    {W Z : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
    {q : Z ⟶ blowupScheme (maxIdeal x y z)} (hq : IsBlowup q (idealQ hf)) (e : W ≅ Z)
    (he : e.hom ≫ q ≫ blowupSchemeToSpec _ = w) {a : A} (ha : a ∈ maxIdeal x y z)
    {Q : Ideal (idealChart (maxIdeal x y z) a)}
    (hD : (idealQ hf).comap (blowupSchemeChartι ha) = specIdealSheaf Q)
    {g : idealChart (maxIdeal x y z) a} (hg : g ∈ Q) :
    IsOpenChart w (idealChart Q g)
      ((algebraMap (idealChart (maxIdeal x y z) a) (idealChart Q g)).comp
        (algebraMap A (idealChart (maxIdeal x y z) a))) := by
  have := isNoetherianRing_idealChart (maxIdeal x y z) a
  obtain ⟨j, hj, hjq⟩ := exists_openImmersion_idealChart_of_isBlowup_of_mem hq _ hD hg
  refine ⟨j ≫ e.inv, inferInstance, ?_⟩
  rw [← he, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hjq, Category.assoc,
    blowupSchemeChartι_toSpec, ← Spec.map_comp]
  rfl

/-- The three generators `x, z_1, 1 + y_1^3` of the ideal `Q` of the chart `A[M/x]`. -/
theorem span_range_chartQ {M : Ideal A} (hy : y ∈ M) (hz : z ∈ M) :
    span (Set.range ![algebraMap A (idealChart M x) x, idealChartDiv hz x,
      1 + idealChartDiv hy x ^ 3]) = chartQ (x := x) hy hz := by
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rfl

section XChart

variable {a b : A} {M : Ideal A} (hb : b ∈ M) (hz : z ∈ M)

local notation "Bₐ" => idealChart M a
local notation "Qₐ" => chartQ (x := a) hb hz
local notation "ψ₁" =>
  RingHom.comp (algebraMap Bₐ (idealChart Qₐ (algebraMap A Bₐ a))) (algebraMap A Bₐ)
local notation "ψ₂" =>
  RingHom.comp (algebraMap Bₐ (idealChart Qₐ (idealChartDiv hz a))) (algebraMap A Bₐ)
local notation "ψ₃" =>
  RingHom.comp (algebraMap Bₐ (idealChart Qₐ (1 + idealChartDiv hb a ^ 3))) (algebraMap A Bₐ)

/-- The points of `W` over the chart `A[M/a]` of `X_1`, sorted into the three charts of the
blowup along `Q`. -/
theorem isOpenChartAt_cases {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)} {P : W}
    (h : ∃ i, IsOpenChartAt w P (idealChart Qₐ (![algebraMap A Bₐ a, idealChartDiv hz a,
      1 + idealChartDiv hb a ^ 3] i)) ((algebraMap Bₐ (idealChart Qₐ (![algebraMap A Bₐ a,
        idealChartDiv hz a, 1 + idealChartDiv hb a ^ 3] i))).comp (algebraMap A Bₐ))) :
    IsOpenChartAt w P (idealChart Qₐ (algebraMap A Bₐ a)) ψ₁ ∨
      IsOpenChartAt w P (idealChart Qₐ (idealChartDiv hz a)) ψ₂ ∨
        IsOpenChartAt w P (idealChart Qₐ (1 + idealChartDiv hb a ^ 3)) ψ₃ :=
  exists_fin_three_or (p := fun g => IsOpenChartAt w P (idealChart Qₐ g)
    ((algebraMap Bₐ (idealChart Qₐ g)).comp (algebraMap A Bₐ))) h

/-- The charts of `W` over the chart `A[M/a]` of `X_1`, for `(a, b)` equal to `(x, y)` or
`(y, x)`: each point lies on an open chart `Spec C ⟶ W` with `C` one of the rings of the charts
`B[Q/a]`, `B[Q/z_1]` and `B[Q/s]` of `B = A[M/a]`. -/
theorem isOpenChartAt_models (hP : IsCubicPresentation k a b z) (hM : M = maxIdeal a b z)
    (hf : z ^ 2 + a ^ 3 + b ^ 3 = 0) {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)} {P : W}
    (h : IsOpenChartAt w P (idealChart Qₐ (algebraMap A Bₐ a)) ψ₁ ∨
      IsOpenChartAt w P (idealChart Qₐ (idealChartDiv hz a)) ψ₂ ∨
        IsOpenChartAt w P (idealChart Qₐ (1 + idealChartDiv hb a ^ 3)) ψ₃) :
    (∃ ψ : A →+* ChartOne k, IsOpenChartAt w P (ChartOne k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = mk₁ (C c)) ∧ ψ a = mk₁ (X 0) ∧
        ψ b = mk₁ (X 0) * mk₁ (X 1) ∧ ψ z = mk₁ (X 0) * (mk₁ (X 0) * mk₁ (X 2))) ∨
    (∃ ψ : A →+* ChartTwo k, IsOpenChartAt w P (ChartTwo k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = u₂ (C c)) ∧ ψ a = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) ∧
        ψ b = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) * u₂ (X 0) ∧
          ψ z = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) * -((1 + u₂ (X 0) ^ 3) * u₂ (X 1))) ∨
    (∃ ψ : A →+* MvPolynomial (Fin 2) k, IsOpenChartAt w P (MvPolynomial (Fin 2) k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = C c) ∧ ψ a = -((1 + X 0 ^ 3) * X 1 ^ 2) ∧
        ψ b = -((1 + X 0 ^ 3) * X 1 ^ 2) * X 0 ∧
          ψ z = -((1 + X 0 ^ 3) * X 1 ^ 2) * ((1 + X 0 ^ 3) * X 1)) := by
  have hB := isChartX hP hM hb hz hf
  have hb' := algebraMap_eq_mul_idealChartDiv (x := a) hb
  have hz' := algebraMap_eq_mul_idealChartDiv (x := a) hz
  rcases h with h | h | h
  · obtain ⟨E, hEk, hEX, hEy, hEz, -⟩ := exists_ringEquiv_idealChart_X₁ hB
    exact Or.inl ⟨_, h.ringEquiv E,
      ringEquiv_comp_values (algebraMap k A) (algebraMap A Bₐ) _ E hb' hz' hEk hEX hEy hEz⟩
  · obtain ⟨E, hEk, hEX, hEy, hEz, -⟩ := exists_ringEquiv_idealChart_z₁ hB
    exact Or.inr (Or.inl ⟨_, h.ringEquiv E,
      ringEquiv_comp_values (algebraMap k A) (algebraMap A Bₐ) _ E hb' hz' hEk hEX hEy hEz⟩)
  · obtain ⟨E, hEk, hEX, hEy, hEz, -⟩ := exists_ringEquiv_idealChart_s hB
    exact Or.inr (Or.inr ⟨_, h.ringEquiv E,
      ringEquiv_comp_values (algebraMap k A) (algebraMap A Bₐ) _ E hb' hz' hEk hEX hEy hEz⟩)

/-- The chart `B[Q/s]` of `W` over the chart `B = A[M/a]` of `X_1` is an open chart
`Spec k[Y, R] ⟶ W` with `a ↦ -(1 + Y^3) R^2`, `b ↦ a Y` and `z ↦ a (1 + Y^3) R`. -/
theorem isOpenChart_s_model (hP : IsCubicPresentation k a b z) (hM : M = maxIdeal a b z)
    (hf : z ^ 2 + a ^ 3 + b ^ 3 = 0) {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
    (h : IsOpenChart w (idealChart Qₐ (1 + idealChartDiv hb a ^ 3)) ψ₃) :
    ∃ ψ : A →+* MvPolynomial (Fin 2) k, IsOpenChart w (MvPolynomial (Fin 2) k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = C c) ∧ ψ a = -((1 + X 0 ^ 3) * X 1 ^ 2) ∧
        ψ b = -((1 + X 0 ^ 3) * X 1 ^ 2) * X 0 ∧
          ψ z = -((1 + X 0 ^ 3) * X 1 ^ 2) * ((1 + X 0 ^ 3) * X 1) := by
  have hB := isChartX hP hM hb hz hf
  obtain ⟨E, hEk, hEX, hEy, hEz, -⟩ := exists_ringEquiv_idealChart_s hB
  exact ⟨_, h.ringEquiv E, ringEquiv_comp_values (algebraMap k A) (algebraMap A Bₐ) _ E
    (algebraMap_eq_mul_idealChartDiv (x := a) hb) (algebraMap_eq_mul_idealChartDiv (x := a) hz)
    hEk hEX hEy hEz⟩

end XChart

/-- **The chart `k[Y, R]` of `W`**, in both orientations. The blowup `w : W ⟶ Spec A` along `𝔪 J`
has open charts `Spec k[Y, R] ⟶ W` over `Spec ψ` with `ψ` sending `(a, b, z)` to
`(-(1 + Y^3) R^2, a Y, a (1 + Y^3) R)`, for `(a, b) = (x, y)` and for `(a, b) = (y, x)`. -/
theorem exists_isOpenChart_s [IsNoetherianRing A] (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    (∃ ψ : A →+* MvPolynomial (Fin 2) k, IsOpenChart w (MvPolynomial (Fin 2) k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = C c) ∧ ψ x = -((1 + X 0 ^ 3) * X 1 ^ 2) ∧
        ψ y = -((1 + X 0 ^ 3) * X 1 ^ 2) * X 0 ∧
          ψ z = -((1 + X 0 ^ 3) * X 1 ^ 2) * ((1 + X 0 ^ 3) * X 1)) ∧
    (∃ ψ : A →+* MvPolynomial (Fin 2) k, IsOpenChart w (MvPolynomial (Fin 2) k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = C c) ∧ ψ y = -((1 + X 0 ^ 3) * X 1 ^ 2) ∧
        ψ x = -((1 + X 0 ^ 3) * X 1 ^ 2) * X 0 ∧
          ψ z = -((1 + X 0 ^ 3) * X 1 ^ 2) * ((1 + X 0 ^ 3) * X 1)) := by
  obtain ⟨Z, q, hq, -⟩ := exists_isBlowup_idealQ hf
  obtain ⟨e, he⟩ := exists_iso_blowup_mul_idealJ hf hw hq
  have hDx : (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_x) =
      specIdealSheaf (chartQ (x := x) (M := maxIdeal x y z) mem_maxIdeal_y mem_maxIdeal_z) :=
    comap_idealQ_chartX hf
  have hDy : (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_y) =
      specIdealSheaf (chartQ (x := y) (y := x) (M := maxIdeal x y z) mem_maxIdeal_x
        mem_maxIdeal_z) :=
    comap_idealQ_chartY hf
  exact ⟨isOpenChart_s_model _ _ hP rfl hf
      (isOpenChart_of_mem hf hq e he _ hDx (s_mem_chartIdeal _ _ _)),
    isOpenChart_s_model _ _ hP.swap (maxIdeal_swap x y z) (by linear_combination hf)
      (isOpenChart_of_mem hf hq e he _ hDy (s_mem_chartIdeal _ _ _))⟩


/-- **The charts of `W`.** Let `A = k[x, y, z]/(z^2 + x^3 + y^3)` and let `w : W ⟶ Spec A` be the
blowup along `𝔪 J`. Every point `P` of `W` lies on an open chart `j : Spec C ⟶ W` with
`j ≫ w = Spec ψ` for a ring map `ψ : A ⟶ C` of one of the following four kinds, where `(a, b)` is
`(x, y)` or `(y, x)`:
* `C = k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)` with `a, b, z ↦ X_0, X_0 X_1, X_0^2 X_2`;
* `C = k[Y, W, W⁻¹]` with `a ↦ -(1 + Y^3) W^2`, `b ↦ a Y` and `z ↦ -a (1 + Y^3) W`;
* `C = k[Y, R]` with `a ↦ -(1 + Y^3) R^2`, `b ↦ a Y` and `z ↦ a (1 + Y^3) R`;
* `C = k[X, Y, (X^3 + Y^3)⁻¹]` with `z` a unit, `x ↦ X z` and `y ↦ Y z`. -/
theorem exists_isOpenChartAt_of_isBlowup_mul_idealJ [IsNoetherianRing A]
    (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) {W : Scheme.{u}}
    {w : W ⟶ Spec (CommRingCat.of A)}
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (P : W) :
    (∃ a b : A, (a = x ∧ b = y ∨ a = y ∧ b = x) ∧
      ((∃ ψ : A →+* ChartOne k, IsOpenChartAt w P (ChartOne k) ψ ∧
        (∀ c, ψ (algebraMap k A c) = mk₁ (C c)) ∧ ψ a = mk₁ (X 0) ∧
          ψ b = mk₁ (X 0) * mk₁ (X 1) ∧ ψ z = mk₁ (X 0) * (mk₁ (X 0) * mk₁ (X 2))) ∨
      (∃ ψ : A →+* ChartTwo k, IsOpenChartAt w P (ChartTwo k) ψ ∧
        (∀ c, ψ (algebraMap k A c) = u₂ (C c)) ∧ ψ a = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) ∧
          ψ b = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) * u₂ (X 0) ∧
            ψ z = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) * -((1 + u₂ (X 0) ^ 3) * u₂ (X 1))) ∨
      (∃ ψ : A →+* MvPolynomial (Fin 2) k, IsOpenChartAt w P (MvPolynomial (Fin 2) k) ψ ∧
        (∀ c, ψ (algebraMap k A c) = C c) ∧ ψ a = -((1 + X 0 ^ 3) * X 1 ^ 2) ∧
          ψ b = -((1 + X 0 ^ 3) * X 1 ^ 2) * X 0 ∧
            ψ z = -((1 + X 0 ^ 3) * X 1 ^ 2) * ((1 + X 0 ^ 3) * X 1)))) ∨
    ∃ ψ : A →+* ChartZ k, IsOpenChartAt w P (ChartZ k) ψ ∧
      (∀ c, ψ (algebraMap k A c) = u₀ (C c)) ∧ IsUnit (ψ z) ∧
        ψ x = u₀ (X 0) * ψ z ∧ ψ y = u₀ (X 1) * ψ z := by
  obtain ⟨Z, q, hq, -⟩ := exists_isBlowup_idealQ hf
  obtain ⟨e, he⟩ := exists_iso_blowup_mul_idealJ hf hw hq
  rcases mem_chartOpen (q (e.hom P)) with h | h | h
  · have hD : (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_x) =
        specIdealSheaf (chartQ (x := x) (M := maxIdeal x y z) mem_maxIdeal_y mem_maxIdeal_z) :=
      comap_idealQ_chartX hf
    exact Or.inl ⟨x, y, Or.inl ⟨rfl, rfl⟩, isOpenChartAt_models _ _ hP rfl hf
      (isOpenChartAt_cases _ _ (exists_isOpenChartAt_of_mem_chartOpen hf hq e he _ hD _
        (span_range_chartQ _ _) h))⟩
  · have hD : (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_y) =
        specIdealSheaf (chartQ (x := y) (y := x) (M := maxIdeal x y z) mem_maxIdeal_x
          mem_maxIdeal_z) :=
      comap_idealQ_chartY hf
    exact Or.inl ⟨y, x, Or.inr ⟨rfl, rfl⟩, isOpenChartAt_models _ _ hP.swap (maxIdeal_swap x y z)
      (by linear_combination hf) (isOpenChartAt_cases _ _
        (exists_isOpenChartAt_of_mem_chartOpen hf hq e he _ hD _ (span_range_chartQ _ _) h))⟩
  · obtain ⟨i, h⟩ := exists_isOpenChartAt_of_mem_chartOpen hf hq e he _
      (comap_idealQ_chartZ hf) (fun _ : Fin 1 => 1) (by rw [Set.range_const, span_singleton_one])
      h
    obtain ⟨E₀, hEk, hEx, hEy, hEz⟩ := exists_ringEquiv_idealChart_z hP hf
    let E := (RingEquiv.ofBijective _ (bijective_algebraMap_idealChart_of_isUnit
      (⊤ : Ideal (idealChart (maxIdeal x y z) z)) isUnit_one)).symm.trans E₀
    let ψ : A →+* ChartZ k := (E : _ →+* ChartZ k).comp
      ((algebraMap (idealChart (maxIdeal x y z) z)
        (idealChart (⊤ : Ideal (idealChart (maxIdeal x y z) z)) 1)).comp
          (algebraMap A (idealChart (maxIdeal x y z) z)))
    have hE : ∀ r, ψ r = E₀ (algebraMap A (idealChart (maxIdeal x y z) z) r) := fun r =>
      congrArg E₀ (RingEquiv.symm_apply_apply (RingEquiv.ofBijective _
        (bijective_algebraMap_idealChart_of_isUnit
          (⊤ : Ideal (idealChart (maxIdeal x y z) z)) isUnit_one)) _)
    have hx : ψ x = u₀ (X 0) * ψ z := by
      rw [hE x, hE z, algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z)), map_mul,
        hEx, mul_comm]
    have hy : ψ y = u₀ (X 1) * ψ z := by
      rw [hE y, hE z, algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z)), map_mul,
        hEy, mul_comm]
    exact Or.inr ⟨ψ, h.ringEquiv E, fun c => (hE _).trans (hEk c), (hE z) ▸ hEz, hx, hy⟩

end Cubic

end Singularity.DFourOneIdeal
