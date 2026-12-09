/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealERegular

/-!
# `F_j` is a projective line and is regular in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(c).

Let `w : W ⟶ Spec A` be the blowup of Proposition 2.5.2 and let `F_j` be the reduced closed
subscheme of `W` on the closure of its generic point `η_{F_j}`
(`Singularity.DFourOneIdeal.fReduced`). The line `Y = -ω^{2j}` of the chart `s = Spec k[Y, R]`,
parametrized by `R = t`, and the line `X_0 = 0`, `X_1 = -ω^{2j}` of the chart
`x = Spec k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`, parametrized by `X_2 = -s`, agree on the
overlap, so they glue to a morphism `fLift : ℙ¹_k ⟶ W`. It is a closed immersion, by the closed
immersion criterion for morphisms glued from the projective line, and its image is the closure of
`η_{F_j}`. Since `ℙ¹_k` is reduced, the kernel of `fLift` is the ideal sheaf of `F_j`, so `fLift`
identifies `ℙ¹_k` with `F_j`. In particular `F_j` is regular.

## Main results

* `Singularity.DFourOneIdeal.exists_isXChart`: `W` has a chart `x` in the orientation `(x, y)`.
* `Singularity.DFourOneIdeal.IsXChart.apply_not_mem_range`: a point of the chart `x` with
  `X_2 = 0` does not lie on the chart `s`.
* `Singularity.DFourOneIdeal.fLift`: the morphism `ℙ¹_k ⟶ W` glued from the two lines.
* `Singularity.DFourOneIdeal.isClosedImmersion_fLift`: `fLift` is a closed immersion.
* `Singularity.DFourOneIdeal.range_fLift`: the image of `fLift` is the closure of `η_{F_j}`.
* `Singularity.DFourOneIdeal.ker_fLift`: the kernel of `fLift` is the ideal sheaf of `F_j`.
* `Singularity.DFourOneIdeal.nonempty_iso_fReduced_and_isRegularScheme`: `F_j ≅ ℙ¹_k` and `F_j`
  is regular.

## Implementation notes

The point `X_2 = 0` of the chart `x` is missed by the chart `s` because `s` sees `x` as
`-(1 + Y^3) R^2`. If a point `Q` of the chart `x` with `X_2 ∈ Q` were on the chart `s`, then so
would be the whole of `Spec C_Q`, with `C` the ring of the chart `x`, since the image of the chart
`s` is open. Lifting the localization through the open immersion of `s` gives a ring map
`φ : k[Y, R] → C_Q` over `A`. Write `u = φ(1 + Y^3)` and `r = φ(R)`. Comparing `x` and `z` gives
`X_0 = -u r^2` and `X_0 u r = X_0^2 X_2`. Since `X_0` is a nonzerodivisor, `u r = X_0 X_2`, so
`X_0 (1 + X_2 r) = 0` and `X_2` is a unit in `C_Q`, which contradicts `X_2 ∈ Q`.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### The parametrized lines of `F_j` -/

section Line

variable {k : Type u} [Field k] {ω : k}

local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})

theorem fLineS_C (j : Fin 3) (c : k) : fLineS ω j (C c) = Polynomial.C c := by
  simp [fLineS]

theorem fLineX_C (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) (c : k) :
    fLineX hω j (mk₁ (C c)) = Polynomial.C c := by
  simp [fLineX, chartOneRoot]

theorem fLineX_X_two (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) :
    fLineX hω j (mk₁ (X 2)) = -Polynomial.X := by
  simp [fLineX, chartOneRoot]

/-- The parametrization `R = t` sends `1 + ω^j Y` to zero. -/
theorem fLineS_linY (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) : fLineS ω j (linY ω j) = 0 := by
  have hc : ω ^ (j : ℕ) * -ω ^ (2 * (j : ℕ)) = -1 := by
    calc ω ^ (j : ℕ) * -ω ^ (2 * (j : ℕ)) = -(ω ^ 3) ^ (j : ℕ) := by ring
      _ = -1 := by rw [omega_pow_three hω, one_pow]
  simp only [fLineS, linY, map_add, map_one, map_mul, eval₂Hom_C, eval₂Hom_X',
    Matrix.cons_val_zero]
  rw [← Polynomial.C_mul, hc, Polynomial.C_neg, Polynomial.C_1, add_neg_cancel]

variable (ω) in
/-- The parametrization `k[Y, R] → k[t]` of the line `Y = -ω^{2j}` is surjective. -/
theorem fLineS_surjective (j : Fin 3) : Function.Surjective (fLineS ω j) := by
  intro p
  refine ⟨Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) p, ?_⟩
  have e : (fLineS ω j).comp (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)).toRingHom =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [fLineS, MvPolynomial.algebraMap_eq]
    · simp [fLineS]
  exact congrArg (fun g : Polynomial k →+* Polynomial k => g p) e

/-- The parametrization `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3) → k[s]` of the line `X_0 = 0`,
`X_1 = -ω^{2j}` is surjective. -/
theorem fLineX_surjective (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) :
    Function.Surjective (fLineX hω j) := by
  intro p
  refine ⟨mk₁ (Polynomial.aeval (-X 2 : MvPolynomial (Fin 3) k) p), ?_⟩
  have e : (fLineX hω j).comp
      ((mk₁).comp (Polynomial.aeval (-X 2 : MvPolynomial (Fin 3) k)).toRingHom) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [fLineX, chartOneRoot, MvPolynomial.algebraMap_eq]
    · simp [fLineX, chartOneRoot]
  exact congrArg (fun g : Polynomial k →+* Polynomial k => g p) e

/-- The substitution `s ↦ -s` of `k[s]` is injective. -/
theorem aeval_neg_X_injective :
    Function.Injective (Polynomial.aeval (R := k) (-Polynomial.X : Polynomial k)) := by
  have e : (Polynomial.aeval (R := k) (-Polynomial.X : Polynomial k)).comp
      (Polynomial.aeval (-Polynomial.X : Polynomial k)) = AlgHom.id k _ := by
    ext
    simp
  exact Function.LeftInverse.injective (g := Polynomial.aeval (-Polynomial.X : Polynomial k))
    fun p => AlgHom.congr_fun e p

/-- The kernel of the parametrization of the line `X_0 = 0`, `X_1 = -ω^{2j}` is
`(X_0, 1 + ω^j X_1)`. -/
theorem ker_fLineX (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) :
    RingHom.ker (fLineX hω j) = xIdeal ω j := by
  rw [fLineX, RingHom.ker_comp_of_injective _ aeval_neg_X_injective, ker_chartOneRoot hω]

/-- The generic point of the line `X_0 = 0`, `X_1 = -ω^{2j}` is the point `(X_0, 1 + ω^j X_1)`
of the chart `x`. -/
theorem comap_fLineX_bot (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) :
    PrimeSpectrum.comap (fLineX hω j) ⟨⊥, inferInstance⟩ = xPrime hω j :=
  PrimeSpectrum.ext (by
    rw [PrimeSpectrum.comap_asIdeal, ← RingHom.ker_eq_comap_bot, ker_fLineX]
    rfl)

/-- Every point of the line `Y = -ω^{2j}` specializes from the point `(1 + ω^j Y)`. -/
theorem primeF_le_comap_fLineS (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3)
    (p : PrimeSpectrum (Polynomial k)) : primeF hω j ≤ PrimeSpectrum.comap (fLineS ω j) p := by
  change span {linY ω j} ≤ (p.asIdeal).comap (fLineS ω j)
  rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_comap, fLineS_linY hω j]
  exact zero_mem _

/-- Every point of the line `X_0 = 0`, `X_1 = -ω^{2j}` specializes from the point
`(X_0, 1 + ω^j X_1)`. -/
theorem xPrime_le_comap_fLineX (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3)
    (p : PrimeSpectrum (Polynomial k)) : xPrime hω j ≤ PrimeSpectrum.comap (fLineX hω j) p := by
  change xIdeal ω j ≤ (p.asIdeal).comap (fLineX hω j)
  rw [← ker_fLineX hω j]
  intro a ha
  rw [mem_comap, RingHom.mem_ker.1 ha]
  exact zero_mem _

instance isClosedImmersion_spec_map_fLineS (j : Fin 3) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (fLineS ω j))) :=
  IsClosedImmersion.spec_of_surjective _ (fLineS_surjective ω j)

instance isClosedImmersion_spec_map_fLineX (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (fLineX hω j))) :=
  IsClosedImmersion.spec_of_surjective _ (fLineX_surjective hω j)

end Line

/-! ### The point `X_2 = 0` of the chart `x` is not on the chart `s` -/

section Separate

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ : A →+* MvPolynomial (Fin 2) k}
  {j' : Spec (CommRingCat.of (ChartOne k)) ⟶ W} {ψ' : A →+* ChartOne k}

local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})

/-- **The point `X_2 = 0` of the chart `x` is not on the chart `s`.** If `js` is a chart `s` and
`j'` a chart `x`, both in the orientation `(x, y)`, a point `Q` of the chart `x` with `X_2 ∈ Q`
is not in the image of `js`. -/
theorem IsXChart.apply_not_mem_range (h' : IsXChart w x y z j' ψ') (h : IsSChart w x y z js ψ)
    {Q : PrimeSpectrum (ChartOne k)} (hQ : mk₁ (X 2) ∈ Q.asIdeal) : j' Q ∉ Set.range js := by
  intro hmem
  have := h.isOpenImmersion
  have hQp : Q.asIdeal.IsPrime := Q.isPrime
  let L := Localization.AtPrime Q.asIdeal
  let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime Q.asIdeal))
  let ι : ChartOne k →+* L := algebraMap _ L
  let g : Spec (CommRingCat.of L) ⟶ W := Spec.map (CommRingCat.ofHom ι) ≫ j'
  have hg : Set.range g ⊆ Set.range js := by
    rintro _ ⟨p, rfl⟩
    have hle : PrimeSpectrum.comap ι p ≤ Q := by
      intro a ha
      by_contra hna
      exact p.isPrime.ne_top (eq_top_of_isUnit_mem _ ha
        (IsLocalization.map_units L (⟨a, hna⟩ : Q.asIdeal.primeCompl)))
    exact (apply_specializes_apply j' hle).mem_open js.isOpenEmbedding.isOpen_range hmem
  let φ := Spec.preimage (IsOpenImmersion.lift js g hg)
  have hφ : Spec.map φ ≫ js = g := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hcomp : φ.hom.comp ψ = ι.comp ψ' := by
    have e : Spec.map φ ≫ js ≫ w = Spec.map (CommRingCat.ofHom ι) ≫ j' ≫ w := by
      rw [← Category.assoc, hφ, Category.assoc]
    rw [h.comp_eq, h'.comp_eq, ← Spec.map_comp, ← Spec.map_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hx := congrArg (fun f : A →+* L => f x) hcomp
  have hz := congrArg (fun f : A →+* L => f z) hcomp
  simp only [RingHom.comp_apply, h.map_x, h.map_z, h'.map_x, h'.map_z, map_mul] at hx hz
  have hs : φ (sX k) = -(φ (1 + X 0 ^ 3) * φ (X 1) ^ 2) := by
    rw [sX, map_neg, map_mul, map_pow]
  have ha : ι (mk₁ (X 0)) ∈ nonZeroDivisors L :=
    IsLocalization.nonZeroDivisors_le_comap Q.asIdeal.primeCompl L
      (mk_X_zero_mem_nonZeroDivisors k)
  have hvr : φ (1 + X 0 ^ 3) * φ (X 1) = ι (mk₁ (X 0)) * ι (mk₁ (X 2)) := by
    have e : ι (mk₁ (X 0)) *
        (φ (1 + X 0 ^ 3) * φ (X 1) - ι (mk₁ (X 0)) * ι (mk₁ (X 2))) = 0 := by
      linear_combination hz - φ (1 + X 0 ^ 3) * φ (X 1) * hx
    exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff ha).1 e)
  have h1 : 1 + ι (mk₁ (X 2)) * φ (X 1) = 0 := by
    have e : ι (mk₁ (X 0)) * (1 + ι (mk₁ (X 2)) * φ (X 1)) = 0 := by
      linear_combination -hx + hs - φ (X 1) * hvr
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff ha).1 e
  have hu : ι (mk₁ (X 2)) * -φ (X 1) = 1 := by
    linear_combination -h1
  exact (IsLocalization.AtPrime.isUnit_to_map_iff L Q.asIdeal (mk₁ (X 2))).1
    (isUnit_iff_exists_inv.2 ⟨_, hu⟩) hQ

/-- **The two parametrized lines of `F_j` meet away from `s = 0`.** If the point `a` of the line
of the chart `s` and the point `b` of the line of the chart `x` have the same image in `W`, then
`b` is not on `s = 0`. -/
theorem IsXChart.fLine_apply_eq_apply (h' : IsXChart w x y z j' ψ') (h : IsSChart w x y z js ψ)
    (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) {a b : PrimeSpectrum (Polynomial k)}
    (hab : (Spec.map (CommRingCat.ofHom (fLineS ω j)) ≫ js) a =
      (Spec.map (CommRingCat.ofHom (fLineX hω j)) ≫ j') b) :
    Polynomial.X ∉ b.asIdeal := fun hX =>
  h'.apply_not_mem_range h (Q := PrimeSpectrum.comap (fLineX hω j) b)
    (by rw [PrimeSpectrum.comap_asIdeal, mem_comap, fLineX_X_two]; exact neg_mem hX)
    ⟨_, hab⟩

/-- The parametrized line `Y = -ω^{2j}` of a chart `s` is a preimmersion into `W`. -/
theorem IsSChart.isPreimmersion_fLineS (h : IsSChart w x y z js ψ) (j : Fin 3) :
    IsPreimmersion (Spec.map (CommRingCat.ofHom (fLineS ω j)) ≫ js) := by
  have := h.isOpenImmersion
  infer_instance

/-- The parametrized line `X_0 = 0`, `X_1 = -ω^{2j}` of a chart `x` is a preimmersion into `W`. -/
theorem IsXChart.isPreimmersion_fLineX (h' : IsXChart w x y z j' ψ') (hω : ω ^ 2 + ω + 1 = 0)
    (j : Fin 3) : IsPreimmersion (Spec.map (CommRingCat.ofHom (fLineX hω j)) ≫ j') := by
  have := h'.isOpenImmersion
  infer_instance

/-- The parametrized line `Y = -ω^{2j}` of a chart `s` lies over `Spec k`. -/
theorem IsSChart.fLineS_comp_structure (h : IsSChart w x y z js ψ) (j : Fin 3) :
    Spec.map (CommRingCat.ofHom (fLineS ω j)) ≫ js ≫ w ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [reassoc_of% h.comp_eq, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp [h.map_algebraMap, fLineS_C]

/-- The parametrized line `X_0 = 0`, `X_1 = -ω^{2j}` of a chart `x` lies over `Spec k`. -/
theorem IsXChart.fLineX_comp_structure (h' : IsXChart w x y z j' ψ') (hω : ω ^ 2 + ω + 1 = 0)
    (j : Fin 3) :
    Spec.map (CommRingCat.ofHom (fLineX hω j)) ≫ j' ≫ w ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [reassoc_of% h'.comp_eq, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp [h'.map_algebraMap, fLineX_C]

end Separate

/-! ### The chart `x` of `W` -/

section XChartExists

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {x y z : A} {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}

/-- **`W` has a chart `x` in the orientation `(x, y)`**: the chart `B[Q/x]` of the blowup along
`Q` of the chart `B = A[𝔪/x]` of `X_1`. -/
theorem exists_isXChart (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    ∃ (j : Spec (CommRingCat.of (ChartOne k)) ⟶ W) (ψ : A →+* ChartOne k),
      IsXChart w x y z j ψ := by
  obtain ⟨Z, q, hq, -⟩ := exists_isBlowup_idealQ hf
  obtain ⟨e, he⟩ := exists_iso_blowup_mul_idealJ hf hw hq
  have hy := mem_maxIdeal_y (x := x) (y := y) (z := z)
  have hz := mem_maxIdeal_z (x := x) (y := y) (z := z)
  obtain ⟨E, hEk, hEX, hEy, hEz, -⟩ := exists_ringEquiv_idealChart_X₁ (isChartX hP rfl hy hz hf)
  have hD : (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_x) =
      specIdealSheaf (chartQ (x := x) (M := maxIdeal x y z) hy hz) :=
    comap_idealQ_chartX hf
  obtain ⟨j, hj, hjw⟩ :=
    (isOpenChart_of_mem hf hq e he _ hD (X₁_mem_chartIdeal _ _ _)).ringEquiv E
  refine ⟨j, _, ⟨hj, hjw, fun c => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [RingHom.comp_apply, RingEquiv.coe_toRingHom] using hEk c
  · simpa only [RingHom.comp_apply, RingEquiv.coe_toRingHom] using hEX
  · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, algebraMap_eq_mul_idealChartDiv hy,
      map_mul, hEX, hEy]
  · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, algebraMap_eq_mul_idealChartDiv hz,
      map_mul, hEX, hEz]

end XChartExists

/-! ### The morphism `ℙ¹_k ⟶ W` onto `F_j` -/

section Lift

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}
  {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ : A →+* MvPolynomial (Fin 2) k}
  {j' : Spec (CommRingCat.of (ChartOne k)) ⟶ W} {ψ' : A →+* ChartOne k}

/-- **The morphism `ℙ¹_k ⟶ W` onto `F_j`**, glued from the line `Y = -ω^{2j}` of the chart `s`,
parametrized by `R = t`, and the line `X_0 = 0`, `X_1 = -ω^{2j}` of the chart `x`, parametrized
by `X_2 = -s`. -/
noncomputable def fLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ')
    (j : Fin 3) : projectiveLine k ⟶ W :=
  projectiveLineLift (Spec.map (CommRingCat.ofHom (fLineS ω j)) ≫ js)
    (Spec.map (CommRingCat.ofHom (fLineX hω j)) ≫ j') (h'.fLine_comp_eq hw hP hω h j)

@[reassoc]
theorem projectiveLineChart_zero_comp_fLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ')
    (j : Fin 3) :
    projectiveLineChart k 0 ≫ fLift hw hP hω h h' j =
      Spec.map (CommRingCat.ofHom (fLineS ω j)) ≫ js :=
  projectiveLineChart_zero_comp_lift _ _ _

@[reassoc]
theorem projectiveLineChart_one_comp_fLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ')
    (j : Fin 3) :
    projectiveLineChart k 1 ≫ fLift hw hP hω h h' j =
      Spec.map (CommRingCat.ofHom (fLineX hω j)) ≫ j' :=
  projectiveLineChart_one_comp_lift _ _ _

/-- **`fLift` is a closed immersion.** The two parametrized lines are preimmersions over
`Spec k`, `W` is proper over `Spec A`, hence separated over `Spec k`, and the lines meet only
away from `s = 0`. -/
theorem isClosedImmersion_fLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ')
    (j : Fin 3) : IsClosedImmersion (fLift hw hP hω h h' j) := by
  have := hw.isProper
  have := h.isPreimmersion_fLineS (ω := ω) j
  have := h'.isPreimmersion_fLineX hω j
  exact isClosedImmersion_projectiveLineLift _ _ _
    (w ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    ((Category.assoc _ _ _).trans (h.fLineS_comp_structure j))
    ((Category.assoc _ _ _).trans (h'.fLineX_comp_structure hω j))
    (fun _ _ hab => h'.fLine_apply_eq_apply h hω j hab)

variable [IsNoetherianRing A]

/-- **The image of `fLift` lies in the closure of `η_{F_j}`.** -/
theorem range_fLift_subset (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ') (j : Fin 3) :
    Set.range (fLift hw hP hω h h' j) ⊆ closure {etaF hP hf hw hω j} := by
  rintro _ ⟨a, rfl⟩
  rw [← specializes_iff_mem_closure]
  have ha : a ∈ (projectiveLineChart k 0).opensRange ⊔ (projectiveLineChart k 1).opensRange := by
    rw [projectiveLineChart_opensRange_sup]
    trivial
  rcases TopologicalSpace.Opens.mem_sup.1 ha with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have e : fLift hw hP hω h h' j (projectiveLineChart k 0 p) =
        js (PrimeSpectrum.comap (fLineS ω j) p) :=
      congrArg (fun g : Spec (CommRingCat.of (Polynomial k)) ⟶ W => g p)
        (projectiveLineChart_zero_comp_fLift hw hP hω h h' j)
    rw [e, ← h.apply_primeF_eq hP hf hw hω h3 j]
    exact apply_specializes_apply js (primeF_le_comap_fLineS hω j p)
  · have e : fLift hw hP hω h h' j (projectiveLineChart k 1 p) =
        j' (PrimeSpectrum.comap (fLineX hω j) p) :=
      congrArg (fun g : Spec (CommRingCat.of (Polynomial k)) ⟶ W => g p)
        (projectiveLineChart_one_comp_fLift hw hP hω h h' j)
    rw [e, ← h'.apply_xPrime_eq hP hf hw hω h3 j]
    exact apply_specializes_apply j' (xPrime_le_comap_fLineX hω j p)

/-- **The image of `fLift` is the closure of `η_{F_j}`.** -/
theorem range_fLift (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ') (j : Fin 3) :
    Set.range (fLift hw hP hω h h' j) = closure {etaF hP hf hw hω j} := by
  have := isClosedImmersion_fLift hw hP hω h h' j
  refine (range_fLift_subset hP hf hw hω h3 h h' j).antisymm
    (closure_minimal (Set.singleton_subset_iff.2 ⟨projectiveLineChart k 1 ⟨⊥, inferInstance⟩, ?_⟩)
      (fLift hw hP hω h h' j).isClosedEmbedding.isClosed_range)
  refine (congrArg (fun g : Spec (CommRingCat.of (Polynomial k)) ⟶ W => g ⟨⊥, inferInstance⟩)
    (projectiveLineChart_one_comp_fLift hw hP hω h h' j)).trans ?_
  change j' (PrimeSpectrum.comap (fLineX hω j) ⟨⊥, inferInstance⟩) = _
  rw [comap_fLineX_bot, h'.apply_xPrime_eq hP hf hw hω h3 j]

/-- **The component `F_j`**: the ideal sheaf of the reduced closed subscheme of `W` on the closure
of `η_{F_j}`. -/
noncomputable def fReduced (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hω : ω ^ 2 + ω + 1 = 0)
    (j : Fin 3) : W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure {etaF hP hf hw hω j})

/-- **The kernel of `fLift` is the ideal sheaf of `F_j`**, since `ℙ¹_k` is reduced. -/
theorem ker_fLift (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (h : IsSChart w x y z js ψ) (h' : IsXChart w x y z j' ψ') (j : Fin 3) :
    (fLift hw hP hω h h' j).ker = fReduced hP hf hw hω j := by
  rw [← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot (X := projectiveLine k),
    ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal,
    fReduced]
  congr 1
  ext1
  simp only [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_top,
    Set.image_univ, range_fLift hP hf hw hω h3 h h' j, closure_closure]

/-- **`F_j` is a projective line and is regular** (Proposition 2.5.2(c)). The component `F_j`
of the exceptional divisor of `W` is isomorphic to `ℙ¹_k`, through `fLift`, and is a regular
scheme. -/
theorem nonempty_iso_fReduced_and_isRegularScheme (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (j : Fin 3) :
    Nonempty (projectiveLine k ≅ (fReduced hP hf hw hω j).subscheme) ∧
      IsRegularScheme (fReduced hP hf hw hω j).subscheme := by
  obtain ⟨js, ψ, h⟩ := exists_isSChart hP hf hw
  obtain ⟨j', ψ', h'⟩ := exists_isXChart hP hf hw
  have := isClosedImmersion_fLift hw hP hω h h' j
  let e : projectiveLine k ≅ (fReduced hP hf hw hω j).subscheme :=
    asIso (fLift hw hP hω h h' j).toImage ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.subscheme (ker_fLift hP hf hw hω h3 h h' j))
  exact ⟨⟨e⟩, isRegularScheme_of_iso e (isRegularScheme_projectiveLine k)⟩

end Lift

end Singularity.DFourOneIdeal
