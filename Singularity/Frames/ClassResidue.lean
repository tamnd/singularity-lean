/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassSaturation
import Singularity.Frames.ClassSplit

/-!
# The residue directions of the chart of `D'_{y'}`

This file proves (DS.3d) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), the residue directions. The paper proof is comment 7614508604.

Let `Ch` be a homogeneous chart of `D_y` whose monomial ideal is the maximal ideal, and let
`T = D'_{y'}` be the localization at `𝔮` of a chart `B_j = D_y[e^c : c ∈ P_j]` of a log blowup of
`Ch`, with `ε : (B_j)_𝔮 ≅ T` over `D_y`. Let `F ⊆ P_j` be the face of `𝔮` and `I_{Q'}` the
monomial ideal of the chart of `T` (`chartAtBoundaryIdeal`, carried to `T` by `ε`).

**(K)** (`frac_mem_of_notMem_unitDegrees`). A homogeneous fraction `κ t^d` of `T` with
`d ∉ H_{y'}` lies in `I_{Q'}`. The monomials `e^c` with `c ∈ P_j` are homogeneous fractions
(`exists_chartMono_eq`). They lie in `I_{Q'}` for `c ∉ F` (`chartMono_mem_chartAtBoundaryIdeal`),
and have weight in `H_{y'}` for `c ∈ F`. The homogeneous elements of `D` lie in `I_{Q'}` when they
lie in `y`, since `𝔪_y = I_Q` and `𝔮` lies over `𝔪_y`, and have weight in `H_y ⊆ H_{y'}`
otherwise. So every element of `B_j`, after clearing the denominators of `D_y`, is good in the
sense of `WallQuotient.goodSubring` for `I_{Q'}` (`exists_mul_mem_goodSubring`). Write
`ε⁻¹(κ t^d) = b / σ` with `σ ∉ 𝔮` and apply the graded saturation `frac_mem_of_mul_eq`.

**(R)** (`maximalIdeal_eq_sup`). If `D'` is graded and `y'` is homogeneous, then
`𝔪_T = I_{Q'} + (κ t^d ∈ 𝔪_T : d ∈ H_{y'})`.

**The chart** (`exists_homChart_blowupChart`). With the class zero split of (DS.3c), this gives a
homogeneous chart of `T` for `π T` (any ideal with the same radical) all of whose free parameters
have weight in `H_{y'}`.

## Main results

* `Singularity.WallQuotient.HomChart.frac_mem_of_notMem_unitDegrees`: (K).
* `Singularity.WallQuotient.HomChart.maximalIdeal_eq_sup`: (R).
* `Singularity.WallQuotient.HomChart.exists_homChart_blowupChart`: the homogeneous chart of
  `D'_{y'}` with free weights in `H_{y'}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open LaurentPolynomial IsLocalRing

namespace Singularity.WallQuotient

variable {F : Type u} [Field F]

/-- **Clearing denominators along an adjoin.** Let `B = R[S]` and let `f : B → T` be additive and
multiplicative and `g : D → T` multiplicative with values in a subring `G`. If every element of
`R` and of `S` lies in `G` after multiplying by some `g s` with `s ∈ U`, then so does every element
of `B`. -/
theorem exists_mul_mem_of_eq_adjoin {R A D T : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing D] [CommRing T] {B : Subalgebra R A} {S : Set A} (hB : B = Algebra.adjoin R S)
    (f : B → T) (hfa : ∀ a b, f (a + b) = f a + f b) (hfm : ∀ a b, f (a * b) = f a * f b)
    (g : D → T) (hgm : ∀ a b, g (a * b) = g a * g b) {U : Submonoid D} {G : Subring T}
    (hg : ∀ s, g s ∈ G) (hR : ∀ r, ∃ s ∈ U, g s * f (algebraMap R B r) ∈ G)
    (hS : ∀ x (hx : x ∈ B), x ∈ S → ∃ s ∈ U, g s * f ⟨x, hx⟩ ∈ G) (z : B) :
    ∃ s ∈ U, g s * f z ∈ G := by
  obtain ⟨x, hx⟩ := z
  have hx₀ : x ∈ Algebra.adjoin R S := hB.le hx
  revert hx
  induction hx₀ using Algebra.adjoin_induction with
  | mem x hxS => exact fun hx => hS x hx hxS
  | algebraMap r => exact fun _ => hR r
  | add x x' hx hx' ihx ihx' =>
    intro hxx
    obtain ⟨s, hs, hsx⟩ := ihx (hB.ge hx)
    obtain ⟨s', hs', hsx'⟩ := ihx' (hB.ge hx')
    refine ⟨s * s', U.mul_mem hs hs', ?_⟩
    have e : (⟨x + x', hxx⟩ : B) = ⟨x, hB.ge hx⟩ + ⟨x', hB.ge hx'⟩ := rfl
    rw [e, hfa, hgm]
    convert add_mem (mul_mem hsx (hg s')) (mul_mem (hg s) hsx') using 1
    ring
  | mul x x' hx hx' ihx ihx' =>
    intro hxx
    obtain ⟨s, hs, hsx⟩ := ihx (hB.ge hx)
    obtain ⟨s', hs', hsx'⟩ := ihx' (hB.ge hx')
    refine ⟨s * s', U.mul_mem hs hs', ?_⟩
    have e : (⟨x * x', hxx⟩ : B) = ⟨x, hB.ge hx⟩ * ⟨x', hB.ge hx'⟩ := rfl
    rw [e, hfm, hgm]
    convert mul_mem hsx hsx' using 1
    ring

/-- Every element `w` of a ring `T ≅ B_𝔮` satisfies `w σ = b` for some `b ∈ B`, `σ ∈ B \ 𝔮`. -/
theorem exists_mul_eq_of_ringEquiv {B T : Type*} [CommRing B] [CommRing T] (𝔮 : Ideal B)
    [𝔮.IsPrime] (ε : Localization.AtPrime 𝔮 ≃+* T) (w : T) :
    ∃ b : B, ∃ σ ∈ 𝔮.primeCompl,
      w * ε (algebraMap B (Localization.AtPrime 𝔮) σ) = ε (algebraMap B _ b) := by
  obtain ⟨⟨b, σ⟩, he⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl (ε.symm w)
  have he' : IsLocalization.mk' (Localization.AtPrime 𝔮) b σ = ε.symm w := he
  refine ⟨b, σ.1, σ.2, ?_⟩
  rw [← ε.apply_symm_apply w, ← map_mul, ← he', IsLocalization.mk'_spec]

/-- The graded saturation `frac_mem_of_mul_eq` with the factors `a, a'` cleared: if `a, a'`,
`a' σ` and `a b` are good, `a' σ` and `a` are units and `κ t^d σ = b` with `d ∉ H_y`, then
`κ t^d ∈ I`. -/
theorem frac_mem_of_mul_eq_mul {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
    {I : Ideal (Localization.AtPrime y)} {κ : F} {d : ℤ} (hκ : IsFrac D y κ d)
    (hd : d ∉ unitDegrees D y) {a a' σ b : Localization.AtPrime y} (ha : a ∈ goodSubring I)
    (ha' : a' ∈ goodSubring I) (hσ : a' * σ ∈ goodSubring I) (hb : a * b ∈ goodSubring I)
    (hσu : IsUnit (a' * σ)) (hau : IsUnit a) (h : frac D y κ d * σ = b) :
    frac D y κ d ∈ I :=
  frac_mem_of_mul_eq hκ hd (mul_mem hσ ha) (fun hm => (mem_maximalIdeal _).1 hm (hσu.mul hau))
    (mul_mem hb ha') (by rw [← h]; ring)

namespace HomChart

open LogBlowup Toric

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] {π : Ideal (Localization.AtPrime y)}
  (Ch : HomChart D y π)

section Residue

variable {D' : Subring F[T;T⁻¹]} {h : D ≤ D'} {y' : Ideal D'} [y'.IsPrime]
  {hy : y'.comap (Subring.inclusion h) = y} {n : ℕ} (q : Fin n → Ch.chart.monoid) (j : Fin n)
  (𝔮 : Ideal (chartAlg Ch.chart q j)) [𝔮.IsPrime]
  (ε : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime y')

theorem ε_algebraMap_algebraMap (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
    (r : Localization.AtPrime y) :
    ε (algebraMap (chartAlg Ch.chart q j) (Localization.AtPrime 𝔮)
      (algebraMap _ (chartAlg Ch.chart q j) r)) = localMap h hy r := by
  rw [← IsScalarTower.algebraMap_apply]
  exact hε r

/-- **The monomials of `B_j` are homogeneous.** For `c ∈ P_j`, `e^c` is the homogeneous fraction
of weight `deg c` in `D'_{y'}`: `e^c e^{q₂} = e^{q₁}` for `c = q₁ - q₂`. -/
theorem exists_chartMono_eq (hD' : IsGraded D') (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
    {c : Fin Ch.chart.rank → ℤ} (hc : c ∈ chartMonoid Ch.chart q j) :
    ∃ κ : F, IsFrac D' y' κ (Ch.deg c) ∧
      ε (algebraMap _ (Localization.AtPrime 𝔮) (chartMono Ch.chart q j hc)) =
        frac D' y' κ (Ch.deg c) := by
  obtain ⟨q₁, q₂, hq⟩ := Ch.chart.exists_sub_eq c
  have e₁ : localMap h hy (Ch.chart.mono q₁) = frac D' y' (Ch.coef q₁) (Ch.deg q₁) :=
    (congrArg (localMap h hy) (Ch.mono_eq q₁)).trans (localMap_frac hy (Ch.isFrac_coef q₁))
  have e₂ : localMap h hy (Ch.chart.mono q₂) = frac D' y' (Ch.coef q₂) (Ch.deg q₂) :=
    (congrArg (localMap h hy) (Ch.mono_eq q₂)).trans (localMap_frac hy (Ch.isFrac_coef q₂))
  have hB : chartMono Ch.chart q j hc * algebraMap _ (chartAlg Ch.chart q j) (Ch.chart.mono q₂) =
      algebraMap _ (chartAlg Ch.chart q j) (Ch.chart.mono q₁) :=
    Subtype.ext (Ch.chart.locMono_mul_eq q₁ q₂ hq)
  have hm₀ : ε (algebraMap _ (Localization.AtPrime 𝔮) (chartMono Ch.chart q j hc)) *
      localMap h hy (Ch.chart.mono q₂) = localMap h hy (Ch.chart.mono q₁) :=
    (congrArg (_ * ·) (Ch.ε_algebraMap_algebraMap q j 𝔮 ε hε _).symm).trans
      ((map_mul ε _ _).symm.trans ((congrArg ε
        ((map_mul (algebraMap (chartAlg Ch.chart q j) (Localization.AtPrime 𝔮)) _ _).symm.trans
          (congrArg _ hB))).trans (Ch.ε_algebraMap_algebraMap q j 𝔮 ε hε _)))
  have hm : ε (algebraMap _ (Localization.AtPrime 𝔮) (chartMono Ch.chart q j hc)) *
      frac D' y' (Ch.coef q₂) (Ch.deg q₂) = frac D' y' (Ch.coef q₁) (Ch.deg q₁) :=
    (congrArg (_ * ·) e₂.symm).trans (hm₀.trans e₁)
  have hκ : Ch.coef q₂ ≠ 0 := by
    intro h0
    have := nonZeroDivisors.ne_zero (Ch.chart.mono_mem q₂)
    rw [Ch.mono_eq, h0, frac_zero] at this
    exact this rfl
  have hd : Ch.deg c = Ch.deg q₁ - Ch.deg q₂ := by
    subst hq
    exact map_sub _ _ _
  have H := exists_isFrac_of_mul_eq hD' ((Ch.isFrac_coef q₁).map hy)
    ((Ch.isFrac_coef q₂).map hy) hκ hm
  exact ⟨_, hd ▸ H.1, H.2.trans (congrArg _ hd.symm)⟩

/-- For `c ∈ P_j` off the face `F`, `e^c` lies in `I_{Q'}`. -/
theorem chartMono_mem_chartAtBoundaryIdeal {c : Fin Ch.chart.rank → ℤ}
    (hc : c ∈ chartMonoid Ch.chart q j) (hF : c ∉ face Ch.chart q j 𝔮) :
    algebraMap _ (Localization.AtPrime 𝔮) (chartMono Ch.chart q j hc) ∈
      chartAtBoundaryIdeal Ch.chart q j 𝔮 := by
  have hcL : c ∉ faceLattice Ch.chart q j 𝔮 := fun hL => hF (mem_face_of_mem_faceLattice hc hL)
  rw [IsScalarTower.algebraMap_apply _ (faceLocAlg Ch.chart q j 𝔮), algebraMap_chartMono,
    ← map_faceLocBoundaryIdeal]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨c, _, hcL, rfl⟩)

/-- For `a ∈ Q \ 0`, `e^a ∈ I_{Q'}`: `e^a ∈ 𝔪_y ⊆ 𝔮`, so `a ∉ F`. -/
theorem algebraMap_mono_mem (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
    (a : {a : Ch.chart.monoid // a ≠ 0}) :
    algebraMap _ (Localization.AtPrime 𝔮) (Ch.chart.mono a) ∈
      chartAtBoundaryIdeal Ch.chart q j 𝔮 := by
  have ha := monoid_le_chartMonoid Ch.chart q j a.1.2
  have hF : (a.1 : Fin Ch.chart.rank → ℤ) ∉ face Ch.chart q j 𝔮 := fun hF => by
    refine (mem_face.1 hF).2 ?_
    rw [chartMono_coe Ch.chart q j a.1, ← Ideal.mem_comap, comap_chartAlg_eq hε]
    exact (mem_maximalIdeal _).2 (Ch.chart.not_isUnit _ a.2)
  have := Ch.chartMono_mem_chartAtBoundaryIdeal q j 𝔮 ha hF
  rw [chartMono_coe Ch.chart q j a.1, ← IsScalarTower.algebraMap_apply] at this
  exact this

/-- **`𝔪_y` lies in `I_{Q'}`**, when the monomial ideal of `Ch` is the maximal ideal. -/
theorem algebraMap_mem_chartAtBoundaryIdeal (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
    (hm : maximalIdeal (Localization.AtPrime y) ≤
      Ideal.span (Set.range fun a : {a : Ch.chart.monoid // a ≠ 0} => Ch.chart.mono a))
    {x : Localization.AtPrime y} (hx : x ∈ maximalIdeal (Localization.AtPrime y)) :
    algebraMap _ (Localization.AtPrime 𝔮) x ∈ chartAtBoundaryIdeal Ch.chart q j 𝔮 := by
  have hle : Ideal.span (Set.range fun a : {a : Ch.chart.monoid // a ≠ 0} => Ch.chart.mono a) ≤
      (chartAtBoundaryIdeal Ch.chart q j 𝔮).comap (algebraMap _ (Localization.AtPrime 𝔮)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact Ideal.mem_comap.2 (Ch.algebraMap_mono_mem q j 𝔮 ε hε a)
  exact Ideal.mem_comap.1 (hle (hm hx))

variable (hD : IsGraded D) (hD' : IsGraded D')
  (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
  (hm : maximalIdeal (Localization.AtPrime y) ≤
    Ideal.span (Set.range fun a : {a : Ch.chart.monoid // a ≠ 0} => Ch.chart.mono a))

include hε hm in
/-- The images in `D'_{y'}` of the elements of `𝔪_y` lie in `I_{Q'}`. -/
theorem localMap_mem {x : Localization.AtPrime y} (hx : x ∈ maximalIdeal (Localization.AtPrime y)) :
    localMap h hy x ∈ (chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε := by
  rw [← hε x]
  exact Ideal.mem_map_of_mem ε (Ch.algebraMap_mem_chartAtBoundaryIdeal q j 𝔮 ε hε hm hx)

include hD hε hm in
/-- The elements of `D` are good in `D'_{y'}`: their homogeneous components lie in `y`, hence in
`I_{Q'}`, or have weight in `H_y ⊆ H_{y'}`. -/
theorem localMap_algebraMap_mem_goodSubring (a : D) :
    localMap h hy (algebraMap D _ a) ∈
      goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) := by
  have hc : ∀ n, localMap h hy (algebraMap D _ ⟨_, hD a a.2 n⟩) ∈
      goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) := fun n => by
    have hf : IsFrac D y ((a : F[T;T⁻¹]).coeff n) n := isFrac_of_mem (hD a a.2 n)
    have e : localMap h hy (algebraMap D _ ⟨_, hD a a.2 n⟩) =
        frac D' y' ((a : F[T;T⁻¹]).coeff n) n :=
      (congrArg (localMap h hy) (frac_of_mem (hD a a.2 n))).symm.trans (localMap_frac hy hf)
    rw [e]
    refine frac_mem_goodSubring ⟨hf.map hy, ?_⟩
    by_cases hn : (⟨_, hD a a.2 n⟩ : D) ∈ y
    · refine Or.inl ?_
      rw [← e]
      exact Ch.localMap_mem q j 𝔮 ε hε hm
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ y _).2 hn)
    · exact Or.inr (mem_unitDegrees_map hy (mem_unitDegrees_of_notMem hn rfl))
  have ha : a = ∑ n ∈ (a : F[T;T⁻¹]).coeff.support, (⟨_, hD a a.2 n⟩ : D) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)
  have hsum : localMap h hy (algebraMap D _ a) = ∑ n ∈ (a : F[T;T⁻¹]).coeff.support,
      localMap h hy (algebraMap D (Localization.AtPrime y) ⟨_, hD a a.2 n⟩) := by
    conv_lhs => rw [ha]
    rw [map_sum, map_sum]
  rw [hsum]
  exact sum_mem fun n _ => hc n

include hD' hε in
/-- The monomials of `B_j` are good in `D'_{y'}`: `e^c ∈ I_{Q'}` for `c ∉ F`, and `deg c ∈ H_{y'}`
for `c ∈ F`. -/
theorem chartMono_mem_goodSubring {c : Fin Ch.chart.rank → ℤ} (hc : c ∈ chartMonoid Ch.chart q j) :
    ε (algebraMap _ (Localization.AtPrime 𝔮) (chartMono Ch.chart q j hc)) ∈
      goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) := by
  refine (Ch.exists_chartMono_eq q j 𝔮 ε hD' hε hc).elim fun κ H => ?_
  refine (congrArg (· ∈ goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε)) H.2).mpr
    (frac_mem_goodSubring ⟨H.1, ?_⟩)
  by_cases hF : c ∈ face Ch.chart q j 𝔮
  · exact Or.inr (Ch.deg_mem_unitDegrees q j 𝔮 ε hD' hε (face_le_faceLattice hF))
  · exact Or.inl ((congrArg (· ∈ (chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) H.2).mp
      (Ideal.mem_map_of_mem ε (Ch.chartMono_mem_chartAtBoundaryIdeal q j 𝔮 hc hF)))

include hD hε hm in
/-- The elements of `D_y` are good in `D'_{y'}` after clearing denominators. -/
theorem exists_mul_algebraMap_mem_goodSubring (r : Localization.AtPrime y) :
    ∃ s ∈ y.primeCompl, localMap h hy (algebraMap D _ s) *
      ε (algebraMap _ (Localization.AtPrime 𝔮) (algebraMap _ (chartAlg Ch.chart q j) r)) ∈
        goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) := by
  refine (IsLocalization.mk'_surjective y.primeCompl r).elim fun p hp => ?_
  have hp' : IsLocalization.mk' (Localization.AtPrime y) p.1 p.2 = r := hp
  refine ⟨(p.2 : D), p.2.2, ?_⟩
  rw [← hp', Ch.ε_algebraMap_algebraMap q j 𝔮 ε hε, ← map_mul]
  have e : algebraMap D (Localization.AtPrime y) p.2 *
      IsLocalization.mk' (Localization.AtPrime y) p.1 p.2 = algebraMap D _ p.1 :=
    IsLocalization.mk'_spec' _ _ _
  rw [e]
  exact Ch.localMap_algebraMap_mem_goodSubring q j 𝔮 ε hD hε hm p.1

include hD' hε in
/-- The generators `e^c` of `B_j` are good in `D'_{y'}`. -/
theorem exists_mul_locMono_mem_goodSubring (x : Localization Ch.chart.monoSubmonoid)
    (hx : x ∈ chartAlg Ch.chart q j) (hxS : x ∈ Ch.chart.locMono '' chartMonoid Ch.chart q j) :
    ∃ s ∈ y.primeCompl, localMap h hy (algebraMap D (Localization.AtPrime y) s) *
      ε (algebraMap _ (Localization.AtPrime 𝔮) (⟨x, hx⟩ : chartAlg Ch.chart q j)) ∈
        goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) := by
  obtain ⟨c, hc, rfl⟩ := hxS
  refine ⟨1, y.primeCompl.one_mem, ?_⟩
  have h1 : localMap h hy (algebraMap D (Localization.AtPrime y) 1) = 1 :=
    (congrArg (localMap h hy) (map_one _)).trans (map_one _)
  rw [h1, one_mul]
  exact Ch.chartMono_mem_goodSubring q j 𝔮 ε hD' hε hc

include hD hD' hε hm in
/-- **The elements of `B_j` are good after clearing denominators.** For `z ∈ B_j` there is
`s ∈ D \ y` with `s z` good in `D'_{y'}` for `I_{Q'}`. -/
theorem exists_mul_mem_goodSubring (z : chartAlg Ch.chart q j) :
    ∃ s ∈ y.primeCompl, localMap h hy (algebraMap D _ s) *
      ε (algebraMap _ (Localization.AtPrime 𝔮) z) ∈
        goodSubring ((chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε) := by
  have hB : chartAlg Ch.chart q j =
      Algebra.adjoin (Localization.AtPrime y) (Ch.chart.locMono '' chartMonoid Ch.chart q j) := by
    rw [chartAlg, LogChart.monoAlg]
  exact exists_mul_mem_of_eq_adjoin hB
    (fun z => ε (algebraMap _ (Localization.AtPrime 𝔮) z))
    (fun a b => (congrArg ε
      ((algebraMap (chartAlg Ch.chart q j) (Localization.AtPrime 𝔮)).map_add a b)).trans
        (map_add ε _ _))
    (fun a b => (congrArg ε
      ((algebraMap (chartAlg Ch.chart q j) (Localization.AtPrime 𝔮)).map_mul a b)).trans
        (map_mul ε _ _))
    (fun s => localMap h hy (algebraMap D (Localization.AtPrime y) s))
    (fun a b => (congrArg (localMap h hy)
      ((algebraMap D (Localization.AtPrime y)).map_mul a b)).trans (map_mul (localMap h hy) _ _))
    (Ch.localMap_algebraMap_mem_goodSubring q j 𝔮 ε hD hε hm)
    (Ch.exists_mul_algebraMap_mem_goodSubring q j 𝔮 ε hD hε hm)
    (Ch.exists_mul_locMono_mem_goodSubring q j 𝔮 ε hD' hε) z

include hD hD' hε hm in
/-- **(K).** A homogeneous fraction of `D'_{y'}` with weight outside `H_{y'}` lies in `I_{Q'}`. -/
theorem frac_mem_of_notMem_unitDegrees {κ : F} {d : ℤ} (hκ : IsFrac D' y' κ d)
    (hd : d ∉ unitDegrees D' y') :
    frac D' y' κ d ∈ (chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε := by
  obtain ⟨b, σ, hσ, key⟩ := exists_mul_eq_of_ringEquiv 𝔮 ε (frac D' y' κ d)
  obtain ⟨s, hs, hsb⟩ := Ch.exists_mul_mem_goodSubring q j 𝔮 ε hD hD' hε hm b
  obtain ⟨s', hs', hsσ⟩ := Ch.exists_mul_mem_goodSubring q j 𝔮 ε hD hD' hε hm σ
  exact frac_mem_of_mul_eq_mul hκ hd (Ch.localMap_algebraMap_mem_goodSubring q j 𝔮 ε hD hε hm s)
    (Ch.localMap_algebraMap_mem_goodSubring q j 𝔮 ε hD hε hm s') hsσ hsb
    (((IsLocalization.map_units (Localization.AtPrime y) (⟨s', hs'⟩ : y.primeCompl)).map
      (localMap h hy)).mul ((IsLocalization.map_units (Localization.AtPrime 𝔮)
        (⟨σ, hσ⟩ : 𝔮.primeCompl)).map ε))
    ((IsLocalization.map_units (Localization.AtPrime y) (⟨s, hs⟩ : y.primeCompl)).map
      (localMap h hy)) key

include hD hD' hε hm in
/-- **(R).** At a homogeneous prime `y'` of a graded `D'`,
`𝔪_{D'_{y'}} = I_{Q'} + (κ t^d ∈ 𝔪 : d ∈ H_{y'})`. -/
theorem maximalIdeal_eq_sup (hhom : IsHomogeneousPrime D' y') :
    maximalIdeal (Localization.AtPrime y') = (chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε ⊔
      Ideal.span ((fun s : F × ℤ => frac D' y' s.1 s.2) '' residueSet D' y') := by
  refine le_antisymm (maximalIdeal_le_sup hD' hhom fun κ d hκ hd _ =>
    Ch.frac_mem_of_notMem_unitDegrees q j 𝔮 ε hD hD' hε hm hκ hd) (sup_le ?_ ?_)
  · refine Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 ?_
    exact (mem_maximalIdeal _).2 fun hu =>
      (mem_maximalIdeal _).1 (chartAtBoundaryIdeal_le_maximalIdeal Ch.chart q j 𝔮 hx)
        ((isUnit_map_iff ε x).1 hu)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hs.2.2

end Residue

section Chart

variable [IsNoetherianRing D] {D' : Subring F[T;T⁻¹]} {h : D ≤ D'} {y' : Ideal D'} [y'.IsPrime]
  {hy : y'.comap (Subring.inclusion h) = y} {n : ℕ} (𝕜 : Type*) [Field 𝕜]
  [Algebra 𝕜 (Localization.AtPrime y)] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]

/-- The monomial ideal of the blowup chart of `D'_{y'}` is `I_{Q'}`. -/
theorem span_blowupChart_mono (q : Fin n → Ch.chart.monoid) (j : Fin n)
    (𝔮 : Ideal (chartAlg Ch.chart q j)) [𝔮.IsPrime]
    (ε : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime y')
    (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x) {P' : Ideal (Localization.AtPrime y')}
    (hP' : P'.radical = (π.map (localMap h hy)).radical) :
    Ideal.span (Set.range fun a : {a : (Ch.blowupChart q j 𝔮 ε 𝕜 hε P' hP').monoid // a ≠ 0} =>
      (Ch.blowupChart q j 𝔮 ε 𝕜 hε P' hP').mono a) =
        (chartAtBoundaryIdeal Ch.chart q j 𝔮).map ε := by
  rw [chartAtBoundaryIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

open Classical in
/-- **(DS.3d), the chart of `D'_{y'}`.** In the setting of the class zero split
`exists_classZero_split` (DS.3c), let `D` and `D'` be graded and `y'` homogeneous. Then `D'_{y'}`
has a homogeneous chart for `P''` all of whose free parameters have weight in `H_{y'}`. -/
theorem exists_homChart_blowupChart [IsNoetherianRing D'] [Algebra 𝕜 (Localization.AtPrime y')]
    (hD : IsGraded D) (hD' : IsGraded D') (hhom : IsHomogeneousPrime D' y')
    (q : Fin n → Ch.boundary.chart.monoid) (j : Fin n)
    (𝔮 : Ideal (chartAlg Ch.boundary.chart q j)) [𝔮.IsPrime]
    (ε : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime y')
    (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x) {e : ℕ} [NeZero e]
    (he : (e : ℤ) ∈ unitDegrees D y) {t : Fin Ch.chart.rank → ℤ} (ht : t ∈ Ch.chart.monoid)
    (hχt : (Ch.deg t : ZMod e) = 1) (G : ZMod e → Finset (Fin Ch.boundary.chart.rank → ℤ))
    (hG : IsClassGenerators (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim))
      (Ch.boundary.classMap e) G)
    (hq : Set.range (fun i => (q i : Fin Ch.boundary.chart.rank → ℤ)) =
      {m | ∃ g : ZMod e → Fin Ch.boundary.chart.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
        m = ∑ c ∈ Finset.univ.erase 0, g c})
    (P'' : Ideal (Localization.AtPrime y')) (hP'' : P''.radical = (π.map (localMap h hy)).radical) :
    ∃ Ch' : HomChart D' y' P'', ∀ k, Ch'.dz k ∈ unitDegrees D' y' := by
  have hm : maximalIdeal (Localization.AtPrime y) ≤ Ideal.span (Set.range fun a :
      {a : Ch.boundary.chart.monoid // a ≠ 0} => Ch.boundary.chart.mono a) :=
    (Ch.span_boundaryMono).ge
  have hR := Ch.boundary.maximalIdeal_eq_sup q j 𝔮 ε hD hD' hε hm hhom
  have hI := Ch.boundary.span_blowupChart_mono 𝕜 q j 𝔮 ε hε
    (P' := (π * Ideal.span {∏ k, Ch.chart.param k}).map (localMap h hy)) rfl
  refine (Ch.exists_classZero_split q j 𝔮 ε 𝕜 hD' hε he ht hχt G hG hq P'' hP'').elim
    fun C' H => H.elim fun deg' H => H.elim fun coef' H => H.elim fun m H => H.elim fun z H => ?_
  have hZ : Ideal.span (Set.range fun k => frac D' y' (z k).1 (z k).2) ≤
      Ideal.span ((fun s : F × ℤ => frac D' y' s.1 s.2) '' residueSet D' y') := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    refine Ideal.subset_span ⟨z k, ⟨(H.2.2.1 k).1, (H.2.2.1 k).2, ?_⟩, rfl⟩
    rw [hR, ← hI, H.2.2.2]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩))
  have hspan : maximalIdeal (Localization.AtPrime y') =
      Ideal.span (Set.range fun a : {a : C'.monoid // a ≠ 0} => C'.mono a) ⊔
        Ideal.span ((fun s : F × ℤ => frac D' y' s.1 s.2) '' residueSet D' y') := by
    rw [hR, ← hI, H.2.2.2, sup_assoc, sup_eq_right.2 hZ]
  exact (exists_homChart C' deg' coef' H.1 H.2.1 (fun s hs => hs.1) hspan).imp
    fun _ hk k => (hk k).2.1

end Chart

end HomChart

end Singularity.WallQuotient
