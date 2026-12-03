/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasis
import Singularity.Threefold.InseparableStep.Clean
import Singularity.Threefold.InseparableStep.PointClean
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The cleaning of `z ^ p + g` over an imperfect field

This file proves Volume 6, Theorem 2.3.7 of the handbook (Section 2.3, the subsection on the cleaning over an imperfect field). It is step B3.6 of the milestone S6.

The file `Singularity/Threefold/InseparableStep/Clean.lean` cleans a power series `g` over a perfect ring: some `g + φ ^ q`, with `q = p ^ e`, has no term with exponent in `q ℕ ^ σ`. Over an imperfect field `k` this fails. For example, for `k = 𝔽_p(t)` the series `t x ^ p` is not of the form `c + φ ^ p` with `c` clean, because `t` is not a `p`-th power. The fix of Cossart and Piltant uses a `p`-basis of `k`. Only the part of `g` in `k ^ p [[x ^ p]]` can be removed, and the rest of the terms with exponent in `p ℕ ^ σ` stay.

We state this with a projection. A Frobenius projection of `k` for `q = p ^ e` is an additive map `π : k → k` that is the identity on the `q`-th powers and takes only `q`-th powers as values (`Singularity.FrobeniusProjection`). A power series `g` is clean for `π` if `π` kills the coefficient of `g` at each exponent in `q ℕ ^ σ` (`Singularity.IsSeriesPClean`). If `B` is a finite `p`-basis of `k` over a perfect subfield, then the coordinate on the monomial `1 = b ^ 0` in the basis of the `p`-monomials is a Frobenius projection for `q = p` (`Singularity.FrobeniusProjection.ofPBasis`). Then `g` is clean if and only if, at each exponent in `p ℕ ^ σ`, the coefficient of `g` has no component on the monomial `1`. Each field of characteristic exponent `p` has a Frobenius projection for each `q = p ^ e`, by linear algebra over the subfield `k ^ q` (`Singularity.FrobeniusProjection.nonempty`). So the cleaning holds over each field, also when the `p`-basis is infinite. Over a perfect ring the identity is a Frobenius projection, and the cleanness for it is the cleanness of `Singularity.IsSeriesClean`.

## Main definitions

* `Singularity.FrobeniusProjection k p e`: an additive map `π : k → k` that is the identity on the `p ^ e`-th powers and whose values are `p ^ e`-th powers.
* `Singularity.IsSeriesPClean P g`: the projection kills the coefficient of `g` at each exponent in `p ^ e ℕ ^ σ`.
* `Singularity.seriesPCleanPart P g`: `g` minus the projection of its terms with exponent in `p ^ e ℕ ^ σ`.
* `Singularity.FrobeniusProjection.ofPBasis`: the coordinate on the monomial `1` for a finite `p`-basis.
* `Singularity.FrobeniusProjection.ofPerfect`: the identity over a perfect ring.

## Main results

* `Singularity.exists_add_pow_eq_seriesPCleanPart`: each `g` has a `φ` with `g + φ ^ q` equal to the clean part of `g`. So `g + φ ^ q` is clean (`Singularity.exists_isSeriesPClean_add_pow`).
* `Singularity.exists_frobeniusProjection_isSeriesPClean_add_pow`: over each field there is a Frobenius projection `π` and a `φ` with `g + φ ^ q` clean for `π`.
* `Singularity.exists_isSeriesPClean_ofPBasis_add_pow` and `Singularity.isSeriesPClean_ofPBasis_iff`: the same for the projection of a finite `p`-basis, and the meaning of the cleanness in the `p`-basis.
* `Singularity.exists_taylor_X_pow_add_C_eq_seriesPCleanPart`: the shift `z ↦ z + φ` sends `z ^ p + g` to `z ^ p + g'` with `g'` the clean part of `g`.
* `Singularity.pow_eq_zero_of_isSeriesPClean` and `Singularity.add_pow_eq_of_isSeriesPClean`: the clean form of `g` modulo `q`-th powers is unique. A clean `q`-th power is `0` (`Singularity.eq_zero_of_isSeriesPClean_of_eq_pow`).
* `Singularity.order_add_pow_le_of_isSeriesPClean`: if `g` is clean, then `ord (g + h ^ q) ≤ ord g` for each `h`.
* `Singularity.isGreatest_order_add_pow`: the order of the clean part of `g` is the largest order of a series `g + h ^ q`. So it does not depend on the choice of `φ`.
* `Singularity.isSeriesPClean_ofPerfect_iff` and `Singularity.seriesPCleanPart_ofPerfect`: over a perfect ring the definitions agree with `Singularity.IsSeriesClean` and `Singularity.seriesCleanPart`.
* `Singularity.exists_isSeriesPClean_seriesPointTransform_add_pow`: at a `k`-rational point of the exceptional divisor after one blowup, over each field, one cleaning step gives a series that is clean for `π` and has order at most `2 m - q`, if `g` is clean in the sense of `Singularity.IsSeriesClean`.

## What is not proved

The bound at a rational point needs the hypothesis that `g` is clean in the strong sense of `Singularity.IsSeriesClean`: all coefficients at exponents in `q ℕ ^ σ` are zero. If `g` is only clean for `π`, the file does not prove the bound `2 m - q` for the clean part of the transform. So the bound cannot yet be iterated over an imperfect field. The file does not compute the invariants of Chapter 3 of Volume 6 for the cleanness in the `p`-basis sense, and it does not prove that the choice of the projection does not change them. The projection of an infinite `p`-basis is not constructed from the basis; the existence result uses a projection that linear algebra gives. The reduction (Volume 6, Proposition 2.2.1) and Theorem 1.2.6 of Volume 6 are not proved.

## References

* [CP08] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic I*, J. Algebra 320 (2008).
* [CP09] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic II*, J. Algebra 321 (2009).
* [Mat] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989, Section 26.
-/

open MvPowerSeries (coeff)

namespace Singularity

/-- A Frobenius projection of `k` for `q = p ^ e`: an additive map `π : k → k` that is the identity on the `q`-th powers and whose values are `q`-th powers. For a finite `p`-basis it is the coordinate on the monomial `1` (`Singularity.FrobeniusProjection.ofPBasis`). -/
structure FrobeniusProjection (k : Type*) [CommRing k] (p e : ℕ) where
  /-- The additive map `π`. -/
  proj : k →+ k
  /-- The map `π` is the identity on the `p ^ e`-th powers. -/
  proj_pow : ∀ c : k, proj (c ^ p ^ e) = c ^ p ^ e
  /-- Each value of `π` is a `p ^ e`-th power. -/
  exists_pow_eq : ∀ c : k, ∃ b : k, b ^ p ^ e = proj c

namespace FrobeniusProjection

variable {k : Type*} [CommRing k] {p e : ℕ} (P : FrobeniusProjection k p e)

theorem proj_proj (c : k) : P.proj (P.proj c) = P.proj c := by
  obtain ⟨b, hb⟩ := P.exists_pow_eq c
  rw [← hb, P.proj_pow]

/-- A `p ^ e`-th root of `π c`. -/
noncomputable def root (c : k) : k :=
  (P.exists_pow_eq c).choose

theorem root_pow (c : k) : P.root c ^ p ^ e = P.proj c :=
  (P.exists_pow_eq c).choose_spec

end FrobeniusProjection

section Clean

variable {σ k : Type*} [CommRing k] {p e : ℕ}

/-- A power series is clean for a Frobenius projection `π` if `π` kills its coefficient at each exponent in `p ^ e ℕ ^ σ`. For a `p`-basis this says that `g` has no part in `k ^ p [[x ^ p]]`. -/
def IsSeriesPClean (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) : Prop :=
  ∀ d : σ →₀ ℕ, (∀ i, p ^ e ∣ d i) → P.proj (coeff d g) = 0

open Classical in
/-- The clean part of `g` for `π`: at each exponent `d` in `p ^ e ℕ ^ σ` the coefficient `c` becomes `c - π c`, and the other coefficients do not change. -/
noncomputable def seriesPCleanPart (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) :
    MvPowerSeries σ k :=
  fun d => if ∀ i, p ^ e ∣ d i then coeff d g - P.proj (coeff d g) else coeff d g

open Classical in
theorem coeff_seriesPCleanPart (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k)
    (d : σ →₀ ℕ) : coeff d (seriesPCleanPart P g) =
      if ∀ i, p ^ e ∣ d i then coeff d g - P.proj (coeff d g) else coeff d g :=
  rfl

theorem isSeriesPClean_seriesPCleanPart (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) :
    IsSeriesPClean P (seriesPCleanPart P g) := by
  intro d hd
  rw [coeff_seriesPCleanPart, if_pos hd, map_sub, P.proj_proj, sub_self]

theorem seriesPCleanPart_eq_self {P : FrobeniusProjection k p e} {g : MvPowerSeries σ k}
    (hg : IsSeriesPClean P g) : seriesPCleanPart P g = g := by
  ext d
  rw [coeff_seriesPCleanPart]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd, hg d hd, sub_zero]
  · rw [if_neg hd]

theorem isSeriesPClean_iff_seriesPCleanPart_eq {P : FrobeniusProjection k p e}
    {g : MvPowerSeries σ k} : IsSeriesPClean P g ↔ seriesPCleanPart P g = g := by
  constructor
  · exact seriesPCleanPart_eq_self
  · intro h
    rw [← h]
    exact isSeriesPClean_seriesPCleanPart P g

theorem isSeriesPClean_zero (P : FrobeniusProjection k p e) :
    IsSeriesPClean P (0 : MvPowerSeries σ k) := by
  intro d _
  simp only [map_zero]

/-- A series that is clean in the strong sense of `Singularity.IsSeriesClean` is clean for each Frobenius projection. -/
theorem IsSeriesClean.isSeriesPClean {g : MvPowerSeries σ k} (hg : IsSeriesClean (p ^ e) g)
    (P : FrobeniusProjection k p e) : IsSeriesPClean P g := by
  intro d hd
  rw [hg d hd, map_zero]

end Clean

/-- An exponent with all entries divisible by `q` is `q • a` for some exponent `a`. -/
theorem exists_nsmul_eq_of_forall_dvd {σ : Type*} {q : ℕ} {d : σ →₀ ℕ} (hd : ∀ i, q ∣ d i) :
    ∃ a : σ →₀ ℕ, q • a = d :=
  ⟨Finsupp.mapRange (fun n => n / q) (Nat.zero_div q) d, by
    ext i
    simp [Nat.mul_div_cancel' (hd i)]⟩

section ExpChar

variable {σ k : Type*} [CommRing k] (p : ℕ) [ExpChar k p] {e : ℕ}

open Classical in
/-- For a Frobenius projection `π`, each power series `g` has a `φ` such that `φ ^ (p ^ e)` is the projection of the part of `g` with exponents in `p ^ e ℕ ^ σ`. The coefficient of `φ` at `a` is a `p ^ e`-th root of `π` of the coefficient of `g` at `p ^ e • a`. -/
theorem exists_coeff_series_pow_eq_proj (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, ∀ d : σ →₀ ℕ,
      coeff d (φ ^ p ^ e) = if ∀ i, p ^ e ∣ d i then P.proj (coeff d g) else 0 := by
  let φ : MvPowerSeries σ k := fun a => P.root (coeff (p ^ e • a) g)
  have hφ : ∀ a, coeff a φ = P.root (coeff (p ^ e • a) g) := fun a => rfl
  refine ⟨φ, fun d => ?_⟩
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd]
    obtain ⟨a, rfl⟩ := exists_nsmul_eq_of_forall_dvd hd
    rw [coeff_series_pow_nsmul p e φ a, hφ, P.root_pow]
  · rw [if_neg hd]
    exact coeff_series_pow_eq_zero_of_not_dvd p e φ hd

/-- **The cleaning over an imperfect ring (Volume 6, Theorem 2.3.7).** For a Frobenius projection `π` of a ring `k` of characteristic exponent `p`, each power series `g` has a `φ` such that `g + φ ^ (p ^ e)` is the clean part of `g` for `π`. Over a perfect ring with `π` the identity this is `Singularity.exists_add_pow_eq_seriesCleanPart`. -/
theorem exists_add_pow_eq_seriesPCleanPart (P : FrobeniusProjection k p e)
    (g : MvPowerSeries σ k) : ∃ φ : MvPowerSeries σ k, g + φ ^ p ^ e = seriesPCleanPart P g := by
  obtain ⟨φ, hφ⟩ := exists_coeff_series_pow_eq_proj p P (-g)
  refine ⟨φ, ?_⟩
  ext d
  rw [map_add, hφ d, coeff_seriesPCleanPart]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd, if_pos hd, map_neg, map_neg, ← sub_eq_add_neg]
  · rw [if_neg hd, if_neg hd, add_zero]

/-- The same cleaning with a minus sign: some `g - φ ^ (p ^ e)` is the clean part of `g`. -/
theorem exists_sub_pow_eq_seriesPCleanPart (P : FrobeniusProjection k p e)
    (g : MvPowerSeries σ k) : ∃ φ : MvPowerSeries σ k, g - φ ^ p ^ e = seriesPCleanPart P g := by
  obtain ⟨φ, hφ⟩ := exists_coeff_series_pow_eq_proj p P g
  refine ⟨φ, ?_⟩
  ext d
  rw [map_sub, hφ d, coeff_seriesPCleanPart]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd, if_pos hd]
  · rw [if_neg hd, if_neg hd, sub_zero]

/-- For each Frobenius projection `π`, some `g + φ ^ (p ^ e)` is clean for `π`. -/
theorem exists_isSeriesPClean_add_pow (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, IsSeriesPClean P (g + φ ^ p ^ e) := by
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesPCleanPart p P g
  refine ⟨φ, ?_⟩
  rw [hφ]
  exact isSeriesPClean_seriesPCleanPart P g

/-- If `g` and `g + h ^ (p ^ e)` are both clean for `π`, then `h ^ (p ^ e) = 0`. -/
theorem pow_eq_zero_of_isSeriesPClean (P : FrobeniusProjection k p e) {g h : MvPowerSeries σ k}
    (hg : IsSeriesPClean P g) (hg' : IsSeriesPClean P (g + h ^ p ^ e)) : h ^ p ^ e = 0 := by
  ext d
  rw [map_zero]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · obtain ⟨a, rfl⟩ := exists_nsmul_eq_of_forall_dvd hd
    have h2 := hg' (p ^ e • a) hd
    rw [map_add, map_add, hg _ hd, zero_add, coeff_series_pow_nsmul p e h a, P.proj_pow] at h2
    rw [coeff_series_pow_nsmul p e h a, h2]
  · exact coeff_series_pow_eq_zero_of_not_dvd p e h hd

/-- A `p ^ e`-th power that is clean for `π` is `0`. So a nonzero clean `g` is not a `p ^ e`-th power, and `z ^ p + g` is irreducible when `e = 1`. -/
theorem eq_zero_of_isSeriesPClean_of_eq_pow (P : FrobeniusProjection k p e)
    {g h : MvPowerSeries σ k} (hg : IsSeriesPClean P g) (hgh : g = h ^ p ^ e) : g = 0 := by
  have h0 : IsSeriesPClean P (0 + h ^ p ^ e) := by
    rw [zero_add, ← hgh]
    exact hg
  rw [hgh]
  exact pow_eq_zero_of_isSeriesPClean p P (isSeriesPClean_zero P) h0

/-- **Uniqueness of the clean form.** If `g + h ^ (p ^ e)` and `g + h' ^ (p ^ e)` are both clean for `π`, then they are equal. -/
theorem add_pow_eq_of_isSeriesPClean (P : FrobeniusProjection k p e) {g h h' : MvPowerSeries σ k}
    (hc : IsSeriesPClean P (g + h ^ p ^ e)) (hc' : IsSeriesPClean P (g + h' ^ p ^ e)) :
    g + h ^ p ^ e = g + h' ^ p ^ e := by
  haveI : ExpChar (MvPowerSeries σ k) p :=
    expChar_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := k)) p
  have hsum : g + h ^ p ^ e + (h' - h) ^ p ^ e = g + h' ^ p ^ e := by
    rw [sub_pow_expChar_pow]
    ring
  have hc'' : IsSeriesPClean P (g + h ^ p ^ e + (h' - h) ^ p ^ e) := by
    rw [hsum]
    exact hc'
  have h0 := pow_eq_zero_of_isSeriesPClean p P hc hc''
  rw [← hsum, h0, add_zero]

/-- **The order of a clean series.** If `g` is clean for `π`, then adding a `p ^ e`-th power does not raise the order: `ord (g + h ^ (p ^ e)) ≤ ord g`. -/
theorem order_add_pow_le_of_isSeriesPClean (P : FrobeniusProjection k p e) {g : MvPowerSeries σ k}
    (hg : IsSeriesPClean P g) (h : MvPowerSeries σ k) : (g + h ^ p ^ e).order ≤ g.order := by
  by_cases hg0 : g = 0
  · rw [hg0, MvPowerSeries.order_zero]
    exact le_top
  obtain ⟨d, hd, hdeg⟩ :=
    MvPowerSeries.exists_coeff_ne_zero_and_order (MvPowerSeries.ne_zero_iff_order_finite.mp hg0)
  rw [← hdeg]
  apply MvPowerSeries.order_le
  by_cases hdv : ∀ i, p ^ e ∣ d i
  · obtain ⟨a, rfl⟩ := exists_nsmul_eq_of_forall_dvd hdv
    rw [map_add, coeff_series_pow_nsmul p e h a]
    intro hsum
    apply hd
    have h1 : P.proj (coeff (p ^ e • a) g + coeff a h ^ p ^ e) = 0 := by
      rw [hsum, map_zero]
    rw [map_add, hg _ hdv, zero_add, P.proj_pow] at h1
    rw [h1, add_zero] at hsum
    exact hsum
  · rw [map_add, coeff_series_pow_eq_zero_of_not_dvd p e h hdv, add_zero]
    exact hd

/-- The clean part of `g` has order at least the order of `g`. -/
theorem order_le_order_seriesPCleanPart (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) :
    g.order ≤ (seriesPCleanPart P g).order := by
  apply MvPowerSeries.le_order
  intro d hd
  have h0 : coeff d g = 0 := MvPowerSeries.coeff_of_lt_order hd
  rw [coeff_seriesPCleanPart, h0, map_zero, sub_zero, ite_self]

/-- For each `h`, the order of `g + h ^ (p ^ e)` is at most the order of the clean part of `g`. -/
theorem order_add_pow_le_order_seriesPCleanPart (P : FrobeniusProjection k p e)
    (g h : MvPowerSeries σ k) : (g + h ^ p ^ e).order ≤ (seriesPCleanPart P g).order := by
  haveI : ExpChar (MvPowerSeries σ k) p :=
    expChar_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := k)) p
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesPCleanPart p P g
  have hsum : g + h ^ p ^ e = seriesPCleanPart P g + (h - φ) ^ p ^ e := by
    rw [← hφ, sub_pow_expChar_pow]
    ring
  rw [hsum]
  exact order_add_pow_le_of_isSeriesPClean p P (isSeriesPClean_seriesPCleanPart P g) (h - φ)

/-- **The order of the clean part (Volume 6, Theorem 2.3.7).** The order of the clean part of `g` for `π` is the largest order of a series `g + h ^ (p ^ e)`. So each cleaning of `g` gives the same order. -/
theorem isGreatest_order_add_pow (P : FrobeniusProjection k p e) (g : MvPowerSeries σ k) :
    IsGreatest (Set.range fun h : MvPowerSeries σ k => (g + h ^ p ^ e).order)
      (seriesPCleanPart P g).order := by
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesPCleanPart p P g
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · show (g + φ ^ p ^ e).order = (seriesPCleanPart P g).order
    rw [hφ]
  · rintro _ ⟨h, rfl⟩
    exact order_add_pow_le_order_seriesPCleanPart p P g h

end ExpChar

section Perfect

variable {σ : Type*} (k : Type*) [CommRing k] (p e : ℕ) [ExpChar k p] [PerfectRing k p]

/-- Over a perfect ring the identity is a Frobenius projection. -/
def FrobeniusProjection.ofPerfect : FrobeniusProjection k p e where
  proj := AddMonoidHom.id k
  proj_pow _ := rfl
  exists_pow_eq c :=
    ⟨(iterateFrobeniusEquiv k p e).symm c, (iterateFrobeniusEquiv k p e).apply_symm_apply c⟩

variable {k p e}

theorem FrobeniusProjection.ofPerfect_proj (c : k) : (ofPerfect k p e).proj c = c :=
  rfl

/-- Over a perfect ring, the cleanness for the identity is the cleanness of `Singularity.IsSeriesClean`. -/
theorem isSeriesPClean_ofPerfect_iff {g : MvPowerSeries σ k} :
    IsSeriesPClean (FrobeniusProjection.ofPerfect k p e) g ↔ IsSeriesClean (p ^ e) g :=
  ⟨fun h d hd => h d hd, fun h d hd => h d hd⟩

/-- Over a perfect ring, the clean part for the identity is `Singularity.seriesCleanPart`. -/
theorem seriesPCleanPart_ofPerfect (g : MvPowerSeries σ k) :
    seriesPCleanPart (FrobeniusProjection.ofPerfect k p e) g = seriesCleanPart (p ^ e) g := by
  ext d
  rw [coeff_seriesPCleanPart, coeff_seriesCleanPart, FrobeniusProjection.ofPerfect_proj]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd, if_pos hd, sub_self]
  · rw [if_neg hd, if_neg hd]

end Perfect

section Field

variable {σ k : Type*} [Field k] (p e : ℕ) [ExpChar k p]

/-- Each field of characteristic exponent `p` has a Frobenius projection for each `q = p ^ e`. The proof takes a left inverse of the inclusion `k ^ q → k` of vector spaces over the subfield `k ^ q`. -/
theorem FrobeniusProjection.nonempty : Nonempty (FrobeniusProjection k p e) := by
  let F : Subfield k := (iterateFrobenius k p e).fieldRange
  have hinj : LinearMap.ker (Algebra.linearMap F k) = ⊥ := by
    rw [LinearMap.ker_eq_bot, Algebra.coe_linearMap]
    exact (algebraMap F k).injective
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F k) hinj
  let π : k →+ k :=
    { toFun := fun c => ((g c : F) : k)
      map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]
      map_add' := fun x y => by simp only [map_add, AddMemClass.coe_add] }
  refine ⟨⟨π, fun c => ?_, fun c => ?_⟩⟩
  · show ((g (c ^ p ^ e) : F) : k) = c ^ p ^ e
    have hc : c ^ p ^ e ∈ F := RingHom.mem_fieldRange.mpr ⟨c, rfl⟩
    have h1 := LinearMap.congr_fun hg ⟨c ^ p ^ e, hc⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have h3 : ((g (Algebra.linearMap F k ⟨c ^ p ^ e, hc⟩) : F) : k) = c ^ p ^ e := by
      rw [h1]
    exact h3
  · obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.mp (g c).2
    exact ⟨b, hb⟩

/-- **The cleaning over each field (Volume 6, Theorem 2.3.7).** Over each field of characteristic exponent `p` there is a Frobenius projection `π` such that each power series `g` has a `φ` with `g + φ ^ (p ^ e)` clean for `π`. -/
theorem exists_frobeniusProjection_isSeriesPClean_add_pow (g : MvPowerSeries σ k) :
    ∃ (P : FrobeniusProjection k p e) (φ : MvPowerSeries σ k), IsSeriesPClean P (g + φ ^ p ^ e) := by
  obtain ⟨P⟩ := FrobeniusProjection.nonempty (k := k) p e
  obtain ⟨φ, hφ⟩ := exists_isSeriesPClean_add_pow p P g
  exact ⟨P, φ, hφ⟩

end Field

section PBasis

open Singularity.Algebra

variable {σ : Type*} {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {k : Type*} [Field k] [Algebra k K]

/-- The exponent `0` of the monomial `1 = ∏ b ^ 0` in the `p`-monomials of `B`. -/
def zeroPExponent (p : ℕ) [Fact p.Prime] (B : Finset K) : B → Fin p :=
  fun _ => ⟨0, Nat.Prime.pos Fact.out⟩

theorem pMonomial_zeroPExponent (B : Finset K) : pMonomial B (zeroPExponent p B) = 1 := by
  simp [pMonomial, zeroPExponent]

/-- If each element of `k` is a `p`-th power in `K`, then the subring `k K ^ p` consists of `p`-th powers. -/
theorem pSubring_le_frobenius_range (hk : ∀ a : k, ∃ b : K, b ^ p = algebraMap k K a) :
    pSubring (K := K) k p ≤ (frobenius K p).range := by
  rw [pSubring, Subring.closure_le]
  rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨b, hb⟩ := hk a
    exact RingHom.mem_range.mpr ⟨b, hb⟩
  · exact RingHom.mem_range.mpr ⟨a, rfl⟩

/-- Over a perfect subfield `k`, each element of `k` is a `p`-th power in `K`. -/
theorem exists_pow_eq_algebraMap_of_perfectRing [ExpChar k p] [PerfectRing k p] (a : k) :
    ∃ b : K, b ^ p = algebraMap k K a :=
  ⟨algebraMap k K ((frobeniusEquiv k p).symm a), by
    rw [← map_pow]
    congr 1
    exact (frobeniusEquiv k p).apply_symm_apply a⟩

/-- The Frobenius projection of a finite `p`-basis `B` of `K` over `k`, where each element of `k` is a `p`-th power in `K`: the coordinate on the monomial `1` in the basis of the `p`-monomials of `K` over `K ^ p`. -/
noncomputable def FrobeniusProjection.ofPBasis {B : Finset K} (hB : IsPBasis k p B)
    (hk : ∀ a : k, ∃ b : K, b ^ p = algebraMap k K a) : FrobeniusProjection K p 1 where
  proj :=
    { toFun := fun c => ((Module.Basis.mk hB.1 hB.2).coord (zeroPExponent p B) c : K)
      map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]
      map_add' := fun x y => by simp only [map_add, AddMemClass.coe_add] }
  proj_pow c := by
    have hc : c ^ p ^ 1 ∈ pSubring (K := K) k p :=
      Subring.subset_closure (Or.inr ⟨c, by simp only [pow_one]⟩)
    have h1 : c ^ p ^ 1 = (⟨c ^ p ^ 1, hc⟩ : pSubring (K := K) k p) •
        Module.Basis.mk hB.1 hB.2 (zeroPExponent p B) := by
      rw [Module.Basis.mk_apply, pMonomial_zeroPExponent, Subring.smul_def, smul_eq_mul, mul_one]
    show ((Module.Basis.mk hB.1 hB.2).coord (zeroPExponent p B) (c ^ p ^ 1) : K) = c ^ p ^ 1
    conv_lhs => rw [h1]
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  exists_pow_eq c := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.mp
      (pSubring_le_frobenius_range hk ((Module.Basis.mk hB.1 hB.2).coord (zeroPExponent p B) c).2)
    refine ⟨b, ?_⟩
    rw [pow_one]
    exact hb

variable {B : Finset K} (hB : IsPBasis k p B) (hk : ∀ a : k, ∃ b : K, b ^ p = algebraMap k K a)

theorem FrobeniusProjection.ofPBasis_proj (c : K) : (ofPBasis hB hk).proj c =
    ((Module.Basis.mk hB.1 hB.2).coord (zeroPExponent p B) c : K) :=
  rfl

/-- **Cleanness in the `p`-basis.** A power series `g` over `K` is clean for the projection of a finite `p`-basis `B` if and only if, at each exponent in `p ℕ ^ σ`, the coefficient of `g` has coordinate `0` on the monomial `1` in the basis of the `p`-monomials of `B`. -/
theorem isSeriesPClean_ofPBasis_iff {g : MvPowerSeries σ K} :
    IsSeriesPClean (FrobeniusProjection.ofPBasis hB hk) g ↔
      ∀ d : σ →₀ ℕ, (∀ i, p ∣ d i) →
        (Module.Basis.mk hB.1 hB.2).coord (zeroPExponent p B) (coeff d g) = 0 := by
  constructor
  · intro h d hd
    have h1 := h d (fun i => by simpa only [pow_one] using hd i)
    rw [FrobeniusProjection.ofPBasis_proj] at h1
    exact ZeroMemClass.coe_eq_zero.mp h1
  · intro h d hd
    rw [FrobeniusProjection.ofPBasis_proj, h d (fun i => by simpa only [pow_one] using hd i),
      ZeroMemClass.coe_zero]

/-- **The cleaning with a finite `p`-basis (Volume 6, Theorem 2.3.7).** For the projection of a finite `p`-basis, each power series `g` has a `φ` such that `g + φ ^ p` is clean. -/
theorem exists_isSeriesPClean_ofPBasis_add_pow (g : MvPowerSeries σ K) :
    ∃ φ : MvPowerSeries σ K, IsSeriesPClean (FrobeniusProjection.ofPBasis hB hk) (g + φ ^ p) := by
  obtain ⟨φ, hφ⟩ := exists_isSeriesPClean_add_pow p (FrobeniusProjection.ofPBasis hB hk) g
  rw [pow_one] at hφ
  exact ⟨φ, hφ⟩

end PBasis

section Equation

variable {σ k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **The clean equation over an imperfect ring (Volume 6, Theorem 2.3.7).** Let `π` be a Frobenius projection of `k` for `q = p`. For each power series `g` there is a `φ` such that the shift `z ↦ z + φ` sends `z ^ p + g` to `z ^ p + g'`, with `g'` the clean part of `g` for `π`. -/
theorem exists_taylor_X_pow_add_C_eq_seriesPCleanPart (P : FrobeniusProjection k p 1)
    (g : MvPowerSeries σ k) : ∃ φ : MvPowerSeries σ k,
      Polynomial.taylor φ (Polynomial.X ^ p + Polynomial.C g) =
        Polynomial.X ^ p + Polynomial.C (seriesPCleanPart P g) := by
  haveI : CharP (MvPowerSeries σ k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := k)) p
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesPCleanPart p P g
  rw [pow_one] at hφ
  refine ⟨φ, ?_⟩
  have h1 : (Polynomial.X ^ p + Polynomial.C g : Polynomial (MvPowerSeries σ k)) =
      Polynomial.X ^ p - Polynomial.C (-g) := by
    rw [Polynomial.C_neg, sub_neg_eq_add]
  rw [h1, taylor_X_pow_sub_C_char (p := p) φ (-g), show -g - φ ^ p = -(g + φ ^ p) by ring,
    Polynomial.C_neg, sub_neg_eq_add, hφ]

end Equation

section Point

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k] (p : ℕ) [ExpChar k p] {e : ℕ}

/-- **One cleaning step at a rational point over each field.** Let `π` be a Frobenius projection of a field `k` for `q = p ^ e`, and let `g` be clean for `q` in the sense of `Singularity.IsSeriesClean`, with `ord g = m ≥ q`. At a `k`-rational point `t` of the exceptional divisor in the `x_j`-chart, there is a `φ` such that `g' + φ ^ q` is clean for `π` and has order at most `2 m - q`. This removes the hypothesis that `k` is perfect from `Singularity.exists_isSeriesClean_seriesPointTransform_add_pow`, with the cleanness for `π` in the conclusion. -/
theorem exists_isSeriesPClean_seriesPointTransform_add_pow (P : FrobeniusProjection k p e)
    (j : σ) (t : σ → k) {m : ℕ} {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g)
    (hg : g.order = m) (hqm : p ^ e ≤ m) :
    ∃ φ : MvPowerSeries σ k, IsSeriesPClean P (seriesPointTransform (p ^ e) j t g + φ ^ p ^ e) ∧
      (seriesPointTransform (p ^ e) j t g + φ ^ p ^ e).order ≤ ((2 * m - p ^ e : ℕ) : ℕ∞) := by
  obtain ⟨d, hdeg, hnd, hne⟩ := exists_coeff_seriesPointTransform_not_dvd p e j t hc hg hqm
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesPCleanPart p P (seriesPointTransform (p ^ e) j t g)
  refine ⟨φ, ?_, ?_⟩
  · rw [hφ]
    exact isSeriesPClean_seriesPCleanPart P _
  · rw [hφ]
    have h : coeff d (seriesPCleanPart P (seriesPointTransform (p ^ e) j t g)) ≠ 0 := by
      rw [coeff_seriesPCleanPart, if_neg hnd]
      exact hne
    exact (MvPowerSeries.order_le h).trans (ENat.natCast_le_natCast.mpr hdeg)

end Point

end Singularity
