/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.InseparableStep.PointClean
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# The equation `z ^ p + g` at a closed point of the exceptional divisor with a larger residue field

In Step 3 of the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook), a purely inseparable step is an equation `z ^ p + g` with `g` in `k[[x, y, w]]`. The files `Singularity.Threefold.InseparableStep.Point` and `Singularity.Threefold.InseparableStep.PointClean` blow up the origin and treat the `k`-rational points of the exceptional divisor. This file treats the closed points of the exceptional divisor whose residue field `k'` is an extension of `k`, by a base change of the coefficients from `k` to `k'`.

The model. A closed point `P` of the exceptional divisor in the `x_j`-chart is the kernel of a surjective `k`-algebra map from `k[x_i / x_j : i ≠ j]` to its residue field `k'`, a finite extension of `k`. This map sends `x_i / x_j` to an element `t_i` of `k'`. In this file the point `P` is represented by the family `t : σ → k'` (the value `t_j` is not used). After the base change from `k` to `k'`, the point `t` is a `k'`-rational point of the exceptional divisor over `k'`, and `P` is the image of `t`. The series `g` becomes its image `g_{k'}` in `k'[[x]]` under the map of coefficients (`MvPowerSeries.map`). So the transform of `g` at the point `t` over `k'` is `seriesPointTransform p j t g_{k'}`, and the results for rational points apply over `k'`.

The base change facts. The map of coefficients by an injective ring map keeps the order of a power series (`Singularity.order_map_of_injective`) and keeps cleanness in both directions (`Singularity.isSeriesClean_map_iff`), for each field extension, separable or not. For a `k`-rational point the base change commutes with the chart and with the transform (`Singularity.map_seriesPointTransform`), so the model over `k'` extends the model over `k`. The order of the transform at `t` does not change if `t` is replaced by its image under a `k`-embedding of `k'` (`Singularity.order_seriesPointTransform_algHom`). So the order depends only on the orbit of `t` under the `k`-embeddings, that is, on the closed point `P`.

The order at `P` and at `t`. The local ring of `P` maps to the local ring of `t` after the base change, and the maximal ideal of `P` maps into the maximal ideal of `t`. So each element of the `r`-th power of the maximal ideal of `P` maps into the `r`-th power of the maximal ideal of `t` (`Singularity.map_mem_maximalIdeal_pow`), and the order at `P` is at most the order at `t`. The bound on the order at `t` thus gives the bound at `P`.

## Main results

* `Singularity.order_map_of_injective`: the map of coefficients by an injective ring map keeps the order.
* `Singularity.isSeriesClean_map_iff`, `Singularity.map_seriesCleanPart`: the map of coefficients by an injective ring map keeps cleanness, and it commutes with the clean part.
* `Singularity.map_seriesPointChart`, `Singularity.map_seriesPointTransform`: the base change commutes with the chart and with the transform at a `k`-rational point.
* `Singularity.order_seriesPointTransform_algHom`: the order of the transform at `t` and at the image of `t` under a `k`-embedding are equal.
* `Singularity.order_seriesPointTransform_extension_le`, `Singularity.order_seriesPointTransform_self_extension_le`: if `ord g = m ≥ p` and `t` has values in an extension `K` of `k`, then the transform of `g_K` at `t` has order at most `2 m - p`, and the strict transform has order at most `m`.
* `Singularity.exists_coeff_seriesPointTransform_extension_not_dvd`, `Singularity.order_seriesCleanPart_seriesPointTransform_extension_le`: if `g` is clean for `q = p ^ e`, then the clean part of the transform at `t` has order at most `2 m - q`, over each extension `K` of `k`.
* `Singularity.exists_isSeriesClean_seriesPointTransform_extension_add_pow`, `Singularity.exists_taylor_seriesPointTransform_extension_isSeriesClean`: if `k` is perfect and `K / k` is algebraic, then one cleaning step over `K` gives a clean equation with the same bound.
* `Singularity.map_mem_pow_of_map_le`, `Singularity.map_mem_maximalIdeal_pow`: a ring map that sends an ideal `I` into an ideal `J` sends `I ^ r` into `J ^ r`, and a local map of local rings sends the `r`-th power of the maximal ideal into the `r`-th power of the maximal ideal.

## What is not proved

The identification of the model with the scheme point is not proved. The file does not prove that a closed point of the exceptional divisor with residue field `k'` is given by a family `t` with values in `k'`, that the point `t` lies over `P` after the base change, or that the completion of the local ring at `t` is `k'[[x]]` with the coordinates `x_j` and `x_i / x_j - t_i`. So the file does not prove the bound for the order of `g'` in the local ring of the blowup at `P` itself. It proves the algebraic step `Singularity.map_mem_maximalIdeal_pow` of the comparison, but not the local map from the local ring of `P` to the local ring of `t`. The cleanness is proved for the image `g_{k'}` over `k'`. If `k'` is not separable over `k`, the completion of the local ring of `P` need not contain `k` in a coefficient field `k'`, and the file says nothing about cleanness at `P` in coordinates over `k`. The cleaning step needs a perfect field `k`, as in `Singularity.exists_add_pow_eq_seriesCleanPart`. The reduction itself (Volume 6, Proposition 2.2.1) and Theorem 1.2.6 of Volume 6 are not proved.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [Hau03] H. Hauser, *The Hironaka theorem on resolution of singularities*, Bull. AMS 40 (2003), Proposition 6.
-/

open MvPowerSeries (coeff)

namespace Singularity

section MapCoefficients

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- The map of coefficients by an injective ring map keeps the order of a power series. -/
theorem order_map_of_injective {f : R →+* S} (hf : Function.Injective f) (g : MvPowerSeries σ R) :
    (MvPowerSeries.map f g).order = g.order := by
  refine le_antisymm ?_ (MvPowerSeries.le_order_map f)
  by_cases hg : g = 0
  · simp only [hg, map_zero, MvPowerSeries.order_zero, le_refl]
  · obtain ⟨d, hd, hdeg⟩ :=
      MvPowerSeries.exists_coeff_ne_zero_and_order (MvPowerSeries.ne_zero_iff_order_finite.mp hg)
    rw [← hdeg]
    refine MvPowerSeries.order_le ?_
    rw [MvPowerSeries.coeff_map]
    intro h0
    apply hd
    apply hf
    rw [h0, map_zero]

/-- The map of coefficients by an injective ring map keeps cleanness, in both directions. -/
theorem isSeriesClean_map_iff {f : R →+* S} (hf : Function.Injective f) {q : ℕ}
    {g : MvPowerSeries σ R} : IsSeriesClean q (MvPowerSeries.map f g) ↔ IsSeriesClean q g := by
  constructor
  · intro h d hd
    apply hf
    have h1 := h d hd
    rw [MvPowerSeries.coeff_map] at h1
    rw [h1, map_zero]
  · intro h d hd
    rw [MvPowerSeries.coeff_map, h d hd, map_zero]

/-- The map of coefficients commutes with the clean part. -/
theorem map_seriesCleanPart (f : R →+* S) (q : ℕ) (g : MvPowerSeries σ R) :
    MvPowerSeries.map f (seriesCleanPart q g) = seriesCleanPart q (MvPowerSeries.map f g) := by
  ext d
  rw [MvPowerSeries.coeff_map, coeff_seriesCleanPart, coeff_seriesCleanPart]
  by_cases hd : ∀ i, q ∣ d i
  · rw [if_pos hd, if_pos hd, map_zero]
  · rw [if_neg hd, if_neg hd, MvPowerSeries.coeff_map]

/-- A ring map that sends the ideal `I` into the ideal `J` sends `I ^ r` into `J ^ r`. -/
theorem map_mem_pow_of_map_le (f : R →+* S) {I : Ideal R} {J : Ideal S} (h : I.map f ≤ J)
    {a : R} {r : ℕ} (ha : a ∈ I ^ r) : f a ∈ J ^ r := by
  have h1 : f a ∈ (I ^ r).map f := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow f I r] at h1
  exact Ideal.pow_right_mono h r h1

/-- **The order goes up along a local map.** A local map of local rings sends the `r`-th power of the maximal ideal into the `r`-th power of the maximal ideal. So the order of an element at the source is at most the order of its image. -/
theorem map_mem_maximalIdeal_pow [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    {a : R} {r : ℕ} (ha : a ∈ IsLocalRing.maximalIdeal R ^ r) :
    f a ∈ IsLocalRing.maximalIdeal S ^ r :=
  map_mem_pow_of_map_le f (IsLocalRing.map_maximalIdeal_le f) ha

end MapCoefficients

section BaseChange

variable {σ k K L : Type*} [Fintype σ] [DecidableEq σ] [Field k] [Field K] [Field L]

omit [Fintype σ] in
/-- The base change commutes with the images of the variables under the chart at a `k`-rational point. -/
theorem map_seriesPointChartVar (f : k →+* K) (j : σ) (t : σ → k) (i : σ) :
    MvPowerSeries.map f (seriesPointChartVar j t i) = seriesPointChartVar j (fun s => f (t s)) i := by
  ext d
  simp only [MvPowerSeries.coeff_map, seriesPointChartVar, MvPolynomial.coeff_coe]
  rw [← MvPolynomial.coeff_map f]
  congr 1
  by_cases h : i = j
  · subst h
    rw [pointChart_X_self, pointChart_X_self, MvPolynomial.map_X]
  · rw [pointChart_X_of_ne t h, pointChart_X_of_ne _ h, map_mul, map_add, MvPolynomial.map_X,
      MvPolynomial.map_X, MvPolynomial.map_C]

/-- The base change commutes with the chart at a `k`-rational point. -/
theorem map_seriesPointChart (f : k →+* K) (j : σ) (t : σ → k) (g : MvPowerSeries σ k) :
    MvPowerSeries.map f (seriesPointChart j t g) =
      seriesPointChart j (fun s => f (t s)) (MvPowerSeries.map f g) := by
  rw [seriesPointChart_apply, seriesPointChart_apply,
    MvPowerSeries.map_subst (hasSubst_seriesPointChartVar j t)]
  simp only [map_seriesPointChartVar]

/-- The base change commutes with the transform at a `k`-rational point. So the model over an extension `K` of `k` extends the model over `k`. -/
theorem map_seriesPointTransform (f : k →+* K) (p : ℕ) (j : σ) (t : σ → k)
    (g : MvPowerSeries σ k) :
    MvPowerSeries.map f (seriesPointTransform p j t g) =
      seriesPointTransform p j (fun s => f (t s)) (MvPowerSeries.map f g) := by
  ext d
  rw [coeff_seriesPointTransform, ← map_seriesPointChart f j t g, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_map, coeff_seriesPointTransform]

variable [Algebra k K] [Algebra k L]

/-- **The order depends only on the closed point.** Let `t` have values in an extension `K` of `k`, and let `τ : K → L` be a `k`-embedding. Then the transforms of `g` at `t` and at `τ ∘ t` have the same order. -/
theorem order_seriesPointTransform_algHom (τ : K →ₐ[k] L) (p : ℕ) (j : σ) (t : σ → K)
    (g : MvPowerSeries σ k) :
    (seriesPointTransform p j (fun s => τ (t s)) (MvPowerSeries.map (algebraMap k L) g)).order =
      (seriesPointTransform p j t (MvPowerSeries.map (algebraMap k K) g)).order := by
  have h : MvPowerSeries.map (τ : K →+* L) (MvPowerSeries.map (algebraMap k K) g) =
      MvPowerSeries.map (algebraMap k L) g := by
    ext d
    simp only [MvPowerSeries.coeff_map]
    exact τ.commutes _
  have h1 := map_seriesPointTransform (τ : K →+* L) p j t (MvPowerSeries.map (algebraMap k K) g)
  have h2 := congrArg MvPowerSeries.order h1
  rw [order_map_of_injective (τ : K →+* L).injective, h] at h2
  exact h2.symm

omit [Fintype σ] [DecidableEq σ] in
/-- The base change from `k` to `K` keeps the order. -/
theorem order_map_algebraMap (g : MvPowerSeries σ k) :
    (MvPowerSeries.map (algebraMap k K) g).order = g.order :=
  order_map_of_injective (algebraMap k K).injective g

/-- **The bound on the order at a point with a larger residue field.** Let `t` have values in an extension `K` of `k`. If `ord g = m ≥ p`, then the transform of `g_K` at `t` has order at most `2 m - p`. -/
theorem order_seriesPointTransform_extension_le (j : σ) (t : σ → K) {p m : ℕ}
    {g : MvPowerSeries σ k} (hg : g.order = m) (hp : p ≤ m) :
    (seriesPointTransform p j t (MvPowerSeries.map (algebraMap k K) g)).order ≤
      ((2 * m - p : ℕ) : ℕ∞) := by
  have hg' : (MvPowerSeries.map (algebraMap k K) g).order = m := by
    rw [order_map_algebraMap, hg]
  exact order_seriesPointTransform_le j t hg' hp

/-- **The order does not go up at a point with a larger residue field.** Let `t` have values in an extension `K` of `k`. If `ord g = m`, then the strict transform of `g_K` at `t` has order at most `m`. -/
theorem order_seriesPointTransform_self_extension_le (j : σ) (t : σ → K) {m : ℕ}
    {g : MvPowerSeries σ k} (hg : g.order = m) :
    (seriesPointTransform m j t (MvPowerSeries.map (algebraMap k K) g)).order ≤ m := by
  have hg' : (MvPowerSeries.map (algebraMap k K) g).order = m := by
    rw [order_map_algebraMap, hg]
  exact order_seriesPointTransform_self_le j t hg'

/-- **A term that survives the cleaning, at a point with a larger residue field.** Let `k` have characteristic exponent `p`, let `g` be clean for `q = p ^ e` with `ord g = m ≥ q`, and let `t` have values in an extension `K` of `k`. Then the transform of `g_K` at `t` has a nonzero term of degree at most `2 m - q` whose exponent is not in `q ℕ ^ σ`. -/
theorem exists_coeff_seriesPointTransform_extension_not_dvd (p : ℕ) [ExpChar k p] (e : ℕ) (j : σ)
    (t : σ → K) {m : ℕ} {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g)
    (hg : g.order = m) (hqm : p ^ e ≤ m) :
    ∃ d : σ →₀ ℕ, d.degree ≤ 2 * m - p ^ e ∧ (¬ ∀ i, p ^ e ∣ d i) ∧
      coeff d (seriesPointTransform (p ^ e) j t (MvPowerSeries.map (algebraMap k K) g)) ≠ 0 := by
  haveI : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have hc' : IsSeriesClean (p ^ e) (MvPowerSeries.map (algebraMap k K) g) :=
    (isSeriesClean_map_iff (algebraMap k K).injective).mpr hc
  have hg' : (MvPowerSeries.map (algebraMap k K) g).order = m := by
    rw [order_map_algebraMap, hg]
  exact exists_coeff_seriesPointTransform_not_dvd p e j t hc' hg' hqm

/-- **The clean part keeps the bound at a point with a larger residue field.** If `g` is clean for `q = p ^ e`, `ord g = m ≥ q`, and `t` has values in an extension `K` of `k`, then the clean part of the transform of `g_K` at `t` has order at most `2 m - q`. -/
theorem order_seriesCleanPart_seriesPointTransform_extension_le (p : ℕ) [ExpChar k p] (e : ℕ)
    (j : σ) (t : σ → K) {m : ℕ} {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g)
    (hg : g.order = m) (hqm : p ^ e ≤ m) :
    (seriesCleanPart (p ^ e)
        (seriesPointTransform (p ^ e) j t (MvPowerSeries.map (algebraMap k K) g))).order ≤
      ((2 * m - p ^ e : ℕ) : ℕ∞) := by
  haveI : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have hc' : IsSeriesClean (p ^ e) (MvPowerSeries.map (algebraMap k K) g) :=
    (isSeriesClean_map_iff (algebraMap k K).injective).mpr hc
  have hg' : (MvPowerSeries.map (algebraMap k K) g).order = m := by
    rw [order_map_algebraMap, hg]
  exact order_seriesCleanPart_seriesPointTransform_le p e j t hc' hg' hqm

/-- **One cleaning step at a point with a larger residue field.** Let `k` be a perfect field of characteristic exponent `p`, let `K` be an algebraic extension of `k`, for example the residue field of a closed point, and let `t` have values in `K`. If `g` is clean for `q = p ^ e` with `ord g = m ≥ q`, then there is a power series `φ` over `K` such that the transform of `g_K` at `t` plus `φ ^ q` is clean and has order at most `2 m - q`. -/
theorem exists_isSeriesClean_seriesPointTransform_extension_add_pow (p : ℕ) [ExpChar k p]
    [PerfectRing k p] [Algebra.IsAlgebraic k K] (e : ℕ) (j : σ) (t : σ → K) {m : ℕ}
    {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g) (hg : g.order = m)
    (hqm : p ^ e ≤ m) :
    ∃ φ : MvPowerSeries σ K,
      IsSeriesClean (p ^ e)
        (seriesPointTransform (p ^ e) j t (MvPowerSeries.map (algebraMap k K) g) + φ ^ p ^ e) ∧
      (seriesPointTransform (p ^ e) j t (MvPowerSeries.map (algebraMap k K) g) +
        φ ^ p ^ e).order ≤ ((2 * m - p ^ e : ℕ) : ℕ∞) := by
  haveI : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  haveI : PerfectField k := PerfectRing.toPerfectField k p
  haveI : PerfectField K := Algebra.IsAlgebraic.perfectField k
  have hc' : IsSeriesClean (p ^ e) (MvPowerSeries.map (algebraMap k K) g) :=
    (isSeriesClean_map_iff (algebraMap k K).injective).mpr hc
  have hg' : (MvPowerSeries.map (algebraMap k K) g).order = m := by
    rw [order_map_algebraMap, hg]
  exact exists_isSeriesClean_seriesPointTransform_add_pow p e j t hc' hg' hqm

/-- **The clean equation at a point with a larger residue field.** Let `k` be a perfect field of characteristic `p`, let `K` be an algebraic extension of `k`, and let `t` have values in `K`. Let `g` be clean for `p` with `ord g = m ≥ p`, and let `g'` be the transform of `g_K` at `t`. Then there is a power series `φ` over `K` such that the shift `z' ↦ z' + φ` sends `z' ^ p + g'` to `z' ^ p + (g' + φ ^ p)`, the series `g' + φ ^ p` is clean, and its order is at most `2 m - p`. -/
theorem exists_taylor_seriesPointTransform_extension_isSeriesClean (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Algebra.IsAlgebraic k K] (j : σ) (t : σ → K) {m : ℕ}
    {g : MvPowerSeries σ k} (hc : IsSeriesClean p g) (hg : g.order = m) (hpm : p ≤ m) :
    ∃ φ : MvPowerSeries σ K,
      Polynomial.taylor φ (Polynomial.X ^ p +
          Polynomial.C (seriesPointTransform p j t (MvPowerSeries.map (algebraMap k K) g))) =
        Polynomial.X ^ p +
          Polynomial.C (seriesPointTransform p j t (MvPowerSeries.map (algebraMap k K) g) +
            φ ^ p) ∧
      IsSeriesClean p (seriesPointTransform p j t (MvPowerSeries.map (algebraMap k K) g) + φ ^ p) ∧
      (seriesPointTransform p j t (MvPowerSeries.map (algebraMap k K) g) + φ ^ p).order ≤
        ((2 * m - p : ℕ) : ℕ∞) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : PerfectField k := PerfectRing.toPerfectField k p
  haveI : PerfectField K := Algebra.IsAlgebraic.perfectField k
  have hc' : IsSeriesClean p (MvPowerSeries.map (algebraMap k K) g) :=
    (isSeriesClean_map_iff (algebraMap k K).injective).mpr hc
  have hg' : (MvPowerSeries.map (algebraMap k K) g).order = m := by
    rw [order_map_algebraMap, hg]
  exact exists_taylor_seriesPointTransform_isSeriesClean p j t hc' hg' hpm

end BaseChange

end Singularity
