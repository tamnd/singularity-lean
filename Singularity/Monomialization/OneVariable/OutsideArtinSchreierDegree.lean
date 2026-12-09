/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierMacLane

/-!
# The degrees of the zeros and the measure of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, the rest of step 2. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `U = xτ + xf` with `f` of positive order and `ψ = Y^p - x^{p-1} Y - x^{p-1}`, with the `p` zeros `x(τ + n)`, `0 ≤ n < p`.

* Every zero `x(τ + n)` has order `1 - 1/p`. The elements of `l^h` have integer order: by (H1) each is a limit of elements of `l`, and the elements of `l` have integer order.
* So each zero has degree `p` over `l^h`. Its minimal polynomial `g` over `l^h` divides `ψ`, so `g` has `d = deg g` zeros in `Ω`, all among those of `ψ`. The constant term of `g` is up to sign the product of these zeros, of order `d(1 - 1/p)`, and it lies in `l^h`, so `d(p - 1)/p` is an integer. As `p` is prime to `p - 1`, `p` divides `d`, and `d ≤ p` gives `d = p`.
* So `ψ` is the minimal polynomial over `l^h` of each of its zeros and is irreducible over `l^h`, `rds(l, ψ) = p · p = p^2`, and with `pot(l, U, ψ) = p` and `|U| < 1`, `μ(l, U, ψ) = (2p, p^2)`.

## Main results

* `exists_order_eq_intCast_of_mem_henselizationIn`: the elements of `l^h` have integer order.
* `absVal_root_artinSchreierExample`: `|x(τ + n)| = |x^{1 - 1/p}|`.
* `natDegree_minpoly_root_artinSchreierExample`: every zero of `ψ` has degree `p` over `l^h`.
* `minpoly_root_artinSchreierExample` and `irreducible_artinSchreierExamplePoly`: `ψ` is the minimal polynomial of each of its zeros over `l^h`, so it is irreducible over `l^h`.
* `rootDegreeSum_artinSchreierExample` and `measure_artinSchreierExample`: `rds(l, ψ) = p^2` and `μ(l, U, ψ) = (2p, p^2)`.

## Choices

The book argues with the ramification of `l^h(x(τ + n))` over `l^h`. Here the same value group argument is made with the constant term of the minimal polynomial, as in `OneVariable/InsideDefectIrreducible.lean` for Example 16.6.5, where the degree is a hypothesis. The fact that `l^h` has the value group of `l` is (H1) of Proposition 13.3.2, which asks that `Ω` be algebraically closed, as in `OneVariable/Measure.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts

attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- The field `l = k(x)` of Example 16.5.5. -/
local notation "𝓁" => adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x

/-- The inclusion `l ⊆ l^h`. -/
local notation "ιₕ" =>
  (IntermediateField.inclusion (le_henselizationIn 𝓁) : 𝓁 →+* henselizationIn 𝓁)

/-- By **Proposition 13.3.2 (H1)**: for `x = t` the elements of `l^h`, `l = k(x)`, have integer order. An element `c ≠ 0` of `l^h` has an approximation `c' ∈ l` with `|c - c'| < |c|`, so `c'` has the order of `c`. -/
theorem exists_order_eq_intCast_of_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    (hx : x = single 1 1) {c : HahnSeries ℝ κ} (hc : c ∈ henselizationIn 𝓁)
    (hc0 : c ≠ 0) : ∃ m : ℤ, c.order = m := by
  obtain ⟨c', hc', hcc⟩ := exists_absVal_sub_lt_of_mem_henselizationIn hc
    ((Valuation.pos_iff _).2 hc0)
  have h := absVal.map_sub_eq_of_lt_left hcc
  rw [sub_sub_cancel] at h
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at h
    exact hc0 h
  rw [hx] at hc'
  obtain ⟨m, hm⟩ := exists_order_eq_intCast_of_mem_adjoinOne hc' hc'0
  exact ⟨m, (order_eq_of_absVal_eq hc'0 hc0 h).symm.trans hm⟩

/-- Example 16.5.5 of Volume 10, step 2: each zero `x(τ + n)` of `ψ` has `|x(τ + n)| = |x^{1 - 1/p}|`, since `|n| ≤ 1 < |τ|`. -/
theorem absVal_root_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1) (n : ℕ) :
    absVal (x * (artinSchreierRoot κ p + (n : HahnSeries ℝ κ))) =
      absVal (single (1 - (p : ℝ)⁻¹) (1 : κ)) := by
  have hs0 : single (-(p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hτ : absVal (artinSchreierRoot κ p) = absVal (single (-(p : ℝ)⁻¹) (1 : κ)) := by
    rw [absVal_of_ne_zero artinSchreierRoot_ne_zero, absVal_of_ne_zero hs0,
      order_artinSchreierRoot, order_single one_ne_zero]
  have hn : absVal (n : HahnSeries ℝ κ) < absVal (artinSchreierRoot κ p) := by
    refine lt_of_le_of_lt ?_ one_lt_absVal_artinSchreierRoot
    rw [← map_natCast HahnSeries.C n]
    exact absVal_C_le_one _
  rw [map_mul, absVal.map_add_eq_of_lt_left hn, hτ, ← map_mul, hx, single_mul_single, mul_one,
    sub_eq_add_neg]

variable [hp : Fact p.Prime] [CharP κ p]

omit hp [CharP κ p] in
/-- Example 16.5.5 of Volume 10: `ψ` over `l^h`, read in `Ω[Y]`, is `Y^p - (x^{p-1} Y + x^{p-1})`. -/
theorem map_map_inclusion_artinSchreierExamplePoly :
    ((artinSchreierExamplePoly k x p).map ιₕ).map
        (algebraMap (henselizationIn 𝓁) (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1))) := by
  rw [Polynomial.map_map]
  exact map_artinSchreierExamplePoly

omit [CharP κ p] in
/-- Example 16.5.5 of Volume 10: `ψ` over `l^h` is monic of degree `p`. -/
theorem monic_inclusion_artinSchreierExamplePoly :
    ((artinSchreierExamplePoly k x p).map ιₕ).Monic ∧
      ((artinSchreierExamplePoly k x p).map ιₕ).natDegree = p := by
  have hmon : (artinSchreierExamplePoly k x p).Monic := by
    rw [artinSchreierExamplePoly]
    exact monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt))
  exact ⟨hmon.map _, by rw [natDegree_map]; exact natDegree_artinSchreierExamplePoly⟩

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Example 16.5.5 of Volume 10, step 2, the degrees.** Every zero `ρ` of `ψ` in `Ω` has degree `p` over `l^h`. The minimal polynomial `g` of `ρ` over `l^h` divides `ψ`, so it has `d = deg g` zeros in `Ω`, each of order `1 - 1/p`, and its constant term in `l^h` has order `d(1 - 1/p)`, an integer. So `p` divides `d ≤ p`. -/
theorem natDegree_minpoly_root_artinSchreierExample (hx : x = single 1 1) {ρ : HahnSeries ℝ κ}
    (hρ : ρ ∈ ((artinSchreierExamplePoly k x p).map (algebraMap 𝓁 (HahnSeries ℝ κ))).roots) :
    (minpoly (henselizationIn 𝓁) ρ).natDegree = p := by
  obtain ⟨hmon, hdeg⟩ := monic_inclusion_artinSchreierExamplePoly (k := k) (κ := κ) (x := x)
    (p := p)
  set L := henselizationIn 𝓁
  set ψL := (artinSchreierExamplePoly k x p).map ιₕ with hψL
  have hΩ : ψL.map (algebraMap L (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1))) :=
    map_map_inclusion_artinSchreierExamplePoly
  rw [map_artinSchreierExamplePoly, ← hΩ] at hρ
  have hne : ψL.map (algebraMap L (HahnSeries ℝ κ)) ≠ 0 := (hmon.map _).ne_zero
  have hroot : aeval ρ ψL = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hne).1 hρ
  have hint : IsIntegral L ρ := ⟨ψL, hmon, by rw [← aeval_def]; exact hroot⟩
  obtain ⟨h, hh⟩ := minpoly.dvd L ρ hroot
  set g := minpoly L ρ
  have hg0 : g ≠ 0 := minpoly.ne_zero hint
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hh
    exact hmon.ne_zero hh
  have hdeg' : g.natDegree + h.natDegree = p := by
    rw [← hdeg, hh, natDegree_mul hg0 hh0]
  have hmul : ψL.map (algebraMap L (HahnSeries ℝ κ)) =
      g.map (algebraMap L (HahnSeries ℝ κ)) * h.map (algebraMap L (HahnSeries ℝ κ)) := by
    rw [hh, Polynomial.map_mul]
  have hroots : (ψL.map (algebraMap L (HahnSeries ℝ κ))).roots =
      (g.map (algebraMap L (HahnSeries ℝ κ))).roots +
        (h.map (algebraMap L (HahnSeries ℝ κ))).roots := by
    rw [hmul, roots_mul (hmul ▸ hne)]
  have hcardψ : Multiset.card (ψL.map (algebraMap L (HahnSeries ℝ κ))).roots = p := by
    rw [hΩ, roots_artinSchreierExample hx, Multiset.card_map, Multiset.card_range]
  have hcg := card_roots' (g.map (algebraMap L (HahnSeries ℝ κ)))
  have hch := card_roots' (h.map (algebraMap L (HahnSeries ℝ κ)))
  rw [natDegree_map] at hcg hch
  rw [hroots, Multiset.card_add] at hcardψ
  have hcard : Multiset.card (g.map (algebraMap L (HahnSeries ℝ κ))).roots =
      (g.map (algebraMap L (HahnSeries ℝ κ))).natDegree := by
    rw [natDegree_map]
    omega
  -- the constant term of `g` is up to sign the product of its zeros
  have hgm : (g.map (algebraMap L (HahnSeries ℝ κ))).Monic := (minpoly.monic hint).map _
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hgm.leadingCoeff, map_one, one_mul] at hprod
  have hall : ∀ z ∈ (g.map (algebraMap L (HahnSeries ℝ κ))).roots,
      absVal (-z) = absVal (single (1 - (p : ℝ)⁻¹) (1 : κ)) := by
    intro z hz
    have hz' : z ∈ (ψL.map (algebraMap L (HahnSeries ℝ κ))).roots := by
      rw [hroots]
      exact Multiset.mem_add.2 (Or.inl hz)
    rw [hΩ, roots_artinSchreierExample hx] at hz'
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz'
    rw [Valuation.map_neg]
    exact absVal_root_artinSchreierExample hx n
  have hc : absVal ((g.map (algebraMap L (HahnSeries ℝ κ))).coeff 0) =
      absVal (single ((g.natDegree : ℝ) * (1 - (p : ℝ)⁻¹)) (1 : κ)) := by
    have he : (g.map (algebraMap L (HahnSeries ℝ κ))).coeff 0 =
        (((g.map (algebraMap L (HahnSeries ℝ κ))).roots.map fun a => -a).prod) := by
      conv_lhs => rw [← hprod]
      rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp
    have hrep : (((g.map (algebraMap L (HahnSeries ℝ κ))).roots.map fun a => -a).map absVal) =
        Multiset.replicate g.natDegree (absVal (single (1 - (p : ℝ)⁻¹) (1 : κ))) := by
      rw [Multiset.eq_replicate]
      refine ⟨by rw [Multiset.card_map, Multiset.card_map, hcard, natDegree_map], fun b hb => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      exact hall w hw
    rw [he, map_multiset_prod, hrep, Multiset.prod_replicate, ← map_pow, single_pow, one_pow,
      nsmul_eq_mul]
  have hs0 : single ((g.natDegree : ℝ) * (1 - (p : ℝ)⁻¹)) (1 : κ) ≠ 0 :=
    single_ne_zero one_ne_zero
  have hc0 : (g.map (algebraMap L (HahnSeries ℝ κ))).coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hc
    exact hs0 hc
  have hmem : (g.map (algebraMap L (HahnSeries ℝ κ))).coeff 0 ∈ L := by
    rw [coeff_map]
    exact (g.coeff 0).2
  obtain ⟨m, hm⟩ := exists_order_eq_intCast_of_mem_henselizationIn hx hmem hc0
  have hord := order_eq_of_absVal_eq hc0 hs0 hc
  rw [hm, order_single one_ne_zero] at hord
  -- so `p` divides `d (p - 1)`, hence `d`
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hR : (g.natDegree : ℝ) * ((p : ℝ) - 1) = (m : ℝ) * p := by
    rw [hord]
    field_simp
  have hZ : (g.natDegree : ℤ) * ((p : ℤ) - 1) = m * p := by exact_mod_cast hR
  have hdvd : (p : ℤ) ∣ (g.natDegree : ℤ) := ⟨(g.natDegree : ℤ) - m, by linear_combination -hZ⟩
  have hd0 : 0 < g.natDegree := minpoly.natDegree_pos hint
  have hle := Nat.le_of_dvd hd0 (Int.natCast_dvd_natCast.1 hdvd)
  omega

/-- Example 16.5.5 of Volume 10, step 2: `ψ` is the minimal polynomial over `l^h` of each of its zeros in `Ω`. -/
theorem minpoly_root_artinSchreierExample (hx : x = single 1 1) {ρ : HahnSeries ℝ κ}
    (hρ : ρ ∈ ((artinSchreierExamplePoly k x p).map (algebraMap 𝓁 (HahnSeries ℝ κ))).roots) :
    minpoly (henselizationIn 𝓁) ρ = (artinSchreierExamplePoly k x p).map ιₕ := by
  obtain ⟨hmon, hdeg⟩ := monic_inclusion_artinSchreierExamplePoly (k := k) (κ := κ) (x := x)
    (p := p)
  have hd := natDegree_minpoly_root_artinSchreierExample hx hρ
  rw [map_artinSchreierExamplePoly, ← map_map_inclusion_artinSchreierExamplePoly (k := k)] at hρ
  have hroot : aeval ρ ((artinSchreierExamplePoly k x p).map ιₕ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots (hmon.map _).ne_zero).1 hρ
  have hint : IsIntegral (henselizationIn 𝓁) ρ := ⟨_, hmon, by rw [← aeval_def]; exact hroot⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon (minpoly.dvd _ _ hroot)
    (by rw [hdeg, hd])).symm

/-- **Example 16.5.5 of Volume 10, step 2, the irreducibility.** `ψ` is irreducible over `l^h`. -/
theorem irreducible_artinSchreierExamplePoly (hx : x = single 1 1) :
    Irreducible ((artinSchreierExamplePoly k x p).map ιₕ) := by
  set ρ := x * (artinSchreierRoot κ p + ((0 : ℕ) : HahnSeries ℝ κ))
  have hρ : ρ ∈ ((artinSchreierExamplePoly k x p).map (algebraMap 𝓁 (HahnSeries ℝ κ))).roots := by
    rw [map_artinSchreierExamplePoly, roots_artinSchreierExample hx]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_range.2 hp.out.pos)
  have hint : IsIntegral (henselizationIn 𝓁) ρ :=
    minpoly.ne_zero_iff.1 fun h => by
      have hd := natDegree_minpoly_root_artinSchreierExample hx hρ
      rw [h, natDegree_zero] at hd
      exact hp.out.ne_zero hd.symm
  rw [← minpoly_root_artinSchreierExample hx hρ]
  exact minpoly.irreducible hint

/-- **Example 16.5.5 of Volume 10, step 2, the root degree sum.** `rds(l, ψ) = p^2`: `ψ` has `p` zeros, each of degree `p` over `l^h`. -/
theorem rootDegreeSum_artinSchreierExample (hx : x = single 1 1) :
    rootDegreeSum 𝓁 (artinSchreierExamplePoly k x p) = p ^ 2 := by
  have hcard : Multiset.card
      ((artinSchreierExamplePoly k x p).map (algebraMap 𝓁 (HahnSeries ℝ κ))).roots = p := by
    rw [map_artinSchreierExamplePoly, roots_artinSchreierExample hx, Multiset.card_map,
      Multiset.card_range]
  rw [rootDegreeSum, Multiset.map_congr rfl fun ρ hρ =>
    natDegree_minpoly_root_artinSchreierExample hx hρ, Multiset.map_const',
    Multiset.sum_replicate, hcard, smul_eq_mul, sq]

/-- **Example 16.5.5 of Volume 10, step 2, the measure.** `μ(l, U, ψ) = (2p, p^2)`, as `pot(l, U, ψ) = p`, `|U| < 1` and `rds(l, ψ) = p^2`. -/
theorem measure_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    measure 𝓁 U (artinSchreierExamplePoly k x p) = toLex (2 * p, p ^ 2) := by
  have hpot : pot 𝓁 U (artinSchreierExamplePoly k x p) = p := pot_artinSchreierExample hx hU hf
  rw [measure, hpot, rootDegreeSum_artinSchreierExample hx]
  simp only [(absVal_lt_one_artinSchreierExample hx hU hf).ne, ↓reduceIte, add_zero]

end Singularity.Monomialization
