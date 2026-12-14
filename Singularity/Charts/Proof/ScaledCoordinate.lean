/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TorusRefine
import Singularity.Monomialization.Chart.MonomialExponents

/-!
# The scaled coordinate of a tight axis

Item TB-2 of the tight block of Lemma AB in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `w` be a tight axis with key polynomial `Π_w`, so that `Π_w(w)` is a monomial of the chart of a solution. One toric refinement makes `Π_w(w)` adapted, and then `Π_w(w) = ω z^m` with `ω` a unit of the new ring, `|ω| = 1` and `m ≥ 0`. The element `ω` is the scaled coordinate of `w`. It is not swapped into the residue coordinates of the chart: Lemma TB (`Charts.isStableAt_of_tight_split`) needs only `ω ∈ R` and `|ω| = 1`.

## Main results

* `Charts.IsAdapted.exists_unit_mul_zMonomial`: in a monomial chart an adapted monomial of absolute value at most `1` is `ω z^m` with `ω` a unit of `R`, `|ω| = 1` and `m ≥ 0`.
* `Charts.Datum.Solution.IsSolution.exists_toricRefine_scaled`: one toric refinement keeps a solution a solution, writes each given monomial of absolute value at most `1` as `ω z'^m` in the new chart, and puts the ratios `D_n(c) / c(u)` of the given polynomials in the new ring.
* `Charts.map_div_mem_chartHensel_of_scaled_torus`: if a letter acts on the tight axes as a torus, `u_i ↦ u_i (1 + σ_i)` with `σ_i ∈ H(C, a)`, fixes the monomial coordinates and the coefficients of `c`, and every `D_n(c) / c(u)` lies in `R`, then the scaled coordinate `ω` of `c(u) = ω z^m` has `g(ω) / ω ∈ H(C, a)`.

## The proofs

An adapted monomial `f = e z^m` with `|f| ≤ 1` lies in `R` by the definition of adapted, so `m ≥ 0` by Lemma 13.1.8(e) (`Monomialization.IsMonomialChart.mul_prod_zpow_mem_ring_iff`), and `|e| = 1` since `e` is a unit of the local ring `R`. The toric refinement is `Charts.Datum.Solution.IsSolution.exists_toricRefine_expandAt`. For the torus letter, `g(c(u)) = c(u(1 + σ))`, so `g(c(u)) / c(u)` is the value at `σ` of the polynomial with coefficients `D_n(c) / c(u)`, which lies in `H(C, a)`. Since `g` fixes `z^m`, this ratio is `g(ω) / ω`.

## The choices

The scaled coordinate is not made a residue coordinate of the chart. That would need the separability clause of a regular local chart for the new residue tuple, which fails when the residue of `ω` is a `p`-th power of the residue it replaces, and Lemma TB does not need it.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- **An adapted monomial of absolute value at most `1`.** In a monomial chart it is `ω z^m` with `ω` a unit of `R`, `|ω| = 1` and `m ≥ 0`. -/
theorem IsAdapted.exists_unit_mul_zMonomial (hC : IsMonomialChart L C) {f : HahnSeries ℝ κ}
    (hf : IsAdapted C f) (hf1 : absVal f ≤ 1) :
    ∃ ω : HahnSeries ℝ κ, ∃ m : Fin C.r → ℤ, IsUnitIn C.ring ω ∧ absVal ω = 1 ∧
      (∀ i, 0 ≤ m i) ∧ f = ω * zMonomial C m := by
  obtain ⟨⟨e, he, m, rfl⟩, hle, -⟩ := hf
  have hm := (Monomialization.IsMonomialChart.mul_prod_zpow_mem_ring_iff hC he m).1 (hle hf1)
  exact ⟨e, m, he, ((isUnitIn_localRing_iff hC.model.2.2.2).1 he).2, hm, rfl⟩

namespace Datum

variable {D : Datum k κ} {ι : Type*}

/-- **Scaled coordinates by one toric refinement.** Let `S` be a solution, `Φ` a finite set of monomials of `S.C` of absolute value at most `1` (the values `Π_w(w)` of the tight axes), and `Gen` a finite set of polynomials whose ratios `D_n(c) / c(u)` are monomials of value at most `1`. Then one toric refinement keeps `S` a solution, writes each `φ ∈ Φ` as `ω z'^m` with `ω` a unit of the new ring, `|ω| = 1` and `m ≥ 0`, and puts every `D_n(c) / c(u)` in the new ring. -/
theorem Solution.IsSolution.exists_toricRefine_scaled
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {S : D.Solution} (hS : S.IsSolution G)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial S.C φ ∧ absVal φ ≤ 1)
    (u : ι → HahnSeries ℝ κ) (Gen : Finset (MvPolynomial ι (HahnSeries ℝ κ)))
    (hGen : ∀ c ∈ Gen, ∀ n ∈ (expandAt u c).support,
      IsMonomial S.C ((expandAt u c).coeff n / MvPolynomial.eval u c) ∧
        absVal ((expandAt u c).coeff n / MvPolynomial.eval u c) ≤ 1) :
    ∃ b : Module.Basis (Fin S.C.r) ℤ (Fin S.C.r → ℤ),
      ({ S with C := toricChart S.C b } : D.Solution).IsSolution G ∧
      S.C.ring ≤ (toricChart S.C b).ring ∧
      (∀ φ ∈ Φ, ∃ ω : HahnSeries ℝ κ, ∃ m : Fin S.C.r → ℤ,
        IsUnitIn (toricChart S.C b).ring ω ∧ absVal ω = 1 ∧ (∀ i, 0 ≤ m i) ∧
          φ = ω * zMonomial (toricChart S.C b) m) ∧
      ∀ c ∈ Gen, ∀ n,
        (expandAt u c).coeff n / MvPolynomial.eval u c ∈ (toricChart S.C b).ring := by
  obtain ⟨b, h₁, h₂, -, -, h₅, h₆⟩ := hS.exists_toricRefine_expandAt hGiso hα0 Φ
    (fun φ hφ => (hΦ φ hφ).1) u Gen hGen
  exact ⟨b, h₁, h₂, fun φ hφ =>
    IsAdapted.exists_unit_mul_zMonomial h₁.chart (h₅ φ hφ) (hΦ φ hφ).2, h₆⟩

end Datum

/-- **A torus letter on a scaled coordinate.** Let `g` act on the tight axes by `g(u_i) = u_i (1 + σ_i)` with `σ_i ∈ H(C, a)`, fix the coefficients of `c` and the monomial coordinates, and let every `D_n(c) / c(u)` lie in `R`. If `c(u) = ω z^m`, then `g(ω) / ω ∈ H(C, a)`. -/
theorem map_div_mem_chartHensel_of_scaled_torus {ι : Type*} {u σ : ι → HahnSeries ℝ κ}
    (hσ : ∀ i, σ i ∈ chartHensel C a) (hgu : ∀ i, g (u i) = u i * (1 + σ i))
    {c : MvPolynomial ι (HahnSeries ℝ κ)} (hc : ∀ n, g (c.coeff n) = c.coeff n)
    (hD : ∀ n, (expandAt u c).coeff n / MvPolynomial.eval u c ∈ C.ring)
    {ω : HahnSeries ℝ κ} {m : Fin C.r → ℤ} (hω : MvPolynomial.eval u c = ω * zMonomial C m)
    (hz : ∀ j, g (C.z j) = C.z j) (hz0 : ∀ j, C.z j ≠ 0) :
    g ω / ω ∈ chartHensel C a := by
  rcases eq_or_ne ω 0 with h0 | hω0
  · rw [h0, div_zero]
    exact (chartHenselSubring C a).zero_mem
  have hzm0 : zMonomial C m ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz0 j)
  have hgz : g (zMonomial C m) = zMonomial C m := by
    simp only [zMonomial, map_prod, map_zpow₀, hz]
  have hcoef : ∀ n, (MvPolynomial.C (MvPolynomial.eval u c)⁻¹ * expandAt u c).coeff n ∈
      chartHensel C a := fun n => by
    rw [MvPolynomial.coeff_C_mul, ← div_eq_inv_mul]
    exact le_hensClosure _ (Subring.subset_closure (Or.inl (hD n)))
  have hratio : g ω / ω = g (MvPolynomial.eval u c) / MvPolynomial.eval u c := by
    rw [hω, map_mul, hgz, mul_div_mul_right _ _ hzm0]
  have heval : MvPolynomial.eval σ (MvPolynomial.C (MvPolynomial.eval u c)⁻¹ * expandAt u c) =
      MvPolynomial.eval σ (expandAt u c) / MvPolynomial.eval u c := by
    rw [map_mul, MvPolynomial.eval_C, div_eq_inv_mul]
  rw [hratio, map_eval_eq_eval_expandAt hgu hc, ← heval]
  exact eval_mem_chartHensel_mv hcoef hσ

end Singularity.Charts
