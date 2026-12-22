/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatScaled
import Singularity.Charts.Proof.TightAxisRing
import Singularity.Charts.Proof.TightAxisTail

/-!
# Tight axes: the integral clauses of a conclusion

Let `Y` be a configuration with axis data, `S` a conclusion of `Y` with new variables `u`, and
`α_l` a formal flow of `Y` with variable `v = T_{var l}`. The extension `α'_l` of `S` is the
extension of `α_l` to `K(u)` that fixes `u`, and the flow `g'_{fam l}` of `S` agrees with
`g_{fam l}` on `K` and fixes `u`. Suppose the chart `C` of `S` is regular local, `(C, a)` is pole
divisible and `g'_{fam l}` is isometric and stable at `C`, with `v ∈ R` and `|v| < 1`. Take
`G₀ ⊆ R_l ∩ L` whose coefficients under `β_l` lie in `R` and whose tails lie in `H(C, a)`, and
`Z ⊆ K` fixed by `α_l` and `g_{fam l}`, with `Z` and `u` in `R`, such that `C` has monomial
denominators over `k[G₀, Z, u]`. Then `v^e coeff_e α'_l(f) ∈ R` for `f ∈ R`, and
`v^e coeff_e α'_l(z_i) / z_i ∈ R`: the integral clauses of a solution at a tight axis.

On `k[G₀, Z, u]` the flow `g'_{fam l}` is an axis family of `α'_l` with coefficients in `R`. The
tails on the generators are those of `G₀`, read through the extensions `β_l → α_l → α'_l`, and
those of the fixed generators `Z`, `u` and the constants, whose series stop at degree `0`. They
pass to the generated subring, and pole divisibility gives the clauses. When `v = 0` the clauses
hold at once, since the constant coefficient of `α'_l` is the identity.

## Main results

* `Charts.Configuration.AxisData.integral_tight`: the integral clauses at a tight axis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Configuration.AxisData

variable {Y : Configuration k κ} (hax : Y.AxisData) {S : Y.Conclusion} (l : Fin Y.m)

/-- **The integral clauses at a tight axis.** For a regular local chart `C` of `K(u)` with `(C, a)`
pole divisible and `g'_{fam l}` isometric and stable at `C`, the scaled coefficients
`v^e coeff_e α'_l(f)` at `v = T_{var l}` lie in `R` for `f ∈ R`, and so do
`v^e coeff_e α'_l(z_i) / z_i`, given generators `G₀` and `Z` of a ring over which `C` has monomial
denominators, with coefficients in `R` and tails in `H(C, a)`. -/
theorem integral_tight
    (hgauss : IsGaussTuple (adjoinTuple Y.field Y.a) S.u S.c) (hc : ∀ b, 0 < S.c b)
    (hext : ∀ f ∈ Y.field, ∀ e,
      seriesCoeff S.field (S.α' l) e f = seriesCoeff Y.field (Y.α l).toAlgHom e f)
    (hfix : ∀ b, S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b)))
    (hgeq : ∀ f ∈ Y.field, S.g' (hax.fam l) f = Y.g (hax.fam l) f)
    (hgfix : ∀ b, S.g' (hax.fam l) (S.u b) = S.u b)
    (hC : IsRegularLocalChart S.field S.C)
    (hstab : IsStableAt S.C Y.a (S.g' (hax.fam l))) (hiso : IsIsometric (S.g' (hax.fam l)))
    (hPD : IsPoleDivisible S.C Y.a)
    (hvR : Y.T (hax.var l) ∈ S.C.ring) (hv1 : absVal (Y.T (hax.var l)) < 1)
    {G₀ : Set Ω} (hG₀R : G₀ ⊆ hax.R l) (hG₀L : G₀ ⊆ hax.L)
    (hcoef₀ : ∀ f ∈ G₀, ∀ e, seriesCoeff hax.L (hax.β l).toAlgHom e f ∈ S.C.ring)
    (htail₀ : ∀ f ∈ G₀, ∀ E : ℕ, (Y.g (hax.fam l) f - ∑ e ∈ Finset.range E,
      seriesCoeff hax.L (hax.β l).toAlgHom e f * (Y.T (hax.var l) * Y.a hax.par) ^ e) /
        Y.T (hax.var l) ^ E ∈ chartHensel S.C Y.a)
    {Z : Set Ω} (hZY : Z ⊆ Y.field)
    (hZα : ∀ x (hx : x ∈ Z), (Y.α l).toAlgHom ⟨x, hZY hx⟩ = PowerSeries.C ⟨x, hZY hx⟩)
    (hZg : ∀ x ∈ Z, Y.g (hax.fam l) x = x) (hZC : Z ⊆ S.C.ring) (huC : ∀ b, S.u b ∈ S.C.ring)
    (hden : HasMonomialDenominators S.C (Algebra.adjoin k (G₀ ∪ Z ∪ Set.range S.u))) :
    (∀ f ∈ S.C.ring, ∀ e,
        Y.T (hax.var l) ^ e * seriesCoeff S.field (S.α' l) e f ∈ S.C.ring) ∧
      ∀ i e, Y.T (hax.var l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i ∈
        S.C.ring := by
  have hind : AlgebraicIndependent Y.field S.u :=
    (hgauss.mono (le_adjoinTuple _ _)).algebraicIndependent hc
  have heq := (Y.α l).eq_extendTuple hind hext hfix
  have hfun : ⇑(S.α' l) = ⇑((Y.α l).extendTuple hind).toAlgHom := congrArg DFunLike.coe heq
  have hα0 : ∀ f : S.field, PowerSeries.constantCoeff (S.α' l f) = f := fun f => by
    rw [heq]
    exact ((Y.α l).extendTuple hind).constantCoeff_eq f
  have hRL : ∀ f ∈ S.C.ring, f ∈ S.field := fun f hf => hC.model.localRing_subset hf
  -- the clauses at `v = 0`
  by_cases hv0 : Y.T (hax.var l) = 0
  · refine ⟨fun f hf e => ?_, fun i e => ?_⟩ <;> rcases e with _ | e
    · have h : seriesCoeff S.field (S.α' l) 0 f = f :=
        seriesCoeff_zero_of_mem (S.α' l) hα0 (hRL f hf)
      rw [pow_zero, one_mul, h]
      exact hf
    · rw [hv0, zero_pow (Nat.succ_ne_zero e), zero_mul]
      exact zero_mem _
    · have h : seriesCoeff S.field (S.α' l) 0 (S.C.z i) = S.C.z i :=
        seriesCoeff_zero_of_mem (S.α' l) hα0 (hRL _ (hC.z_mem i))
      rw [pow_zero, one_mul, h, div_self (hC.z_ne_zero i)]
      exact one_mem _
    · rw [hv0, zero_pow (Nat.succ_ne_zero e), zero_mul, zero_div]
      exact zero_mem _
  -- the axis family and its coefficients on `P = k[G₀, Z, u]`
  set H : Subring Ω := hensClosure (Subring.closure ((S.C.ring : Set Ω) ∪ Set.range Y.a))
  have hRH : ∀ x ∈ S.C.ring, x ∈ H := fun x hx =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hx))
  have haH : Y.a hax.par ∈ H := le_hensClosure _ (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
  have hP := hax.isAxisFamily_conclusion l hind hext hfix hgeq hgfix hG₀R hG₀L hZY hZα hZg
  have hcoef : ∀ f ∈ Algebra.adjoin k (G₀ ∪ Z ∪ Set.range S.u), ∀ e,
      seriesCoeff S.field (S.α' l) e f ∈ S.C.ring := fun f hf e =>
    hax.seriesCoeff_mem_conclusion l hind hext hfix hG₀L hcoef₀ hZY hZα hZC huC hf e
  have hPL : (Algebra.adjoin k (G₀ ∪ Z ∪ Set.range S.u) : Set Ω) ⊆ S.field := fun x hx =>
    Algebra.adjoin_le (S := S.field.toSubalgebra) (Set.union_subset (Set.union_subset
      (fun y hy => le_adjoinTuple _ _ (hax.le (hG₀L hy))) fun y hy => le_adjoinTuple _ _ (hZY hy))
      (by rintro _ ⟨b, rfl⟩; exact mem_adjoinTuple _ _ b)) hx
  -- the generators: `G₀` and the fixed elements
  have hGP : G₀ ∪ (Z ∪ Set.range S.u ∪ Set.range (algebraMap k Ω)) ⊆
      Algebra.adjoin k (G₀ ∪ Z ∪ Set.range S.u) := by
    rintro x (hx | (hx | hx) | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · exact Algebra.subset_adjoin (Or.inr hx)
    · exact Subalgebra.algebraMap_mem _ c
  have hfixed := Conclusion.extendTuple_fixed (S := S) (l := l) hind hZY hZα
  have htailG : ∀ f ∈ G₀ ∪ (Z ∪ Set.range S.u ∪ Set.range (algebraMap k Ω)), ∀ E : ℕ,
      (S.g' (hax.fam l) f - ∑ e ∈ Finset.range E,
        seriesCoeff S.field ((Y.α l).extendTuple hind).toAlgHom e f *
          (Y.T (hax.var l) * Y.a hax.par) ^ e) / Y.T (hax.var l) ^ E ∈ H := by
    rintro f (hf | hf) E
    · have hs : ∀ e, seriesCoeff S.field ((Y.α l).extendTuple hind).toAlgHom e f =
          seriesCoeff hax.L (hax.β l).toAlgHom e f := fun e =>
        ((Y.α l).seriesCoeff_extendTuple hind (hax.le (hG₀L hf)) e).trans
          ((hax.extendsTo l).seriesCoeff_eq f (hG₀L hf) e)
      simp only [hs, hgeq f (hax.le (hG₀L hf))]
      exact htail₀ f hf E
    · obtain ⟨hfL, hfF⟩ := hfixed f hf
      have hfP := hGP (Or.inr hf)
      have hn : ∀ e, 0 < e → seriesCoeff S.field (S.α' l) e f = 0 := fun e he => by
        rw [hfun]
        exact (seriesCoeff_of_map_eq_C _ hfL hfF e).trans (ite_eq_right (by omega))
      have h := hP.tail_div_mem_of_eventually_zero hv0 (hRH _ hvR) haH hfP
        (fun e => hRH _ (hcoef f hfP e)) hn E
      rwa [hfun] at h
  -- the tails on `P`, and pole divisibility
  have htail : ∀ f ∈ Algebra.adjoin k (G₀ ∪ Z ∪ Set.range S.u), ∀ E : ℕ,
      (S.g' (hax.fam l) f - ∑ e ∈ Finset.range E,
        seriesCoeff S.field (S.α' l) e f * (Y.T (hax.var l) * Y.a hax.par) ^ e) /
          Y.T (hax.var l) ^ E ∈ chartHensel S.C Y.a := fun f hf E => by
    rw [hfun]
    exact tail_div_mem_of_mem_closure (fun x hx => hPL (hGP hx)) hv0 (hRH _ hvR) haH
      (fun x hx e => by
        have h := hRH _ (hcoef x (hGP hx) e)
        rw [hfun] at h
        exact h) htailG
      (Conclusion.adjoin_subset_closure G₀ Z hf) E
  exact scaled_mem_ring_of_isPoleDivisible hC.z_ne_zero hC.z_mem hPD hstab hiso hα0 hRL hvR hv1
    hPL hP hcoef htail hden.2

end Configuration.AxisData

end

end Singularity.Charts
