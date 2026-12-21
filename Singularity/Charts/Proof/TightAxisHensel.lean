/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightAxisTail

/-!
# Tight axes: the polynomial at the partial sums of a root

Let `Φ` be an axis family of `β : L → L⟦X⟧` at `v a_{i₀}`, and let `θ ∈ L` be a root of a
polynomial `P` whose coefficients are polynomials over `k` in elements `t_i` of `L`. Let `P^Φ` be
`P` with `t_i` replaced by `Φ(t_i)`. When the series of the `t_i` stop and the coefficients of
`β` at the `t_i` and at `θ` lie in a subring `H` holding `v`, `a_{i₀}` and `k`, the value of `P^Φ`
at the partial sum `p_E = Σ_{e < E} coeff_e β(θ) (v a_{i₀})^e` is `v^E` times an element of `H`.
This is the division step for the tail of a Hensel generator in the tight descent.

The series `Σ_e coeff_e β(f) a_{i₀}^e X^e` is a ring map `ρ : L → Ω⟦X⟧`, so `P` with the series
of the `t_i` vanishes at the series of `θ`. The series of the `t_i` are polynomials over `H`, and
the series of `θ` agrees with its truncation below `E` up to `X^E`. So `P` over `H[X]` at this
truncation is a polynomial `G` over `H` with no terms below degree `E`. Its value at `v` is
`P^Φ(p_E)`, and it is `v^E` times an element of `H`.

## Main results

* `Charts.IsAxisFamily.exists_eval_partialSum_eq_pow_mul`: `P^Φ(p_E) = v^E w` with `w ∈ H`.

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

/-- **S12-2c-1. The division step.** Let `Φ` be an axis family of `β` on `R` at `v a_{i₀}`, `H`
a subring holding `v`, `a_{i₀}` and the image of `k`, and `θ ∈ L` a root of
`P ∈ k[T_1, …, T_D][Y]` at `t_1, …, t_D ∈ L ∩ R`. If the coefficients of `β` at the `t_i` lie in
`H` and vanish above some `n`, and those at `θ` lie in `H`, then `P` at `Φ(t)` takes the value
`v^E w`, `w ∈ H`, at the partial sum `Σ_{e < E} coeff_e β(θ) (v a_{i₀})^e`. -/
theorem IsAxisFamily.exists_eval_partialSum_eq_pow_mul {L : IntermediateField k Ω}
    {β : L →ₐ[k] PowerSeries L} {R : Set Ω} {v : Ω} {N : ℕ} {a : Fin N → Ω} {i₀ : Fin N}
    {Φ : Ω ≃+* Ω} (h : IsAxisFamily L β R v a i₀ Φ) {H : Subring Ω} (hv : v ∈ H)
    (ha : a i₀ ∈ H) (hk : ∀ c : k, algebraMap k Ω c ∈ H) {D : ℕ} {t : Fin D → Ω} {θ : Ω}
    {P : Polynomial (MvPolynomial (Fin D) k)} (htR : ∀ i, t i ∈ R) (htL : ∀ i, t i ∈ L)
    (hθL : θ ∈ L) (hP : P.eval₂ (MvPolynomial.aeval t).toRingHom θ = 0)
    (hct : ∀ i e, seriesCoeff L β e (t i) ∈ H)
    (hstop : ∀ i, ∃ n, ∀ e, n < e → seriesCoeff L β e (t i) = 0)
    (hcθ : ∀ e, seriesCoeff L β e θ ∈ H) (E : ℕ) :
    ∃ w ∈ H, P.eval₂ (MvPolynomial.aeval fun i => Φ (t i)).toRingHom
      (∑ e ∈ Finset.range E, seriesCoeff L β e θ * (v * a i₀) ^ e) = v ^ E * w := by
  choose n hn using hstop
  -- The series of the `t_i` and of `θ` over `H`, and the polynomials of the `t_i`.
  let c : Fin D → PowerSeries H := fun i => PowerSeries.mk fun e =>
    ⟨seriesCoeff L β e (t i) * a i₀ ^ e, H.mul_mem (hct i e) (H.pow_mem ha e)⟩
  let d : PowerSeries H := PowerSeries.mk fun e =>
    ⟨seriesCoeff L β e θ * a i₀ ^ e, H.mul_mem (hcθ e) (H.pow_mem ha e)⟩
  let T : Fin D → Polynomial H := fun i => PowerSeries.trunc (n i + 1) (c i)
  let φH : MvPolynomial (Fin D) k →+* Polynomial H :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp ((algebraMap k Ω).codRestrict H hk)) T
  let G : Polynomial H := P.eval₂ φH (PowerSeries.trunc E d)
  -- The maps to `Ω⟦X⟧` and to `Ω`.
  let ι : Polynomial H →+* PowerSeries Ω :=
    (PowerSeries.map H.subtype).comp Polynomial.coeToPowerSeries.ringHom
  let ρ : L →+* PowerSeries Ω :=
    (PowerSeries.rescale (a i₀)).comp ((PowerSeries.map (algebraMap L Ω)).comp β.toRingHom)
  let ev : Polynomial H →+* Ω := Polynomial.eval₂RingHom H.subtype v
  let tL : Fin D → L := fun i => ⟨t i, htL i⟩
  have hι : ∀ p e, PowerSeries.coeff e (ι p) = (p.coeff e : Ω) := fun p e => by
    simp [ι, PowerSeries.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe]
  have hρ : ∀ (f : L) e,
      PowerSeries.coeff e (ρ f) = a i₀ ^ e * seriesCoeff L β e (f : Ω) := fun f e => by
    simp [ρ, PowerSeries.coeff_rescale, PowerSeries.coeff_map, seriesCoeff, ofAmbient_coe]
  have hterm : ∀ i e, seriesCoeff L β e (t i) * (v * a i₀) ^ e =
      v ^ e * ((PowerSeries.coeff e (c i) : H) : Ω) := fun i e => by
    rw [PowerSeries.coeff_mk]
    show _ = v ^ e * (seriesCoeff L β e (t i) * a i₀ ^ e)
    ring
  have hzero : ∀ i e, n i < e → seriesCoeff L β e (t i) * (v * a i₀) ^ e = 0 :=
    fun i e he => by rw [hn i e he, zero_mul]
  -- `P` with the series of the `t_i` vanishes at the series of `θ`.
  have hC : ∀ r : k, ι (φH (MvPolynomial.C r)) = ρ (algebraMap k L r) := fun r => by
    refine PowerSeries.ext fun e => ?_
    rw [hι, hρ, seriesCoeff, ofAmbient_coe, AlgHom.commutes, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C]
    simp only [φH, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C]
    split_ifs with he
    · simp [he]
    · simp
  have hX : ∀ i, ι (T i) = ρ (tL i) := fun i => by
    refine PowerSeries.ext fun e => ?_
    rw [hι, hρ, PowerSeries.coeff_trunc]
    by_cases he : e < n i + 1
    · rw [ite_eq_left he, PowerSeries.coeff_mk]
      exact mul_comm _ _
    · rw [ite_eq_right he, show ((tL i : L) : Ω) = t i from rfl, hn i e (by omega), mul_zero,
        ZeroMemClass.coe_zero]
  have hφ : ι.comp φH = ρ.comp (MvPolynomial.aeval tL).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simpa [MvPolynomial.aeval_C] using hC r)
      (fun i => by simpa [φH] using hX i)
  have hPL : P.eval₂ (MvPolynomial.aeval tL).toRingHom ⟨θ, hθL⟩ = 0 := by
    refine Subtype.val_injective ?_
    have hL : (algebraMap L Ω).comp (MvPolynomial.aeval (R := k) tL).toRingHom =
        (MvPolynomial.aeval t).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_C]
          exact (IsScalarTower.algebraMap_apply k L Ω r).symm)
        (fun i => by simp [tL])
    rw [show ((P.eval₂ (MvPolynomial.aeval tL).toRingHom ⟨θ, hθL⟩ : L) : Ω) =
      algebraMap L Ω (P.eval₂ (MvPolynomial.aeval tL).toRingHom ⟨θ, hθL⟩) from rfl,
      Polynomial.hom_eval₂, hL]
    exact hP
  -- So `G` has no terms below degree `E`.
  have hdvd : (PowerSeries.X : PowerSeries Ω) ^ E ∣ ι G := by
    have hρθ : P.eval₂ (ι.comp φH) (ρ ⟨θ, hθL⟩) = 0 := by
      rw [hφ, ← Polynomial.hom_eval₂, hPL, map_zero]
    have hd : (PowerSeries.X : PowerSeries Ω) ^ E ∣ ι (PowerSeries.trunc E d) - ρ ⟨θ, hθL⟩ :=
      PowerSeries.X_pow_dvd_iff.2 fun m hm => by
        rw [map_sub, hι, hρ, PowerSeries.coeff_trunc, ite_eq_left hm, PowerSeries.coeff_mk]
        exact sub_eq_zero.2 (mul_comm _ _)
    have h2 := Polynomial.sub_dvd_eval_sub (ι (PowerSeries.trunc E d)) (ρ ⟨θ, hθL⟩) (P.map (ι.comp φH))
    rw [Polynomial.eval_map, Polynomial.eval_map, hρθ, sub_zero, ← Polynomial.hom_eval₂] at h2
    exact hd.trans h2
  have hG : ∀ e ∈ Finset.range E, v ^ e * (G.coeff e : Ω) = 0 := fun e he => by
    rw [← hι, PowerSeries.X_pow_dvd_iff.1 hdvd e (Finset.mem_range.1 he), mul_zero]
  -- The value of `G` at `v` is `P^Φ(p_E)`.
  have hT : ∀ i, ev (T i) = Φ (t i) := fun i => by
    obtain ⟨hs, hΦ⟩ := h.1 _ (htR i)
    rw [hΦ, hs.hsum_eq_sum (s := Finset.range (n i + 1)) fun e he =>
      hzero i e (by rw [Finset.mem_range] at he; omega)]
    exact (sum_eq_eval₂_trunc (hterm i) (n i + 1)).symm
  have hev : ev.comp φH = (MvPolynomial.aeval fun i => Φ (t i)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [φH, ev])
      (fun i => by simpa [φH] using hT i)
  have hsum : ev (PowerSeries.trunc E d) =
      ∑ e ∈ Finset.range E, seriesCoeff L β e θ * (v * a i₀) ^ e :=
    (sum_eq_eval₂_trunc (c := d) (fun e => by
      rw [PowerSeries.coeff_mk]
      show _ = v ^ e * (seriesCoeff L β e θ * a i₀ ^ e)
      ring) E).symm
  obtain ⟨w, hw, hGw⟩ := eval₂_eq_sum_add hv G E
  refine ⟨w, hw, ?_⟩
  rw [← hev, ← hsum, ← Polynomial.hom_eval₂]
  show G.eval₂ H.subtype v = _
  rw [hGw, Finset.sum_eq_zero hG, zero_add]

end

end Singularity.Charts
