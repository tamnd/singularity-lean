/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PoleDivisible
import Singularity.Charts.Proof.PoleCoordPoint
import Singularity.Charts.Proof.PoleCoordIdeal
import Singularity.Charts.Proof.PoleHenselPoint
import Singularity.Charts.Proof.PushHenselValues
import Singularity.Charts.GaussRadius

/-!
# Poles at the coordinates of a regular local chart

Let `C` be a regular local chart of `L` with ring `R`, and `a` a Gauss tuple of radius `1` over `L`, in a field `κ` whose transcendence degree over `k` exceeds both `ℵ₀` and `#k`. Let `v ∈ R` with `|v| < 1`, and let `s` satisfy `s = Σ_{e < E} d_e (v a_{i₀})^e + v^E T_E` with `T_E ∈ H(C, a)` for every `E`. This file shows that `s / ∏_j z_j^{n_j} ∈ H(C, a)` forces `v^e d_e / ∏_j z_j^{n_j} ∈ R` for every `e`, the core case of the pole divisibility `Charts.IsPoleDivisible`.

## Main results

* `Charts.IsRegularLocalChart.div_z_mem_of_pole`: one more factor `z_i` in the denominator.
* `Charts.IsRegularLocalChart.pole_core`: the statement for the monomials `∏_j z_j^{n_j}`.

## The proofs

Write `ν = ∏_j z_j^{n_j}` and `h_e = v^e d_e / ν ∈ R`. Take a point `Q₀` of `R` that kills `z_i`, fixes the other coordinates and moves `R` by at most `|z_i|` (`Charts.IsRegularLocalChart.exists_coordPoint_near` at the inclusion). For every `m > 0`, the same lemma moves `Q₀` to a point `Q₁` with `Q₁ z_i = z_i^m`, within `|z_i|^m` of `Q₀` and with values in a field `M` of countable transcendence degree. Pick a Gauss tuple `t` of radius `1` over `M`, and a local contraction `σ` of `H(C, a)` that is `Q₁` on `R` and sends `a` to `t` (`Charts.IsRegularLocalChart.exists_point_chartHensel`). Applying `σ` to

`(z_i · s / (z_i ν) - Σ_{e < E} h_e a_{i₀}^e) · ν = v^E · T_E`

and taking `E` large shows `|Σ_{e < E} Q₁(h_e) t_{i₀}^e| ≤ |z_i|^m`. Since `t_{i₀}` is a Gauss element over `M`, every `|Q₁ h_e|` is at most `|z_i|^m`, and so is `|Q₀ h_e|`. Hence `Q₀ h_e = 0`, and `h_e = z_i g` with `g ∈ R` by `Charts.IsRegularLocalChart.exists_eq_z_mul_of_map_eq_zero`. Induction on `Σ_j n_j` then gives the statement for `∏_j z_j^{n_j}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Let `σ` be a local contraction of `H(C, a)` that is a point `Q` of `R` on `R` and sends `a`
to a Gauss tuple `t` of radius `1` over a field holding the values of `Q`. If `Q z_i = ρ ≠ 0`,
no `Q z_j` vanishes, every tail of `s` lies in `H(C, a)` and `s / (z_i ν) ∈ H(C, a)`, then
`|Q (v^e d_e / ν)| ≤ |ρ|`. -/
private theorem absVal_point_le (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (i₀ : Fin N) {v : Ω} (hv : v ∈ C.ring) (hv1 : absVal v < 1) {d : ℕ → Ω} {s : Ω}
    (hT : ∀ E : ℕ, ∃ T ∈ chartHensel C a,
      s = ∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e + v ^ E * T)
    (i : Fin C.r) (n : Fin C.r → ℕ) (hn : ∀ e, v ^ e * d e / ∏ j, C.z j ^ n j ∈ C.ring)
    (hs : s / (C.z i * ∏ j, C.z j ^ n j) ∈ chartHensel C a)
    (Q : C.ring →ₐ[k] Ω) (hQ : ∀ f : C.ring, absVal (Q f - (f : Ω)) < 1)
    {M : IntermediateField k Ω} (hQM : ∀ f : C.ring, Q f ∈ M) {t : Fin N → Ω}
    (ht : IsGaussTuple M t fun _ => 1) (σ : chartHenselSubring C a →+* Ω)
    (hσ : IsLocalContraction σ)
    (hσR : ∀ f (hf : f ∈ C.ring), σ ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩ = Q ⟨f, hf⟩)
    (hσa : ∀ j, σ ⟨a j, mem_chartHenselSubring_apply j⟩ = t j)
    {ρ : Ω} (hρ : ρ ≠ 0) (hQi : Q ⟨C.z i, hC.z_mem i⟩ = ρ)
    (hQz : ∀ j, Q ⟨C.z j, hC.z_mem j⟩ ≠ 0) (e : ℕ) :
    absVal (Q ⟨v ^ e * d e / ∏ j, C.z j ^ n j, hn e⟩) ≤ absVal ρ := by
  classical
  set ν := ∏ j, C.z j ^ n j with hν
  have hνR : ν ∈ C.ring := prod_mem fun j _ => pow_mem (hC.z_mem j) _
  have hz0 : C.z i ≠ 0 := hC.z_ne_zero i
  have hν0 : ν ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hC.z_ne_zero j)
  have hQν : Q ⟨ν, hνR⟩ ≠ 0 := by
    have h : (⟨ν, hνR⟩ : C.ring) = ∏ j, (⟨C.z j, hC.z_mem j⟩ : C.ring) ^ n j :=
      Subtype.ext (by simp [hν])
    rw [h, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [map_pow]; exact pow_ne_zero _ (hQz j)
  have hQv : absVal (Q ⟨v, hv⟩) < 1 := by
    rw [← sub_add_cancel (Q ⟨v, hv⟩) v]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hQ ⟨v, hv⟩) hv1)
  have hpos : 0 < absVal (Q ⟨ν, hνR⟩) * absVal ρ :=
    mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hQν))
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hρ))
  obtain ⟨E₀, hE₀⟩ := _root_.exists_pow_lt_of_lt_one hpos hQv
  obtain ⟨T, hTH, hsE⟩ := hT (E₀ + e + 1)
  -- the identity behind the estimate, first in `Ω`, then in `H(C, a)`
  have hid : (C.z i * (s / (C.z i * ν)) - ∑ e' ∈ Finset.range (E₀ + e + 1),
      v ^ e' * d e' / ν * a i₀ ^ e') * ν = v ^ (E₀ + e + 1) * T := by
    have h1 : C.z i * (s / (C.z i * ν)) * ν = s := by field_simp
    have h2 : ∀ e', v ^ e' * d e' / ν * a i₀ ^ e' * ν = d e' * (v * a i₀) ^ e' := fun e' => by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hν0, mul_pow]; ring
    rw [sub_mul, Finset.sum_mul, h1, Finset.sum_congr rfl fun e' _ => h2 e', hsE]
    ring
  have hH : ((⟨C.z i, mem_chartHenselSubring_of_mem_ring (hC.z_mem i)⟩ : chartHenselSubring C a) *
      ⟨s / (C.z i * ν), hs⟩ - ∑ e' ∈ Finset.range (E₀ + e + 1),
        ⟨v ^ e' * d e' / ν, mem_chartHenselSubring_of_mem_ring (hn e')⟩ *
          ⟨a i₀, mem_chartHenselSubring_apply i₀⟩ ^ e') *
      ⟨ν, mem_chartHenselSubring_of_mem_ring hνR⟩ =
      ⟨v, mem_chartHenselSubring_of_mem_ring hv⟩ ^ (E₀ + e + 1) * ⟨T, hTH⟩ :=
    Subtype.ext (by push_cast; exact hid)
  have hrel : (ρ * σ ⟨s / (C.z i * ν), hs⟩ - ∑ e' ∈ Finset.range (E₀ + e + 1),
      Q ⟨v ^ e' * d e' / ν, hn e'⟩ * t i₀ ^ e') * Q ⟨ν, hνR⟩ =
      Q ⟨v, hv⟩ ^ (E₀ + e + 1) * σ ⟨T, hTH⟩ := by
    have h := congrArg σ hH
    have hσh : ∀ e', σ ⟨v ^ e' * d e' / ν, mem_chartHenselSubring_of_mem_ring (hn e')⟩ =
        Q ⟨v ^ e' * d e' / ν, hn e'⟩ := fun e' => hσR _ (hn e')
    simpa only [map_mul, map_sub, map_sum, map_pow, hσR _ (hC.z_mem i), hσR _ hνR, hσR _ hv,
      hσh, hσa, hQi] using h
  have hy1 := hσ.1 ⟨s / (C.z i * ν), hs⟩
  have hT1 := hσ.1 ⟨T, hTH⟩
  generalize σ ⟨s / (C.z i * ν), hs⟩ = y at hrel hy1
  generalize hS : ∑ e' ∈ Finset.range (E₀ + e + 1), Q ⟨v ^ e' * d e' / ν, hn e'⟩ * t i₀ ^ e'
    = S at hrel
  -- `|ρ y - S| < |ρ|`, hence `|S| ≤ |ρ|`
  have hlt : absVal (ρ * y - S) < absVal ρ := by
    have h := congrArg absVal hrel
    rw [map_mul, map_mul, map_pow] at h
    have h2 : absVal (ρ * y - S) * absVal (Q ⟨ν, hνR⟩) < absVal ρ * absVal (Q ⟨ν, hνR⟩) := by
      rw [h, mul_comm (absVal ρ)]
      refine lt_of_le_of_lt ?_ hE₀
      exact (mul_le_of_le_one_right zero_le hT1).trans
        (pow_le_pow_of_le_one zero_le hQv.le (by omega))
    exact lt_of_mul_lt_mul_right h2 zero_le
  have hSle : absVal S ≤ absVal ρ := by
    rw [show S = ρ * y - (ρ * y - S) by ring]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ hlt.le)
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hy1
  -- the Gauss element `t i₀` over `M` bounds each coefficient by `|S|`
  have hG : IsGaussTuple M ![t i₀] fun _ => (1 : ℝ≥0) := by
    have h := ht.comp (f := fun _ : Fin 1 => i₀) fun _ _ _ => Subsingleton.elim _ _
    have hf : (t ∘ fun _ : Fin 1 => i₀) = ![t i₀] := by
      funext j
      fin_cases j
      rfl
    rwa [hf] at h
  have hsup := hG.absVal_sum_mul_pow_eq
    (fun e' => (⟨Q ⟨v ^ e' * d e' / ν, hn e'⟩, hQM _⟩ : M)) (E₀ + e + 1)
  calc absVal (Q ⟨v ^ e * d e / ν, hn e⟩)
      = absVal (Q ⟨v ^ e * d e / ν, hn e⟩) * 1 ^ e := by rw [one_pow, mul_one]
    _ ≤ (Finset.range (E₀ + e + 1)).sup fun e' =>
          absVal ((⟨Q ⟨v ^ e' * d e' / ν, hn e'⟩, hQM _⟩ : M) : Ω) * 1 ^ e' :=
        Finset.le_sup (f := fun e' =>
          absVal ((⟨Q ⟨v ^ e' * d e' / ν, hn e'⟩, hQM _⟩ : M) : Ω) * 1 ^ e')
          (Finset.mem_range.2 (by omega))
    _ = absVal S := by rw [← hS]; exact hsup.symm
    _ ≤ absVal ρ := hSle

/-- **One more factor `z_i`.** Let `C` be a regular local chart of `L`, `a` a Gauss tuple of radius
`1` over `L`, `v ∈ R` with `|v| < 1`, and `s` with `s = Σ_{e < E} d_e (v a_{i₀})^e + v^E T_E` and
`T_E ∈ H(C, a)` for every `E`. If `v^e d_e / ν ∈ R` for every `e`, where `ν = ∏_j z_j^{n_j}`, and
`s / (z_i ν) ∈ H(C, a)`, then `v^e d_e / (z_i ν) ∈ R` for every `e`. -/
theorem div_z_mem_of_pole (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) (i₀ : Fin N) {v : Ω} (hv : v ∈ C.ring)
    (hv1 : absVal v < 1) {d : ℕ → Ω} {s : Ω}
    (hT : ∀ E : ℕ, ∃ T ∈ chartHensel C a,
      s = ∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e + v ^ E * T)
    (i : Fin C.r) (n : Fin C.r → ℕ) (hn : ∀ e, v ^ e * d e / ∏ j, C.z j ^ n j ∈ C.ring)
    (hs : s / (C.z i * ∏ j, C.z j ^ n j) ∈ chartHensel C a) (e : ℕ) :
    v ^ e * d e / (C.z i * ∏ j, C.z j ^ n j) ∈ C.ring := by
  classical
  have hz : absVal (C.z i) < 1 := hC.absVal_z_lt_one i
  have hcoord : ∀ l, absVal (C.coord l) ≤ 1 := fun l =>
    absVal_le_one_of_mem_ring hC (Monomialization.IsRegularLocalChart.coord_mem hC l)
  -- a point `Q₀` of `R` that kills `z_i` and fixes the other coordinates
  have hξ₀ : ∀ l, absVal (Function.update C.coord (Sum.inl i) 0 l) ≤ 1 := by
    intro l
    rcases eq_or_ne l (Sum.inl i) with rfl | hl
    · simp
    · rw [Function.update_of_ne hl]; exact hcoord l
  have h₀ : ∀ l (hl : C.coord l ∈ C.ring), absVal (Function.update C.coord (Sum.inl i) 0 l -
      C.ring.val ⟨C.coord l, hl⟩) ≤ absVal (C.z i) := by
    intro l hl
    rcases eq_or_ne l (Sum.inl i) with rfl | hl'
    · rw [Function.update_self, zero_sub, Valuation.map_neg]; exact le_rfl
    · simp [Function.update_of_ne hl']
  obtain ⟨Q₀, hQ₀c, hQ₀, -, -⟩ := exists_coordPoint_near hC C.ring.val hz le_rfl
    (fun f => by simp) hξ₀ h₀
  have hQ₀i : Q₀ ⟨C.z i, hC.z_mem i⟩ = _ := hQ₀c (Sum.inl i) (hC.z_mem i)
  rw [Function.update_self] at hQ₀i
  have hQ₀o : ∀ l (hl : C.coord l ∈ C.ring), l ≠ Sum.inl i → Q₀ ⟨C.coord l, hl⟩ = C.coord l :=
    fun l hl hl' => by rw [hQ₀c l hl, Function.update_of_ne hl']
  -- `Q₀ (v^e d_e / ν)` is smaller than every power of `|z_i|`
  have key : ∀ m, 0 < m →
      absVal (Q₀ ⟨v ^ e * d e / ∏ j, C.z j ^ n j, hn e⟩) ≤ absVal (C.z i ^ m) := by
    intro m hm
    have hρ0 : C.z i ^ m ≠ 0 := pow_ne_zero _ (hC.z_ne_zero i)
    have hρle : absVal (C.z i ^ m) ≤ absVal (C.z i) := by
      rw [map_pow]; exact pow_le_of_le_one zero_le hz.le hm.ne'
    have hξ₁ : ∀ l, absVal (Function.update C.coord (Sum.inl i) (C.z i ^ m) l) ≤ 1 := by
      intro l
      rcases eq_or_ne l (Sum.inl i) with rfl | hl
      · rw [Function.update_self]; exact hρle.trans hz.le
      · rw [Function.update_of_ne hl]; exact hcoord l
    have h₁ : ∀ l (hl : C.coord l ∈ C.ring), absVal (Function.update C.coord (Sum.inl i)
        (C.z i ^ m) l - Q₀ ⟨C.coord l, hl⟩) ≤ absVal (C.z i ^ m) := by
      intro l hl
      rcases eq_or_ne l (Sum.inl i) with rfl | hl'
      · rw [hQ₀c, Function.update_self, Function.update_self, sub_zero]
      · rw [Function.update_of_ne hl', hQ₀o l hl hl', sub_self, map_zero]; exact zero_le
    obtain ⟨Q₁, hQ₁c, hQ₁, hQ₀₁, M, hM, hQ₁M⟩ := exists_coordPoint_near hC Q₀ hz hρle hQ₀ hξ₁ h₁
    obtain ⟨ω, ht⟩ := exists_isGaussTuple h0 h1 hM (fun _ : Fin N => (1 : ℝ≥0)) fun _ => one_pos
    have hQ₁1 : ∀ f : C.ring, absVal (Q₁ f - (f : Ω)) < 1 := fun f => (hQ₁ f).trans_lt hz
    obtain ⟨σ, hσ, hσR, hσa⟩ := exists_point_chartHensel hC ha Q₁ hQ₁1 hQ₁M ht
    have hQ₁i : Q₁ ⟨C.z i, hC.z_mem i⟩ = _ := hQ₁c (Sum.inl i) (hC.z_mem i)
    rw [Function.update_self] at hQ₁i
    have hQz : ∀ j, Q₁ ⟨C.z j, hC.z_mem j⟩ ≠ 0 := by
      intro j
      have hj : Q₁ ⟨C.z j, hC.z_mem j⟩ = _ := hQ₁c (Sum.inl j) (hC.z_mem j)
      rcases eq_or_ne j i with rfl | hji
      · rw [hQ₁i]; exact hρ0
      · rw [hj, Function.update_of_ne (Sum.inl_injective.ne hji)]; exact hC.z_ne_zero j
    have hle := absVal_point_le hC i₀ hv hv1 hT i n hn hs Q₁ hQ₁1 hQ₁M ht σ hσ hσR hσa hρ0
      hQ₁i hQz e
    rw [← sub_add_cancel (Q₀ _) (Q₁ _)]
    exact (Valuation.map_add _ _ _).trans (max_le (hQ₀₁ _) hle)
  -- hence `Q₀ (v^e d_e / ν) = 0`, and `v^e d_e / ν` is a multiple of `z_i`
  have hQ0 : Q₀ ⟨v ^ e * d e / ∏ j, C.z j ^ n j, hn e⟩ = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ :=
      _root_.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hne)) hz
    have h := key (m + 1) m.succ_pos
    rw [map_pow] at h
    exact absurd hm (not_lt.2 (h.trans (pow_le_pow_of_le_one zero_le hz.le m.le_succ)))
  obtain ⟨g, hg, hgeq⟩ := exists_eq_z_mul_of_map_eq_zero hC i Q₀ hQ₀i hQ₀o (hn e) hQ0
  rw [div_mul_eq_div_div_swap, hgeq, mul_div_cancel_left₀ _ (hC.z_ne_zero i)]
  exact hg

/-- **Monomials in the coordinates.** Let `C` be a regular local chart of `L`, `a` a Gauss tuple
of radius `1` over `L`, `v ∈ R` with `|v| < 1`, `d_e ∈ R`, and `s` with all its tails `T_E` in
`H(C, a)`. If `s / ∏_j z_j^{n_j} ∈ H(C, a)`, then `v^e d_e / ∏_j z_j^{n_j} ∈ R` for every `e`. -/
theorem pole_core (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) (i₀ : Fin N) {v : Ω} (hv : v ∈ C.ring)
    (hv1 : absVal v < 1) {d : ℕ → Ω} (hd : ∀ e, d e ∈ C.ring) {s : Ω}
    (hT : ∀ E : ℕ, ∃ T ∈ chartHensel C a,
      s = ∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e + v ^ E * T)
    (n : Fin C.r → ℕ) (hs : s / ∏ j, C.z j ^ n j ∈ chartHensel C a) (e : ℕ) :
    v ^ e * d e / ∏ j, C.z j ^ n j ∈ C.ring := by
  classical
  suffices hall : ∀ K (n : Fin C.r → ℕ), ∑ j, n j = K →
      s / ∏ j, C.z j ^ n j ∈ chartHensel C a → ∀ e, v ^ e * d e / ∏ j, C.z j ^ n j ∈ C.ring from
    hall _ n rfl hs e
  intro K
  induction K with
  | zero =>
    intro n hK _ e
    have hn1 : ∏ j, C.z j ^ n j = 1 := Finset.prod_eq_one fun j _ => by
      rw [Finset.sum_eq_zero_iff.1 hK j (Finset.mem_univ j), pow_zero]
    rw [hn1]
    exact pow_mul_div_one_mem_ring C hv hd e
  | succ K ih =>
    intro n hK hs e
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h
      simp [h] at hK
    obtain ⟨n', hn'i, hn'o⟩ : ∃ n' : Fin C.r → ℕ, n' i + 1 = n i ∧ ∀ j, j ≠ i → n' j = n j :=
      ⟨Function.update n i (n i - 1), by simp; omega, fun j hj => Function.update_of_ne hj _ _⟩
    have hP : ∏ j ∈ Finset.univ.erase i, C.z j ^ n j = ∏ j ∈ Finset.univ.erase i, C.z j ^ n' j :=
      Finset.prod_congr rfl fun j hj => by rw [hn'o j (Finset.ne_of_mem_erase hj)]
    have hsplit : ∏ j, C.z j ^ n j = C.z i * ∏ j, C.z j ^ n' j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hn'i, hP, pow_succ]
      ring
    have hK' : ∑ j, n' j = K := by
      have hE : ∑ j ∈ Finset.univ.erase i, n' j = ∑ j ∈ Finset.univ.erase i, n j :=
        Finset.sum_congr rfl fun j hj => hn'o j (Finset.ne_of_mem_erase hj)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hK ⊢
      rw [hE]
      omega
    have hs' : s / ∏ j, C.z j ^ n' j ∈ chartHensel C a := by
      have heq : s / ∏ j, C.z j ^ n' j = C.z i * (s / ∏ j, C.z j ^ n j) := by
        rw [hsplit, mul_div_assoc', mul_div_mul_left _ _ (hC.z_ne_zero i)]
      rw [heq]
      exact (chartHenselSubring C a).mul_mem (mem_chartHenselSubring_of_mem_ring (hC.z_mem i)) hs
    rw [hsplit]
    exact div_z_mem_of_pole hC ha h0 h1 i₀ hv hv1 hT i n' (ih n' hK' hs') (hsplit ▸ hs) e

end IsRegularLocalChart

end Singularity.Charts
