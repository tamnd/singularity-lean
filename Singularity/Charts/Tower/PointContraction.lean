/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Point
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.DeltaHensel

/-!
# Local contractions and centred points

Two facts on local contractions of a Hensel closure, and two on centred points of a product
chart, used to extend centred points to the Henselian chart ring `H(C, a)` and to compare the
extensions.

## Main results

* `Tower.IsLocalContraction.absVal_map_sub_map_le`: two local contractions of `Hens(D)` that are
  `θ`-close on `D`, for `θ < 1`, are `θ`-close on `Hens(D)`.
* `Tower.IsCentredPt.isLocalContraction`: a centred point of the product chart of a regular local
  chart and a tuple of the closed unit ball is a local contraction of the product chart ring.
* `Tower.IsCentredPt.absVal_map_of_isMonomial`: a point centred at the monomial coordinates keeps
  the absolute value of every monomial of the chart that lies in its ring.

## The proofs

For two local contractions `σ`, `σ'` of `Hens(D)`, the elements `x` with `|σ x - σ' x| ≤ θ` form a
subring `T` of `Ω` (`Charts.IsBallPoint.nearSubring`), since both maps send `Hens(D)` into the
closed unit ball. It contains `D`, so `Hens(D) ⊆ T` once `T` is Hensel closed.

* Inverses: for `s ∈ T` with `|s| = 1`, `s⁻¹` lies in `Hens(D)`, so `σ s` and `σ' s` have absolute
  value `1`, and `b⁻¹ - b'⁻¹ = b⁻¹ (b' - b) b'⁻¹`.
* Hensel roots: let `t` be a root of a monic `P` over `T` with `|P'(t)| = 1` and `|t - t₀| < 1`
  for some `t₀ ∈ T`. Then `t ∈ Hens(D)`. Since `t - t₀` lies in the open unit ball of `Hens(D)`,
  both maps send it into the open unit ball, and `|σ t₀ - σ' t₀| ≤ θ < 1`, so
  `|σ t - σ' t| < 1`. The root `σ t` of `P^σ` then lies at distance `|P^σ(σ' t)|` from `σ' t`
  (`Charts.absVal_sub_eq_absVal_eval`), and `P^σ(σ' t) = (P^σ - P^σ')(σ' t)` has absolute value at
  most `θ`.

A monomial `b = e z^m` gives `b z^{m⁻} = e z^{m⁺}` in the product chart ring. A centred point keeps
`|z_i|`, and it keeps `|e| = 1` since `e` and `e⁻¹` lie in the chart ring, inside the closed unit
ball.

## The choices

The nearness lemma asks nothing of `D`: the inverse and root steps only use that both maps are
local contractions of `Hens(D)`. It holds for ball points (`Charts.IsBallPoint.absVal_map_sub_map_le`
asks `D ≤ 𝒪`) and for the extensions of centred points, which need not be ball points.

This is part S1a of block B4 of route R1 for Statement C (issue #1435).
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts.Tower

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### Nearness on a Hensel closure -/

section Near

variable {D : Subring (HahnSeries ℝ κ)}

/-- An element of `Hens(D)` of absolute value `1` has its inverse in `Hens(D)`. -/
private theorem mul_inv_eq_one {u : hensClosure D} (hu : absVal (u : HahnSeries ℝ κ) = 1) :
    u * ⟨(u : HahnSeries ℝ κ)⁻¹, (isHenselClosed_hensClosure D).1 _ u.2 hu⟩ = 1 :=
  Subtype.ext (mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 (by rw [hu]; exact one_ne_zero)))

/-- **Nearness.** Two local contractions of `Hens(D)` that move apart the elements of `D` by at
most `θ < 1` move apart all of `Hens(D)` by at most `θ`. -/
theorem IsLocalContraction.absVal_map_sub_map_le {σ σ' : hensClosure D →+* HahnSeries ℝ κ}
    (hσ : IsLocalContraction σ) (hσ' : IsLocalContraction σ') {θ : ℝ≥0} (hθ : θ < 1)
    (h : ∀ x (hx : x ∈ D),
      absVal (σ ⟨x, le_hensClosure D hx⟩ - σ' ⟨x, le_hensClosure D hx⟩) ≤ θ)
    (f : hensClosure D) : absVal (σ f - σ' f) ≤ θ := by
  let T := IsBallPoint.nearSubring σ σ' θ hσ.1 hσ'.1
  have hmem : ∀ g : hensClosure D, absVal (σ g - σ' g) ≤ θ → (g : HahnSeries ℝ κ) ∈ T :=
    fun g hg => ⟨g, rfl, hg⟩
  have hmem' : ∀ {x : HahnSeries ℝ κ} (hx : x ∈ hensClosure D), x ∈ T →
      absVal (σ ⟨x, hx⟩ - σ' ⟨x, hx⟩) ≤ θ := by
    rintro _ hx ⟨g, rfl, hg⟩
    exact hg
  have hTH : T ≤ hensClosure D := by
    rintro _ ⟨g, rfl, -⟩
    exact g.2
  have hDT : D ≤ T := fun x hx => hmem ⟨x, le_hensClosure D hx⟩ (h x hx)
  have hev : ∀ (p : (hensClosure D)[X]) (x : hensClosure D),
      (p.map (hensClosure D).subtype).eval (x : HahnSeries ℝ κ) =
        ((p.eval x : hensClosure D) : HahnSeries ℝ κ) :=
    fun p x => by
      change (p.map (hensClosure D).subtype).eval ((hensClosure D).subtype x) =
        (hensClosure D).subtype (p.eval x)
      rw [eval_map, eval₂_at_apply]
  have hT : IsHenselClosed T := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, rfl, hg⟩ hg1
      have hgv := mul_inv_eq_one hg1
      set v : hensClosure D :=
        ⟨(g : HahnSeries ℝ κ)⁻¹, (isHenselClosed_hensClosure D).1 _ g.2 hg1⟩ with hvdef
      refine hmem v ?_
      have hb := hσ.absVal_map_eq_one hgv
      have hb' := hσ'.absVal_map_eq_one hgv
      have hb0 : σ g ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hb]; exact one_ne_zero)
      have hb0' : σ' g ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hb']; exact one_ne_zero)
      have hi : σ g * σ v = 1 := by rw [← map_mul, hgv, map_one]
      have hi' : σ' g * σ' v = 1 := by rw [← map_mul, hgv, map_one]
      rw [eq_inv_of_mul_eq_one_right hi, eq_inv_of_mul_eq_one_right hi',
        show (σ g)⁻¹ - (σ' g)⁻¹ = (σ g)⁻¹ * (σ' g - σ g) * (σ' g)⁻¹ by
          rw [mul_sub, sub_mul, inv_mul_cancel₀ hb0, one_mul, mul_assoc, mul_inv_cancel₀ hb0',
            mul_one],
        map_mul, map_mul, map_inv₀, map_inv₀, hb, hb', inv_one, one_mul, mul_one,
        Valuation.map_sub_swap]
      exact hg
    · rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
      have hϑ : ϑ ∈ hensClosure D := (isHenselClosed_hensClosure D).2 P hP (fun i => hTH (hc i))
        ϑ h0 hd ⟨ϑ₀, hTH hϑ₀, hlt⟩
      obtain ⟨q, rfl⟩ : ∃ q : (hensClosure D)[X], q.map (hensClosure D).subtype = P :=
        (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, hTH (hc n)⟩, rfl⟩)
      set t : hensClosure D := ⟨ϑ, hϑ⟩
      set t₀ : hensClosure D := ⟨ϑ₀, hTH hϑ₀⟩
      have hq0 : q.eval t = 0 := Subtype.ext (by rw [← hev]; exact h0)
      have hqd : absVal ((q.derivative.eval t : hensClosure D) : HahnSeries ℝ κ) = 1 := by
        rw [← hev, ← derivative_map]
        exact hd
      have hqc : ∀ i, absVal (σ (q.coeff i) - σ' (q.coeff i)) ≤ θ := fun i => by
        have hci := hc i
        rw [coeff_map] at hci
        exact hmem' (q.coeff i).2 hci
      have hevσ : ∀ (ρ : hensClosure D →+* HahnSeries ℝ κ) (p : (hensClosure D)[X]),
          (p.map ρ).eval (ρ t) = ρ (p.eval t) := fun ρ p => by rw [eval_map, eval₂_at_apply]
      have hcoeff : ∀ i, absVal ((q.map σ - q.map σ').coeff i) ≤ θ := fun i => by
        rw [coeff_sub, coeff_map, coeff_map]
        exact hqc i
      have hdiff : ∀ i, absVal ((q.map σ).coeff i - (q.map σ').coeff i) < 1 := fun i => by
        rw [← coeff_sub]
        exact (hcoeff i).trans_lt hθ
      have hv := mul_inv_eq_one hqd
      have hder : absVal ((q.map σ).derivative.eval (σ' t)) = 1 := by
        refine absVal_eq_one_of_absVal_sub_lt_one
          (absVal_derivative_eval_sub_eval_lt_one hdiff (hσ'.1 t)) ?_
        rw [derivative_map, hevσ]
        exact hσ'.absVal_map_eq_one hv
      have hnear : absVal (σ t - σ' t) < 1 := by
        have hsmall : absVal ((t - t₀ : hensClosure D) : HahnSeries ℝ κ) < 1 := hlt
        rw [show σ t - σ' t = (σ t₀ - σ' t₀) + (σ (t - t₀) - σ' (t - t₀)) by
          rw [map_sub, map_sub]; ring]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ((hmem' _ hϑ₀).trans_lt hθ) ?_)
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hσ.2 _ hsmall) (hσ'.2 _ hsmall))
      refine hmem t ?_
      rw [absVal_sub_eq_absVal_eval (fun i => by rw [coeff_map]; exact hσ.1 _) (hσ'.1 t) hder
        (by rw [hevσ, hq0, map_zero]) hnear,
        ← sub_zero ((q.map σ).eval (σ' t)),
        ← show (q.map σ').eval (σ' t) = 0 by rw [hevσ, hq0, map_zero], ← eval_sub]
      exact absVal_eval_le_of_coeff_le hcoeff (hσ'.1 t)
  exact hmem' f.2 (hensClosure_le hDT hT f.2)

end Near

/-! ### Centred points of a product chart -/

section Chart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

/-- **Centred points are local contractions.** A point of the product chart of a regular local
chart `C` and a tuple `a` with `|a| ≤ 1` that is centred for some tuple is a local contraction of
the ring of the product chart. -/
theorem IsCentredPt.isLocalContraction (hC : IsRegularLocalChart L C)
    (ha1 : ∀ i, absVal (a i) ≤ 1) {ι : Type*} {x : ι → (productChart C a).ring}
    {π : ChartPt C a} (hπ : IsCentredPt x π) :
    IsLocalContraction (S := (chartBaseRing C a).toSubring) π.toRingHom :=
  ⟨fun f => hπ.1 f (hC.chartBaseRing_le_integer ha1 f.2), fun f hf => hπ.2.1 f hf⟩

/-- **Monomials.** A point of the product chart of a regular local chart `C` and `a` that is
centred at the monomial coordinates of `C` followed by `a` keeps the absolute value of every
monomial of `C` that lies in the ring of `C`. -/
theorem IsCentredPt.absVal_map_of_isMonomial (hC : IsRegularLocalChart L C) {π : ChartPt C a}
    (hπ : IsCentredPt (ptTuple hC a) π) {b : HahnSeries ℝ κ} (hb : b ∈ C.ring)
    (hm : IsMonomial C b) : absVal (π ⟨b, ring_le_productChart hb⟩) = absVal b := by
  obtain ⟨e, ⟨he, he0, hei⟩, m, hbm⟩ := hm
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 hf
  have hu : ∀ {u v : HahnSeries ℝ κ}, absVal u ≤ 1 → absVal v ≤ 1 → u * v = 1 → absVal u = 1 :=
    fun {u v} h1 h2 huv => le_antisymm h1 (by
      calc (1 : ℝ≥0) = absVal u * absVal v := by rw [← map_mul, huv, map_one]
        _ ≤ absVal u * 1 := by gcongr
        _ = absVal u := mul_one _)
  have he1 : absVal e = 1 := hu (hR e he) (hR _ hei) (mul_inv_cancel₀ he0)
  have hee : (⟨e, ring_le_productChart he⟩ : (productChart C a).ring) *
      ⟨e⁻¹, ring_le_productChart hei⟩ = 1 := Subtype.ext (mul_inv_cancel₀ he0)
  have hE : absVal (π ⟨e, ring_le_productChart he⟩) = 1 :=
    hu (hπ.1 _ (hR e he)) (hπ.1 _ (hR _ hei)) (by rw [← map_mul, hee, map_one])
  have hzpow : ∀ i, C.z i ^ m i * C.z i ^ (-m i).toNat = C.z i ^ (m i).toNat := fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC.z_ne_zero i)]
    congr 1
    omega
  have key : b * ∏ i, C.z i ^ (-m i).toNat = e * ∏ i, C.z i ^ (m i).toNat := by
    rw [hbm, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [hzpow]
  have hkey : (⟨b, ring_le_productChart hb⟩ : (productChart C a).ring) *
      ∏ i, ptTuple hC a (Sum.inl i) ^ (-m i).toNat =
        ⟨e, ring_le_productChart he⟩ * ∏ i, ptTuple hC a (Sum.inl i) ^ (m i).toNat :=
    Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
        coe_ptTuple_inl]
      exact key)
  have hz : ∀ i, absVal (π (ptTuple hC a (Sum.inl i))) = absVal (C.z i) := fun i =>
    hπ.2.2 (Sum.inl i)
  have h1 := congrArg (fun f => absVal (π f)) hkey
  simp only [map_mul, map_prod, map_pow, hz, hE] at h1
  have h2 := congrArg absVal key
  simp only [map_mul, map_prod, map_pow, he1] at h2
  have h0 : ∏ i, absVal (C.z i) ^ (-m i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hC.z_ne_zero i))
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

end Chart

end Singularity.Charts.Tower
