/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Monomial

/-!
# Ball points of chart rings

This file is step S0 of the ball-map descent (item L5-1a of Statement C, route Θ). A ball point of a subring `S` of `Ω` is a ring hom `π : S → Ω` that moves every element of `S` by less than `1`, moves each monomial coordinate `z_i ∈ S` by less than `|z_i|`, and moves every element of `k` by at most a uniform bound `η`. The first two conditions are pointwise and strict; only the bound on `k` is uniform. A `k`-algebra hom with `|Q f - f| ≤ ε < 1` on its domain and `ε < |z_i|` is a ball point with `η = 0`.

## Main results

* `Charts.IsBallPoint`: the definition.
* `Charts.IsBallPoint.absVal_map_of_absVal_eq_one`, `absVal_map_le_one`, `absVal_map_lt_one`, `absVal_map_coord`: a ball point keeps `|f| = 1`, `|f| ≤ 1`, `|f| < 1` and `|z_i|`.
* `Charts.IsBallPoint.subtype`: the inclusion of a subring is a ball point when the coordinates are nonzero.
* `Charts.IsBallPoint.absVal_map_of_isMonomial`: a ball point of a ring that contains the ring `R` of a regular local chart keeps the absolute value of every monomial of the chart, and `absVal_map_le_of_div_mem` bounds `|π m|` by `|μ|` when `m / μ ∈ R`.
* `Charts.existsUnique_localRing_ballPoint`: a ball point of a model `A` with `|A| ≤ 1` that contains the coordinates extends uniquely to a ball point of the local ring `R_A`, with the same bound on `k`.
* `Charts.IsRegularLocalChart.existsUnique_ballPoint`: the same for the model and the ring of a regular local chart.

## The proofs

The norms come from the ultrametric inequality. For a monomial `μ = e z^m`, write `m = m⁺ - m⁻`, so that `μ z^(m⁻) = e z^(m⁺)` inside `S`. The coordinates keep their absolute values, and `|e| = 1` because `e` and `e⁻¹` lie in `R` and `|R| ≤ 1` (this is where the chart is used), so `|π e| = 1`.

The extension to `R_A` is `π(a / s) = π₀ a / π₀ s`, well defined since `|π₀ s| = 1` when `|s| = 1`. The identity `π₀ s (π f - f) = (π₀ a - a) + f (s - π₀ s)` for `f = a / s` gives `|π f - f| < 1`. The coordinates and `k` lie in `A`, so their bounds carry over. Uniqueness is the uniqueness of the extension of a ring hom through a localization: `π(a / s) π₀(s) = π₀(a)`.

## The choices

* A ball point is a ring hom, not a `k`-algebra hom, so that composites with near identity flows (`IsNearIdentityOn`) stay ball points; the bound `η` on `k` has the same shape as `IsNearIdentityOn`.
* Ball points live on a `Subring`, so that both `C.ring.toSubring` and `chartHenselSubring C a` fit without coercion lemmas.
* The field `k` is an explicit argument of `IsBallPoint`, since it occurs only in the bound on `k`.
* The extension to the ring of a chart asks `z_i ∈ A` for the model `A`. A regular local chart only gives `z_i ∈ R_A`, and the bound `|π z_i - z_i| < |z_i|` does not pass from the model to `R_A` for a coordinate outside the model. Adjoining the coordinates to the model does not change `R_A` (`Monomialization.localRing_le_localRing`).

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

variable (k) in
/-- A **ball point** of the subring `S` with monomial coordinates `z` and bound `η` on `k`: a ring hom `π : S → Ω` that moves every element of `S` by less than `1`, each coordinate `z_i ∈ S` by less than `|z_i|`, and every element of `k` by at most `η`. -/
structure IsBallPoint (S : Subring Ω) {r : ℕ} (z : Fin r → Ω) (η : ℝ≥0) (π : S →+* Ω) : Prop where
  near : ∀ f : S, absVal (π f - (f : Ω)) < 1
  coord : ∀ i (h : z i ∈ S), absVal (π ⟨z i, h⟩ - z i) < absVal (z i)
  ground : ∀ (c : k) (h : algebraMap k Ω c ∈ S), absVal (π ⟨_, h⟩ - algebraMap k Ω c) ≤ η

namespace IsBallPoint

variable {S T : Subring (HahnSeries ℝ κ)} {r : ℕ} {z : Fin r → (HahnSeries ℝ κ)} {η η' : ℝ≥0} {π : S →+* (HahnSeries ℝ κ)}

/-- A ball point keeps elements of absolute value `1` at absolute value `1`. -/
theorem absVal_map_of_absVal_eq_one (hπ : IsBallPoint k S z η π) {f : S}
    (hf : absVal (f : Ω) = 1) : absVal (π f) = 1 :=
  (Valuation.map_eq_of_sub_lt _ (by rw [hf]; exact hπ.near f)).trans hf

/-- A ball point keeps the closed unit ball. -/
theorem absVal_map_le_one (hπ : IsBallPoint k S z η π) {f : S} (hf : absVal (f : Ω) ≤ 1) :
    absVal (π f) ≤ 1 := by
  rw [← sub_add_cancel (π f) (f : Ω)]
  exact Valuation.map_add_le _ (hπ.near f).le hf

/-- A ball point keeps the open unit ball. -/
theorem absVal_map_lt_one (hπ : IsBallPoint k S z η π) {f : S} (hf : absVal (f : Ω) < 1) :
    absVal (π f) < 1 := by
  rw [← sub_add_cancel (π f) (f : Ω)]
  exact Valuation.map_add_lt _ (hπ.near f) hf

/-- A ball point keeps the absolute value of each coordinate in its domain. -/
theorem absVal_map_coord (hπ : IsBallPoint k S z η π) (i : Fin r) (h : z i ∈ S) :
    absVal (π ⟨z i, h⟩) = absVal (z i) :=
  Valuation.map_eq_of_sub_lt _ (hπ.coord i h)

/-- A ball point keeps the absolute value of a product of coordinates. -/
theorem absVal_map_prod_coord (hπ : IsBallPoint k S z η π) (hz : ∀ i, z i ∈ S) (n : Fin r → ℕ) :
    absVal (π (∏ i, (⟨z i, hz i⟩ : S) ^ n i)) = ∏ i, absVal (z i) ^ n i := by
  simp only [map_prod, map_pow, hπ.absVal_map_coord]

/-- The restriction of a ball point to a smaller subring is a ball point. -/
theorem comp_inclusion (hπ : IsBallPoint k S z η π) (hTS : T ≤ S) :
    IsBallPoint k T z η (π.comp (Subring.inclusion hTS)) where
  near f := hπ.near (Subring.inclusion hTS f)
  coord i h := hπ.coord i (hTS h)
  ground c h := hπ.ground c (hTS h)

/-- A ball point with bound `η` on `k` has every larger bound. -/
theorem mono (hπ : IsBallPoint k S z η π) (h : η ≤ η') : IsBallPoint k S z η' π where
  near := hπ.near
  coord := hπ.coord
  ground c hc := (hπ.ground c hc).trans h

/-- The inclusion of a subring `S` is a ball point with every bound on `k`, when the coordinates are nonzero: it moves nothing. -/
theorem subtype (S : Subring Ω) (hz : ∀ i, z i ≠ 0) (η : ℝ≥0) : IsBallPoint k S z η S.subtype where
  near f := by simp
  coord i _ := by
    rw [Subring.coe_subtype, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hz i))
  ground c _ := by simp

/-- A `k`-algebra hom `Q` of a subalgebra `A` with `|Q f - f| ≤ ε < 1` on `A` and `ε < |z_i|` is a ball point with bound `0` on `k`. -/
theorem ofAlgHom {A : Subalgebra k Ω} (Q : A →ₐ[k] Ω) {ε : ℝ≥0} (hε : ε < 1)
    (hQ : ∀ f : A, absVal (Q f - (f : Ω)) ≤ ε) (hz : ∀ i, ε < absVal (z i)) :
    IsBallPoint k A.toSubring z 0 (Q.toRingHom : A →+* Ω) where
  near f := (hQ f).trans_lt hε
  coord i h := (hQ ⟨z i, h⟩).trans_lt (hz i)
  ground c _ := by
    change absVal (Q (algebraMap k A c) - algebraMap k Ω c) ≤ 0
    rw [AlgHom.commutes, sub_self, map_zero]

/-- **Monomials.** A ball point of a ring `S` that contains the ring `R` of a regular local chart keeps the absolute value of every monomial `μ = e z^m` of the chart. The unit `e` has `|e| = 1` since `e, e⁻¹ ∈ R` and `|R| ≤ 1` for the affine model of the chart. -/
theorem absVal_map_of_isMonomial {L : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (hRS : C.ring.toSubring ≤ S) {π : S →+* Ω}
    (hπ : IsBallPoint k S C.z η π) {μ : S} (hμ : IsMonomial C μ) :
    absVal (π μ) = absVal (μ : Ω) := by
  obtain ⟨e, ⟨he, he0, hei⟩, m, hμe⟩ := hμ
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 hf
  have he1 : absVal e = 1 := by
    refine le_antisymm (hR e he) ?_
    calc (1 : ℝ≥0) = absVal e * absVal e⁻¹ := by rw [← map_mul, mul_inv_cancel₀ he0, map_one]
      _ ≤ absVal e * 1 := by gcongr; exact hR _ hei
      _ = absVal e := mul_one _
  have hz : ∀ i, C.z i ∈ S := fun i => hRS (hC.z_mem i)
  have hzpow : ∀ i, C.z i ^ m i * C.z i ^ (-m i).toNat = C.z i ^ (m i).toNat := fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC.z_ne_zero i)]
    congr 1
    omega
  have key : (μ : Ω) * ∏ i, C.z i ^ (-m i).toNat = e * ∏ i, C.z i ^ (m i).toNat := by
    rw [hμe, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [hzpow]
  have hkeyS : μ * ∏ i, (⟨C.z i, hz i⟩ : S) ^ (-m i).toNat =
      ⟨e, hRS he⟩ * ∏ i, (⟨C.z i, hz i⟩ : S) ^ (m i).toNat := Subtype.ext (by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    exact key)
  have h1 := congrArg (fun x => absVal (π x)) hkeyS
  simp only [map_mul] at h1
  rw [hπ.absVal_map_prod_coord hz, hπ.absVal_map_prod_coord hz,
    hπ.absVal_map_of_absVal_eq_one (f := ⟨e, hRS he⟩) he1, ← he1] at h1
  have h2 := congrArg absVal key
  simp only [map_mul, map_prod, map_pow] at h2
  have h0 : ∏ i, absVal (C.z i) ^ (-m i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hC.z_ne_zero i))
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

/-- **Division by a monomial.** If `μ` is a monomial of a regular local chart and `m / μ ∈ R`, then a ball point of a ring `S ⊇ R` has `|π m| ≤ |μ|`. -/
theorem absVal_map_le_of_div_mem {L : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (hRS : C.ring.toSubring ≤ S) {π : S →+* Ω}
    (hπ : IsBallPoint k S C.z η π) {m μ : S} (hμ : IsMonomial C μ)
    (hmμ : (m : Ω) / μ ∈ C.ring) : absVal (π m) ≤ absVal (μ : Ω) := by
  have hμ0 : (μ : Ω) ≠ 0 := by
    obtain ⟨e, ⟨-, he0, -⟩, n, h⟩ := hμ
    rw [h]
    exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.z_ne_zero i))
  have hm : m = ⟨_, hRS hmμ⟩ * μ := Subtype.ext (by
    rw [MulMemClass.coe_mul]
    exact (div_mul_cancel₀ _ hμ0).symm)
  rw [hm, map_mul, map_mul, hπ.absVal_map_of_isMonomial hC hRS hμ]
  exact mul_le_of_le_one_left zero_le
    (hπ.absVal_map_le_one (absVal_le_one_of_mem_localRing hC.model.2.2.2 hmμ))

end IsBallPoint

section LocalRing

variable {A : Subalgebra k (HahnSeries ℝ κ)} {r : ℕ} {z : Fin r → (HahnSeries ℝ κ)} {η : ℝ≥0}

/-- The model `A` lies in its local ring, as subrings. -/
theorem toSubring_le_localRing (A : Subalgebra k Ω) : A.toSubring ≤ (localRing A).toSubring :=
  fun _ hx => mem_localRing_of_mem hx

/-- An element of `R_A` as a quotient `a / s` with `a, s ∈ A` and `|s| = 1`, as subrings. -/
theorem exists_localRing_toSubring_rep (f : (localRing A).toSubring) :
    ∃ p : A.toSubring × A.toSubring, absVal (p.2 : Ω) = 1 ∧ (f : Ω) = p.1 / p.2 := by
  obtain ⟨a, ha, s, hs, hs1, hf⟩ := f.2
  exact ⟨(⟨a, ha⟩, ⟨s, hs⟩), hs1, hf⟩

/-- `π₀ a / π₀ s` depends only on `a / s`, when `π₀ s ≠ 0` for `|s| = 1`. -/
theorem ringHom_map_div_map_eq (π₀ : A.toSubring →+* Ω)
    (h : ∀ s : A.toSubring, absVal (s : Ω) = 1 → π₀ s ≠ 0) {p q : A.toSubring × A.toSubring}
    (hp : absVal (p.2 : Ω) = 1) (hq : absVal (q.2 : Ω) = 1)
    (hpq : (p.1 : Ω) / p.2 = (q.1 : Ω) / q.2) : π₀ p.1 / π₀ p.2 = π₀ q.1 / π₀ q.2 := by
  have hp0 : (p.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hp
  have hq0 : (q.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hq
  have e : p.1 * q.2 = q.1 * p.2 := Subtype.ext (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact (div_eq_div_iff hp0 hq0).1 hpq)
  rw [div_eq_div_iff (h _ hp) (h _ hq), ← map_mul, ← map_mul, e]

/-- The extension `a / s ↦ π₀ a / π₀ s` of a ring hom `π₀` of `A` to `R_A`, when `π₀ s ≠ 0` for `|s| = 1`. -/
noncomputable def localRingExtHom (π₀ : A.toSubring →+* Ω)
    (h : ∀ s : A.toSubring, absVal (s : Ω) = 1 → π₀ s ≠ 0) :
    (localRing A).toSubring →+* Ω where
  toFun f := π₀ (exists_localRing_toSubring_rep f).choose.1 /
    π₀ (exists_localRing_toSubring_rep f).choose.2
  map_one' := by
    refine (ringHom_map_div_map_eq π₀ h (exists_localRing_toSubring_rep 1).choose_spec.1
      (q := (1, 1)) (by simp) ?_).trans (by simp)
    rw [← (exists_localRing_toSubring_rep 1).choose_spec.2]
    simp
  map_mul' f g := by
    have hp := (exists_localRing_toSubring_rep f).choose_spec
    have hq := (exists_localRing_toSubring_rep g).choose_spec
    have hfg := (exists_localRing_toSubring_rep (f * g)).choose_spec
    set p := (exists_localRing_toSubring_rep f).choose
    set q := (exists_localRing_toSubring_rep g).choose
    rw [ringHom_map_div_map_eq π₀ h hfg.1 (q := (p.1 * q.1, p.2 * q.2))
      (by rw [MulMemClass.coe_mul, map_mul, hp.1, hq.1, one_mul]) (by
        rw [← hfg.2, MulMemClass.coe_mul, hp.2, hq.2, MulMemClass.coe_mul, MulMemClass.coe_mul,
          div_mul_div_comm])]
    simp only [map_mul]
    exact (div_mul_div_comm _ _ _ _).symm
  map_zero' := by
    refine (ringHom_map_div_map_eq π₀ h (exists_localRing_toSubring_rep 0).choose_spec.1
      (q := (0, 1)) (by simp) ?_).trans (by simp)
    rw [← (exists_localRing_toSubring_rep 0).choose_spec.2]
    simp
  map_add' f g := by
    have hp := (exists_localRing_toSubring_rep f).choose_spec
    have hq := (exists_localRing_toSubring_rep g).choose_spec
    have hfg := (exists_localRing_toSubring_rep (f + g)).choose_spec
    set p := (exists_localRing_toSubring_rep f).choose
    set q := (exists_localRing_toSubring_rep g).choose
    have hp0 : (p.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hp
    have hq0 : (q.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hq
    rw [ringHom_map_div_map_eq π₀ h hfg.1 (q := (p.1 * q.2 + p.2 * q.1, p.2 * q.2))
      (by rw [MulMemClass.coe_mul, map_mul, hp.1, hq.1, one_mul]) (by
        rw [← hfg.2, AddMemClass.coe_add, hp.2, hq.2, div_add_div _ _ hp0 hq0]
        simp only [AddMemClass.coe_add, MulMemClass.coe_mul])]
    simp only [map_add, map_mul]
    rw [div_add_div _ _ (h _ hp.1) (h _ hq.1)]

theorem localRingExtHom_apply (π₀ : A.toSubring →+* Ω)
    (h : ∀ s : A.toSubring, absVal (s : Ω) = 1 → π₀ s ≠ 0) (f : (localRing A).toSubring)
    {p : A.toSubring × A.toSubring} (hp : absVal (p.2 : Ω) = 1) (hf : (f : Ω) = p.1 / p.2) :
    localRingExtHom π₀ h f = π₀ p.1 / π₀ p.2 :=
  ringHom_map_div_map_eq π₀ h (exists_localRing_toSubring_rep f).choose_spec.1 hp
    ((exists_localRing_toSubring_rep f).choose_spec.2.symm.trans hf)

/-- **Extension to the local ring.** Let `|A| ≤ 1` and let the coordinates `z_i` lie in `A`. A ball point `π₀` of `A` extends uniquely to a ball point `π` of `R_A` with the same bound on `k`. -/
theorem existsUnique_localRing_ballPoint (hA : ∀ a ∈ A, absVal a ≤ 1) (hz : ∀ i, z i ∈ A)
    {π₀ : A.toSubring →+* Ω} (hπ₀ : IsBallPoint k A.toSubring z η π₀) :
    ∃! π : (localRing A).toSubring →+* Ω, IsBallPoint k (localRing A).toSubring z η π ∧
      π.comp (Subring.inclusion (toSubring_le_localRing A)) = π₀ := by
  have hne : ∀ s : A.toSubring, absVal (s : Ω) = 1 → π₀ s ≠ 0 := fun s hs h0 => by
    have := hπ₀.absVal_map_of_absVal_eq_one hs
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hcomp : (localRingExtHom π₀ hne).comp (Subring.inclusion (toSubring_le_localRing A)) = π₀ :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, localRingExtHom_apply π₀ hne _ (p := (a, 1)) (by simp) (by simp),
        map_one, div_one]
  have hmem : ∀ (f : (localRing A).toSubring) (h : (f : Ω) ∈ A),
      localRingExtHom π₀ hne f = π₀ ⟨f, h⟩ := fun f h => RingHom.congr_fun hcomp ⟨f, h⟩
  refine ⟨localRingExtHom π₀ hne, ⟨⟨fun f => ?_, fun i _ => ?_, fun c _ => ?_⟩, hcomp⟩, ?_⟩
  · obtain ⟨p, hp1, hf⟩ := exists_localRing_toSubring_rep f
    have hps := hπ₀.absVal_map_of_absVal_eq_one hp1
    have hp0 : π₀ p.2 ≠ 0 := hne _ hp1
    have hs0 : (p.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hp1
    have key : π₀ p.1 / π₀ p.2 - f = ((π₀ p.1 - p.1) + f * (p.2 - π₀ p.2)) / π₀ p.2 := by
      rw [hf]
      field_simp
      ring
    rw [localRingExtHom_apply π₀ hne f hp1 hf, key, map_div₀, hps, div_one]
    refine Valuation.map_add_lt _ (hπ₀.near _) ?_
    rw [map_mul, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hA f.2)).trans_lt
      (hπ₀.near _)
  · rw [hmem _ (hz i)]
    exact hπ₀.coord i (hz i)
  · rw [hmem _ (A.algebraMap_mem c)]
    exact hπ₀.ground c _
  · rintro π ⟨-, hπ⟩
    refine RingHom.ext fun f => ?_
    obtain ⟨p, hp1, hf⟩ := exists_localRing_toSubring_rep f
    have hs0 : (p.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hp1
    rw [localRingExtHom_apply π₀ hne f hp1 hf, eq_div_iff (hne _ hp1), ← hπ,
      RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    congr 1
    exact Subtype.ext (by
      rw [MulMemClass.coe_mul, Subring.coe_inclusion, Subring.coe_inclusion, hf,
        div_mul_cancel₀ _ hs0])

/-- **Extension to the ring of a chart.** For a regular local chart `C` whose coordinates lie in the model `A` (a regular local chart only gives them in `R = R_A`), a ball point of `A` extends uniquely to a ball point of `R` with the same bound on `k`. -/
theorem IsRegularLocalChart.existsUnique_ballPoint {L : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (hz : ∀ i, C.z i ∈ C.model)
    {π₀ : C.model.toSubring →+* Ω} (hπ₀ : IsBallPoint k C.model.toSubring C.z η π₀) :
    ∃! π : C.ring.toSubring →+* Ω, IsBallPoint k C.ring.toSubring C.z η π ∧
      π.comp (Subring.inclusion (toSubring_le_localRing C.model)) = π₀ :=
  existsUnique_localRing_ballPoint hC.model.2.2.2 hz hπ₀

end LocalRing

end Singularity.Charts
