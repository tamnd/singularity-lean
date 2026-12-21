/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LevelChain
import Singularity.Charts.Tower.MovedPt
import Singularity.Charts.Tower.PushAxioms

/-!
# Level data and level moves over a chart

A level chain over the monomial chart `C₁` carries level data when each step `D m → D (m + 1)`
has lifts of the pushed action `P.Θ`, of its inverse and of the extra letters `ℓA`, and the flows
of the isometric families map the ring of `D m` into `H(D (m + 1), a)` and its coordinates to
unit multiples. A point `π` of the product chart of `C₁` is moved at its working level
`w = topLev 7 π - 1`: if `π` lies on level `w + 1`, the move is the moved point (or the flow
point) of `D w` at the lift of `π` to `D (w + 1)`, read on `C₁`; otherwise `π` stays.

## Main definitions

* `Tower.flowPt`: the point `f ↦ π' (flow f)` of the product chart of `C`, with `π'` extended.
* `Tower.LevelData`: a level chain over `C₁` with lifts of the letters and flows at each step.
* `Tower.LevelData.moveAt`, `.mΘ`, `.mA`, `.mφ`: the level moves.

## Main results

* `Tower.isCentredPt_flowPt`, `Tower.flowPt_aPt`: the flow point is centred and is `π'` on `a`.
* `Tower.LevelData.moveAt_lev`, `Tower.LevelData.moveAt_aPt`, `Tower.LevelData.mφ_lev`,
  `Tower.LevelData.mφ_aPt`: a move maps level `m + 1` into level `m` and keeps the values at `a`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Monomialization Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-! ### The flow point -/

section Flow

variable {C C' : Chart k κ}

/-- The ring map `f ↦ π' (flow f)` of the product chart of `C`, with `π'` extended to
`H(C', a)`. -/
noncomputable def flowHom (Φ : Bridge.IsometricFamily K a) (b : Bool)
    (hg : ∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a) (π' : ChartPt C' a) :
    (productChart C a).ring →+* Ω :=
  (extendToHensel π').comp ((((Φ.flow b : Ω ≃+* Ω) : Ω →+* Ω).comp
    ((productChart C a).ring.val : (productChart C a).ring →+* Ω)).codRestrict
      (chartHenselSubring C' a) fun f => flow_mem_chartHenselSubring Φ b hg f.2)

open Classical in
/-- `f ↦ ext π' (flow b f)` on the product chart of `C`, when it fixes `k`; else the inclusion. -/
noncomputable def flowPt (Φ : Bridge.IsometricFamily K a) (b : Bool)
    (hg : ∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a) (π' : ChartPt C' a) : ChartPt C a :=
  if h : ∀ c : k, flowHom Φ b hg π' (algebraMap k _ c) = algebraMap k Ω c then
    { flowHom Φ b hg π' with commutes' := h }
  else (productChart C a).ring.val

variable {Φ : Bridge.IsometricFamily K a} {b : Bool}
  {hg : ∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a} {π' : ChartPt C' a}

theorem flowHom_algebraMap (hβ : ∀ f, extendToHensel π' (inclHens C' a f) = π' f) (c : k) :
    flowHom Φ b hg π' (algebraMap k _ c) = algebraMap k Ω c := by
  have hk : Φ.flow b (algebraMap k Ω c) = algebraMap k Ω c := by
    cases b
    · exact Φ.g.symm_apply_eq.2 (Φ.fixesGround c).symm
    · exact Φ.fixesGround c
  have e : (⟨Φ.flow b (algebraMap k Ω c), flow_mem_chartHenselSubring Φ b hg
      (algebraMap k (productChart C a).ring c).2⟩ : chartHenselSubring C' a) =
      inclHens C' a (algebraMap k _ c) := Subtype.ext hk
  exact (congrArg (extendToHensel π') e).trans ((hβ _).trans (π'.commutes c))

theorem flowPt_apply (hC' : IsRegularLocalChart K C') (ha : IsGaussTuple K a fun _ => 1)
    (hπ' : IsCentredPt (ptTuple hC' a) π') (f : (productChart C a).ring) :
    flowPt Φ b hg π' f =
      extendToHensel π' ⟨Φ.flow b f, flow_mem_chartHenselSubring Φ b hg f.2⟩ := by
  have hβ := extendToHensel_spec
    (IsCentredPt.existsUnique_extend_chartHensel hC' ha (fun i => (ha.absVal_eq i).le) hπ').exists
  rw [flowPt, dite_eq_left (flowHom_algebraMap hβ.2)]
  rfl

theorem flowPt_aPt (hC' : IsRegularLocalChart K C') (ha : IsGaussTuple K a fun _ => 1)
    (hπ' : IsCentredPt (ptTuple hC' a) π') (j : Fin N) :
    flowPt Φ b hg π' (aPt C a j) = π' (aPt C' a j) := by
  have hβ := extendToHensel_spec
    (IsCentredPt.existsUnique_extend_chartHensel hC' ha (fun i => (ha.absVal_eq i).le) hπ').exists
  rw [flowPt_apply hC' ha hπ']
  exact (congrArg (extendToHensel π') (Subtype.ext (Φ.flow_param b j))).trans (hβ.2 _)

/-- **The flow point is centred.** A local contraction is at most `1` and keeps `< 1`, the flow
is an isometry and fixes `a`, and it multiplies each coordinate of `C` by a unit of `H(C', a)`. -/
theorem isCentredPt_flowPt (hC : IsRegularLocalChart K C) (hC' : IsRegularLocalChart K C')
    (hd : C'.Dominates C) (ha : IsGaussTuple K a fun _ => 1)
    (hπ' : IsCentredPt (ptTuple hC' a) π')
    (hu : ∀ i, ∃ u ∈ chartHensel C' a, u⁻¹ ∈ chartHensel C' a ∧ Φ.flow b (C.z i) = C.z i * u) :
    IsCentredPt (ptTuple hC a) (flowPt Φ b hg π') := by
  obtain ⟨hβ1, hβ2⟩ := extendToHensel_spec
    (IsCentredPt.existsUnique_extend_chartHensel hC' ha (fun i => (ha.absVal_eq i).le) hπ').exists
  have e := flowPt_apply (Φ := Φ) (b := b) (hg := hg) hC' ha hπ'
  refine ⟨fun f _ => by rw [e]; exact hβ1.1 _,
    fun f hf => by rw [e]; exact hβ1.2 _ ((Φ.isIsometric_flow b f).trans_lt hf), ?_⟩
  rintro (i | j)
  · obtain ⟨u, hu1, hu2, hfz⟩ := hu i
    have hz : C.z i ∈ C'.ring := hd.ring_le (hC.z_mem i)
    have hzπ : absVal (extendToHensel π' (inclHens C' a ⟨C.z i, ring_le_productChart hz⟩)) =
        absVal (C.z i) :=
      (congrArg absVal (hβ2 _)).trans (IsCentredPt.absVal_map_of_isMonomial hC' hπ' hz (hd.2 i))
    have hx : (⟨Φ.flow b (ptTuple hC a (Sum.inl i) : Ω), flow_mem_chartHenselSubring Φ b hg
        (ptTuple hC a (Sum.inl i)).2⟩ : chartHenselSubring C' a) =
        inclHens C' a ⟨C.z i, ring_le_productChart hz⟩ * ⟨u, hu1⟩ := Subtype.ext hfz
    rw [e, hx, map_mul, Valuation.map_mul, hzπ, coe_ptTuple_inl]
    by_cases hz0 : C.z i = 0
    · rw [hz0, Valuation.map_zero, zero_mul]
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hz0 ((Φ.flow b).injective (by rw [hfz, mul_zero, map_zero]))
    have h1 : extendToHensel π' ⟨u, hu1⟩ * extendToHensel π' ⟨u⁻¹, hu2⟩ = 1 := by
      rw [← map_mul, ← map_one (extendToHensel π')]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ hu0))
    have hσ : absVal (extendToHensel π' ⟨u, hu1⟩) = 1 := by
      refine le_antisymm (hβ1.1 _) ?_
      calc (1 : ℝ≥0) = absVal (extendToHensel π' ⟨u, hu1⟩) *
            absVal (extendToHensel π' ⟨u⁻¹, hu2⟩) := by rw [← Valuation.map_mul, h1, map_one]
        _ ≤ absVal (extendToHensel π' ⟨u, hu1⟩) := mul_le_of_le_one_right' (hβ1.1 _)
    rw [hσ, mul_one]
  · rw [ptTuple_inr, flowPt_aPt hC' ha hπ' j]
    exact hπ'.2.2 (Sum.inr j)

end Flow

/-! ### Level data -/

/-- A chain over `C₁` with, at each step `D m → D (m + 1)`, lifts `T m b` of `P.Θ` (`b`) or
`P.Θi` along `ν m`, lifts `TA m i` of `ℓA i` along `νA m`, and flows that map the ring of `D m`
into `H(D (m + 1), a)` and its coordinates to unit multiples. -/
structure LevelData (p : ℕ) (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {n : ℕ} (FF : Fin n → Bridge.IsometricFamily K a)
    (P : PushAxioms p K a FF) (C₁ : Chart k κ) {nA : ℕ}
    (ℓA : Fin nA → HenselianPointAction K 1) extends LevelChain K C₁ where
  /-- The lift parameters of the pushed action. -/
  ν : ∀ m, chartSub K (D (m + 1))
  /-- The lifts of `P.Θ` (`true`) and `P.Θi` (`false`) from `D m` to `D (m + 1)`. -/
  T : ∀ m, Bool → (MvPolynomial (Fin P.e) (chartSub K (D (m + 1))) →+* HahnSeries ℝ κ) →
    chartSub K (D m) →+* HahnSeries ℝ κ
  hT : ∀ m b, IsActionLift K (if b then P.Θ else P.Θi) (D m) (D (m + 1)) (ν m) (T m b)
  /-- The lift parameters of the extra letters. -/
  νA : ∀ m, chartSub K (D (m + 1))
  /-- The lifts of the extra letters from `D m` to `D (m + 1)`. -/
  TA : ∀ m, Fin nA → (MvPolynomial (Fin 1) (chartSub K (D (m + 1))) →+* HahnSeries ℝ κ) →
    chartSub K (D m) →+* HahnSeries ℝ κ
  hTA : ∀ m i, IsActionLift K (ℓA i) (D m) (D (m + 1)) (νA m) (TA m i)
  g_step : ∀ m t b, ∀ f ∈ (D m).ring, (FF t).flow b f ∈ chartHensel (D (m + 1)) a
  u_step : ∀ m t b i, ∃ u ∈ chartHensel (D (m + 1)) a, u⁻¹ ∈ chartHensel (D (m + 1)) a ∧
    (FF t).flow b ((D m).z i) = (D m).z i * u

namespace LevelData

variable {p : ℕ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {C₁ : Chart k κ} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  (L : LevelData p K a FF P C₁ ℓA)

/-- The working level of a point: one below its highest level up to `7`. -/
noncomputable abbrev wl (π : ChartPt C₁ a) : ℕ := L.topLev a 7 π - 1

theorem mem_lev_wl {m : ℕ} (hm : m + 1 ≤ 7) {π : ChartPt C₁ a} (h : π ∈ L.Lev a (m + 1)) :
    π ∈ L.Lev a (L.wl π + 1) ∧ m ≤ L.wl π ∧ L.wl π < 7 := by
  have h1 := L.le_topLev a hm h
  have h2 := L.topLev_le a 7 π
  have e : L.topLev a 7 π - 1 + 1 = L.topLev a 7 π := by omega
  refine ⟨?_, show m ≤ L.topLev a 7 π - 1 by omega, show L.topLev a 7 π - 1 < 7 by omega⟩
  show π ∈ L.Lev a (L.topLev a 7 π - 1 + 1)
  rw [e]
  exact L.mem_lev_topLev a hm h

open Classical in
/-- The move along lifts `T m` of one letter along `ν m` (`e` parameters). -/
noncomputable def moveAt (ha : IsGaussTuple K a fun _ => 1) {e : ℕ}
    (T : ∀ m, (MvPolynomial (Fin e) (chartSub K (L.D (m + 1))) →+* Ω) → chartSub K (L.D m) →+* Ω)
    (ν : ∀ m, chartSub K (L.D (m + 1))) (s : Fin e → Ω) (π : ChartPt C₁ a) : ChartPt C₁ a :=
  if h : π ∈ L.Lev a (L.wl π + 1) then
    restrictChartPt (movedPt (L.mono (L.wl π)).toIsRegularLocalChart ha (T (L.wl π))
      (ν (L.wl π)) (L.lift a h) s) (L.dom (L.wl π)).ring_le
  else π

/-- The move of the pushed action (`b`) or its inverse at the parameter `s`. -/
noncomputable def mΘ (ha : IsGaussTuple K a fun _ => 1) (b : Bool) (s : Fin P.e → Ω) :
    ChartPt C₁ a → ChartPt C₁ a :=
  L.moveAt ha (fun m => L.T m b) L.ν s

/-- The move of the extra letter `ℓA i` at the parameter `c`. -/
noncomputable def mA (ha : IsGaussTuple K a fun _ => 1) (i : Fin nA) (c : Ω) :
    ChartPt C₁ a → ChartPt C₁ a :=
  L.moveAt ha (fun m => L.TA m i) L.νA fun _ => c

open Classical in
/-- The move of the flow of the family `t` in the direction `b`. -/
noncomputable def mφ (t : Fin n) (b : Bool) (π : ChartPt C₁ a) : ChartPt C₁ a :=
  if h : π ∈ L.Lev a (L.wl π + 1) then
    restrictChartPt (flowPt (FF t) b (L.g_step (L.wl π) t b) (L.lift a h))
      (L.dom (L.wl π)).ring_le
  else π

/-! ### Level and coordinate -/

section Move

variable {ha : IsGaussTuple K a fun _ => 1} {e : ℕ} {ℓ : HenselianPointAction K e}
  {T : ∀ m, (MvPolynomial (Fin e) (chartSub K (L.D (m + 1))) →+* HahnSeries ℝ κ) →
    chartSub K (L.D m) →+* HahnSeries ℝ κ}
  {ν : ∀ m, chartSub K (L.D (m + 1))} {s : Fin e → HahnSeries ℝ κ} {m : ℕ} {π : ChartPt C₁ a}

theorem moveAt_mem_lev (hT : ∀ m, IsActionLift K ℓ (L.D m) (L.D (m + 1)) (ν m) (T m))
    (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((ν m : K) : Ω) ≤ 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) : L.moveAt ha T ν s π ∈ L.Lev a (L.wl π) := by
  obtain ⟨h', -, hw⟩ := L.mem_lev_wl hm h
  rw [moveAt, dite_eq_left h']
  exact ⟨_, isCentredPt_movedPt _ (L.mono _).toIsRegularLocalChart ha (hT _)
    (L.isCentredPt_lift a h') (hs _ hw), rfl⟩

theorem moveAt_lev (hT : ∀ m, IsActionLift K ℓ (L.D m) (L.D (m + 1)) (ν m) (T m))
    (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((ν m : K) : Ω) ≤ 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) : L.moveAt ha T ν s π ∈ L.Lev a m :=
  L.lev_anti a (L.mem_lev_wl hm h).2.1 (L.moveAt_mem_lev hT hs hm h)

theorem moveAt_aPt (hT : ∀ m, IsActionLift K ℓ (L.D m) (L.D (m + 1)) (ν m) (T m))
    (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((ν m : K) : Ω) ≤ 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) (j : Fin N) :
    L.moveAt ha T ν s π (aPt C₁ a j) = π (aPt C₁ a j) := by
  obtain ⟨h', -, hw⟩ := L.mem_lev_wl hm h
  calc L.moveAt ha T ν s π (aPt C₁ a j)
      = movedPt (L.mono (L.wl π)).toIsRegularLocalChart ha (T (L.wl π)) (ν (L.wl π))
          (L.lift a h') s (aPt (L.D (L.wl π)) a j) := by rw [moveAt, dite_eq_left h']; rfl
    _ = L.lift a h' (aPt (L.D (L.wl π + 1)) a j) :=
      movedPt_aPt _ (L.mono _).toIsRegularLocalChart ha (hT _) (L.isCentredPt_lift a h')
        (hs _ hw) j
    _ = π (aPt C₁ a j) := DFunLike.congr_fun (L.restrict_lift a h') (aPt C₁ a j)

theorem mφ_mem_lev (ha : IsGaussTuple K a fun _ => 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) (t : Fin n) (b : Bool) : L.mφ t b π ∈ L.Lev a (L.wl π) := by
  obtain ⟨h', -, -⟩ := L.mem_lev_wl hm h
  rw [mφ, dite_eq_left h']
  exact ⟨_, isCentredPt_flowPt (L.mono _).toIsRegularLocalChart
    (L.mono _).toIsRegularLocalChart (L.dom_succ _) ha (L.isCentredPt_lift a h')
    (L.u_step _ t b), rfl⟩

theorem mφ_lev (ha : IsGaussTuple K a fun _ => 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) (t : Fin n) (b : Bool) : L.mφ t b π ∈ L.Lev a m :=
  L.lev_anti a (L.mem_lev_wl hm h).2.1 (L.mφ_mem_lev ha hm h t b)

theorem mφ_aPt (ha : IsGaussTuple K a fun _ => 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) (t : Fin n) (b : Bool) (j : Fin N) :
    L.mφ t b π (aPt C₁ a j) = π (aPt C₁ a j) := by
  obtain ⟨h', -, -⟩ := L.mem_lev_wl hm h
  calc L.mφ t b π (aPt C₁ a j)
      = flowPt (FF t) b (L.g_step (L.wl π) t b) (L.lift a h') (aPt (L.D (L.wl π)) a j) := by
        rw [mφ, dite_eq_left h']; rfl
    _ = L.lift a h' (aPt (L.D (L.wl π + 1)) a j) :=
      flowPt_aPt (L.mono _).toIsRegularLocalChart ha (L.isCentredPt_lift a h') j
    _ = π (aPt C₁ a j) := DFunLike.congr_fun (L.restrict_lift a h') (aPt C₁ a j)

end Move

variable {ha : IsGaussTuple K a fun _ => 1} {s : Fin P.e → HahnSeries ℝ κ} {m : ℕ}
  {π : ChartPt C₁ a}

theorem mΘ_lev (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((L.ν m : K) : Ω) ≤ 1)
    (hm : m + 1 ≤ 7) (h : π ∈ L.Lev a (m + 1)) (b : Bool) : L.mΘ ha b s π ∈ L.Lev a m :=
  L.moveAt_lev (fun m => L.hT m b) hs hm h

theorem mΘ_aPt (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((L.ν m : K) : Ω) ≤ 1)
    (hm : m + 1 ≤ 7) (h : π ∈ L.Lev a (m + 1)) (b : Bool) (j : Fin N) :
    L.mΘ ha b s π (aPt C₁ a j) = π (aPt C₁ a j) :=
  L.moveAt_aPt (fun m => L.hT m b) hs hm h j

theorem mA_lev {c : Ω} (hc : ∀ m < 7, absVal c * absVal ((L.νA m : K) : Ω) ≤ 1)
    (hm : m + 1 ≤ 7) (h : π ∈ L.Lev a (m + 1)) (i : Fin nA) : L.mA ha i c π ∈ L.Lev a m :=
  L.moveAt_lev (fun m => L.hTA m i) (fun m hm _ => hc m hm) hm h

theorem mA_aPt {c : Ω} (hc : ∀ m < 7, absVal c * absVal ((L.νA m : K) : Ω) ≤ 1)
    (hm : m + 1 ≤ 7) (h : π ∈ L.Lev a (m + 1)) (i : Fin nA) (j : Fin N) :
    L.mA ha i c π (aPt C₁ a j) = π (aPt C₁ a j) :=
  L.moveAt_aPt (fun m => L.hTA m i) (fun m hm _ => hc m hm) hm h j

end LevelData

end Singularity.Charts.Tower
