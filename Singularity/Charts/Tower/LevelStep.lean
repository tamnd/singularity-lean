/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LevelChain
import Singularity.Charts.Tower.OverChartEventual
import Singularity.Charts.Tower.TwistCoeff

/-!
# One step of the level data of the tower over a chart

Each step of the level data picks one `ν ∈ K` with `|ν|` close to `1` and a next chart that
carries lifts along `ν` of all the letters, with the flow and twist clauses that hold far enough up.

## Main results

* `Bridge.IsometricFamily.symm`: the inverse of an isometric family.
* `Bridge.IsometricFamily.eventuallyDom_flowStep`: far enough up, both flows map the ring of a
  chart into `H(C', a)` and move each coordinate by a unit of `H(C', a)`.
* `Tower.PushAxioms.isNear_act_zero`, `Tower.PushAxioms.exists_not_pointNear`: the zero and
  not-null clauses of the tower.
* `Tower.exists_levelDataStep`: one step of the level data, with one `ν` for all the letters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Letter Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {C : Chart k κ}

local notation "Ω" => HahnSeries ℝ κ

namespace Bridge.IsometricFamily

/-- The inverse of an isometric family: the automorphism `g⁻¹`, with the same tuple. -/
noncomputable def symm (Φ : IsometricFamily K a) : IsometricFamily K a where
  g := Φ.g.symm
  isIsometric f := by rw [← Φ.isIsometric (Φ.g.symm f), RingEquiv.apply_symm_apply]
  fixesGround c := (RingEquiv.symm_apply_eq _).2 (Φ.fixesGround c).symm
  map_param i := (RingEquiv.symm_apply_eq _).2 (Φ.map_param i).symm
  image_henselization := by
    nth_rw 1 [← Φ.image_henselization]
    simp only [Set.image_image, RingEquiv.symm_apply_apply, Set.image_id']

/-- **The flows far enough up.** Far enough up over `C`, both flows of `Φ` map the ring of `C`
into `H(C', a)` and move each `z_i` by a unit `u` of `H(C', a)`: `eventuallyDom_map_ring` for `Φ`
and `Φ.symm`, and `u⁻¹ = z_i / flow z_i` is in the henselization of `K(a)` with `|u⁻¹| = 1`. -/
theorem eventuallyDom_flowStep (hLM : HasLM K) (ha : IsGaussTuple K a 1)
    (Φ : IsometricFamily K a) (hC : IsMonomialChart K C) :
    EventuallyDom K C fun C' => ∀ b,
      (∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a) ∧
      ∀ i, ∃ u ∈ chartHensel C' a, u⁻¹ ∈ chartHensel C' a ∧ Φ.flow b (C.z i) = C.z i * u := by
  set E := henselizationField (adjoinTuple K a)
  have hzE : ∀ i, C.z i ∈ E := fun i =>
    (le_adjoinTuple K a).trans (le_henselizationField _) (hC.model.localRing_subset (hC.z_mem i))
  have hinv : ∀ b i, EventuallyDom K C fun C' => C.z i / Φ.flow b (C.z i) ∈ chartHensel C' a := by
    intro b i
    refine eventuallyDom_mem_chartHensel hLM hC ha ?_ ?_
    · have h := flow_mem_henselization Φ b (f := C.z i)
        (by rw [← coe_henselizationField]; exact hzE i)
      rw [← coe_henselizationField] at h ⊢
      exact E.div_mem (hzE i) h
    · rw [map_div₀, Φ.isIsometric_flow]
      exact div_le_one_of_le₀ le_rfl zero_le
  have hstep : ∀ b, EventuallyDom K C fun C' =>
      ((∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a) ∧
        ∀ i, Φ.flow b (C.z i) / C.z i ∈ chartHensel C' a) ∧
      ∀ i, C.z i / Φ.flow b (C.z i) ∈ chartHensel C' a := by
    intro b
    refine EventuallyDom.and (HasLM.directed hLM) ?_
      (EventuallyDom.forall_fintype (HasLM.directed hLM) hC (hinv b))
    cases b
    · exact Φ.symm.eventuallyDom_map_ring hLM ha hC
    · exact Φ.eventuallyDom_map_ring hLM ha hC
  refine (EventuallyDom.forall_fintype (HasLM.directed hLM) hC hstep).mono
    fun C' _ h b => ⟨(h b).1.1, fun i => ⟨_, (h b).1.2 i, ?_, ?_⟩⟩
  · rw [inv_div]
    exact (h b).2 i
  · rw [mul_div_assoc', mul_div_cancel_left₀ _ (hC.z_ne_zero i)]

end Bridge.IsometricFamily

namespace Tower

variable {p n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a}

/-- **The action at parameter `0` is near the point**, for `Θ` and `Θi`: with `R = Θi.act Q 0`,
`Θ.act R 0 = Q` and near-additivity at `R` make `Θ.act Q 0` near `Q`; at `R` this gives `Θi`. -/
theorem PushAxioms.isNear_act_zero (P : PushAxioms p K a FF) (Q : K →ₐ[k] Ω) (hQ : IsPt Q) :
    Charts.IsNear K (Q : K →+* Ω) (P.Θ.act Q 0) ∧ Charts.IsNear K (Q : K →+* Ω) (P.Θi.act Q 0) := by
  have h0 : ∀ i, absVal ((0 : Fin P.e → Ω) i) ≤ 1 := fun _ => by simp
  have h1 : ∀ Q : K →ₐ[k] Ω, IsPt Q → Charts.IsNear K (Q : K →+* Ω) (P.Θ.act Q 0) := by
    intro Q hQ
    have h := P.add _ 0 0 (P.Θi.isPt_act hQ h0) h0 h0
    rw [add_zero, (P.inv Q 0 hQ h0).2] at h
    exact h.symm
  have h := h1 _ (P.Θi.isPt_act hQ h0)
  rw [(P.inv Q 0 hQ h0).2] at h
  exact ⟨h1 Q hQ, h.symm⟩

/-- **A parameter that moves the point far**: `P.notNull` at the inclusion of `K`, read as
`¬ PointNear K ϑ` for every `ϑ < 1`. -/
theorem PushAxioms.exists_not_pointNear (P : PushAxioms p K a FF) :
    ∃ s : Fin P.e → Ω, (∀ i, absVal (s i) ≤ 1) ∧ ∀ ϑ : ℝ≥0, ϑ < 1 →
      ¬ PointNear K ϑ (K.val : K →+* Ω) (P.Θ.act K.val s : K →+* Ω) := by
  obtain ⟨s, hs, hn⟩ := P.notNull K.val fun _ => rfl
  exact ⟨s, hs, fun ϑ hϑ h => hn ⟨ϑ, hϑ, h⟩⟩

/-- **One step of the level data.** Given lift thresholds below `1` at every monomial chart
(`hA`) and a property `Q ν` far enough up whenever `x < |ν| < 1`, one `ν` with `x < |ν| < 1` and
one chart `C'` over `C` serve `P.Θ`, `P.Θi` and every `ℓA i`, with the clauses of
`eventuallyDom_flowStep` and of the twist coefficients at `C'`, `ν` and `Φ` adapted, and
`Q ν C'`. -/
theorem exists_levelDataStep (hLM : HasLM K)
    (hval : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < absVal r ∧ absVal r < y)
    (hA : ∀ C : Chart k κ, IsMonomialChart K C → ∀ (e : ℕ) (ℓ : HenselianPointAction K e),
      PreservesSameGraded ℓ → ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < absVal (ν : Ω) →
        absVal (ν : Ω) < 1 → EventuallyDom K C fun C' =>
          IsAdapted C' (ν : Ω) → ∀ hν : ν ∈ chartSub K C', ∃ T, IsActionLift K ℓ C C' ⟨ν, hν⟩ T)
    (ha : IsGaussTuple K a 1) (P : PushAxioms p K a FF) {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction K 1} (hℓA : ∀ i, PreservesSameGraded (ℓA i))
    (hC : IsMonomialChart K C) (Φ : Finset Ω) (hΦ : ∀ φ ∈ Φ, φ ∈ K ∧ φ ≠ 0)
    (x : ℝ≥0) (hx : x < 1) {Q : K → Chart k κ → Prop}
    (hQ : ∀ ν : K, x < absVal (ν : Ω) → absVal (ν : Ω) < 1 → EventuallyDom K C (Q ν)) :
    ∃ (C' : Chart k κ) (ν : K) (hν : ν ∈ chartSub K C')
      (T : Bool → (MvPolynomial (Fin P.e) (chartSub K C') →+* Ω) → chartSub K C →+* Ω)
      (TA : Fin nA → (MvPolynomial (Fin 1) (chartSub K C') →+* Ω) → chartSub K C →+* Ω),
      IsMonomialChart K C' ∧ C'.Dominates C ∧ x < absVal (ν : Ω) ∧ absVal (ν : Ω) < 1 ∧
      IsAdapted C' (ν : Ω) ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
      (∀ b, IsActionLift K (if b then P.Θ else P.Θi) C C' ⟨ν, hν⟩ (T b)) ∧
      (∀ i, IsActionLift K (ℓA i) C C' ⟨ν, hν⟩ (TA i)) ∧
      (∀ t b, ∀ f ∈ C.ring, (FF t).flow b f ∈ chartHensel C' a) ∧
      (∀ t b i, ∃ u ∈ chartHensel C' a, u⁻¹ ∈ chartHensel C' a ∧
        (FF t).flow b (C.z i) = C.z i * u) ∧
      (∀ t i j d, P.c t i j d ∈ (Monomialization.productChart C' a).ring ∧
        (FF t).flow false (P.c t i j d) ∈ chartHensel C' a) ∧
      Q ν C' := by
  classical
  have hdir := HasLM.directed hLM
  choose ϱ hϱ1 hϱ using fun i => hA C hC 1 (ℓA i) (hℓA i)
  set y : ℝ≥0 := max x (Finset.univ.sup ϱ)
  have hy1 : y < 1 := max_lt hx ((Finset.sup_lt_iff zero_lt_one).2 fun i _ => hϱ1 i)
  obtain ⟨C', ν, hν, T, hC', hd, hyν, hν1, hadν, had, hT, hQν, hTA, hR1, hc⟩ :=
    exists_levelStep hLM hval hC (fun b : Bool => if b then P.Θ else P.Θi)
      (fun b => hA C hC P.e (if b then P.Θ else P.Θi) (by cases b; exacts [P.gr.2, P.gr.1]))
      Φ hΦ y hy1 (Q := fun ν C' => Q ν C' ∧
        (IsAdapted C' (ν : Ω) → ∃ hν : ν ∈ chartSub K C', ∀ i, ∃ T, IsActionLift K (ℓA i) C C'
          ⟨ν, hν⟩ T) ∧
        (∀ t b, (∀ f ∈ C.ring, (FF t).flow b f ∈ chartHensel C' a) ∧ ∀ i, ∃ u ∈ chartHensel C' a,
          u⁻¹ ∈ chartHensel C' a ∧ (FF t).flow b (C.z i) = C.z i * u) ∧
        ∀ t i j d, P.c t i j d ∈ (Monomialization.productChart C' a).ring ∧
          (FF t).flow false (P.c t i j d) ∈ chartHensel C' a) fun ν hyν hν1 =>
      EventuallyDom.and hdir (hQ ν (lt_of_le_of_lt (le_max_left _ _) hyν) hν1) <|
        EventuallyDom.and hdir (eventuallyDom_actionLift hLM hC ℓA ν hν1.le fun i =>
          hϱ i ν (lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))
            hyν) hν1) <|
        EventuallyDom.and hdir (EventuallyDom.forall_fintype hdir hC fun t =>
          (FF t).eventuallyDom_flowStep hLM ha hC) <|
        EventuallyDom.forall_fintype hdir hC fun t => EventuallyDom.forall_fintype hdir hC
          fun i => EventuallyDom.forall_fintype hdir hC fun j =>
            EventuallyDom.forall_fintype hdir hC fun d =>
              eventuallyDom_mem_productChart_flow hLM hC ha (FF t) false
                ((P.ψ_bound t).1 i j d).1 ((P.ψ_bound t).1 i j d).2
  obtain ⟨_, hTA⟩ := hTA hadν
  choose TA hTA using hTA
  exact ⟨C', ν, hν, T, TA, hC', hd, lt_of_le_of_lt (le_max_left _ _) hyν, hν1, hadν, had, hT, hTA,
    fun t b => (hR1 t b).1, fun t b i => (hR1 t b).2 i, hc, hQν⟩

end Tower

end Singularity.Charts
