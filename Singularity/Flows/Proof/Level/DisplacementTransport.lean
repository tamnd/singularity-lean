/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.PointTransport

/-!
# Displacements measured by invariant series

This file is step Q5b'2 of Lemma Q of the plan for Statement F (issue #1434). Let `H` be a set of
families of series and `W` an integral family with constant terms `0`, fixed by `H`, such that the
integral series fixed by `H` are the integral series in `W`. The displacement `max_m |W_m(y) -
W_m(x)|` between two points of the open unit polydisc is then the largest move `|f(y) - f(x)|` of an
integral series `f` fixed by `H`. An automorphism of the closed unit polydisc and an isometric
automorphism of the field that conjugate `H` to `H'` transport these moves.

## Main results

* `Singularity.Polydisc.sup_valuation_sub_le_iff`: the displacement measured by `W` between two
  points is at most `ρ` exactly when every integral series fixed by `H` moves by at most `ρ`.
* `Singularity.Polydisc.valueAt_valueAt_of_comp_eq_comp`: the relation `δ' ∘ τ = τ ∘ g(δ)` at
  the points of the open unit polydisc.
* `Singularity.Polydisc.forall_valuation_sub_le_iff_of_comp_eq_comp`: an automorphism `τ` with
  `τ(0) = a` and an isometric automorphism `g` of the field that match `H` with `H'` and `c` with
  `c'` transport the bound on the moves from the pair `(a, c(a))` to the pair `(0, c'(0))`.

## Proof

If `f = g(W)` with integral `g`, then `|f(y) - f(x)| ≤ max_m |W_m(y) - W_m(x)|` since integral
series are `1`-Lipschitz, and conversely every `W_m` is fixed by `H`. For the transport, an integral
series `h` fixed by `H'` gives an integral `f` with `f ∘ τ = g(h)` on the open unit polydisc, and an
integral `f` fixed by `H` gives `g⁻¹(f ∘ τ)`. The relation `δ' ∘ τ = τ ∘ g(δ)` shows that these are
fixed by `H` and `H'`, since integral series with the same values are equal over a large valued
field, and `c(a) = τ(g(c'(0)))` matches the moves.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Displacement through invariants.** Let `W` be integral with constant terms `0`, fixed by
every member of `H`, such that every integral series fixed by `H` is `g(W)` with integral `g`.
Then `max_m |W_m(y) - W_m(x)| ≤ ρ` if and only if `|f(y) - f(x)| ≤ ρ` for every integral series
`f` fixed by `H`. -/
theorem sup_valuation_sub_le_iff (hsc : IsSphericallyComplete w)
    {H : Set (Fin j → MvPowerSeries (Fin j) P)} {W : Fin j → MvPowerSeries (Fin j) P}
    (hWi : ∀ m, HasIntegralCoeffs w (W m)) (hW0 : ∀ m, constantCoeff (W m) = 0)
    (hWH : ∀ m, ∀ δ ∈ H, comp w δ (W m) = W m)
    (hW : ∀ f, HasIntegralCoeffs w f → (∀ δ ∈ H, comp w δ f = f) →
      ∃ g, HasIntegralCoeffs w g ∧ f = subst W g)
    {x y : Fin j → P} (hx : InOpenUnitPolydisc w x) (hy : InOpenUnitPolydisc w y) (ρ : ℝ≥0) :
    (Finset.univ.sup fun m => w (valueAt w y (W m) - valueAt w x (W m))) ≤ ρ ↔
      ∀ f, HasIntegralCoeffs w f → (∀ δ ∈ H, comp w δ f = f) →
        w (valueAt w y f - valueAt w x f) ≤ ρ := by
  refine ⟨fun h f hf hinv => ?_, fun h => Finset.sup_le fun m _ => h (W m) (hWi m) (hWH m)⟩
  obtain ⟨g, hg, rfl⟩ := hW f hf hinv
  have hWo : ∀ {z : Fin j → P}, InOpenUnitPolydisc w z →
      InOpenUnitPolydisc w fun m => valueAt w z (W m) := fun hz =>
    inOpenUnitPolydisc_valueAt hsc hWi (fun m => by rw [hW0 m, map_zero]; exact zero_lt_one) hz
  have hv : ∀ {z : Fin j → P}, InOpenUnitPolydisc w z →
      valueAt w z (subst W g) = valueAt w (fun m => valueAt w z (W m)) g := fun hz =>
    (HasValueAt.subst hsc hWi hW0 hg.isUnitBounded hz (fun m => (hWi m).hasValueAt_valueAt hsc hz)
      (hg.hasValueAt_valueAt hsc (hWo hz))).valueAt_eq
  rw [hv hy, hv hx]
  exact (hg.valuation_valueAt_sub_le hsc (hWo hy) (hWo hx)).trans h

/-- **Pointwise conjugacy.** If `δ' ∘ τ = τ ∘ g(δ)` as families of series, then
`δ'(τ(v)) = τ(g(δ(g⁻¹(v))))` at every point `v` of the open unit polydisc. -/
theorem valueAt_valueAt_of_comp_eq_comp (hsc : IsSphericallyComplete w)
    {τ δ δ' : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ)
    (hδ : IsUnitPolydiscAutomorphism w δ) (hδ' : ∀ m, HasIntegralCoeffs w (δ' m)) {g : P ≃+* P}
    (hg : ∀ x, w (g x) = w x)
    (h : ∀ m, comp w τ (δ' m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m))
    {v : Fin j → P} (hv : InOpenUnitPolydisc w v) (m : Fin j) :
    valueAt w (fun b => valueAt w v (τ b)) (δ' m) =
      valueAt w (fun b => g (valueAt w (fun i => g.symm (v i)) (δ b))) (τ m) := by
  have hτi : ∀ m, HasIntegralCoeffs w (τ m) := hτ.1
  have hδi : ∀ m, HasIntegralCoeffs w (δ m) := hδ.1
  have hgδ := hδ.map (g : P →+* P) hg
  have e1 := valueAt_comp hsc hτ.1 hτ.2.1 (hδ' m).isUnitBounded hv
  have e2 := valueAt_comp hsc hgδ.1 hgδ.2.1 (hτi m).isUnitBounded hv
  rw [h m] at e1
  rw [← e1, e2]
  congr 1
  funext b
  exact (valueAt_map_ringEquiv hsc g hg (hδi b) hv).2

/-- **Transport of displacements.** Let `τ` be an automorphism of the closed unit polydisc with
`τ(0) = a` and `g` an isometric automorphism of a large valued field, matching the families of
`H` with those of `H'` and `c` with `c'` by `δ' ∘ τ = τ ∘ g(δ)`. Every integral series fixed by `H`
moves from `a` to `c(a)` by at most `ρ` if and only if every integral series fixed by `H'` moves
from `0` to `c'(0)` by at most `ρ`. -/
theorem forall_valuation_sub_le_iff_of_comp_eq_comp {k : Type*} [Field k] [Algebra k P]
    (hP : IsLargeValuedField k w) {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) {a : Fin j → P} (hτa : ∀ m, constantCoeff (τ m) = a m)
    {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {H H' : Set (Fin j → MvPowerSeries (Fin j) P)}
    (hH : ∀ δ ∈ H, IsUnitPolydiscAutomorphism w δ)
    (hH' : ∀ δ ∈ H', IsUnitPolydiscAutomorphism w δ)
    (hHH' : ∀ δ' ∈ H, ∃ δ ∈ H', ∀ m,
      comp w τ (δ' m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m))
    (hH'H : ∀ δ ∈ H', ∃ δ' ∈ H, ∀ m,
      comp w τ (δ' m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m))
    {c c' : Fin j → MvPowerSeries (Fin j) P} (hc : IsUnitPolydiscAutomorphism w c)
    (hc' : IsUnitPolydiscAutomorphism w c')
    (hcc' : ∀ m, comp w τ (c m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (c' b)) (τ m))
    (ρ : ℝ≥0) :
    (∀ f, HasIntegralCoeffs w f → (∀ δ ∈ H, comp w δ f = f) →
      w (valueAt w (fun m => valueAt w a (c m)) f - valueAt w a f) ≤ ρ) ↔
    ∀ h, HasIntegralCoeffs w h → (∀ δ ∈ H', comp w δ h = h) →
      w (valueAt w (fun m => valueAt w 0 (c' m)) h - valueAt w 0 h) ≤ ρ := by
  have hsc := hP.isSphericallyComplete
  have hg' : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hτi : ∀ m, HasIntegralCoeffs w (τ m) := hτ.1
  have h0 : InOpenUnitPolydisc w (0 : Fin j → P) := fun m => by
    show w 0 < 1
    rw [map_zero]
    exact zero_lt_one
  have hopen : ∀ {δ : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w δ →
      ∀ {v : Fin j → P}, InOpenUnitPolydisc w v → InOpenUnitPolydisc w fun m => valueAt w v (δ m) :=
    fun hδ _ hv => inOpenUnitPolydisc_valueAt hsc hδ.1 hδ.2.1 hv
  have hgo : ∀ {v : Fin j → P}, InOpenUnitPolydisc w v → InOpenUnitPolydisc w fun i => g (v i) :=
    fun hv i => (hg _).trans_lt (hv i)
  have hgo' : ∀ {v : Fin j → P}, InOpenUnitPolydisc w v →
      InOpenUnitPolydisc w fun i => g.symm (v i) :=
    fun hv i => (hg' _).trans_lt (hv i)
  have hτ0 : (fun m => valueAt w 0 (τ m)) = a := funext fun m => by
    rw [(hasValueAt_zero (w := w) (τ m)).valueAt_eq, hτa m]
  have hz : (fun i => g.symm ((0 : Fin j → P) i)) = 0 := funext fun i => by simp
  have hz' : (fun i => g ((0 : Fin j → P) i)) = 0 := funext fun i => by simp
  -- `c(a) = τ(g(c'(0)))`
  have hca : (fun m => valueAt w a (c m)) =
      fun m => valueAt w (fun b => g (valueAt w 0 (c' b))) (τ m) := by
    funext m
    have e := valueAt_valueAt_of_comp_eq_comp hsc hτ hc' hc.1 hg hcc' h0 m
    rw [hτ0, hz] at e
    exact e
  have hgc : InOpenUnitPolydisc w fun b => g (valueAt w 0 (c' b)) := hgo (hopen hc' h0)
  constructor
  · -- pull an invariant `h` back to `f` with `f ∘ τ = g(h)`
    intro hf h hh hhinv
    obtain ⟨f, hfi, hfv⟩ := hτ.exists_valueAt_valueAt_eq hsc (hh.map_of_isometry (g : P →+* P) hg)
    have hfinv : ∀ δ' ∈ H, comp w δ' f = f := fun δ' hδ' => by
      obtain ⟨δ, hδ, hR⟩ := hHH' δ' hδ'
      have hδa := hH' δ hδ
      have hδ'a := hH δ' hδ'
      refine eq_of_forall_valueAt_eq hP (HasIntegralCoeffs.comp hδ'a.1 hfi) hfi fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := hτ.exists_valueAt_eq hsc hy
      have hgδ := hgo (hopen hδa (hgo' hv))
      rw [valueAt_comp hsc hδ'a.1 hδ'a.2.1 hfi.isUnitBounded (hopen hτ hv),
        funext (valueAt_valueAt_of_comp_eq_comp hsc hτ hδa hδ'a.1 hg hR hv), hfv _ hgδ, hfv v hv,
        (valueAt_map_ringEquiv hsc g hg hh hgδ).2, (valueAt_map_ringEquiv hsc g hg hh hv).2]
      congr 1
      simp only [RingEquiv.symm_apply_apply]
      rw [← valueAt_comp hsc hδa.1 hδa.2.1 hh.isUnitBounded (hgo' hv), hhinv δ hδ]
    have key := hf f hfi hfinv
    rw [hca, ← hτ0, hfv _ hgc, hfv _ h0, (valueAt_map_ringEquiv hsc g hg hh hgc).2,
      (valueAt_map_ringEquiv hsc g hg hh h0).2, ← map_sub, hg, hz] at key
    simpa only [RingEquiv.symm_apply_apply] using key
  · -- push an invariant `f` forward to `F = g⁻¹(f ∘ τ)`
    intro hh f hfi hfinv
    have hcf : HasIntegralCoeffs w (comp w τ f) := HasIntegralCoeffs.comp hτi hfi
    have hFi : HasIntegralCoeffs w (MvPowerSeries.map (g.symm : P →+* P) (comp w τ f)) :=
      hcf.map_of_isometry _ hg'
    have hFv : ∀ y, InOpenUnitPolydisc w y →
        valueAt w y (MvPowerSeries.map (g.symm : P →+* P) (comp w τ f)) =
          g.symm (valueAt w (fun m => valueAt w (fun i => g (y i)) (τ m)) f) := fun y hy => by
      rw [(valueAt_map_ringEquiv hsc g.symm hg' hcf hy).2]
      simp only [RingEquiv.symm_symm]
      rw [valueAt_comp hsc hτ.1 hτ.2.1 hfi.isUnitBounded (hgo hy)]
    have hFinv : ∀ δ ∈ H',
        comp w δ (MvPowerSeries.map (g.symm : P →+* P) (comp w τ f)) =
          MvPowerSeries.map (g.symm : P →+* P) (comp w τ f) := fun δ hδ => by
      obtain ⟨δ', hδ', hR⟩ := hH'H δ hδ
      have hδa := hH' δ hδ
      have hδ'a := hH δ' hδ'
      refine eq_of_forall_valueAt_eq hP (HasIntegralCoeffs.comp hδa.1 hFi) hFi fun y hy => ?_
      rw [valueAt_comp hsc hδa.1 hδa.2.1 hFi.isUnitBounded hy, hFv _ (hopen hδa hy), hFv y hy]
      congr 1
      have e := funext (valueAt_valueAt_of_comp_eq_comp hsc hτ hδa hδ'a.1 hg hR (hgo hy))
      simp only [RingEquiv.symm_apply_apply] at e
      rw [← e, ← valueAt_comp hsc hδ'a.1 hδ'a.2.1 hfi.isUnitBounded (hopen hτ (hgo hy)),
        hfinv δ' hδ']
    have key := hh _ hFi hFinv
    rw [hFv _ (hopen hc' h0), hFv _ h0, ← map_sub, hg'] at key
    rw [hz', hτ0, ← hca] at key
    exact key

end Polydisc

end Singularity
