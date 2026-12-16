/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DisplacementTransport
import Singularity.Flows.Proof.Level.Isometric.TowerDivision
import Singularity.Flows.Proof.Level.Terminal

/-!
# A point where a deck transformation moves the most

This file is step Q5b'3 of Lemma Q of the plan for Statement F (issue #1434). Let a model have the
deck properties over a large valued field of characteristic `p`, with finitely many deck
transformations. Let `H` be a set of deck transformations and `W` an Artin-Schreier tower such
that the bounded series fixed by `H` are the series `g(W)`, with the sup norm of `g`. Then for every
deck transformation `c` there is a point `b` of the open unit polydisc at which the displacement
`D(x) = max_m |W_m(c(x)) - W_m(x)|` of `c` measured by `W` is largest, and `D(b)` bounds the sup
norms of the series `W_m ∘ c - W_m`.

## Main results

* `Singularity.Polydisc.exists_comp_eq_comp_of_isHomogeneousEverywhere`: homogeneity over the
  field itself, for a set `G` of automorphisms homogeneous everywhere.
* `Singularity.Polydisc.exists_point_displacement_max`: the point `b`, for a finite set `G` of
  automorphisms homogeneous everywhere in place of the deck transformations.
* `Singularity.Model.PowerSeriesModel.DeckProperties.exists_comp_eq_comp`: homogeneity over the
  field itself.
* `Singularity.Model.PowerSeriesModel.DeckProperties.exists_point_displacement_max`: the point
  `b`.

## Proof

Homogeneity over the field itself gives, for every point `a`, an automorphism `τ` with `τ(0) = a`
and an isometric automorphism `g` with `δ' ∘ τ = τ ∘ g(δ)` for matching deck transformations `δ'`
and `δ`. By the transport of step Q5b'2, `D(a)` depends only on the set `H'` of the `δ` matching
members of `H` and on the `c'` matching `c`. These pairs lie in a finite set, so `D` takes finitely
many values and has a largest one, at a point `b`. Over a large valued field the sup norm of
`W_m ∘ c - W_m` is the sup of the absolute values of its values, which are at most `D(x) ≤ D(b)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {p : ℕ} {w : Valuation P ℝ≥0} {j : ℕ}

open Model.PowerSeriesModel (IsHomogeneousEverywhere)

/-- **Homogeneity over the field itself.** Over a large valued field, if `G` is homogeneous
everywhere with `β`, every point `a` of the open unit polydisc is `τ(0)` for an automorphism `τ` of
the closed unit polydisc which, with an isometric automorphism `g` of the field, matches every
`δ' ∈ G` with some `δ ∈ G` by `δ' ∘ τ = τ ∘ g(δ)`. -/
theorem exists_comp_eq_comp_of_isHomogeneousEverywhere (hP : IsLargeValuedField k w)
    {G : Set (Fin j → MvPowerSeries (Fin j) P)} {β : Fin j → MvPowerSeries (Fin j) P}
    (hhom : IsHomogeneousEverywhere k w β G) {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    ∃ (g : P ≃+* P) (τ : Fin j → MvPowerSeries (Fin j) P), (∀ x, w (g x) = w x) ∧
      IsUnitPolydiscAutomorphism w τ ∧ (∀ m, constantCoeff (τ m) = a m) ∧
      ∀ δ' ∈ G, ∃ δ ∈ G,
        ∀ m, comp w τ (δ' m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m) := by
  obtain ⟨g, τ, hτa, hg, hτ, -, -, hconj⟩ := hhom (Hull.BigIsometricExtension.self hP) a ha
  refine ⟨g, τ, hg, hτ, hτa, fun δ' hδ' => ?_⟩
  obtain ⟨_, ⟨δ, hδ, rfl⟩, h⟩ := hconj _ ⟨δ', hδ', rfl⟩
  exact ⟨δ, hδ, h⟩

/-- **A point of largest displacement.** Over a large valued field of characteristic `p`, let `G`
be a finite set of automorphisms of the closed unit polydisc, homogeneous everywhere with a family
`β`. Let `H ⊆ G` and let `W` be an Artin-Schreier tower such that the bounded series fixed by `H`
are the series `g(W)` with bounded `g` of the same sup norm. For every `c ∈ G` there is a point `b`
of the open unit polydisc such that the sup norm of every `W_m ∘ c - W_m` is at most
`max_m' |(W_m' ∘ c)(b) - W_m'(b)|`. -/
theorem exists_point_displacement_max [Fact p.Prime] [CharP P p] (hP : IsLargeValuedField k w)
    {G : Set (Fin j → MvPowerSeries (Fin j) P)} (hG : G.Finite)
    (hGa : ∀ δ ∈ G, IsUnitPolydiscAutomorphism w δ) {β : Fin j → MvPowerSeries (Fin j) P}
    (hhom : IsHomogeneousEverywhere k w β G) {H : Set (Fin j → MvPowerSeries (Fin j) P)}
    (hH : H ⊆ G) {W : Fin j → MvPowerSeries (Fin j) P} (hWt : ∃ r, IsArtinSchreierTower w p r W)
    (hW : ∀ f, IsUnitBounded w f → ((∀ h ∈ H, comp w h f = f) ↔
      ∃ g, IsUnitBounded w g ∧ f = subst W g ∧ unitNorm w g = unitNorm w f))
    {c : Fin j → MvPowerSeries (Fin j) P} (hc : c ∈ G) :
    ∃ b, InOpenUnitPolydisc w b ∧ ∀ m, unitNorm w (comp w c (W m) - W m) ≤
      ((Finset.univ.sup fun m' => w (valueAt w b (comp w c (W m')) - valueAt w b (W m')) :
        ℝ≥0) : ℝ) := by
  have hsc := hP.isSphericallyComplete
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hWr⟩ := hWt
  have hWi : ∀ m, HasIntegralCoeffs w (W m) := hWr.hasIntegralCoeffs hp0
  have hW0 : ∀ m, constantCoeff (W m) = 0 := hWr.constantCoeff_eq_zero hp0
  have hs : HasSubst W := hasSubst_of_constantCoeff_zero hW0
  obtain ⟨l, hl, -, hlW⟩ := hWr.exists_towerSubst hp0
  -- each `W_m` is fixed by `H`, and the integral series fixed by `H` are integral series in `W`
  have hWH : ∀ m, ∀ δ ∈ H, comp w δ (W m) = W m := fun m => by
    refine (hW (W m) (hWi m).isUnitBounded).2
      ⟨X m, (hasIntegralCoeffs_X (w := w) m).isUnitBounded, (subst_X hs m).symm, ?_⟩
    have e := unitNorm_subst_towerSubst (p := p) hl (hasIntegralCoeffs_X (w := w) m).isUnitBounded
    rw [hlW, subst_X hs] at e
    exact e.symm
  have hW' : ∀ f, HasIntegralCoeffs w f → (∀ δ ∈ H, comp w δ f = f) →
      ∃ g, HasIntegralCoeffs w g ∧ f = subst W g := fun f hf hinv => by
    obtain ⟨g, hg, hfg, hn⟩ := (hW f hf.isUnitBounded).1 hinv
    exact ⟨g, hg.hasIntegralCoeffs (hn.trans_le hf.unitNorm_le_one), hfg⟩
  have hci : ∀ m, HasIntegralCoeffs w (c m) := (hGa c hc).1
  have hco : ∀ {x : Fin j → P}, InOpenUnitPolydisc w x →
      InOpenUnitPolydisc w fun m => valueAt w x (c m) :=
    fun hx => inOpenUnitPolydisc_valueAt hsc hci (hGa c hc).2.1 hx
  -- the displacement `D(x)` measured by `W`
  obtain ⟨D, hDx⟩ : ∃ D : (Fin j → P) → ℝ≥0, ∀ x, D x = Finset.univ.sup fun m =>
      w (valueAt w (fun i => valueAt w x (c i)) (W m) - valueAt w x (W m)) := ⟨_, fun _ => rfl⟩
  -- the displacement of `c'` at `0` measured by the series fixed by `H'`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Set (Fin j → MvPowerSeries (Fin j) P) × (Fin j → MvPowerSeries (Fin j) P) →
      ℝ≥0 → Prop, ∀ q ρ, Φ q ρ ↔ ∀ h, HasIntegralCoeffs w h → (∀ δ ∈ q.1, comp w δ h = h) →
        w (valueAt w (fun m => valueAt w 0 (q.2 m)) h - valueAt w 0 h) ≤ ρ :=
    ⟨_, fun _ _ => Iff.rfl⟩
  -- `D(x)` is determined by a pair `(H', c')` of deck transformations
  have hcls : ∀ x, InOpenUnitPolydisc w x → ∃ q ∈ {t | t ⊆ G} ×ˢ G, D x = sInf {ρ | Φ q ρ} := by
    intro x hx
    obtain ⟨g, τ, hg, hτ, hτa, hconj⟩ := exists_comp_eq_comp_of_isHomogeneousEverywhere hP hhom hx
    obtain ⟨c', hc', hcc'⟩ := hconj c hc
    obtain ⟨H', hH'⟩ : ∃ H' : Set (Fin j → MvPowerSeries (Fin j) P), ∀ δ, δ ∈ H' ↔
        δ ∈ G ∧ ∃ δ' ∈ H, ∀ m, comp w τ (δ' m) =
          comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m) :=
      ⟨{δ | δ ∈ G ∧ ∃ δ' ∈ H, ∀ m, comp w τ (δ' m) =
          comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m)}, fun _ => Iff.rfl⟩
    have hHH' : ∀ δ' ∈ H, ∃ δ ∈ H', ∀ m, comp w τ (δ' m) =
        comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m) := fun δ' hδ' => by
      obtain ⟨δ, hδ, hR⟩ := hconj δ' (hH hδ')
      exact ⟨δ, (hH' δ).2 ⟨hδ, δ', hδ', hR⟩, hR⟩
    have hiff := forall_valuation_sub_le_iff_of_comp_eq_comp hP hτ hτa hg
      (fun δ hδ => hGa δ (hH hδ)) (fun δ hδ => hGa δ ((hH' δ).1 hδ).1) hHH'
      (fun δ hδ => ((hH' δ).1 hδ).2) (hGa c hc) (hGa c' hc') hcc'
    refine ⟨(H', c'), Set.mk_mem_prod (show H' ⊆ G from fun δ hδ => ((hH' δ).1 hδ).1) hc', ?_⟩
    have e : {ρ | Φ (H', c') ρ} = Set.Ici (D x) := Set.ext fun ρ => by
      rw [Set.mem_ofPred_eq, Set.mem_Ici, hΦ, hDx x,
        sup_valuation_sub_le_iff hsc hWi hW0 hWH hW' hx (hco hx) ρ]
      exact (hiff ρ).symm
    rw [e, csInf_Ici]
  -- so `D` takes finitely many values and has a largest one
  have h0 : InOpenUnitPolydisc w (0 : Fin j → P) := fun m => by
    show w 0 < 1
    rw [map_zero]
    exact zero_lt_one
  have hfin : (D '' {x | InOpenUnitPolydisc w x}).Finite := by
    refine ((hG.finite_subsets.prod hG).image fun q => sInf {ρ | Φ q ρ}).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, e⟩ := hcls x hx
    exact ⟨q, hq, e.symm⟩
  obtain ⟨b, hb, hbmax⟩ := Set.Nonempty.csSup_mem (Set.Nonempty.image D ⟨0, h0⟩) hfin
  have hle : ∀ x, InOpenUnitPolydisc w x → D x ≤ D b := fun x hx => by
    rw [hbmax]
    exact le_csSup hfin.bddAbove ⟨x, hx, rfl⟩
  refine ⟨b, hb, fun m => ?_⟩
  have hsup : (Finset.univ.sup fun m' => w (valueAt w b (comp w c (W m')) - valueAt w b (W m'))) =
      D b := by
    rw [hDx b]
    exact Finset.sup_congr rfl fun m' _ => by
      rw [valueAt_comp hsc hci (hGa c hc).2.1 (hWi m').isUnitBounded hb]
  rw [hsup]
  -- the values of `W_m ∘ c - W_m` are at most `D(x) ≤ D(b)`
  have hcW : HasIntegralCoeffs w (comp w c (W m)) := HasIntegralCoeffs.comp hci (hWi m)
  have hd : HasIntegralCoeffs w (comp w c (W m) - W m) := fun u => by
    rw [map_sub]
    exact w.map_sub_le (hcW u) (hWi m u)
  refine unitNorm_le_of_forall_hasValueAt hP hd.isUnitBounded fun z hz y hy => ?_
  have hv : HasValueAt w z (comp w c (W m) - W m)
      (valueAt w (fun i => valueAt w z (c i)) (W m) - valueAt w z (W m)) := by
    rw [← valueAt_comp hsc hci (hGa c hc).2.1 (hWi m).isUnitBounded hz]
    exact hasValueAt_iff_hasValuedSum.2 <|
      ((hasValueAt_iff_hasValuedSum.1 (hcW.hasValueAt_valueAt hsc hz)).sub
        (hasValueAt_iff_hasValuedSum.1 ((hWi m).hasValueAt_valueAt hsc hz))).congr
        fun u => by rw [← sub_mul, ← map_sub]
  rw [← hv.unique hy]
  have h1 : w (valueAt w (fun i => valueAt w z (c i)) (W m) - valueAt w z (W m)) ≤ D z := by
    rw [hDx z]
    exact Finset.le_sup (f := fun m =>
      w (valueAt w (fun i => valueAt w z (c i)) (W m) - valueAt w z (W m))) (Finset.mem_univ m)
  exact_mod_cast h1.trans (hle z hz)

end Polydisc

namespace Model

open Polydisc

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- **Homogeneity over the field itself.** Over a large valued field, every point `a` of the open
unit polydisc is `τ(0)` for an automorphism `τ` of the closed unit polydisc which, with an
isometric automorphism `g` of the field, matches every deck transformation `δ'` with a deck
transformation `δ` by `δ' ∘ τ = τ ∘ g(δ)`. -/
theorem DeckProperties.exists_comp_eq_comp (hP : IsLargeValuedField k w)
    (hD : S.DeckProperties hj) {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    ∃ (g : P ≃+* P) (τ : Fin j → MvPowerSeries (Fin j) P), (∀ x, w (g x) = w x) ∧
      IsUnitPolydiscAutomorphism w τ ∧ (∀ m, constantCoeff (τ m) = a m) ∧
      ∀ δ', S.IsDeckTransformation hj δ' → ∃ δ, S.IsDeckTransformation hj δ ∧
        ∀ m, comp w τ (δ' m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (δ b)) (τ m) := by
  obtain ⟨g, τ, hτa, hg, hτ, -, -, hconj⟩ :=
    hD.isHomogeneousEverywhere 1 (Hull.BigIsometricExtension.self hP) a ha
  refine ⟨g, τ, hg, hτ, hτa, fun δ' hδ' => ?_⟩
  obtain ⟨_, ⟨δ, ⟨hδ, -⟩, rfl⟩, h⟩ :=
    hconj _ ⟨δ', ⟨hδ', (hD.displacementNorm_lt δ' hδ').le⟩, rfl⟩
  refine ⟨δ, hδ, fun m => ?_⟩
  exact h m

/-- **A point of largest displacement.** Over a large valued field of characteristic `p`, let a
model have the deck properties and finitely many deck transformations, let `H` be a set of deck
transformations, and let `W` be an Artin-Schreier tower such that the bounded series fixed by `H`
are the series `g(W)` with bounded `g` of the same sup norm. For every deck transformation `c`
there is a point `b` of the open unit polydisc such that the sup norm of every `W_m ∘ c - W_m` is
at most `max_m' |(W_m' ∘ c)(b) - W_m'(b)|`. -/
theorem DeckProperties.exists_point_displacement_max [Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) (hD : S.DeckProperties hj) (hF : S.DeckTransformationsFinite hj)
    {H : Set (Fin j → MvPowerSeries (Fin j) P)} (hH : ∀ h ∈ H, S.IsDeckTransformation hj h)
    {W : Fin j → MvPowerSeries (Fin j) P} (hWt : ∃ r, IsArtinSchreierTower w p r W)
    (hW : ∀ f, IsUnitBounded w f → ((∀ h ∈ H, comp w h f = f) ↔
      ∃ g, IsUnitBounded w g ∧ f = subst W g ∧ unitNorm w g = unitNorm w f))
    {c : Fin j → MvPowerSeries (Fin j) P} (hc : S.IsDeckTransformation hj c) :
    ∃ b, InOpenUnitPolydisc w b ∧ ∀ m, unitNorm w (comp w c (W m) - W m) ≤
      ((Finset.univ.sup fun m' => w (valueAt w b (comp w c (W m')) - valueAt w b (W m')) :
        ℝ≥0) : ℝ) := by
  have hset : {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ 1} =
      {δ | S.IsDeckTransformation hj δ} :=
    Set.ext fun δ => ⟨fun h => h.1, fun h => ⟨h, (hD.displacementNorm_lt δ h).le⟩⟩
  have hhom := hD.isHomogeneousEverywhere 1
  rw [hset] at hhom
  exact Polydisc.exists_point_displacement_max hP hF (fun δ hδ => hδ.1) hhom (fun h hh => hH h hh)
    hWt hW hc

end PowerSeriesModel

end Model

end Singularity
