/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.HasseSchmidt
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Abhyankar.RankOneUniformization
import Singularity.Monomialization.Chart.StatementM
import Singularity.Monomialization.Chart.Transfer
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.Thick.Basic
import Singularity.Statements.Flow

/-!
# From bounded derivations to the hypotheses of Statement F

The first step of the reduction of Statement T to Statement F (issue #1433). Let `k` be a perfect field of characteristic `p` and `L ⊆ Ω` a function field in the big field `Ω = κ((t^ℝ))` with `trdeg_k L ≤ n`, positive corank and bounded derivations. Then `L`, with the absolute value of `Ω` restricted to it, satisfies the hypotheses of Statement F (`Singularity.ApproximateAdditiveFlowOver`):

* `L` is a function field over `k` (`isFunctionField_of_isFunctionFieldIn`) and the restricted absolute value is nontrivial (`isNontrivial_absValIn`);
* bounded derivations give absolute thickness over the perfect field `k` (`isAbsolutelyThick_of_hasBoundedDerivations`);
* `0 < cork(L)` gives `rr(v) + s(v) < trdeg_k L` (`rank_add_trdeg_lt_of_corank_pos`).

So Statement F gives an approximate additive flow `θ : L → L⟦X⟧`. An approximate flow is a Hasse-Schmidt map, and a Hasse-Schmidt map fixes the perfect field `k` (Lemma 18.2.3, `HasseSchmidtMap.map_algebraMap`), so the flow is a `k`-algebra map (`HasseSchmidtMap.toAlgHom`, `exists_flow_of_approximateAdditiveFlowOver`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open NNReal PowerSeries TensorProduct Charts

section Fix

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

/-- A Hasse-Schmidt map `θ : K → K⟦X⟧` of a field over a perfect field `k` of characteristic `p`, read as a `k`-algebra map: it fixes `k` by Lemma 18.2.3 (`HasseSchmidtMap.map_algebraMap`). -/
noncomputable def _root_.Singularity.HasseSchmidtMap.toAlgHom (p : ℕ) [Fact p.Prime]
    [CharP K p] [CharP k p] [PerfectRing k p] (θ : HasseSchmidtMap K) : K →ₐ[k] K⟦X⟧ where
  __ := θ.toRingHom
  commutes' c := by
    rw [PowerSeries.algebraMap_apply]
    exact θ.map_algebraMap p c

@[simp]
theorem _root_.Singularity.HasseSchmidtMap.toRingHom_toAlgHom (p : ℕ) [Fact p.Prime]
    [CharP K p] [CharP k p] [PerfectRing k p] (θ : HasseSchmidtMap K) :
    (θ.toAlgHom (k := k) p).toRingHom = θ.toRingHom :=
  rfl

end Fix

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A subfield of `Ω` over a field `k` of characteristic `p` has characteristic `p`. -/
instance charP_intermediateField {E : Type*} [Field E] [Algebra k E] (L : IntermediateField k E)
    (p : ℕ) [CharP k p] : CharP L p :=
  charP_of_injective_algebraMap (algebraMap k L).injective p

/-- The absolute value of `Ω` restricted to the subfield `L`. -/
noncomputable abbrev absValIn (L : IntermediateField k (HahnSeries ℝ κ)) : Valuation L ℝ≥0 :=
  absVal.comap (algebraMap L (HahnSeries ℝ κ))

theorem absValIn_apply (L : IntermediateField k (HahnSeries ℝ κ)) (f : L) :
    absValIn L f = absVal (f : HahnSeries ℝ κ) :=
  rfl

/-- The absolute value of `Ω` restricted to `L` is trivial on `k`. -/
noncomputable def absValueIn (L : IntermediateField k (HahnSeries ℝ κ)) :
    ValuedField.AbsValue k L where
  val := absValIn L
  map_algebraMap c hc := by
    rw [absValIn_apply, IntermediateField.coe_algebraMap_apply, HahnSeries.algebraMap_apply]
    exact absVal_C ((algebraMap k κ).injective.ne_iff' (map_zero _) |>.2 hc)

/-- The valuation ring of the restricted absolute value contains `k`. -/
noncomputable instance algebraValuationSubringIn (L : IntermediateField k (HahnSeries ℝ κ)) :
    Algebra k (absValIn L).valuationSubring :=
  (absValueIn L).groundHom.toAlgebra

instance isScalarTowerValuationSubringIn (L : IntermediateField k (HahnSeries ℝ κ)) :
    IsScalarTower k (absValIn L).valuationSubring L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- A function field in `Ω` is a function field over `k`. -/
theorem isFunctionField_of_isFunctionFieldIn {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) : IsFunctionField k L :=
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.2 hL.1
  IntermediateField.fg_top_iff.2 this

/-- On a function field in `Ω` the restricted absolute value is nontrivial. -/
theorem isNontrivial_absValIn {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) : (absValIn L).IsNontrivial := by
  obtain ⟨f, hf, h0, h1⟩ := hL.2
  exact ⟨⟨⟨f, hf⟩, h0, h1⟩⟩

/-- Over a perfect field `k` of characteristic `p`, a subfield of `Ω` with bounded derivations is absolutely thick (`isThick_iff_isAbsolutelyThick`). -/
theorem isAbsolutelyThick_of_hasBoundedDerivations (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)} (hB : HasBoundedDerivations L) :
    IsAbsolutelyThick (absValIn L) :=
  (isThick_iff_isAbsolutelyThick k p (absValIn L)).1 hB

/-- The rational rank of the valuation ring of the restricted absolute value is the rational rank `rr(L)` of `L` (`rank_valueGroup_eq_rank_span`). -/
theorem rank_valueGroup_absValIn (L : IntermediateField k (HahnSeries ℝ κ)) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (absValIn L).valuationSubring.ValueGroupˣ) =
      Cardinal.lift.{u} (Charts.ratRank L) := by
  set V := (absValIn L).valuationSubring
  have hmul : ∀ x y : L, x ≠ 0 → y ≠ 0 →
      ((x * y : L) : HahnSeries ℝ κ).order =
        (x : HahnSeries ℝ κ).order + (y : HahnSeries ℝ κ).order :=
    fun x y hx hy => by
      rw [IntermediateField.coe_mul, HahnSeries.order_mul (by exact_mod_cast hx)
        (by exact_mod_cast hy)]
  have heq : ∀ x y : L, x ≠ 0 → y ≠ 0 →
      ((x : HahnSeries ℝ κ).order = (y : HahnSeries ℝ κ).order ↔
        V.valuation x = V.valuation y) := by
    intro x y hx hy
    have hx' : (x : HahnSeries ℝ κ) ≠ 0 := by exact_mod_cast hx
    have hy' : (y : HahnSeries ℝ κ) ≠ 0 := by exact_mod_cast hy
    rw [valuation_eq_iff_div_le_one V.valuation hx hy, V.valuation_le_one_iff,
      V.valuation_le_one_iff, Valuation.mem_valuationSubring_iff,
      Valuation.mem_valuationSubring_iff, ← valuation_eq_iff_div_le_one (absValIn L) hx hy,
      absValIn_apply, absValIn_apply, absVal_of_ne_zero hx', absVal_of_ne_zero hy',
      Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
      neg_inj]
  have horders : {a : ℝ | ∃ x : L, x ≠ 0 ∧ (x : HahnSeries ℝ κ).order = a} =
      {a | ∃ f ∈ L, f ≠ 0 ∧ f.order = a} := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, x.2, by exact_mod_cast hx, rfl⟩
    · rintro ⟨f, hf, hf0, rfl⟩
      exact ⟨⟨f, hf⟩, fun h => hf0 (congrArg Subtype.val h), rfl⟩
  rw [rank_valueGroup_eq_rank_span V (fun x => (x : HahnSeries ℝ κ).order) hmul heq, horders]
  rfl

/-- The transcendence degree of the residue field of the restricted absolute value is the residue transcendence degree `s(L)` of `L`. -/
theorem trdeg_residueField_absValIn (L : IntermediateField k (HahnSeries ℝ κ)) :
    Algebra.trdeg k (IsLocalRing.ResidueField (absValIn L).valuationSubring) =
      Charts.residueTrdeg L := by
  rw [trdeg_residueField_eq_residueTrdeg (V := (absValIn L).valuationSubring) (absValueIn L)
      rfl,
    ← residueTrdeg_fieldRange (absValueIn L) L.val (fun _ => rfl),
    IntermediateField.fieldRange_val]

/-- For a function field `L` in `Ω` of positive corank, `rr(v) + s(v) < trdeg_k L` for the restricted absolute value `v`: the three invariants are finite by Abhyankar's inequality (`ratRank_add_residueTrdeg_le`), and `cork(L) = trdeg_k L - rr(L) - s(L)`. -/
theorem rank_add_trdeg_lt_of_corank_pos {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) (hc : 0 < corank L) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (absValIn L).valuationSubring.ValueGroupˣ) +
        Algebra.trdeg k (IsLocalRing.ResidueField (absValIn L).valuationSubring) <
      Algebra.trdeg k L := by
  rw [rank_valueGroup_absValIn, trdeg_residueField_absValIn]
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hL.1
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hr
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 hs
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_fg hL.1)
  unfold corank at hc
  rw [ha, hb, ht, Cardinal.toNat_natCast, Cardinal.toNat_natCast, Cardinal.toNat_natCast] at hc
  rw [ha, hb, ht, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_lt]
  omega

/-- **From bounded derivations to Statement F.** Let `k` be a perfect field of characteristic `p` over which Statement F holds in transcendence degree at most `n`, and let `L ⊆ Ω` be a function field with `trdeg_k L ≤ n`, positive corank and bounded derivations. Then `L` carries an approximate additive flow `θ : L → L⟦X⟧` over `k` for the absolute value of `Ω` restricted to `L`. -/
theorem exists_flow_of_approximateAdditiveFlowOver {p : ℕ} [Fact p.Prime] [PerfectField k]
    [CharP k p] {n : ℕ} (hF : ApproximateAdditiveFlowOver p k n)
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L)
    (hn : Algebra.trdeg k L ≤ n) (hc : 0 < corank L) (hB : HasBoundedDerivations L) :
    ∃ (θ : L →ₐ[k] L⟦X⟧) (Λ : ℝ≥0),
      IsApproximateAdditiveFlow p (absValIn L) θ.toRingHom Λ := by
  obtain ⟨θ, Λ, hθ⟩ := hF L (isFunctionField_of_isFunctionFieldIn hL) hn (absValIn L)
    (isNontrivial_absValIn hL) (isAbsolutelyThick_of_hasBoundedDerivations p hB)
    (rank_add_trdeg_lt_of_corank_pos hL hc)
  exact ⟨hθ.toHasseSchmidtMap.toAlgHom p, Λ, hθ⟩

end Singularity.Monomialization
