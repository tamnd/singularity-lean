/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.LocalSubring
import Singularity.Monomialization.Valuation.Basic
import Singularity.Valuation.CompositeValuation

/-!
# The structure of a valuation ring

This file proves Proposition 4.1.4 of Volume 10 of the handbook for a valuation ring `V` of a field `K`, with the rank and the rational rank of Definition 4.1.2 (`Singularity.Monomialization.valuationRank` and `valuationRationalRank`). Most of the work is in the valuation library of Volume 3, and this file assembles it.

Mathlib writes valuations multiplicatively. The value group `Γ_v` is `V.ValueGroupˣ`, with the order reversed, so the condition `v(a) > δ` of the book reads `V.valuation a < δ`. The prime `𝔭_Δ` of a convex subgroup is `Singularity.idealOfSubgroup`, and the convex subgroup `Δ_𝔭` of a prime is `Singularity.subgroupOfIdeal`, both in `Singularity/Valuation/RankDimension.lean`.

## Main results

* `Singularity.Monomialization.valuationSubring_basic`: Proposition 4.1.4(a). The local ring structure of `V` is the Mathlib instance `IsLocalRing V`.
* `Singularity.Monomialization.primeSpectrumOrderIsoConvexSubgroup`: Proposition 4.1.4(b), the order reversing bijection `𝔭 ↦ Δ_𝔭` between the primes of `V` and the convex subgroups of `Γ_v`.
* `Singularity.Monomialization.ringKrullDim_eq_valuationRank`: Proposition 4.1.4(b), `rk v = dim O_v`, also when both are infinite.
* `Singularity.Monomialization.valuationRank_le_valuationRationalRank`: Proposition 4.1.4(c), `rk v ≤ rr(v)`.
* `Singularity.Monomialization.valuationSubring_composite`: Proposition 4.1.4(d). The ring `O_𝔭` is the coarsening of `V` along `Δ_𝔭`, its maximal ideal meets `V` in `𝔭`, its value group is `Γ_v / Δ_𝔭`, the image `O/𝔭` of `V` in `κ(𝔭)` is a valuation ring with value group `Δ_𝔭`, and `V` is the preimage of `O/𝔭`.

The converse in part (d), that `π'⁻¹(Ō)` is a valuation ring of `K`, is `Singularity.ValuationSubring.liftResidue` with `Singularity.ValuationSubring.mem_liftResidue`.

## What is not here

Nothing of Proposition 4.1.4 is missing. The ring `O/𝔭` appears as the valuation ring `Singularity.ValuationSubring.reductionOfLE` of `κ(𝔭)`, the image of `V` under the residue map of `O_𝔭`.
-/

open IsLocalRing

namespace Singularity.Monomialization

/-- An infinite partial order in which any two elements are comparable has infinite Krull dimension: it has strict chains of each length. -/
theorem krullDim_eq_top_of_infinite {α : Type*} [PartialOrder α] [Infinite α]
    (h : ∀ a b : α, a ≤ b ∨ b ≤ a) : Order.krullDim α = ⊤ := by
  classical
  let _ : LinearOrder α :=
    { (inferInstance : PartialOrder α) with
      le_total := h
      toDecidableLE := Classical.decRel _ }
  refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun n => ?_
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
  exact Order.le_krullDim_iff.mpr
    ⟨LTSeries.mk n (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono, rfl⟩

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- **Proposition 4.1.4(a).** Let `V` be a valuation ring of `K`. It is a local ring (the Mathlib instance `IsLocalRing V`). Its maximal ideal is the set of the `a` with `v(a) > 0`, written `V.valuation a < 1` in the multiplicative notation of Mathlib. It is integrally closed in `K`, and its ideals are totally ordered by inclusion. -/
theorem valuationSubring_basic :
    (∀ a : V, a ∈ maximalIdeal V ↔ V.valuation (a : K) < 1) ∧
      (∀ x : K, IsIntegral V x → x ∈ V) ∧ ∀ I J : Ideal V, I ≤ J ∨ J ≤ I := by
  refine ⟨V.valuation_lt_one_iff, fun x hx => ?_, fun I J => Std.Total.total I J⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := K)).mp hx
  exact y.2

/-- **Proposition 4.1.4(b), the bijection.** The map `𝔭 ↦ Δ_𝔭` is an order reversing bijection from the prime ideals of `V` to the convex subgroups of the value group. Its inverse is `Δ ↦ 𝔭_Δ`. In the multiplicative notation, `Δ_𝔭` is `Singularity.subgroupOfIdeal V 𝔭` and `𝔭_Δ` is `Singularity.idealOfSubgroup V Δ`. -/
noncomputable def primeSpectrumOrderIsoConvexSubgroup :
    PrimeSpectrum V ≃o {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H}ᵒᵈ :=
  ((primeSpectrumEquivConvexSubgroup V).trans OrderDual.toDual).toOrderIso
    (fun _ _ hPQ _ ⟨x, hx, h₁, h₂⟩ => ⟨x, fun hxP => hx (hPQ hxP), h₁, h₂⟩)
    fun _ _ h _ hx γ hγ => hx γ (h hγ)

/-- The prime ideal `𝔭_Δ` of a convex subgroup `Δ` under the bijection of Proposition 4.1.4(b). -/
theorem primeSpectrumOrderIsoConvexSubgroup_symm_apply
    (H : {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H}ᵒᵈ) :
    ((primeSpectrumOrderIsoConvexSubgroup V).symm H).asIdeal =
      idealOfSubgroup V (OrderDual.ofDual H).1 :=
  rfl

/-- The rank of a valuation plus one is the number of all convex subgroups of its value group, the group itself included. -/
theorem valuationRank_add_one :
    valuationRank V + 1 = {H : Subgroup V.ValueGroupˣ | IsConvexSubgroup H}.encard :=
  Set.encard_sdiff_singleton_add_one (s := {H : Subgroup V.ValueGroupˣ | IsConvexSubgroup H})
    isConvexSubgroup_top

/-- If the value group has only finitely many convex subgroups, the rank is their number minus one. -/
theorem valuationRank_eq_natCard_sub_one
    [Finite {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H}] :
    valuationRank V = (Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} - 1 : ℕ) := by
  have : Nonempty {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} :=
    ⟨⟨⊤, isConvexSubgroup_top⟩⟩
  have : Finite {H : Subgroup V.ValueGroupˣ | IsConvexSubgroup H} :=
    ‹Finite {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H}›
  have hpos := Nat.card_pos (α := {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H})
  have h := valuationRank_add_one V
  rw [Set.encard, ENat.card_eq_coe_natCard] at h
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp fun ht : valuationRank V = ⊤ => by
    rw [ht, top_add] at h
    exact ENat.top_ne_natCast _ h
  rw [← hm] at h ⊢
  have h' : m + 1 = Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} := by
    exact_mod_cast h
  exact_mod_cast (Nat.eq_sub_of_add_eq h')

/-- **Proposition 4.1.4(b), the dimension.** The Krull dimension of a valuation ring is the rank of its valuation, `rk v = dim O_v`, also when both are infinite. -/
theorem ringKrullDim_eq_valuationRank : ringKrullDim V = valuationRank V := by
  rcases finite_or_infinite {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} with hC | hC
  · rw [ringKrullDim_eq_natCard_convexSubgroup_sub_one, valuationRank_eq_natCard_sub_one]
    rfl
  · have : Infinite (PrimeSpectrum V) :=
      (primeSpectrumEquivConvexSubgroup V).infinite_iff.mpr hC
    have hinf : (valuationRank V) = ⊤ := Set.encard_eq_top_iff.mpr
      ((Set.infinite_coe_iff.mp hC).sdiff (Set.finite_singleton ⊤))
    rw [hinf]
    exact krullDim_eq_top_of_infinite fun P Q =>
      Std.Total.total (r := fun I J : Ideal V => I ≤ J) P.asIdeal Q.asIdeal

/-- **Proposition 4.1.4(c).** The rank of a valuation is at most its rational rank, `rk v ≤ rr(v)`. The rational rank is a cardinal, read in `ℕ∞`. -/
theorem valuationRank_le_valuationRationalRank :
    valuationRank V ≤ Cardinal.toENat (valuationRationalRank V) := by
  rcases lt_or_ge (valuationRationalRank V) Cardinal.aleph0 with hr | hr
  · obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hr
    obtain ⟨hfin, hcard⟩ := IsConvexSubgroup.finite_and_card_le hr
    rw [hr, Cardinal.toENat_nat, valuationRank_eq_natCard_sub_one]
    exact_mod_cast Nat.sub_le_iff_le_add.mpr hcard
  · rw [Cardinal.toENat_eq_top.mpr hr]
    exact le_top

variable {V}

/-- The maximal ideal of the coarsening of `V` along `Δ_𝔭` meets `V` in `𝔭`. -/
theorem idealOfLE_coarsening_subgroupOfIdeal (P : Ideal V) [P.IsPrime] :
    V.idealOfLE (coarsening V (subgroupOfIdeal V P)) (le_coarsening V _) = P := by
  conv_rhs => rw [← idealOfSubgroup_subgroupOfIdeal V P]
  ext x
  rw [mem_idealOfSubgroup, ← mem_nonunits_coarsening_iff]
  exact (ValuationSubring.coe_mem_nonunits_iff (A := coarsening V (subgroupOfIdeal V P))
    (a := V.inclusion _ (le_coarsening V _) x)).symm

/-- The localization `O_𝔭` of `V` at a prime `𝔭` (Mathlib's `ValuationSubring.ofPrime`) is the coarsening of `V` along the convex subgroup `Δ_𝔭`. -/
theorem coarsening_subgroupOfIdeal (P : Ideal V) [P.IsPrime] :
    coarsening V (subgroupOfIdeal V P) = V.ofPrime P := by
  have key : ∀ (I : Ideal V) [I.IsPrime], I = P → V.ofPrime I = V.ofPrime P := by
    rintro I _ rfl
    rfl
  exact (V.ofPrime_idealOfLE _ (le_coarsening V _)).symm.trans
    (key _ (idealOfLE_coarsening_subgroupOfIdeal P))

/-- **Proposition 4.1.4(d).** Let `𝔭` be a prime of `V`, with convex subgroup `Δ = Δ_𝔭`, and let `W` be the coarsening of `V` along `Δ`.

1. `W` is the localization `O_𝔭`.
2. The maximal ideal of `W` meets `V` in `𝔭`.
3. The value group of `W` is `Γ_v / Δ`.
4. The image `O/𝔭` of `V` in the residue field `κ(𝔭)` of `W` is a valuation ring of `κ(𝔭)` (`Singularity.ValuationSubring.reductionOfLE`), and its value group is `Δ`.
5. `V` is the preimage of `O/𝔭` under the residue map `W → κ(𝔭)`. -/
theorem valuationSubring_composite (P : Ideal V) [P.IsPrime] :
    coarsening V (subgroupOfIdeal V P) = V.ofPrime P ∧
      V.idealOfLE (coarsening V (subgroupOfIdeal V P)) (le_coarsening V _) = P ∧
      Nonempty (V.ValueGroupˣ ⧸ subgroupOfIdeal V P ≃*
        (coarsening V (subgroupOfIdeal V P)).ValueGroupˣ) ∧
      Nonempty ((ValuationSubring.reductionOfLE (le_coarsening V (subgroupOfIdeal V P))).ValueGroupˣ
        ≃* subgroupOfIdeal V P) ∧
      ∀ x : coarsening V (subgroupOfIdeal V P),
        residue _ x ∈ ValuationSubring.reductionOfLE (le_coarsening V (subgroupOfIdeal V P)) ↔
          (x : K) ∈ V :=
  ⟨coarsening_subgroupOfIdeal P, idealOfLE_coarsening_subgroupOfIdeal P,
    nonempty_mulEquiv_valueGroup_coarsening V (isConvexSubgroup_subgroupOfIdeal V P),
    nonempty_mulEquiv_valueGroup_reductionOfLE_coarsening V (isConvexSubgroup_subgroupOfIdeal V P),
    ValuationSubring.residue_mem_reductionOfLE_iff _⟩

end Singularity.Monomialization
