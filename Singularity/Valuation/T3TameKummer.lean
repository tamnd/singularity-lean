/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TameDescent
import Singularity.Valuation.T3TameClosedField
import Singularity.Valuation.T3OrthogonalPerturb
import Singularity.Valuation.T3PBasisClosure
import Singularity.Valuation.T3ClosurePDegree
import Singularity.Valuation.T3TypeFourSplit
import Singularity.Valuation.T3TameClosureType
import Mathlib.FieldTheory.Galois.Basic

/-!
# The tame descent in the Kummer case

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K2. It proves the inputs of the tame descent of Volume 9, Section 7.4, of the handbook in the Kummer case, with plain hypotheses only.

## Main results

* `Singularity.T3TameKummer.TameBaseChange.ofKummer`: Lemma 7.4.39, parts 1 and 3, in the Kummer case. Let `κ ≤ M` be closed, with `κ` algebraically closed in `M`, a valuation that is not trivial on `κ` and an algebraically closed residue field. Let `B` be a finite set with `b ^ N ∈ κ` for each `b ∈ B`, and let `p` not divide `N`. Put `l = κ(B)`, `Ml = M(B)` and `G = Gal(Ml | M)`. Then `G` acts on `Ml` as the structure `T3TameBaseChange.TameBaseChange` asks: it fixes exactly `M`, it maps `l` into `l`, it acts faithfully on `l`, and it keeps the valuation. The group `G` is commutative (`kummerCommGroup`), and `p` does not divide its order (`not_dvd_card`).
* `Singularity.T3TameKummer.algClosed_of_tameBaseChange`: Lemma 7.4.39, part 2: `l` is algebraically closed in `Ml`.
* `Singularity.T3TameKummer.isAlgApprox_of_tameBaseChange` and `Singularity.T3TameKummer.isOneDimTypeFour_of_le`: `Ml` is one-dimensional of type 4 over `l`.
* `Singularity.T3TameKummer.exists_generator_of_kummer`: Theorem 7.4.41, part 1, in the Kummer case. If `Ml` lies in the closure of `l(Y)` for some `Y ∈ Ml`, then there is `T ∈ M` such that `M` is the closure of `κ(T)`, and `T` is split over `κ`: `dist(T, κ) = dist(T, κ^a)`. `tameGeneratorDescent_of_finset` is the same conclusion in the form `M ⊆ closure (κ(T))`.
* `Singularity.T3TameKummer.tameGeneratorDescent_of_kummer`: the same for a Kummer field `T3TameClosureDescent.IsKummerField`, in the form of the hypothesis `hdesc` of `T3TameClosureDescent.exists_generator`. `algClosed_sup_of_isKummerField` is its hypothesis `hreg`.
* `Singularity.T3TameClosureDescent.exists_generator'`: Theorem 7.13.35 (Theorem B) with `hreg` and `hdesc` proved. In their place it asks that `K` is one-dimensional of type 4 over `k` and that `k` is algebraically closed in `K`.
* `Singularity.T3TameKummer.tameKummerDescentStatement_holds` and `Singularity.T3TameKummer.kummerRegularStatement_holds`: the statements `T3TypeFourSplit.TameKummerDescentStatement` and `T3TypeFourSplit.KummerRegularStatement` of box K4 hold.
* `Singularity.T3TameKummer.temkinTypeFourSplit_of_generator` and `Singularity.T3TameKummer.temkinSplitDiscOver_of_generator`: `TemkinTypeFourSplit p` and `TemkinSplitDiscOver p` from Theorem A (`T3TypeFourSplit.TypeFourGeneratorStatement p`) alone.

## The proof

The group. Each `σ ∈ G` maps `b ∈ B` to `ζ b`, with `ζ ^ N = 1` (`exists_root_mul`). The roots of unity of order `N` lie in `κ` (`T3TameBaseChange.roots_mem_of_isClosed`). So `G` is commutative, `σ ^ N = 1` for each `σ`, and `p` does not divide the order of `G` by the theorem of Cauchy. The polynomials `X ^ N - b ^ N` are separable and split in `M(B)`, so `M(B)` is a Galois extension of `M`, and the fixed field of `G` is `M`. The field `M` is complete, so its valuation extends uniquely to `M(B)`, and each `σ` keeps the valuation (`T3ClosurePDegree.isHenselianIn_of_isClosed`).

Part 2. Let `x ∈ Ml` be algebraic over `l`. Then `x` is algebraic over `κ`, and so is each `σ(x)` and each component `x_χ`. The element `ϖ_χ⁻¹ x_χ` lies in `M` and is algebraic over `κ`, so it lies in `κ`. So `x = Σ_χ ϖ_χ (ϖ_χ⁻¹ x_χ)` lies in `l`.

Type 4. A coordinate `z` of `M` over `κ` is a coordinate of `Ml` over `l`: add the elements of `B` to the finite set of generators. Each nonzero `x ∈ Ml` is near an element that is algebraic over `l`: approximate each `ϖ_χ⁻¹ x_χ ∈ M` by an element that is algebraic over `κ`, and use `v (x_χ) ≤ v (x)`.

## The scope

* The field `κ(B)` is closed (fact (F1), `T3PBasisClosure.isClosed_closure_union`), so it is equal to its closure. The same holds for `M(B)`. The theorems use `Subfield.closure (κ ∪ B)` and `Subfield.closure (M ∪ B)`.
* Part 2 of Theorem 7.4.41 (a base that is not perfect) is not in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.38, Lemma 7.4.39 and Theorem 7.4.41.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), 65-119, Section 3.1 and Section 3.2.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Finset

namespace Singularity

namespace T3TameKummer

open T3SplitCoordinate T3TameBaseChange T3QuotedInputs T3TameDescent

variable {Ω : Type*} [Field Ω]

/-! ### Algebraic elements -/

section Algebraic

/-- **Algebraic elements along an injective ring map.** If `f : R → S` is injective and commutes with the maps to `Ω`, then each element that is algebraic over `R` is algebraic over `S`. -/
theorem isAlgebraic_of_injective {R S : Type*} [CommRing R] [CommRing S] [Algebra R Ω]
    [Algebra S Ω] (f : R →+* S) (hf : Function.Injective f)
    (hfΩ : ∀ a, algebraMap S Ω (f a) = algebraMap R Ω a) {β : Ω} (hβ : IsAlgebraic R β) :
    IsAlgebraic S β := by
  obtain ⟨P, hP0, hP⟩ := hβ
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP0, ?_⟩
  rw [aeval_def, eval₂_map, show (algebraMap S Ω).comp f = algebraMap R Ω from RingHom.ext hfΩ,
    ← aeval_def]
  exact hP

/-- **Algebraic elements over a larger subfield.** If `R ≤ S` and `β` is algebraic over `R`, then `β` is algebraic over `S`. -/
theorem isAlgebraic_mono {R S : Subfield Ω} (h : R ≤ S) {β : Ω} (hβ : IsAlgebraic R β) :
    IsAlgebraic S β :=
  isAlgebraic_of_injective (Subfield.inclusion h) (Subfield.inclusion h).injective
    (fun _ => rfl) hβ

/-- **Algebraic over an algebraic field.** Let each element of `l` be algebraic over `k`. Then each element of `Ω` that is algebraic over `l` is algebraic over `k`. -/
theorem isAlgebraic_trans {k l : Subfield Ω} (hl : ∀ y ∈ l, IsAlgebraic k y) {x : Ω}
    (hx : IsAlgebraic l x) : IsAlgebraic k x := by
  let A := algebraicClosure k Ω
  have h1 : IsAlgebraic A.toSubfield x :=
    isAlgebraic_mono (fun y hy => mem_algebraicClosure_iff.2 (hl y hy)) hx
  have h2 : IsAlgebraic A x := isAlgebraic_of_injective
    { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b hab => Subtype.ext (congrArg (fun t : A => (t : Ω)) hab)) (fun _ => rfl) h1
  exact h2.restrictScalars k

/-- **A field with all `p`-th roots is perfect.** -/
theorem perfectField_of_forall_pow (p : ℕ) [Fact p.Prime] [CharP Ω p] {k : Subfield Ω}
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) : PerfectField k := by
  have : CharP k p := (RingHom.charP_iff_charP k.subtype p).2 inferInstance
  have : PerfectRing k p := PerfectRing.ofSurjective k p fun a =>
    let ⟨b, hb, hba⟩ := hkp a a.2
    ⟨⟨b, hb⟩, Subtype.ext (by simp only [frobenius_def, SubmonoidClass.coe_pow]; exact hba)⟩
  exact PerfectRing.toPerfectField k p

/-- The field `F(S)` as a subfield of `Ω` is the subfield that `F` and `S` generate. -/
theorem toSubfield_adjoin (F : Subfield Ω) (S : Set Ω) :
    (adjoin F S).toSubfield = Subfield.closure ((F : Set Ω) ∪ S) := by
  rw [adjoin_toSubfield]
  congr
  ext y
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-- An element with a power in `F` is integral over `F`. -/
theorem isIntegral_of_pow_mem {F : Subfield Ω} {N : ℕ} (hN : N ≠ 0) {b : Ω} (hb : b ^ N ∈ F) :
    IsIntegral F b :=
  ⟨X ^ N - C (⟨b ^ N, hb⟩ : F), monic_X_pow_sub_C _ hN, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_self _⟩

/-- A limit of elements of `A` is a limit of elements of each larger set. -/
theorem isLimit_mono {W : ValuationSubring Ω} {A A' : Set Ω} (h : A ⊆ A') {y : Ω}
    (hy : IsLimit W A y) : IsLimit W A' y := fun z hz =>
  let ⟨a, ha, h'⟩ := hy z hz
  ⟨a, h ha, h'⟩

end Algebraic

/-! ### The tame base change: part 2 and the type 4 -/

section Generic

variable [Valued Ω ℝ≥0] {κ M l Ml : Subfield Ω} {G : Type*} [CommGroup G] [Fintype G]

/-- Each `σ ∈ G` maps an element that is algebraic over `κ` to an element that is algebraic over `κ`. -/
theorem isAlgebraic_act (B : TameBaseChange κ M l Ml G) (σ : G) (x : Ml)
    (h : IsAlgebraic κ (x : Ω)) : IsAlgebraic κ (B.act σ x : Ω) := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨P, hP0, ?_⟩
  let i : κ →+* Ml := Subfield.inclusion (B.κ_le_M.trans B.M_le)
  have hi : ∀ y : Ml, ((P.eval₂ i y : Ml) : Ω) = aeval (y : Ω) P := fun y => by
    rw [aeval_def]
    have := Polynomial.hom_eval₂ P i Ml.subtype y
    rw [show Ml.subtype.comp i = algebraMap κ Ω from RingHom.ext fun _ => rfl] at this
    exact this
  have h0 : P.eval₂ i x = 0 := Subtype.ext ((hi x).trans hP)
  have hfix : (B.act σ : Ml ≃+* Ml).toRingHom.comp i = i :=
    RingHom.ext fun c => B.fix σ (i c) (B.κ_le_M c.2)
  have h1 : P.eval₂ i (B.act σ x) = 0 := by
    have := Polynomial.hom_eval₂ P i (B.act σ : Ml ≃+* Ml).toRingHom x
    rw [h0, map_zero, hfix] at this
    exact this.symm
  rw [← hi, h1]
  rfl

/-- Each component `x_χ` of an element that is algebraic over `κ` is algebraic over `κ`. -/
theorem isAlgebraic_comp (B : TameBaseChange κ M l Ml G) (χ : MulChar G Ω) (x : Ml)
    (h : IsAlgebraic κ (x : Ω)) : IsAlgebraic κ (B.comp χ x : Ω) := by
  refine mem_algebraicClosure_iff.1 ?_
  rw [T3TameBaseChange.TameBaseChange.coe_comp]
  refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (sum_mem fun σ _ => mul_mem (inv_mem ?_) ?_)
  · exact (algebraicClosure κ Ω).algebraMap_mem ⟨χ σ, B.chi_mem_κ χ σ⟩
  · exact mem_algebraicClosure_iff.2 (isAlgebraic_act B σ x h)

/-- The component does not increase the value, when `v n = 1`. -/
theorem valuation_comp_le (B : TameBaseChange κ M l Ml G)
    (hn : Valued.v (Fintype.card G : Ω) = 1) (χ : MulChar G Ω) (z : Ml) :
    Valued.v (B.comp χ z : Ω) ≤ Valued.v (z : Ω) := by
  rw [T3TameBaseChange.TameBaseChange.coe_comp, map_mul, map_inv₀, hn, inv_one, one_mul]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  rw [map_mul, map_inv₀, MulChar.valuation_apply, inv_one, one_mul, B.valuation]

variable [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- **The field `l` is algebraically closed in `Ml`** (Lemma 7.4.39, part 2). Let `x ∈ Ml` be algebraic over `l`. Then `x` is algebraic over `κ`, so each `ϖ_χ⁻¹ x_χ ∈ M` is algebraic over `κ` and lies in `κ`, and `x = Σ_χ x_χ` lies in `l`. -/
theorem algClosed_of_tameBaseChange (B : TameBaseChange κ M l Ml G)
    (hp : ¬ p ∣ Fintype.card G) : ∀ x ∈ Ml, IsAlgebraic l x → x ∈ l := by
  classical
  have : Fintype (MulChar G Ω) := Fintype.ofFinite _
  have : HasEnoughRootsOfUnity Ω (Monoid.exponent Gˣ) := hasEnoughRootsOfUnity p hp
  have hn0 : (Fintype.card G : Ω) ≠ 0 := T3TameBaseChange.natCast_ne_zero (Ω := Ω) p hp
  intro x hx hxl
  set xM : Ml := ⟨x, hx⟩
  have hxκ : IsAlgebraic κ (xM : Ω) := isAlgebraic_trans B.isAlgebraic hxl
  change (xM : Ω) ∈ l
  rw [← B.sum_comp hn0 xM]
  refine sum_mem fun χ _ => ?_
  obtain ⟨w, hw0, hwl, hw⟩ := B.exists_varpi hn0 χ
  have hw0' : (w : Ω) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hmM := B.inv_mul_comp_mem χ hw xM
  have hmalg : IsAlgebraic κ ((w : Ω)⁻¹ * B.comp χ xM) :=
    mem_algebraicClosure_iff.1 (mul_mem (inv_mem (mem_algebraicClosure_iff.2 (B.isAlgebraic _ hwl)))
      (mem_algebraicClosure_iff.2 (isAlgebraic_comp B χ xM hxκ)))
  have hmκ := B.algClosed _ hmM hmalg
  have e : (B.comp χ xM : Ω) = w * ((w : Ω)⁻¹ * B.comp χ xM) := by
    rw [← mul_assoc, mul_inv_cancel₀ hw0', one_mul]
  rw [e]
  exact mul_mem hwl (B.κ_le_l hmκ)

/-- **The approximation passes to `l ≤ Ml`.** If each nonzero element of `M` is near an element that is algebraic over `κ`, then each nonzero element of `Ml` is near an element that is algebraic over `l`. Approximate each `ϖ_χ⁻¹ x_χ ∈ M`, and use `v (x_χ) ≤ v (x)`. -/
theorem isAlgApprox_of_tameBaseChange (B : TameBaseChange κ M l Ml G)
    (hp : ¬ p ∣ Fintype.card G)
    (hM : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring κ M) :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring l Ml := by
  classical
  have : Fintype (MulChar G Ω) := Fintype.ofFinite _
  have : HasEnoughRootsOfUnity Ω (Monoid.exponent Gˣ) := hasEnoughRootsOfUnity p hp
  have hn1 : Valued.v (Fintype.card G : Ω) = 1 := T3TameBaseChange.valuation_natCast_eq_one (Ω := Ω) p hp
  have hn0 : (Fintype.card G : Ω) ≠ 0 := T3TameBaseChange.natCast_ne_zero (Ω := Ω) p hp
  rw [T3TameClosedField.isAlgApprox_iff] at hM ⊢
  intro x hx hx0
  set xM : Ml := ⟨x, hx⟩
  have hvx : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  have hch : ∀ χ : MulChar G Ω, ∃ β : Ω, IsAlgebraic l β ∧
      Valued.v ((B.comp χ xM : Ω) - β) < Valued.v x := by
    intro χ
    by_cases h0 : (B.comp χ xM : Ω) = 0
    · exact ⟨0, isAlgebraic_zero, by rw [h0, sub_zero, map_zero]; exact hvx⟩
    obtain ⟨w, hw0, hwl, hw⟩ := B.exists_varpi hn0 χ
    have hw0' : (w : Ω) ≠ 0 := fun h => hw0 (Subtype.ext h)
    have hmM := B.inv_mul_comp_mem χ hw xM
    have hm0 : (w : Ω)⁻¹ * B.comp χ xM ≠ 0 := mul_ne_zero (inv_ne_zero hw0') h0
    obtain ⟨α, hα, hαm⟩ := hM _ hmM hm0
    refine ⟨w * α, ?_, ?_⟩
    · have h1 : (w : Ω) ∈ algebraicClosure l Ω := (algebraicClosure l Ω).algebraMap_mem ⟨w, hwl⟩
      have h2 : α ∈ algebraicClosure l Ω :=
        mem_algebraicClosure_iff.2 (isAlgebraic_mono B.κ_le_l hα)
      exact mem_algebraicClosure_iff.1 (mul_mem h1 h2)
    · have e : (B.comp χ xM : Ω) - w * α = w * ((w : Ω)⁻¹ * B.comp χ xM - α) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hw0', one_mul]
      have e2 : (B.comp χ xM : Ω) = w * ((w : Ω)⁻¹ * B.comp χ xM) := by
        rw [← mul_assoc, mul_inv_cancel₀ hw0', one_mul]
      rw [e, map_mul]
      calc Valued.v (w : Ω) * Valued.v ((w : Ω)⁻¹ * B.comp χ xM - α)
          < Valued.v (w : Ω) * Valued.v ((w : Ω)⁻¹ * B.comp χ xM) :=
            mul_lt_mul_of_pos_left hαm (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hw0'))
        _ = Valued.v (B.comp χ xM : Ω) := by rw [← map_mul, ← e2]
        _ ≤ Valued.v x := valuation_comp_le B hn1 χ xM
  choose β hβ hβv using hch
  refine ⟨∑ χ, β χ, mem_algebraicClosure_iff.1
    (sum_mem fun χ _ => mem_algebraicClosure_iff.2 (hβ χ)), ?_⟩
  have e : x - ∑ χ, β χ = ∑ χ, ((B.comp χ xM : Ω) - β χ) := by
    rw [Finset.sum_sub_distrib, B.sum_comp hn0 xM]
  rw [e]
  exact Valuation.map_sum_lt _ hvx.ne' fun χ _ => hβv χ

end Generic

/-! ### Type 4 after the adjunction of a finite set -/

section TypeFour

/-- **Type 4 after the adjunction of a finite set** (Lemma 7.4.39, the first claim of part 3, the coordinate). Let `K` be one-dimensional of type 4 over `k`, and let `k ≤ l` with `l` algebraic over `k`, and `K ≤ Ml ≤ K(B)` for a finite set `B ⊆ Ml` of elements that are roots of nonzero polynomials with coefficients in `l`. If `Ml` is approximated by the elements that are algebraic over `l`, then `Ml` is one-dimensional of type 4 over `l`. -/
theorem isOneDimTypeFour_of_le {W : ValuationSubring Ω} {k K l Ml : Subfield Ω}
    (hT : IsOneDimTypeFour W k K) (hkl : k ≤ l) (hlMl : l ≤ Ml)
    (hlalg : ∀ x ∈ l, IsAlgebraic k x) (hKMl : K ≤ Ml) (B : Finset Ω)
    (hMl : Ml ≤ Subfield.closure ((K : Set Ω) ∪ B)) (hBMl : ∀ b ∈ B, b ∈ Ml)
    (hBpoly : ∀ b ∈ B, ∃ f : Polynomial Ω, f ≠ 0 ∧ (∀ i, f.coeff i ∈ l) ∧ f.eval b = 0)
    (happrox : IsAlgApprox W l Ml) : IsOneDimTypeFour W l Ml := by
  classical
  obtain ⟨z, hzK, hzlim, G0, hG0, hG0span⟩ := hT.coord
  have hsub : {x | IsLimit W (Subfield.closure (insert z (k : Set Ω))) x} ⊆
      {x | IsLimit W (Subfield.closure (insert z (l : Set Ω))) x} := fun x hx =>
    isLimit_mono (Subfield.closure_mono (Set.insert_subset_insert hkl)) hx
  refine ⟨hlMl, ⟨z, hKMl hzK, fun h => hzlim (isLimit_mono (fun y hy => ?_) h), G0 ∪ B,
    fun g hg => ?_, fun y hy => ?_⟩, happrox⟩
  · exact isAlgebraic_trans hlalg hy
  · rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨hgK, f, hf0, hfc, hfg⟩ := hG0 g hg
      exact ⟨hKMl hgK, f, hf0, fun i => hsub (hfc i), hfg⟩
    · obtain ⟨f, hf0, hfc, hfg⟩ := hBpoly g hg
      exact ⟨hBMl g hg, f, hf0, fun i => isLimit_of_mem W
        (Subfield.subset_closure (Set.mem_insert_of_mem _ (hfc i))), hfg⟩
  · refine (Subfield.closure_le.2 (Set.union_subset (fun x hx => ?_) (fun b hb => ?_))) (hMl hy)
    · exact Subfield.closure_mono (Set.union_subset_union (by simp) hsub) (hG0span x hx)
    · exact Subfield.subset_closure (Or.inl (by simp [hb]))

end TypeFour

/-! ### The Kummer extension -/

section Kummer

variable {K : Subfield Ω} {B : Finset Ω} {N : ℕ}

/-- **The action on a generator** (Lemma 7.4.39, part 4, in the Kummer case). Each `σ ∈ Gal(K(B) | K)` maps `b ∈ B` to `c b` with `c ^ N = 1`. -/
theorem exists_root_mul (hpow : ∀ b ∈ B, b ^ N ∈ K)
    (σ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) {b : Ω} (hb : b ∈ B) :
    ∃ c : Ω, c ^ N = 1 ∧ (σ ⟨b, subset_adjoin K _ hb⟩ : Ω) = c * b := by
  by_cases h0 : b = 0
  · refine ⟨1, one_pow N, ?_⟩
    have : (⟨b, subset_adjoin K _ hb⟩ : adjoin K (B : Set Ω)) = 0 := Subtype.ext h0
    rw [this, map_zero, h0, mul_zero]
    rfl
  · set y : adjoin K (B : Set Ω) := ⟨b, subset_adjoin K _ hb⟩
    have hyN : y ^ N = algebraMap K (adjoin K (B : Set Ω)) ⟨b ^ N, hpow b hb⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_pow]; rfl)
    have hσN : (σ y : Ω) ^ N = b ^ N := by
      rw [← IntermediateField.coe_pow, ← map_pow, hyN, AlgEquiv.commutes]
      rfl
    have hc : ((σ y : Ω) / b) ^ N = 1 := by rw [div_pow, hσN, div_self (pow_ne_zero _ h0)]
    exact ⟨_, hc, by rw [div_mul_cancel₀ _ h0]⟩

/-- The action on a generator, as an equation in `K(B)`. -/
theorem exists_algebraMap_mul (hpow : ∀ b ∈ B, b ^ N ∈ K) (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K)
    (σ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) {b : Ω} (hb : b ∈ B) :
    ∃ c : K, c ^ N = 1 ∧ σ ⟨b, subset_adjoin K _ hb⟩ =
      algebraMap K (adjoin K (B : Set Ω)) c * ⟨b, subset_adjoin K _ hb⟩ := by
  obtain ⟨c, hc, hσ⟩ := exists_root_mul hpow σ hb
  exact ⟨⟨c, hμ c hc⟩, Subtype.ext hc, Subtype.ext hσ⟩

/-- Two automorphisms of `K(B)` over `K` that agree on `B` are equal. -/
theorem algEquiv_ext_of_gen {σ τ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)}
    (h : ∀ b (hb : b ∈ B), σ ⟨b, subset_adjoin K _ hb⟩ = τ ⟨b, subset_adjoin K _ hb⟩) :
    σ = τ :=
  AlgEquiv.coe_toAlgHom_injective (adjoin_algHom_ext K fun x hx => h x hx)

/-- **The group is commutative** (Lemma 7.4.39, part 4, the first claim, in the Kummer case). -/
noncomputable abbrev kummerCommGroup (hpow : ∀ b ∈ B, b ^ N ∈ K)
    (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K) :
    CommGroup (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) :=
  { (inferInstance : Group (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω))) with
    mul_comm := fun σ τ => algEquiv_ext_of_gen fun b hb => by
      obtain ⟨c, -, hc⟩ := exists_algebraMap_mul hpow hμ σ hb
      obtain ⟨d, -, hd⟩ := exists_algebraMap_mul hpow hμ τ hb
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hd, map_mul, AlgEquiv.commutes, hc, map_mul,
        AlgEquiv.commutes, hd]
      ring }

/-- **The order of each automorphism divides `N`.** -/
theorem pow_eq_one (hpow : ∀ b ∈ B, b ^ N ∈ K) (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K)
    (σ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) : σ ^ N = 1 := by
  refine algEquiv_ext_of_gen fun b hb => ?_
  obtain ⟨c, hcN, hc⟩ := exists_algebraMap_mul hpow hμ σ hb
  have key : ∀ n : ℕ, (σ ^ n) ⟨b, subset_adjoin K _ hb⟩ =
      algebraMap K (adjoin K (B : Set Ω)) (c ^ n) * ⟨b, subset_adjoin K _ hb⟩ := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hc, pow_succ', map_mul]
      ring
  rw [key, hcN, map_one, one_mul]
  rfl

/-- **The order of the group is prime to `p`** (Lemma 7.4.39, part 4). An element of order `p` would have `p ∣ N`. -/
theorem not_dvd_card (p : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N) (hpow : ∀ b ∈ B, b ^ N ∈ K)
    (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K)
    [Fintype (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω))] :
    ¬ p ∣ Fintype.card (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) := by
  intro hdvd
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card p hdvd
  exact hN (hσ ▸ orderOf_dvd_of_pow_eq_one (pow_eq_one hpow hμ σ))

variable [Valued Ω ℝ≥0]

/-- **The Kummer extension is a Galois extension** (Lemma 7.4.39, part 1, in the Kummer case). The polynomials `X ^ N - b ^ N` are separable, since `p` does not divide `N`, and they split in `K(B)`, since the roots of unity of order `N` lie in `K`. -/
theorem isGalois (p : ℕ) [Fact p.Prime] [CharP Ω p] (hN : ¬ p ∣ N)
    (hpow : ∀ b ∈ B, b ^ N ∈ K) (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K) [IsAlgClosed Ω] :
    IsGalois K (adjoin K (B : Set Ω)) := by
  have hN0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  have hint : ∀ b ∈ B, IsIntegral K b := fun b hb => isIntegral_of_pow_mem hN0 (hpow b hb)
  have hNK : (N : K) ≠ 0 := fun h => by
    have h2 := map_natCast K.subtype N
    rw [h, map_zero] at h2
    exact T3TameBaseChange.natCast_ne_zero (Ω := Ω) p hN h2.symm
  have haev : ∀ b (hb : b ∈ B), aeval b (X ^ N - C (⟨b ^ N, hpow b hb⟩ : K)) = 0 :=
    fun b hb => by
      rw [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_self _
  have hroot : ∀ b ∈ B, ∀ y : Ω, aeval y (minpoly K b) = 0 → y ∈ adjoin K (B : Set Ω) := by
    intro b hb y hy
    obtain ⟨q, hq⟩ := minpoly.dvd K b (haev b hb)
    have hyN : y ^ N = b ^ N := by
      have h0 : aeval y (X ^ N - C (⟨b ^ N, hpow b hb⟩ : K)) = 0 := by
        rw [hq, map_mul, hy, zero_mul]
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
      exact h0
    by_cases h0 : b = 0
    · rw [h0, zero_pow hN0, pow_eq_zero_iff hN0] at hyN
      rw [hyN]
      exact zero_mem _
    · have hc : (y / b) ^ N = 1 := by rw [div_pow, hyN, div_self (pow_ne_zero _ h0)]
      rw [show y = y / b * b by rw [div_mul_cancel₀ _ h0]]
      exact mul_mem ((adjoin K (B : Set Ω)).algebraMap_mem ⟨y / b, hμ _ hc⟩)
        (subset_adjoin K _ hb)
  have : FiniteDimensional K (adjoin K (B : Set Ω)) := finiteDimensional_adjoin hint
  rw [isGalois_iff]
  refine ⟨(isSeparable_adjoin_iff_isSeparable K Ω).2 fun b hb => ?_, normal_iff.2 fun x => ?_⟩
  · by_cases h0 : b = 0
    · rw [h0]
      simpa using isSeparable_algebraMap (K := Ω) (0 : K)
    · have ha : (⟨b ^ N, hpow b hb⟩ : K) ≠ 0 := fun h =>
        pow_ne_zero N h0 (congrArg Subtype.val h)
      exact (separable_X_pow_sub_C _ hNK ha).of_dvd (minpoly.dvd K b (haev b hb))
  · refine ⟨IsIntegral.of_finite K x, ?_⟩
    rw [IntermediateField.minpoly_eq]
    refine splits_of_mem_adjoin K Ω (fun b hb => ⟨hint b hb, ?_⟩) x.2
    exact IntermediateField.splits_of_splits (IsAlgClosed.splits _) fun y hy =>
      hroot b hb y (mem_rootSet.1 hy).2

/-- **The fixed field is `K`** (Lemma 7.4.39, part 1, in the Kummer case). -/
theorem mem_of_forall_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] (hN : ¬ p ∣ N)
    (hpow : ∀ b ∈ B, b ^ N ∈ K) (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K) [IsAlgClosed Ω]
    (x : adjoin K (B : Set Ω))
    (hx : ∀ σ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω), σ x = x) : (x : Ω) ∈ K := by
  have hN0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  have : FiniteDimensional K (adjoin K (B : Set Ω)) :=
    finiteDimensional_adjoin fun b hb => isIntegral_of_pow_mem hN0 (hpow b hb)
  have := isGalois p hN hpow hμ
  have h := (IsGalois.mem_bot_iff_fixed x).2 hx
  rw [IntermediateField.mem_bot] at h
  obtain ⟨c, hc⟩ := h
  rw [← hc]
  exact c.2

/-- **The automorphisms keep the valuation** (Lemma 7.4.39, part 3, in the Kummer case). The field `K` is closed in the complete field `Ω`, so its valuation extends uniquely to `K(B)`, and conjugate elements have the same value. -/
theorem valuation_algEquiv [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]
    (hKc : IsClosed (K : Set Ω)) (hKv : ∃ x ∈ K, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hint : ∀ b ∈ B, IsIntegral K b)
    (σ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) (x : adjoin K (B : Set Ω)) :
    Valued.v (σ x : Ω) = Valued.v (x : Ω) := by
  have : FiniteDimensional K (adjoin K (B : Set Ω)) := finiteDimensional_adjoin hint
  refine T3ClosurePDegree.isHenselianIn_of_isClosed hKc hKv (x : Ω) (σ x)
    (IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite K x)) ?_
  change minpoly K (x : Ω) = minpoly K ((σ x : adjoin K (B : Set Ω)) : Ω)
  rw [← IntermediateField.minpoly_eq, ← IntermediateField.minpoly_eq, minpoly.algEquiv_eq]

omit [Valued Ω ℝ≥0] in
/-- `σ` maps `k(B)` into `k(B)`: it multiplies each `b ∈ B` by a root of unity, which lies in `k`. -/
theorem mem_adjoin_of_algEquiv {k : Subfield Ω} (hkK : k ≤ K) (hpow : ∀ b ∈ B, b ^ N ∈ K)
    (hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ k)
    (σ : adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) {x : Ω}
    (hx : x ∈ adjoin k (B : Set Ω)) (hxM : x ∈ adjoin K (B : Set Ω)) :
    ((σ ⟨x, hxM⟩ : adjoin K (B : Set Ω)) : Ω) ∈ adjoin k (B : Set Ω) := by
  have hle : ∀ y, y ∈ adjoin k (B : Set Ω) → y ∈ adjoin K (B : Set Ω) := fun y hy => by
    have h := hy
    rw [← mem_toSubfield, toSubfield_adjoin] at h
    rw [← mem_toSubfield, toSubfield_adjoin]
    exact Subfield.closure_mono (Set.union_subset_union_left _ hkK) h
  refine adjoin_induction (F := k) (motive := fun x _ => ∀ hxM : x ∈ adjoin K (B : Set Ω),
    ((σ ⟨x, hxM⟩ : adjoin K (B : Set Ω)) : Ω) ∈ adjoin k (B : Set Ω)) ?_ ?_ ?_ ?_ ?_ hx hxM
  · intro b hb hbM
    obtain ⟨c, hc, hσ⟩ := exists_root_mul hpow σ hb
    rw [show ((σ ⟨b, hbM⟩ : adjoin K (B : Set Ω)) : Ω) = c * b from hσ]
    exact mul_mem ((adjoin k (B : Set Ω)).algebraMap_mem ⟨c, hμ c hc⟩) (subset_adjoin k _ hb)
  · intro c hcM
    have : (⟨algebraMap k Ω c, hcM⟩ : adjoin K (B : Set Ω)) =
        algebraMap K (adjoin K (B : Set Ω)) ⟨c, hkK c.2⟩ := rfl
    rw [this, AlgEquiv.commutes]
    exact (adjoin k (B : Set Ω)).algebraMap_mem c
  · intro x y hx hy ihx ihy hxyM
    have : (⟨x + y, hxyM⟩ : adjoin K (B : Set Ω)) = ⟨x, hle x hx⟩ + ⟨y, hle y hy⟩ := rfl
    rw [this, map_add]
    exact add_mem (ihx _) (ihy _)
  · intro x hx ihx hxM
    have : (⟨x⁻¹, hxM⟩ : adjoin K (B : Set Ω)) = (⟨x, hle x hx⟩)⁻¹ := rfl
    rw [this, map_inv₀]
    exact inv_mem (ihx _)
  · intro x y hx hy ihx ihy hxyM
    have : (⟨x * y, hxyM⟩ : adjoin K (B : Set Ω)) = ⟨x, hle x hx⟩ * ⟨y, hle y hy⟩ := rfl
    rw [this, map_mul]
    exact mul_mem (ihx _) (ihy _)

/-- The action of `Gal(K(B) | K)` on `K(B)` by ring automorphisms. -/
noncomputable def kummerAct :
    (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) →* RingAut (adjoin K (B : Set Ω)).toSubfield where
  toFun σ := σ.toRingEquiv
  map_one' := RingEquiv.ext fun _ => rfl
  map_mul' _ _ := RingEquiv.ext fun _ => rfl

variable [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]
  (p : ℕ) [Fact p.Prime] [CharP Ω p] {k : Subfield Ω}

/-- **The tame base change in the Kummer case** (Lemma 7.4.39, parts 1 and 3). Let `k ≤ K` be closed subfields of `Ω`, with `k` algebraically closed in `K`, a valuation that is not trivial on `k` and an algebraically closed residue field. Let `B` be a finite set with `b ^ N ∈ k` for each `b ∈ B`, and let `p` not divide `N`. Then `Gal(K(B) | K)` acts on `K(B)` with the fields of `T3TameBaseChange.TameBaseChange` for `k ≤ K`, `k ≤ k(B)` and `K(B)`. -/
noncomputable def TameBaseChange.ofKummer (hkK : k ≤ K) (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hKc : IsClosed (K : Set Ω)) (hcl : ∀ x ∈ K, IsAlgebraic k x → x ∈ k) (hN : ¬ p ∣ N)
    (hpow : ∀ b ∈ B, b ^ N ∈ k) [Fintype (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω))] :
    TameBaseChange k K (adjoin k (B : Set Ω)).toSubfield (adjoin K (B : Set Ω)).toSubfield
      (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) :=
  have hN0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  have hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ k := fun _ hζ =>
    roots_mem_of_isClosed hkc hkv hres (T3TameBaseChange.valuation_natCast_eq_one (Ω := Ω) p hN) hζ
  have hpowK : ∀ b ∈ B, b ^ N ∈ K := fun b hb => hkK (hpow b hb)
  have hμK : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K := fun ζ hζ => hkK (hμ ζ hζ)
  { act := kummerAct
    κ_le_M := hkK
    κ_le_l := fun x hx => (adjoin k (B : Set Ω)).algebraMap_mem ⟨x, hx⟩
    l_le := by
      rw [toSubfield_adjoin, toSubfield_adjoin]
      exact Subfield.closure_mono (Set.union_subset_union_left _ hkK)
    M_le := fun x hx => (adjoin K (B : Set Ω)).algebraMap_mem ⟨x, hx⟩
    isClosed_M := hKc
    algClosed := hcl
    isAlgebraic := fun x hx => by
      have : FiniteDimensional k (adjoin k (B : Set Ω)) :=
        finiteDimensional_adjoin fun b hb => isIntegral_of_pow_mem hN0 (hpow b hb)
      exact IntermediateField.isAlgebraic_iff.1
        (IsIntegral.of_finite k (⟨x, hx⟩ : adjoin k (B : Set Ω))).isAlgebraic
    map_mem := fun σ x hx => mem_adjoin_of_algEquiv hkK hpowK hμ σ hx x.2
    fix := fun σ x hx => σ.commutes ⟨x, hx⟩
    mem_of_fix := fun x hx => mem_of_forall_eq p hN hpowK hμK x hx
    faithful := fun σ hσ => by
      refine Classical.byContradiction fun h => hσ (algEquiv_ext_of_gen fun b hb => ?_)
      by_contra hne
      exact h ⟨⟨b, subset_adjoin K _ hb⟩, subset_adjoin k _ hb, hne⟩
    valuation := fun σ x => valuation_algEquiv hKc
      (let ⟨y, hy, hy'⟩ := hkv; ⟨y, hkK hy, hy'⟩)
      (fun b hb => isIntegral_of_pow_mem hN0 (hpowK b hb)) σ x
    roots := fun _ hζ => roots_mem_of_isClosed hkc hkv hres
      (T3TameBaseChange.valuation_natCast_eq_one (Ω := Ω) p (not_dvd_card p hN hpowK hμK)) hζ }

end Kummer

/-! ### The tame descent -/

section Descent

variable [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
  {k K : Subfield Ω}

omit [IsAlgClosed Ω] in
/-- **The field `F(B)` is closed** (fact (F1)). Let `F` be closed with a valuation that is not trivial on `F`, and let `b ^ N ∈ F` for each `b ∈ B`. -/
theorem isClosed_adjoin [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {F : Subfield Ω}
    (hFc : IsClosed (F : Set Ω)) (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (B : Finset Ω) {N : ℕ} (hN0 : N ≠ 0) (hpow : ∀ b ∈ B, b ^ N ∈ F) :
    IsClosed ((adjoin F (B : Set Ω)).toSubfield : Set Ω) := by
  rw [toSubfield_adjoin]
  exact T3PBasisClosure.isClosed_closure_union hFc hFv B fun b hb =>
    isIntegral_of_pow_mem hN0 (hpow b hb)

/-- **The tame descent in the Kummer case** (Theorem 7.4.41, part 1, with Lemma 7.4.39). Let `k ≤ K` be closed subfields of `Ω`, with `k` perfect, a valuation that is not trivial on `k`, an algebraically closed residue field, `K` one-dimensional of type 4 over `k`, and `k` algebraically closed in `K`. Let `B` be a finite set with `b ^ N ∈ k` for each `b ∈ B`, and let `p` not divide `N`. Put `l = k(B)` and `Ml = K(B)`. If `Ml` lies in the closure of `l(Y)` for some `Y ∈ Ml`, then there is `T ∈ K` such that `K` is the closure of `k(T)`, and `T` is split over `k`: its distance to `k` is equal to its distance to `k^a`. -/
theorem exists_generator_of_kummer [PerfectField k]
    (hk : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hK : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hcl : ∀ x ∈ K, IsAlgebraic k x → x ∈ k) (B : Finset Ω) {N : ℕ} (hN : ¬ p ∣ N)
    (hpow : ∀ b ∈ B, b ^ N ∈ k) {Y : Ω} (hYM : Y ∈ Subfield.closure ((K : Set Ω) ∪ B))
    (hY : (Subfield.closure ((K : Set Ω) ∪ B) : Set Ω) ⊆
      closure ((Subfield.closure ((k : Set Ω) ∪ B))⟮Y⟯ : Set Ω)) :
    ∃ T ∈ K, closure (k⟮T⟯ : Set Ω) = K ∧ ∃ D : ℝ≥0, IsSplitAt k T D := by
  classical
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := ⟨let ⟨x, _, hx⟩ := hkv; ⟨x, hx⟩⟩
  have hkc : IsClosed (k : Set Ω) := T3BaseChangeHR.isClosedField_iff.1 hk
  have hKc : IsClosed (K : Set Ω) := T3BaseChangeHR.isClosedField_iff.1 hK
  have hkK : k ≤ K := hT.le
  have hN0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  have hKv : ∃ x ∈ K, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    let ⟨y, hy, hy'⟩ := hkv
    ⟨y, hkK hy, hy'⟩
  have hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ k := fun _ hζ =>
    roots_mem_of_isClosed hkc hkv hres (T3TameBaseChange.valuation_natCast_eq_one (Ω := Ω) p hN) hζ
  have hpowK : ∀ b ∈ B, b ^ N ∈ K := fun b hb => hkK (hpow b hb)
  have hμK : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K := fun ζ hζ => hkK (hμ ζ hζ)
  have : FiniteDimensional K (adjoin K (B : Set Ω)) :=
    finiteDimensional_adjoin fun b hb => isIntegral_of_pow_mem hN0 (hpowK b hb)
  have : FiniteDimensional k (adjoin k (B : Set Ω)) :=
    finiteDimensional_adjoin fun b hb => isIntegral_of_pow_mem hN0 (hpow b hb)
  let : CommGroup (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) := kummerCommGroup hpowK hμK
  let D := TameBaseChange.ofKummer p hkK hkc hkv hres hKc hcl hN hpow
  have hp := not_dvd_card p hN hpowK hμK
  have hl : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (adjoin k (B : Set Ω)).toSubfield :=
    T3BaseChangeHR.isClosedField_iff.2 (isClosed_adjoin hkc hkv B hN0 hpow)
  have hMl : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (adjoin K (B : Set Ω)).toSubfield :=
    T3BaseChangeHR.isClosedField_iff.2 (isClosed_adjoin hKc hKv B hN0 hpowK)
  have hlv : ∃ x ∈ (adjoin k (B : Set Ω)).toSubfield, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    let ⟨y, hy, hy'⟩ := hkv
    ⟨y, D.κ_le_l hy, hy'⟩
  have : PerfectField (adjoin k (B : Set Ω)) := Algebra.IsAlgebraic.perfectField k
  have : PerfectField (adjoin k (B : Set Ω)).toSubfield := this
  have hTl : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (adjoin k (B : Set Ω)).toSubfield (adjoin K (B : Set Ω)).toSubfield := by
    refine isOneDimTypeFour_of_le hT D.κ_le_l D.l_le D.isAlgebraic D.M_le B
      (toSubfield_adjoin K _).le (fun b hb => subset_adjoin K _ hb) (fun b hb => ?_)
      (isAlgApprox_of_tameBaseChange p D hp hT.approx)
    refine ⟨X ^ N - C (b ^ N), X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN0) _, fun i => ?_,
      by simp⟩
    rw [coeff_sub, coeff_X_pow, coeff_C]
    refine sub_mem ?_ ?_
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact D.κ_le_l (hpow b hb)
      · exact zero_mem _
  have hs := (T3SplitCriterion.isSplitOver_iff p D.l_le hl hMl hlv).2
    (algClosed_of_tameBaseChange p D hp)
  rw [← toSubfield_adjoin, ← toSubfield_adjoin] at hY
  rw [← toSubfield_adjoin] at hYM
  obtain ⟨-, -, χ, w, -, -, -, -, -, hmem, hclos, -⟩ :=
    tameGeneratorDescent_of_isSplitOver p D hp hTl hs ⟨Y, hYM⟩ hY
  exact ⟨_, hmem, hclos, exists_isSplitAt_of_isAlgClosed p hT hk hK hkv hcl hmem hclos.ge⟩

/-- **The tame descent for a finite set of radicals** (Theorem 7.4.41, part 1, with Lemma 7.4.39). The hypotheses are those of `exists_generator_of_kummer`: `k ≤ K` closed, `k` perfect with a valuation that is not trivial on `k` and an algebraically closed residue field, `K` one-dimensional of type 4 over `k`, `k` algebraically closed in `K`, and `B` a finite set with `b ^ N ∈ k` for each `b ∈ B`, where `p` does not divide `N`. If `K(B)` lies in the closure of `k(B)(Y)` for some `Y ∈ K(B)`, then `K` lies in the closure of `k(T)` for some `T ∈ K`. -/
theorem tameGeneratorDescent_of_finset [PerfectField k]
    (hk : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hK : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hcl : ∀ x ∈ K, IsAlgebraic k x → x ∈ k) (B : Finset Ω) {N : ℕ} (hN : ¬ p ∣ N)
    (hpow : ∀ b ∈ B, b ^ N ∈ k) {Y : Ω} (hYM : Y ∈ Subfield.closure ((K : Set Ω) ∪ B))
    (hY : (Subfield.closure ((K : Set Ω) ∪ B) : Set Ω) ⊆
      closure ((Subfield.closure ((k : Set Ω) ∪ B))⟮Y⟯ : Set Ω)) :
    ∃ T ∈ K, (K : Set Ω) ⊆ closure (k⟮T⟯ : Set Ω) :=
  let ⟨T, hTK, h, _⟩ := exists_generator_of_kummer p hk hkv hres hK hT hcl B hN hpow hYM hY
  ⟨T, hTK, h.ge⟩

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- `K ⊔ k(B) = K(B)` for `k ≤ K`. -/
theorem sup_closure_union (hkK : k ≤ K) (B : Set Ω) :
    K ⊔ Subfield.closure ((k : Set Ω) ∪ B) = Subfield.closure ((K : Set Ω) ∪ B) := by
  refine le_antisymm (sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
    (Subfield.closure_mono (Set.union_subset_union_left _ hkK)))
    (Subfield.closure_le.2 (Set.union_subset (fun x hx => le_sup_left (a := K) hx)
      (fun x hx => le_sup_right (b := Subfield.closure ((k : Set Ω) ∪ B))
        (Subfield.subset_closure (Or.inr hx)))))

omit [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- The closure of `L(u)` as a set. -/
theorem coe_adjoinClosure (L : Subfield Ω) (u : Ω) :
    (T3PDegreeAtMostM.adjoinClosure L u : Set Ω) = closure (L⟮u⟯ : Set Ω) := by
  change closure (Subfield.closure (insert u (L : Set Ω)) : Set Ω) = _
  rw [← Set.union_singleton, ← toSubfield_adjoin]
  rfl

/-- **A Kummer field is algebraically closed in `K ⊔ M`** (Lemma 7.13.33, part 1, by Lemma 7.4.39, part 2). Let `k ≤ K` be closed, with `k` algebraically closed in `K`, a valuation that is not trivial on `k` and an algebraically closed residue field. Then each Kummer field `M` over `k` is algebraically closed in `K ⊔ M`. This is the hypothesis `hreg` of `T3TameClosureDescent.exists_generator`. -/
theorem algClosed_sup_of_isKummerField (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkK : k ≤ K)
    (hKc : IsClosed (K : Set Ω)) (hcl : ∀ x ∈ K, IsAlgebraic k x → x ∈ k) {M : Subfield Ω}
    (hM : T3TameClosureDescent.IsKummerField p k M) :
    ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M := by
  classical
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := ⟨let ⟨x, _, hx⟩ := hkv; ⟨x, hx⟩⟩
  obtain ⟨N, B, hN0, hpN, hB, rfl⟩ := hM
  have hN : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hpN
  have hpow : ∀ b ∈ B, b ^ N ∈ k := fun b hb => (hB b hb).2
  have hμ : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ k := fun _ hζ =>
    roots_mem_of_isClosed hkc hkv hres (T3TameBaseChange.valuation_natCast_eq_one (Ω := Ω) p hN) hζ
  have hpowK : ∀ b ∈ B, b ^ N ∈ K := fun b hb => hkK (hpow b hb)
  have hμK : ∀ ζ : Ω, ζ ^ N = 1 → ζ ∈ K := fun ζ hζ => hkK (hμ ζ hζ)
  have : FiniteDimensional K (adjoin K (B : Set Ω)) :=
    finiteDimensional_adjoin fun b hb => isIntegral_of_pow_mem hN0.ne' (hpowK b hb)
  let : CommGroup (adjoin K (B : Set Ω) ≃ₐ[K] adjoin K (B : Set Ω)) := kummerCommGroup hpowK hμK
  let D := TameBaseChange.ofKummer p hkK hkc hkv hres hKc hcl hN hpow
  intro x hx halg
  rw [sup_closure_union hkK, ← toSubfield_adjoin] at hx
  rw [← toSubfield_adjoin]
  exact algClosed_of_tameBaseChange p D (not_dvd_card p hN hpowK hμK) x hx
    (isAlgebraic_mono D.κ_le_l halg)

/-- **The tame descent in the Kummer case** (Theorem 7.4.41, part 1, with Lemma 7.4.39, applied with `κ = k`, `𝕄 = K` and `l = M`). This is the step 4 of Theorem B, the hypothesis `hdesc` of `T3TameClosureDescent.exists_generator`. Let `k ≤ K` be closed subfields of `Ω`. Assume that `k` is perfect, that the valuation is not trivial on `k`, that the residue field of `k` is algebraically closed, that `K` is one-dimensional of type 4 over `k`, and that `k` is algebraically closed in `K`. Let `M` be a Kummer field over `k`. If `K ⊔ M` is the closure of `M(Y)` for some `Y ∈ K ⊔ M`, then `K` is the closure of `k(T)` for some `T ∈ K`. -/
theorem tameGeneratorDescent_of_kummer (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hKc : IsClosed (K : Set Ω))
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hcl : ∀ x ∈ K, IsAlgebraic k x → x ∈ k) {M : Subfield Ω}
    (hM : T3TameClosureDescent.IsKummerField p k M) {Y : Ω} (hYM : Y ∈ K ⊔ M)
    (hKM : K ⊔ M = T3PDegreeAtMostM.adjoinClosure M Y) :
    ∃ T ∈ K, K = T3PDegreeAtMostM.adjoinClosure k T := by
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := ⟨let ⟨x, _, hx⟩ := hkv; ⟨x, hx⟩⟩
  have : PerfectField k := perfectField_of_forall_pow p hkp
  obtain ⟨N, B, -, hpN, hB, rfl⟩ := hM
  have hN : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hpN
  rw [sup_closure_union hT.le] at hYM hKM
  have hY : (Subfield.closure ((K : Set Ω) ∪ B) : Set Ω) ⊆
      closure ((Subfield.closure ((k : Set Ω) ∪ B))⟮Y⟯ : Set Ω) := fun y hy => by
    rw [hKM, coe_adjoinClosure] at hy
    exact hy
  obtain ⟨T, hTK, hclos, -⟩ := exists_generator_of_kummer p
    (T3BaseChangeHR.isClosedField_iff.2 hkc) hkv hres (T3BaseChangeHR.isClosedField_iff.2 hKc) hT
    hcl B hN (fun b hb => (hB b hb).2) hYM hY
  exact ⟨T, hTK, SetLike.coe_injective ((coe_adjoinClosure k T).trans hclos).symm⟩

end Descent

end T3TameKummer

namespace T3TameClosureDescent

open T3QuotedInputs

/-- **Theorem B with the tame descent** (Theorem 7.13.35). The theorem `T3TameClosureDescent.exists_generator` with its hypotheses `hreg` and `hdesc` proved: `hreg` by `T3TameKummer.algClosed_sup_of_isKummerField` (Lemma 7.4.39, part 2) and `hdesc` by `T3TameKummer.tameGeneratorDescent_of_kummer` (Theorem 7.4.41, part 1). In their place the theorem asks that `K` is one-dimensional of type 4 over `k` and that `k` is algebraically closed in `K`. -/
theorem exists_generator' {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
    [IsAlgClosed Ω] [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hkK : k ≤ K) (hKc : IsClosed (K : Set Ω))
    (hA : ∀ k' L : Subfield Ω, IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      (∀ a ∈ k', ∃ b ∈ k', b ^ p = a) →
      IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert t (k' : Set Ω))) y)
    (htame : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure)
    (htype : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure (K ⊔ tameClosure p k).topologicalClosure)
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hcl : ∀ x ∈ K, IsAlgebraic k x → x ∈ k) :
    ∃ T ∈ K, K = T3PDegreeAtMostM.adjoinClosure k T :=
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := ⟨let ⟨x, _, hx⟩ := hkv; ⟨x, hx⟩⟩
  exists_generator p hkc hkv hres hkp hkK hKc
    (fun _ hM => T3TameKummer.algClosed_sup_of_isKummerField p hkc hkv hres hkK hKc hcl hM)
    hA htame htype (fun _ hM _ hYM hKM => T3TameKummer.tameGeneratorDescent_of_kummer p hkc hkv
      hres hkp hKc hT hcl hM hYM hKM)

end T3TameClosureDescent

namespace T3TameKummer

open T3TypeFourSplit

universe u

/-- **The hypothesis `hdesc` holds** (Theorem 7.4.41, part 1, in the Kummer case, the step 4 of Theorem 7.13.35). This proves the statement `T3TypeFourSplit.TameKummerDescentStatement` by `tameGeneratorDescent_of_kummer`. -/
theorem tameKummerDescentStatement_holds (p : ℕ) : TameKummerDescentStatement.{u} p := by
  intro hp Ω _ _ _ _ _ _ k K hkc hkp hkv hres hKc hT hcl M hM Y hYM hKM
  have : Fact p.Prime := ⟨hp⟩
  exact tameGeneratorDescent_of_kummer p hkc hkv hres hkp hKc hT hcl hM hYM hKM

/-- **The hypothesis `hreg` holds** (Lemma 7.13.33, part 1, by Lemma 7.4.39, part 2). This proves the statement `T3TypeFourSplit.KummerRegularStatement` by `algClosed_sup_of_isKummerField`. -/
theorem kummerRegularStatement_holds (p : ℕ) : KummerRegularStatement.{u} p := by
  intro hp Ω _ _ _ _ _ _ k K hkc _ hkv hres hKc hT hcl M hM
  have : Fact p.Prime := ⟨hp⟩
  exact algClosed_sup_of_isKummerField p hkc hkv hres hT.le hKc hcl hM

/-- **The theorem of Temkin on fields of type 4 from Theorem A alone** (Volume 9, Theorem 7.13.36 of the handbook, [Tem13, Theorem 3.2.3] with an algebraically closed residue field). This is `T3TameClosureType.temkinTypeFourSplit_of_three_parts` with `hreg` and `hdesc` proved by `kummerRegularStatement_holds` and `tameKummerDescentStatement_holds`. The one named hypothesis left is `hA` (Theorem A, Theorem 7.13.29). -/
theorem temkinTypeFourSplit_of_generator {p : ℕ} (hA : TypeFourGeneratorStatement.{u} p) :
    T3QuotedInputs.TemkinTypeFourSplit.{u} p :=
  T3TameClosureType.temkinTypeFourSplit_of_three_parts (kummerRegularStatement_holds p) hA
    (tameKummerDescentStatement_holds p)

/-- **The split disc from Theorem A alone** (Volume 9, Theorem 7.4.47, part 2, and Theorem 7.13.36 of the handbook). This is `T3TameClosureType.temkinSplitDiscOver_of_three_parts` with `hreg` and `hdesc` proved. The one named hypothesis left is `hA`. -/
theorem temkinSplitDiscOver_of_generator {p : ℕ} (hA : TypeFourGeneratorStatement.{u} p) :
    T3QuotedInputs.TemkinSplitDiscOver.{u} p :=
  T3TameClosureType.temkinSplitDiscOver_of_three_parts (kummerRegularStatement_holds p) hA
    (tameKummerDescentStatement_holds p)

end T3TameKummer

end Singularity
