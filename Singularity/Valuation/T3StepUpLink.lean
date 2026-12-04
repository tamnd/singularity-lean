/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionPPowers
import Singularity.Valuation.T3FrobeniusLink
import Singularity.Valuation.T3BaseChangeHR
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# The step up from `L` to `L^p(g)`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B7b of the proof tree. It proves Theorem 7.4.27, part 2, of Volume 9 of the handbook, in the form with the Frobenius map: assume (UP`_m`), let `d(L) = m + 1`, let HR(`L`) hold and let `g ∈ L` not be a `p`-th power in `L`. Then HR(`L^p(g)`) holds.

HR enters in the form of Theorem 7.4.9, part 1: the closure `L̂` of `L` has a rational coordinate system. This is the structure `IsDenseCoordinates`.

## Main definitions

* `Singularity.T3StepUpLink.IsDenseCoordinates`: the family `ζ = (T, X_1, ..., X_m)` of elements of the subfield `C` of `Ω` is algebraically independent over `k`, the values `v (X_i)` are nonzero and multiplicatively independent, and `C` is in the closure of `k(ζ)`.

## Main results

* `Singularity.T3StepUpLink.exists_isDenseCoordinates_of_isClosed`: the step for a closed field `C`. Assume (UP`_m`), let `[C : C^p] = p ^ (m + 1)`, let `C` have a rational coordinate system and let `g ∈ C` not be a `p`-th power in `C`. Then `C^p(g)` has a rational coordinate system.
* `Singularity.T3StepUpLink.exists_isDenseCoordinates_closure`: Theorem 7.4.27, part 2. Let `[L : L^p] = [L̂ : L̂^p] = p ^ (m + 1)`, let `L̂` have a rational coordinate system and let `g ∈ L` not be a `p`-th power in `L`. Then the closure of `L^p(g)` has a rational coordinate system.
* `Singularity.T3StepUpLink.IsDenseCoordinates.of_map_frobenius`: Lemma 7.4.12, part 4, in this form. If the closure of `L^p` has a rational coordinate system `ζ`, then the closure of `L` has the rational coordinate system `ζ^{1/p}`.

## The proof

Let `C = L̂`. The field `C` with the restriction of `v` is a rational complete field of rational rank `m` (Definition 6.11.7). It is complete since it is closed in the complete field `Ω`. Its residue field is `k`, and the values of `k` are `1`. The coordinate system of `C` is the one of the hypothesis. Each nonzero value has a power in the group of the values `v (X_i)`, since the value group of `Ω` has rational rank `m`. By Lemma 7.4.1, part 3 (`T3CompletionPPowers.exists_pow_eq_of_mem_closure`), the element `g` is not a `p`-th power in `C`. So (UP`_m`) gives a rational coordinate system `ζ'` of `C^p(g)`. The field `C^p(g)` contains `L^p(g)`, and it is in the closure of `L^p(g)`, since the map `u ↦ u ^ p` is continuous. So `ζ'` is a rational coordinate system of the closure of `L^p(g)`.

## The scope

* The value group of `Ω` has rational rank `m`. This enters as the hypothesis `hrank`: no `m + 1` nonzero elements of `Ω` have free values. In the Setting, `Ω` is algebraic over `K`, and this is the rational rank `r = m` of `K`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.27, part 2, Theorem 7.4.9, part 1, Lemma 7.4.1, part 3, and Lemma 7.4.12, part 4.
* The handbook, Volume 9, Section 6.11: Definition 6.11.7 and the statement (UP).
-/

open scoped NNReal

open IntermediateField

namespace Singularity

namespace T3StepUpLink

open T3CompletionDegree T3PDegreeAtMostM T3ClosurePDegree

universe u

section Coordinates

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] {m : ℕ}

/-- **A rational coordinate system of a subfield of `Ω`** (Volume 9, Definition 6.11.7, and Theorem 7.4.9, part 1, of the handbook). The family `ζ = (T, X_1, ..., X_m)`, with `ζ 0 = T` and `ζ i.succ = X_{i+1}`, has its entries in `C`, it is algebraically independent over `k`, the values `v (X_i)` are nonzero and multiplicatively independent, and `C` is in the closure of `k(ζ)`. -/
structure IsDenseCoordinates (k C : Subfield Ω) (ζ : Fin (m + 1) → Ω) : Prop where
  /-- The entries are in `C`. -/
  mem : ∀ i, ζ i ∈ C
  /-- The family is algebraically independent over `k`. -/
  indep : AlgebraicIndependent k ζ
  /-- The elements `X_i` are not zero. -/
  ne_zero : ∀ i : Fin m, ζ i.succ ≠ 0
  /-- The values of the elements `X_i` are multiplicatively independent. -/
  free : ∀ a : Fin m → ℤ, ∏ i, Valued.v (ζ i.succ) ^ a i = 1 → a = 0
  /-- The field `C` is in the closure of `k(ζ)`. -/
  le_closure : C ≤ (adjoin k (Set.range ζ)).toSubfield.topologicalClosure

/-- **Free values are not `1`.** If the values of `z` are multiplicatively independent, then each value `v (z i)` is not `1`. -/
theorem valuation_ne_one_of_free {z : Fin m → Ω}
    (h : ∀ a : Fin m → ℤ, ∏ i, Valued.v (z i) ^ a i = 1 → a = 0) (i : Fin m) :
    Valued.v (z i) ≠ 1 := by
  intro h1
  have h0 := h (Pi.single i 1) (by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [h1])
  simpa using congrFun h0 i

/-- **The values `v (X_i)` are not `1`.** -/
theorem IsDenseCoordinates.valuation_ne_one {k C : Subfield Ω} {ζ : Fin (m + 1) → Ω}
    (h : IsDenseCoordinates k C ζ) (i : Fin m) : Valued.v (ζ i.succ) ≠ 1 :=
  valuation_ne_one_of_free (z := fun i => ζ i.succ) h.free i

/-- **A larger field in the closure.** If `ζ` is a rational coordinate system of `C`, and `C ≤ D ≤ Ĉ`, then `ζ` is a rational coordinate system of `D`. -/
theorem IsDenseCoordinates.of_le {k C D : Subfield Ω} {ζ : Fin (m + 1) → Ω}
    (h : IsDenseCoordinates k C ζ) (hCD : C ≤ D) (hDC : D ≤ C.topologicalClosure) :
    IsDenseCoordinates k D ζ where
  mem i := hCD (h.mem i)
  indep := h.indep
  ne_zero := h.ne_zero
  free := h.free
  le_closure := hDC.trans (Subfield.topologicalClosure_minimal _ h.le_closure
    (Subfield.isClosed_topologicalClosure _))

/-- **A value has a power in the group of free values.** Let no `m + 1` nonzero elements of `Ω` have free values, and let `z_1, ..., z_m` be nonzero with free values. Then each nonzero `x` has a power `v x ^ n` with `n > 0` in the group that the values `v (z_i)` generate. -/
theorem exists_pow_eq_prod
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    {z : Fin m → Ω} (hz : ∀ i, z i ≠ 0)
    (hfree : ∀ a : Fin m → ℤ, ∏ i, Valued.v (z i) ^ a i = 1 → a = 0) {x : Ω} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin m → ℤ, Valued.v x ^ n = ∏ i, Valued.v (z i) ^ a i := by
  obtain ⟨a, ha, hprod⟩ := hrank (Fin.cons x z) fun i =>
    Fin.cases (by simpa using hx) (fun j => by simpa using hz j) i
  rw [Fin.prod_univ_succ] at hprod
  simp only [Fin.cons_zero, Fin.cons_succ] at hprod
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hP0 : ∏ i : Fin m, Valued.v (z i) ^ a i.succ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hz i))
  rcases lt_trichotomy (a 0) 0 with hneg | hzero | hpos
  · refine ⟨(a 0).natAbs, Int.natAbs_pos.2 hneg.ne, fun i => a i.succ, ?_⟩
    have h1 : Valued.v x ^ a 0 = (Valued.v x ^ (a 0).natAbs)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg hneg, neg_neg]
    rw [h1, inv_mul_eq_one₀ (pow_ne_zero _ hvx)] at hprod
    exact hprod
  · exfalso
    apply ha
    rw [hzero, zpow_zero, one_mul] at hprod
    have htail := hfree _ hprod
    funext i
    refine Fin.cases hzero (fun j => ?_) i
    exact congrFun htail j
  · refine ⟨(a 0).natAbs, Int.natAbs_pos.2 hpos.ne', fun i => -a i.succ, ?_⟩
    have h1 : Valued.v x ^ a 0 = Valued.v x ^ (a 0).natAbs := by
      rw [← zpow_natCast, Int.natCast_natAbs, abs_of_pos hpos]
    rw [h1, mul_eq_one_iff_eq_inv₀ hP0] at hprod
    rw [hprod, ← Finset.prod_inv_distrib]
    simp [zpow_neg]

/-- **Small elements.** If a subfield `S` of `Ω` has an element with a value that is not `0` and not `1`, then for each `ε > 0` it has a nonzero element of value less than `ε`. -/
theorem exists_mem_valuation_lt {S : Subfield Ω} {a : Ω} (ha : a ∈ S) (h0 : Valued.v a ≠ 0)
    (h1 : Valued.v a ≠ 1) {ε : ℝ≥0} (hε : 0 < ε) : ∃ y ∈ S, y ≠ 0 ∧ Valued.v y < ε := by
  obtain ⟨b, hb, hb0, hb1⟩ : ∃ b ∈ S, Valued.v b ≠ 0 ∧ Valued.v b < 1 := by
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact ⟨a, ha, h0, hlt⟩
    · refine ⟨a⁻¹, inv_mem ha, by rw [map_inv₀]; exact inv_ne_zero h0, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hε hb1
  refine ⟨b ^ n, pow_mem hb n, pow_ne_zero n ?_, by rwa [map_pow]⟩
  rintro rfl
  exact hb0 (map_zero _)

end Coordinates

section Frobenius

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {m : ℕ}

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The map `u ↦ u ^ p` and closures.** If `z` is in the closure of `C`, then `z ^ p` is in the closure of `C^p`. -/
theorem pow_mem_closure_map {C : Subfield Ω} {z : Ω} (hz : z ∈ C.topologicalClosure) :
    z ^ p ∈ (C.map (frobenius Ω p)).topologicalClosure := by
  rw [← SetLike.mem_coe, coe_topologicalClosure] at hz ⊢
  exact map_mem_closure (f := fun z : Ω => z ^ p) (continuous_pow p) hz fun w hw =>
    Subfield.mem_map.2 ⟨w, hw, frobenius_def p w⟩

/-- **The `p`-th root and closures.** If `z ^ p` is in the closure of `C^p`, then `z` is in the closure of `C`. -/
theorem mem_closure_of_pow_mem {C : Subfield Ω} {z : Ω}
    (hz : z ^ p ∈ (C.map (frobenius Ω p)).topologicalClosure) : z ∈ C.topologicalClosure := by
  rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation] at hz ⊢
  intro ε hε
  obtain ⟨y, hy, hlt⟩ := hz (ε ^ p) (pow_pos hε p)
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hy
  refine ⟨c, hc, ?_⟩
  rw [frobenius_def, ← sub_pow_char, map_pow] at hlt
  exact (pow_lt_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 hlt

variable [IsAlgClosed Ω] {k : Subfield Ω} [IsAlgClosed k]

/-- **Lemma 7.4.12, part 4, for rational coordinate systems** (Volume 9 of the handbook). If `ζ` is a rational coordinate system of the closure of `C^p`, then the family of the `p`-th roots of the `ζ i` is a rational coordinate system of the closure of `C`. -/
theorem IsDenseCoordinates.of_map_frobenius {C : Subfield Ω} {ζ : Fin (m + 1) → Ω}
    (h : IsDenseCoordinates k (C.map (frobenius Ω p)).topologicalClosure ζ) :
    IsDenseCoordinates k C.topologicalClosure fun i => (frobeniusEquiv Ω p).symm (ζ i) := by
  set ρ : Fin (m + 1) → Ω := fun i => (frobeniusEquiv Ω p).symm (ζ i) with hρdef
  have hρ : ∀ i, ρ i ^ p = ζ i := fun i => by
    rw [← frobenius_def]
    exact frobenius_apply_frobeniusEquiv_symm Ω p (ζ i)
  have hrange : (fun u : Ω => u ^ p ^ 1) '' Set.range ρ = Set.range ζ := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [hρ]
  refine ⟨fun i => mem_closure_of_pow_mem (by rw [hρ]; exact h.mem i), ?_, fun i hi => ?_,
    fun a ha => h.free a ?_, ?_⟩
  · refine T3BaseChangeHR.algebraicIndependent_of_isAlgebraic h.indep le_rfl fun j => ?_
    have hj : ζ j ∈ adjoin k (Set.range ρ) := by
      rw [← hρ j]
      exact pow_mem (subset_adjoin _ _ (Set.mem_range_self j)) p
    exact isAlgebraic_algebraMap (⟨ζ j, hj⟩ : adjoin k (Set.range ρ))
  · apply h.ne_zero i
    rw [← hρ, hi, zero_pow hp.out.ne_zero]
  · have hpow : ∀ i : Fin m, Valued.v (ζ i.succ) ^ a i = (Valued.v (ρ i.succ) ^ a i) ^ p :=
      fun i => by
        rw [← hρ, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    simp only [hpow, Finset.prod_pow, ha, one_pow]
  · intro z hz
    rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation]
    intro ε hε
    have hzp := h.le_closure (pow_mem_closure_map hz)
    rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation] at hzp
    obtain ⟨d, hd, hlt⟩ := hzp (ε ^ p) (pow_pos hε p)
    set d' := (frobeniusEquiv Ω p).symm d with hd'def
    have hd' : d' ^ p = d := by
      rw [← frobenius_def]
      exact frobenius_apply_frobeniusEquiv_symm Ω p d
    refine ⟨d', ?_, ?_⟩
    · have hmem := (T3FrobeniusLink.mem_adjoin_iff_pow_mem (k := k) 1 (Set.range ρ) d').2
      rw [hrange, pow_one, hd'] at hmem
      exact hmem hd
    · rw [← hd', ← sub_pow_char, map_pow] at hlt
      exact (pow_lt_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 hlt

end Frobenius

section Step

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **The step by a `p`-th root for a closed field** (Volume 9, Theorem 7.4.27, part 2, of the handbook, for `C = L̂`). Assume (UP`_m`) with `m > 0`. Let the values of `k` be `1`, let `k` be the residue field of `Ω`, and let no `m + 1` nonzero elements of `Ω` have free values. Let `C` be a closed subfield of `Ω` that contains `k`, with `[C : C^p] = p ^ (m + 1)` and with a rational coordinate system. Let `g ∈ C` not be a `p`-th power in `C`. Then the field `C^p(g)` has a rational coordinate system. -/
theorem exists_isDenseCoordinates_of_isClosed (hUP : StepByPthRootProblem.{u} p m) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    {C : Subfield Ω} (hCc : IsClosed (C : Set Ω)) (hkC : k ≤ C) (hC : pDegree C p = p ^ (m + 1))
    {ζ : Fin (m + 1) → Ω} (hζ : IsDenseCoordinates k C ζ) {g : Ω} (hg : g ∈ C)
    (hgp : ∀ b ∈ C, b ^ p ≠ g) :
    ∃ ζ' : Fin (m + 1) → Ω,
      IsDenseCoordinates k (Subfield.closure (insert g (C.map (frobenius Ω p) : Set Ω))) ζ' := by
  let : Algebra k C := (Subfield.inclusion hkC).toAlgebra
  have : IsScalarTower k C Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set f : C →ₐ[k] Ω := IsScalarTower.toAlgHom k C Ω with hfdef
  set w : Valuation C ℝ≥0 := (Valued.v : Valuation Ω ℝ≥0).comap C.subtype with hw
  have hadj : ∀ η : Fin (m + 1) → C,
      (adjoin k (Set.range η)).map f = adjoin k (Set.range fun i => (η i : Ω)) := fun η => by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  -- The field `C` is a rational complete field of rational rank `m`.
  have hRC : IsRationalCompleteField k w m := by
    refine ⟨fun c hc => hk c hc, ?_, ?_, fun x hx => hres x hx, ?_⟩
    · exact ⟨⟨_, hζ.mem (Fin.succ ⟨0, hm⟩)⟩,
        (Valuation.ne_zero_iff _).2 fun h0 => hζ.ne_zero _ (congrArg Subtype.val h0),
        hζ.valuation_ne_one _⟩
    · intro a ha
      obtain ⟨x, hx⟩ :=
        T3CompletionEmbedding.isSequentiallyComplete_of_completeSpace (fun n => (a n : Ω)) ha
      have hxC : x ∈ C := by
        rw [← SetLike.mem_coe, ← hCc.closure_eq, mem_closure_iff_valuation]
        intro ε hε
        obtain ⟨N, hN⟩ := hx ε hε
        exact ⟨a N, (a N).2, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
      exact ⟨⟨x, hxC⟩, hx⟩
    · refine ⟨fun i => ⟨ζ i, hζ.mem i⟩, ⟨le_top, AlgebraicIndependent.of_comp f hζ.indep,
        fun i => (Valuation.ne_zero_iff _).2 fun h0 => hζ.ne_zero i (congrArg Subtype.val h0),
        hζ.free, ?_⟩, ?_⟩
      · intro z y hy
        have hz := hζ.le_closure z.1.2
        rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation] at hz
        have hy0 : ((y : C) : Ω) ≠ 0 := fun h0 => hy (Subtype.ext (Subtype.ext h0))
        obtain ⟨d, hd, hlt⟩ := hz _ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0))
        have hd' : d ∈ (adjoin k (Set.range fun i => ((⟨ζ i, hζ.mem i⟩ : C) : Ω))) := hd
        rw [← hadj] at hd'
        obtain ⟨d'', hd'', rfl⟩ := hd'
        exact ⟨⟨d'', Subfield.mem_top d''⟩, hd'', hlt⟩
      · intro x hx
        exact exists_pow_eq_prod hrank (fun i => hζ.ne_zero i) hζ.free
          fun h0 => hx (Subtype.ext h0)
  -- The element `g` is good.
  have hs : ∀ b : C, b ^ p ≠ ⟨g, hg⟩ := fun b hb => hgp b b.2 (congrArg Subtype.val hb)
  obtain ⟨-, ζ', hζ'⟩ := hUP hp.out k C w hRC hC ⟨g, hg⟩ hs
  -- The field `C^p(g)` in `Ω`.
  have hE : (pthPowerAdjoin p (⟨g, hg⟩ : C)).map C.subtype =
      Subfield.closure (insert g (C.map (frobenius Ω p) : Set Ω)) := by
    rw [pthPowerAdjoin, RingHom.map_field_closure, Set.image_insert_eq]
    congr 2
    ext z
    simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe, Subfield.mem_map, frobenius_def]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, b.2, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩ ^ p, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
  have hmem := hζ'.mem
  obtain ⟨-, hind, hne, hfree, hdense⟩ := hζ'
  refine ⟨fun i => ((ζ' i : C) : Ω), ⟨fun i => ?_, hind.map' (f := f) Subtype.val_injective,
    fun i h0 => hne i ?_, hfree, ?_⟩⟩
  · rw [← hE]
    exact Subfield.mem_map.2 ⟨ζ' i, hmem i, rfl⟩
  · change Valued.v ((ζ' i.succ : C) : Ω) = 0
    rw [h0, map_zero]
  · intro z hz
    rw [← hE] at hz
    obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hz
    rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation]
    intro ε hε
    obtain ⟨y, hy, hy0, hyε⟩ := exists_mem_valuation_lt
      (S := Subfield.closure (insert g (C.map (frobenius Ω p) : Set Ω)))
      (by rw [← hE]; exact Subfield.mem_map.2 ⟨ζ' (Fin.succ ⟨0, hm⟩), hmem _, rfl⟩)
      (fun h0 => hne _ h0) (valuation_ne_one_of_free (z := fun i => ((ζ' i.succ : C) : Ω))
        hfree ⟨0, hm⟩) hε
    rw [← hE] at hy
    obtain ⟨y', hy', rfl⟩ := Subfield.mem_map.1 hy
    obtain ⟨c, hc, hlt⟩ := hdense ⟨e, he⟩ ⟨y', hy'⟩ fun h0 => hy0 (by
      rw [show y' = 0 from congrArg Subtype.val h0]
      rfl)
    refine ⟨f c, ?_, hlt.trans hyε⟩
    change f c ∈ adjoin k (Set.range fun i => ((ζ' i : C) : Ω))
    rw [← hadj]
    exact ⟨c, hc, rfl⟩

/-- **Theorem 7.4.27, part 2** (Volume 9 of the handbook, in the form with the Frobenius map). Assume (UP`_m`) with `m > 0`. Let the values of `k` be `1`, let `k` be the residue field of `Ω`, and let no `m + 1` nonzero elements of `Ω` have free values. Let `L` be a subfield of `Ω` that contains `k` and an element of value not `0` and not `1`, with `[L : L^p] = [L̂ : L̂^p] = p ^ (m + 1)`, and let the closure `L̂` have a rational coordinate system, which is HR(`L`) in the form of Theorem 7.4.9, part 1. Let `g ∈ L` not be a `p`-th power in `L`. Then the closure of `L^p(g)` has a rational coordinate system. -/
theorem exists_isDenseCoordinates_closure (hUP : StepByPthRootProblem.{u} p m) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    {L : Subfield Ω} (hkL : k ≤ L) (hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    (hL : pDegree L p = p ^ (m + 1)) (hd : pDegree L.topologicalClosure p = p ^ (m + 1))
    {ζ : Fin (m + 1) → Ω} (hζ : IsDenseCoordinates k L.topologicalClosure ζ) {g : Ω}
    (hg : g ∈ L) (hgp : ∀ b ∈ L, b ^ p ≠ g) :
    ∃ ζ' : Fin (m + 1) → Ω, IsDenseCoordinates k
      (Subfield.closure (insert g (L.map (frobenius Ω p) : Set Ω))).topologicalClosure ζ' := by
  have hgp' : ∀ b ∈ L.topologicalClosure, b ^ p ≠ g := by
    intro b hb hbg
    obtain ⟨c, hc, hcg⟩ := T3CompletionPPowers.exists_pow_eq_of_mem_closure hLv hL hd hg hb hbg
    exact hgp c hc hcg
  obtain ⟨ζ', hζ'⟩ := exists_isDenseCoordinates_of_isClosed hUP hm hk hres hrank
    (Subfield.isClosed_topologicalClosure L) (hkL.trans L.le_topologicalClosure) hd hζ
    (L.le_topologicalClosure hg) hgp'
  set N := Subfield.closure (insert g (L.map (frobenius Ω p) : Set Ω))
  have hND : N ≤ Subfield.closure (insert g (L.topologicalClosure.map (frobenius Ω p) : Set Ω)) :=
    Subfield.closure_mono (Set.insert_subset_insert fun x hx => by
      obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hx
      exact Subfield.mem_map.2 ⟨c, L.le_topologicalClosure hc, rfl⟩)
  refine ⟨ζ', hζ'.of_le ?_ (Subfield.topologicalClosure_minimal _
    (hND.trans (Subfield.le_topologicalClosure _)) (Subfield.isClosed_topologicalClosure _))⟩
  rw [Subfield.closure_le]
  rintro z (rfl | hz)
  · exact N.le_topologicalClosure (Subfield.subset_closure (Set.mem_insert _ _))
  · obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hz
    have hcp := pow_mem_closure_map (p := p) hc
    rw [frobenius_def]
    refine Subfield.topologicalClosure_minimal _ ?_ (Subfield.isClosed_topologicalClosure _) hcp
    exact fun x hx => N.le_topologicalClosure (Subfield.subset_closure (Set.mem_insert_of_mem _ hx))

end Step

end T3StepUpLink

end Singularity
