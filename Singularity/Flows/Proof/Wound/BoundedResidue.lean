/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Wound.ResidueTaylor

/-!
# Independence of the residues of `z + Y` among bounded series

This file is step SEP-Z2a of item F33 of the plan for the proof of Statement F (issue #1434), on the
end level of Route E. Let `(P, w)` be a valued field of characteristic `p`, and let `E_Y` be the
residue field of the fraction field of the series over `P` in the variables `Y_i` that are bounded
on the closed unit polydisc, with the sup norm. The monomials in the residues of the `Y_i` with
exponents below `p` are linearly independent over `E_Y^p`, and this independence is kept when
`p`-th powers are added to the residues. These are the parts of SEP-Z2a that do not depend on
the route; they feed the independence that
`Singularity.isAbsolutePBasis_of_closure_eq_top_of_linearIndependent` asks for.

The independence is read among series in the variables `Y`, not after a substitution `Y ↦ base`:
the substitution `Y_0 ↦ X_0^p` keeps the sup norm, but sends the residue of `Y_0` to a `p`-th
power.

## Main definitions

* `Singularity.Polydisc.resBounded`: the residue in `E_Y` of a bounded series.
* `Singularity.Polydisc.resConst`: the map to `E_Y` from the residue field of `P` given by the
  constants.

## Main results

* `Singularity.linearIndependent_prod_add_pow`: independence of the monomials over `K^p` is kept
  when `p`-th powers are added to the family.
* `Singularity.Polydisc.unitNorm_pow_le_sum_pow_mul_prod_X_pow`: the sup norm of
  `∑_α B_α^p Y^α` over exponents below `p` is at least `|B_α|^p` for each `α`.
* `Singularity.Polydisc.resBounded_add`, `Singularity.Polydisc.resBounded_mul` and
  `Singularity.Polydisc.resBounded_C`: the residue is additive and multiplicative on series of sup
  norm at most `1`, and is given by `resConst` on the constants.
* `Singularity.Polydisc.linearIndependent_resBounded_X`: the residues of the variables are
  independent over `E_Y^p`.

## The proof

The coefficient of `∑_α B_α^p Y^α` at `p u + β` is the `p`-th power of the coefficient of `B_β`
at `u`, so the sup norm of the sum is at least `|B_β|^p`. Let `∑_α e_α^p Ȳ^α = 0` in `E_Y`, and
lift `e_α` to `c_α` with `|c_α| ≤ 1`. Then `s = ∑_α c_α^p Y^α` has `|s| < 1`. A common denominator
`b` gives bounded series `a_α = b c_α`, and `b^p s = ∑_α a_α^p Y^α`, so
`|b|^p |c_β|^p = |a_β|^p ≤ |b|^p |s| < |b|^p`. Hence `|c_β| < 1` and `e_β = 0`.

The span over `K^p` of the monomials in a family is closed under products, so it contains the
monomials in the family with `p`-th powers added, and conversely. The two spans agree, and there
are as many monomials as the dimension, so the new monomials are independent.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

section AddPow

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]

/-- The span over `K^p` of the monomials in `τ` with exponents below `p` is closed under
products: a product of two monomials is a `p`-th power times a monomial. -/
theorem mul_mem_span_prod_pow (τ : ι → K) {x y : K}
    (hx : x ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)))
    (hy : y ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ))) :
    x * y ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
  have hp := (Fact.out : p.Prime)
  set mono : (ι → Fin p) → K := fun α => ∏ i, τ i ^ (α i : ℕ) with hmono_def
  set M := Submodule.span (frobenius K p).fieldRange (Set.range mono)
  have hpow : ∀ c : K, ∀ y ∈ M, c ^ p * y ∈ M := fun c y hy =>
    M.smul_mem (⟨c ^ p, RingHom.mem_fieldRange.2 ⟨c, rfl⟩⟩ : (frobenius K p).fieldRange) hy
  have hmono : ∀ α β, mono α * mono β ∈ M := fun α β => by
    have h : mono α * mono β = (∏ i, τ i ^ (((α i : ℕ) + β i) / p)) ^ p *
        mono fun i => ⟨((α i : ℕ) + β i) % p, Nat.mod_lt _ hp.pos⟩ := by
      simp only [mono]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ p, Nat.div_add_mod]
    rw [h]
    exact hpow _ _ (Submodule.subset_span ⟨_, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hx
      obtain ⟨β, rfl⟩ := hy
      exact hmono α β
    | zero => rw [mul_zero]; exact M.zero_mem
    | add y z _ _ h1 h2 => rw [mul_add]; exact M.add_mem h1 h2
    | smul a y _ h => rw [mul_smul_comm]; exact M.smul_mem a h
  | zero => rw [zero_mul]; exact M.zero_mem
  | add x z _ _ h1 h2 => rw [add_mul]; exact M.add_mem h1 h2
  | smul a x _ h => rw [smul_mul_assoc]; exact M.smul_mem a h

/-- If each `y'_i - y_i` is a `p`-th power, the monomials in `y'` with exponents below `p` lie in
the span over `K^p` of the monomials in `y`. -/
theorem span_prod_pow_le_of_sub_mem {y y' : ι → K}
    (h : ∀ i, y' i - y i ∈ (frobenius K p).fieldRange) :
    Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : ι → Fin p => ∏ i, y' i ^ (α i : ℕ)) ≤
      Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : ι → Fin p => ∏ i, y i ^ (α i : ℕ)) := by
  classical
  have hp := (Fact.out : p.Prime)
  set M := Submodule.span (frobenius K p).fieldRange
    (Set.range fun α : ι → Fin p => ∏ i, y i ^ (α i : ℕ))
  have hone : (1 : K) ∈ M := Submodule.subset_span ⟨fun _ => ⟨0, hp.pos⟩, by simp⟩
  have hS : ∀ c ∈ (frobenius K p).fieldRange, c ∈ M := fun c hc => by
    have h1 := M.smul_mem (⟨c, hc⟩ : (frobenius K p).fieldRange) hone
    rwa [Subfield.smul_def, smul_eq_mul, mul_one] at h1
  have hy : ∀ i, y i ∈ M := fun i => Submodule.subset_span
    ⟨fun l => if l = i then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩, by
      dsimp only
      rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
      simp⟩
  have hy' : ∀ i, y' i ∈ M := fun i => by
    have h1 := M.add_mem (hy i) (hS _ (h i))
    rwa [add_sub_cancel] at h1
  have hpowM : ∀ x ∈ M, ∀ n : ℕ, x ^ n ∈ M := fun x hx n => by
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact mul_mem_span_prod_pow y ih hx
  rw [Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  exact Finset.prod_induction _ (· ∈ M) (fun a b ha hb => mul_mem_span_prod_pow y ha hb) hone
    fun i _ => hpowM _ (hy' i) _

/-- **Adding `p`-th powers keeps `p`-independence.** If the monomials in `τ` with exponents below
`p` are linearly independent over `K^p`, so are the monomials in `τ + d^p`, for every family `d`.
Compare `Singularity.IsAbsolutePBasis.add_pow`, which assumes that `τ` is a `p`-basis. -/
theorem linearIndependent_prod_add_pow {τ : ι → K}
    (hτ : LinearIndependent (frobenius K p).fieldRange
      (fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ))) (d : ι → K) :
    LinearIndependent (frobenius K p).fieldRange
      (fun α : ι → Fin p => ∏ i, (τ i + d i ^ p) ^ (α i : ℕ)) := by
  classical
  have hspan : Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : ι → Fin p => ∏ i, (τ i + d i ^ p) ^ (α i : ℕ)) =
      Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
    refine le_antisymm (span_prod_pow_le_of_sub_mem fun i => ?_)
      (span_prod_pow_le_of_sub_mem fun i => ?_)
    · rw [add_sub_cancel_left]
      exact ⟨d i, rfl⟩
    · rw [sub_add_cancel_left]
      exact (frobenius K p).fieldRange.neg_mem ⟨d i, rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span] at hτ ⊢
  rw [hτ, Set.finrank, Set.finrank, hspan]

end AddPow

namespace Polydisc

section Orthogonal

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP P p]
  [Fintype σ] [DecidableEq σ]

omit [Fact p.Prime] [CharP P p] in
/-- A sum `∑_α B_α^p Y^α` of bounded `B_α` is bounded. -/
theorem isUnitBounded_sum_pow_mul_prod_X_pow {B : (σ → Fin p) → MvPowerSeries σ P}
    (hB : ∀ α, IsUnitBounded w (B α)) :
    IsUnitBounded w (∑ α, B α ^ p * ∏ i, (X i : MvPowerSeries σ P) ^ (α i : ℕ)) := by
  have h : ∑ α, B α ^ p * ∏ i, (X i : MvPowerSeries σ P) ^ (α i : ℕ) ∈ unitBounded σ w :=
    Subring.sum_mem _ fun α _ => Subring.mul_mem _ (Subring.pow_mem _ (hB α) p)
      (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (Polydisc.isUnitBounded_X i) _)
  exact mem_gaussBounded.1 h

/-- **The variables are orthogonal for the sup norm.** The sup norm of `∑_α B_α^p Y^α`, over the
exponents `α` below `p`, is at least `|B_β|^p` for each `β`: its coefficient at `p u + β` is the
`p`-th power of the coefficient of `B_β` at `u`. -/
theorem unitNorm_pow_le_sum_pow_mul_prod_X_pow {B : (σ → Fin p) → MvPowerSeries σ P}
    (hB : ∀ α, IsUnitBounded w (B α)) (β : σ → Fin p) :
    unitNorm w (B β) ^ p ≤
      unitNorm w (∑ α, B α ^ p * ∏ i, (X i : MvPowerSeries σ P) ^ (α i : ℕ)) := by
  have hG := isUnitBounded_sum_pow_mul_prod_X_pow hB
  rw [unitNorm, ← gaussNorm_pow_of_isGaussBounded (r := 1) (isNonarchimedean_seminormOfValuation w)
    (fun _ => one_pos) (hB β) p]
  refine unitNorm_le_of_forall (unitNorm_nonneg _) fun K => ?_
  by_cases hK : ∀ s, p ∣ K s
  · set N := quotExp p K
    have hKN : K = p • N := by
      ext s
      simp [N, quotExp, Nat.mul_div_cancel' (hK s)]
    have h := hG.coeff_le (p • N + finExponent β)
    rw [map_sum, Finset.sum_eq_single β (fun α _ hα => by rw [coeff_pow_mul_prod_X_pow, ite_eq_right hα])
      (fun h => absurd (Finset.mem_univ β) h), coeff_pow_mul_prod_X_pow, ite_eq_left rfl,
      map_pow] at h
    rw [hKN, coeff_smul_pow, map_pow]
    exact h
  · push Not at hK
    obtain ⟨s, hs⟩ := hK
    rw [coeff_pow_of_not_dvd _ hs, map_zero, NNReal.coe_zero]
    exact unitNorm_nonneg _

end Orthogonal

section Residue

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} [Fintype σ]

variable (σ w) in
/-- The constants as bounded series. -/
def constBounded : P →+* unitBounded σ w :=
  (C : P →+* MvPowerSeries σ P).codRestrict (unitBounded σ w) fun c => isUnitBounded_C c

/-- The extended sup norm of a bounded series is its sup norm. -/
theorem coe_boundedFracVal_algebraMap (f : unitBounded σ w) :
    (boundedFracVal σ w (algebraMap _ (FractionRing (unitBounded σ w)) f) : ℝ) =
      unitNorm w (f : MvPowerSeries σ P) := by
  rw [boundedFracVal_algebraMap, coe_unitNormVal]

/-- A bounded series of sup norm at most `1` has extended sup norm at most `1`. -/
theorem boundedFracVal_algebraMap_le_one {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (hf1 : unitNorm w f ≤ 1) :
    boundedFracVal σ w (algebraMap _ (FractionRing (unitBounded σ w))
      (⟨f, hf⟩ : unitBounded σ w)) ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_boundedFracVal_algebraMap, NNReal.coe_one]
  exact hf1

/-- **The residue of a bounded series.** The residue in the residue field `E_Y` of the fraction
field of the bounded series, for the extended sup norm. It is `0` on series of sup norm above
`1`. -/
def resBounded (f : MvPowerSeries σ P) (hf : IsUnitBounded w f) :
    LargeField.ResidueField (boundedFracVal σ w) :=
  LargeField.res _
    (algebraMap (unitBounded σ w) (FractionRing (unitBounded σ w)) (⟨f, hf⟩ : unitBounded σ w))

/-- The residue does not depend on the proof of boundedness. -/
theorem resBounded_congr {f g : MvPowerSeries σ P} (h : f = g) (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) : resBounded f hf = resBounded g hg := by
  subst h
  rfl

/-- The residue is additive on series of sup norm at most `1`. -/
theorem resBounded_add {f g : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) (hfg : IsUnitBounded w (f + g)) (hf1 : unitNorm w f ≤ 1)
    (hg1 : unitNorm w g ≤ 1) : resBounded (f + g) hfg = resBounded f hf + resBounded g hg := by
  have e : (⟨f + g, hfg⟩ : unitBounded σ w) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
  unfold resBounded
  rw [e, map_add]
  exact LargeField.res_add (boundedFracVal_algebraMap_le_one hf hf1)
    (boundedFracVal_algebraMap_le_one hg hg1)

/-- The residue is multiplicative on series of sup norm at most `1`. -/
theorem resBounded_mul {f g : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) (hfg : IsUnitBounded w (f * g)) (hf1 : unitNorm w f ≤ 1)
    (hg1 : unitNorm w g ≤ 1) : resBounded (f * g) hfg = resBounded f hf * resBounded g hg := by
  have e : (⟨f * g, hfg⟩ : unitBounded σ w) = ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
  unfold resBounded
  rw [e, map_mul]
  exact LargeField.res_mul (boundedFracVal_algebraMap_le_one hf hf1)
    (boundedFracVal_algebraMap_le_one hg hg1)

variable (σ w) in
/-- The map to `E_Y` from the residue field of `P` given by the constants, which keep absolute
values. -/
def resConst : LargeField.ResidueField w →+* LargeField.ResidueField (boundedFracVal σ w) :=
  LargeField.resMap ((algebraMap (unitBounded σ w) (FractionRing (unitBounded σ w))).comp
    (constBounded σ w)) fun c => by
      apply NNReal.coe_injective
      rw [RingHom.comp_apply, coe_boundedFracVal_algebraMap]
      exact Hull.unitNorm_C w c

/-- The residue of a constant is the image of its residue under `resConst`. -/
theorem resBounded_C (c : P) (hc : IsUnitBounded w (C c : MvPowerSeries σ P)) :
    resBounded (C c) hc = resConst σ w (LargeField.res w c) := by
  rw [resConst, LargeField.resMap_res]
  rfl

omit [Fintype σ] in
/-- The bounded series have characteristic `p`. -/
theorem charP_unitBounded (p : ℕ) [CharP P p] : CharP (unitBounded σ w) p :=
  charP_of_injective_ringHom (constBounded σ w).injective p

omit [Fintype σ] in
/-- The fraction field of the bounded series has characteristic `p`. -/
theorem charP_boundedFrac (p : ℕ) [CharP P p] : CharP (FractionRing (unitBounded σ w)) p :=
  have := charP_unitBounded (σ := σ) (w := w) p
  charP_of_injective_algebraMap
    (IsFractionRing.injective (unitBounded σ w) (FractionRing (unitBounded σ w))) p

/-- The residue field `E_Y` has characteristic `p`. -/
instance charP_boundedResidue {p : ℕ} [Fact p.Prime] [CharP P p] :
    CharP (LargeField.ResidueField (boundedFracVal σ w)) p :=
  have := charP_boundedFrac (σ := σ) (w := w) p
  charP_residueField_valuationSubring _

variable {p : ℕ} [Fact p.Prime] [CharP P p]

/-- **The residues of the variables are `p`-independent.** The monomials in the residues of the
variables, with exponents below `p`, are linearly independent over the `p`-th powers of `E_Y`. -/
theorem linearIndependent_resBounded_X :
    LinearIndependent (frobenius (LargeField.ResidueField (boundedFracVal σ w)) p).fieldRange
      (fun α : σ → Fin p => ∏ i,
        resBounded (w := w) (X i : MvPowerSeries σ P) (Polydisc.isUnitBounded_X i) ^ (α i : ℕ)) := by
  classical
  have hp := (Fact.out : p.Prime)
  set v := boundedFracVal σ w
  set O := v.valuationSubring
  set ι := algebraMap (unitBounded σ w) (FractionRing (unitBounded σ w))
  let xb : σ → unitBounded σ w := fun i => ⟨X i, Polydisc.isUnitBounded_X i⟩
  have hY : ∀ i, v (ι (xb i)) ≤ 1 := fun i =>
    boundedFracVal_algebraMap_le_one _ (unitNorm_X i).le
  refine Fintype.linearIndependent_iff.mpr fun g hg β => ?_
  choose e he using fun α => RingHom.mem_fieldRange.mp (g α).2
  choose c hc1 hc using fun α => LargeField.exists_res_eq (e α)
  let c' : (σ → Fin p) → O := fun α => ⟨c α, (Valuation.mem_valuationSubring_iff _ _).2 (hc1 α)⟩
  let Y' : σ → O := fun i => ⟨ι (xb i), (Valuation.mem_valuationSubring_iff _ _).2 (hY i)⟩
  set S : O := ∑ α, c' α ^ p * ∏ i, Y' i ^ (α i : ℕ)
  have hres : IsLocalRing.residue O S = 0 := by
    have h1 : ∀ α, IsLocalRing.residue O (c' α) = e α := fun α =>
      (LargeField.res_coe (c' α)).symm.trans (hc α)
    have h2 : ∀ i, IsLocalRing.residue O (Y' i) =
        resBounded (X i : MvPowerSeries σ P) (Polydisc.isUnitBounded_X i) := fun i =>
      (LargeField.res_coe (Y' i)).symm
    simp only [S, map_sum, map_mul, map_pow, map_prod, h1, h2]
    rw [← hg]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Subfield.smul_def, ← he α, frobenius_def, smul_eq_mul]
  have hs : v (S : FractionRing (unitBounded σ w)) < 1 := by
    have h := (LargeField.res_eq_zero_iff ((Valuation.mem_valuationSubring_iff _ _).1 S.2)).1
    rw [LargeField.res_coe] at h
    exact h hres
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (unitBounded σ w))
    Finset.univ c
  choose a ha using fun α => hb α (Finset.mem_univ α)
  set T : unitBounded σ w := ∑ α, a α ^ p * ∏ i, xb i ^ (α i : ℕ)
  have hT : ι T = ι b ^ p * (S : FractionRing (unitBounded σ w)) := by
    simp only [T, S, map_sum, map_mul, map_pow, map_prod, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ha α, Algebra.smul_def]
    simp only [c', Y']
    ring
  have hT1 : (T : MvPowerSeries σ P) =
      ∑ α, (a α : MvPowerSeries σ P) ^ p * ∏ i, (X i : MvPowerSeries σ P) ^ (α i : ℕ) := by
    simp only [T, xb, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finsetProd]
  have hA : v (ι (a β)) ^ p ≤ v (ι T) := by
    have h := unitNorm_pow_le_sum_pow_mul_prod_X_pow (w := w)
      (B := fun α => (a α : MvPowerSeries σ P)) (fun α => mem_gaussBounded.1 (a α).2) β
    rw [← hT1, ← coe_boundedFracVal_algebraMap, ← coe_boundedFracVal_algebraMap] at h
    exact_mod_cast h
  have hb0 : v (ι (b : unitBounded σ w)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  rw [ha, Algebra.smul_def, map_mul, mul_pow, hT, map_mul, map_pow] at hA
  have hlt : v (c β) ^ p < 1 :=
    (le_of_mul_le_mul_left hA (pow_pos (pos_iff_ne_zero.mpr hb0) p)).trans_lt hs
  have hc0 : e β = 0 := by
    rw [← hc β, LargeField.res_eq_zero_iff (hc1 β)]
    exact (pow_lt_one_iff_of_nonneg (v (c β)).2 hp.ne_zero).1 hlt
  apply Subtype.ext
  rw [← he β, hc0, map_zero, ZeroMemClass.coe_zero]

end Residue

end Polydisc

end Singularity
