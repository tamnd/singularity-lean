/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Level.Isometric.OrthonormalConst
import Singularity.Flows.Proof.Level.Isometric.TowerDivision

/-!
# Division along the translates of a tower

This file is item F26-7d-5a1 of the plan for Statement F (issue #1434), following Section 19.3,
subsection "The descent on levels". It proves part (W'2) of Lemma W' for the translates of a tower
at a contractive point, and adds the Frobenius steps that raise a composite to the power `p^a`.

Let `l` be an admissible tower over `P` with composite `Z` and monomials `β_ρ`
(`Singularity.Polydisc.towerSubst`, `Singularity.Polydisc.towerMonomial`), and let `ψ` be a
contractive point with values in a field `Q` of characteristic `p`. Write `Z'` for the translates
`Z(x + X) - Z(x)` of `Z` at `ψ` and `β'_ρ` for the translates `β_ρ(x + X)` of the monomials.

## Main results

* `Singularity.Polydisc.unitNorm_le_unitNorm_sum_add_C_pow_mul_subst_artinSchreierSubst`: for
  `|π| < 1`, `|c| ≤ 1` and bounded `H_s`, the sup norm of `∑_(s < p) (X_a + c)^s H_s(AS)` is at
  least the sup norm of each `H_s`.
* `Singularity.Polydisc.towerSubst_append`: the composite of `l₁ ++ l₂` is the composite of `l₁`
  after the composite of `l₂`.
* `Singularity.Polydisc.towerSubst_frobeniusTower_append`: after the Frobenius steps
  `Singularity.Polydisc.frobeniusTower`, the composite is raised to the power `p^a`.
* `Singularity.Polydisc.translateFamily_pow_char_pow`: in characteristic `p` the translates of the
  `p^a`-th powers are the `p^a`-th powers of the translates.
* `Singularity.Polydisc.IsContractiveEval.unitNorm_le_sum_translate_towerMonomial`: (W'2) for the
  translates, `|g_ρ| ≤ |∑_ρ g_ρ(Z') β'_ρ|` for bounded `g_ρ`.

## Proof

For the shifted step, `(X_a + c)^s = ∑_t binom(s, t) c^(s - t) X_a^t`, so the sum is
`∑_t X_a^t K_t(AS)` with `K_t = ∑_s binom(s, t) c^(s - t) H_s`. The bound for one Artin-Schreier
step (`Singularity.Polydisc.unitNorm_le_unitNorm_sum_X_pow_mul_subst_artinSchreierSubst`) gives
`|K_t|` at most the sup norm of the sum. The matrix of the `K_t` in the `H_s` is upper triangular
with diagonal `1` and entries of absolute value at most `1`, so `H_s` is a combination of the
`K_t` by its adjugate, with coefficients of absolute value at most `1`.

For the translates, induct on the tower. For a step `s` after a tower with composite `Z₀`, the
chain rule (`Singularity.Polydisc.translateFamily_substBounded`) gives `Z' = s'(Z₀')`, where `s'`
is the translate of `s` at `Z₀(x)`. For an Artin-Schreier step, `s'` is the Artin-Schreier
substitution with `π` replaced by its value, which has absolute value below `1`
(`Singularity.Polydisc.translateFamily_artinSchreierSubst`), and the new factor of the monomials
is the translate `Z₀'_a + Z₀(x)_a` of `Z₀_a`. So the sum is `∑_ρ' G_ρ'(Z₀') β₀'_ρ'` with
`G_ρ' = ∑_s (X_a + Z₀(x)_a)^s g_(s,ρ')(s')`, and the shifted step bounds `|g_(s,ρ')|` by `|G_ρ'|`.
For an automorphism step, `s'` is an automorphism of the closed unit polydisc fixing the origin
(`Singularity.Polydisc.IsContractiveEval.isUnitPolydiscAutomorphism_translateFamily`), which keeps
sup norms.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Shift

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

private theorem valuation_natCast_le_one' (n : ℕ) : w (n : P) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (by rw [map_one])

variable (p) in
/-- The matrix `binom(s, t) c^(s - t)` of the shift by `c`, with rows `t` and columns `s`. -/
private def shiftMatrix (c : P) : Matrix (Fin p) (Fin p) P :=
  Matrix.of fun t s => ((s : ℕ).choose t : P) * c ^ ((s : ℕ) - t)

private theorem det_shiftMatrix (c : P) : (shiftMatrix p c).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [shiftMatrix]
  · intro t s hst
    simp only [shiftMatrix, Matrix.of_apply]
    rw [Nat.choose_eq_zero_of_lt (show (s : ℕ) < t from hst), Nat.cast_zero, zero_mul]

private theorem add_C_pow_eq_sum (a : Fin j) (c : P) {s : ℕ} (hs : s < p) :
    (X a + C c : MvPowerSeries (Fin j) P) ^ s =
      ∑ t : Fin p, C ((s.choose t : P) * c ^ (s - t)) * X a ^ (t : ℕ) := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun t => C ((s.choose t : P) * c ^ (s - t)) * X a ^ t) p]
  refine (Finset.sum_congr rfl fun m _ => ?_).trans
    (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_)
  · rw [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, map_zero, zero_mul]

/-- **A shifted Artin-Schreier step.** For `|π| < 1`, `|c| ≤ 1` and bounded series `H_s`, the
series `∑_(s < p) (X_a + c)^s H_s(AS)` is bounded with sup norm at least that of each `H_s`. -/
theorem unitNorm_le_unitNorm_sum_add_C_pow_mul_subst_artinSchreierSubst [Fact p.Prime] {π c : P}
    (hπ : w π < 1) (hc : w c ≤ 1) (a : Fin j) {H : Fin p → MvPowerSeries (Fin j) P}
    (hH : ∀ r, IsUnitBounded w (H r)) :
    IsUnitBounded w (∑ s : Fin p, (X a + C c) ^ (s : ℕ) * subst (artinSchreierSubst p a π) (H s)) ∧
      ∀ r, unitNorm w (H r) ≤ unitNorm w
        (∑ s : Fin p, (X a + C c) ^ (s : ℕ) * subst (artinSchreierSubst p a π) (H s)) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hAS : HasSubst (artinSchreierSubst p a π) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
  set A := shiftMatrix p c with hA_def
  have hA1 : ∀ t s, w (A t s) ≤ 1 := fun t s => by
    simp only [hA_def, shiftMatrix, Matrix.of_apply, map_mul, map_pow]
    exact mul_le_one' (valuation_natCast_le_one' _) (pow_le_one' hc _)
  set K : Fin p → MvPowerSeries (Fin j) P := fun t => ∑ s, C (A t s) * H s with hK_def
  have hK : ∀ t, IsUnitBounded w (K t) := fun t => by
    choose B hB using fun s => (hH s).exists_le
    refine isUnitBounded_of_le (C := ∑ s, B s) fun u => ?_
    rw [hK_def, map_sum]
    refine w.map_sum_le fun s _ => ?_
    rw [coeff_C_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (hA1 t s)).trans ((hB s u).trans
      (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ s)))
  have hsum : ∑ s : Fin p, (X a + C c) ^ (s : ℕ) * subst (artinSchreierSubst p a π) (H s) =
      ∑ t : Fin p, X a ^ (t : ℕ) * subst (artinSchreierSubst p a π) (K t) := by
    have e1 : ∀ s : Fin p, (X a + C c : MvPowerSeries (Fin j) P) ^ (s : ℕ) =
        ∑ t : Fin p, C (A t s) * X a ^ (t : ℕ) := fun s => add_C_pow_eq_sum a c s.isLt
    simp_rw [e1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hK_def, ← substAlgHom_apply (R := P) hAS, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, substAlgHom_apply, substAlgHom_apply, subst_C]
    ring
  have hmain := unitNorm_le_unitNorm_sum_X_pow_mul_subst_artinSchreierSubst hπ a hK
  rw [hsum]
  refine ⟨hmain.1, fun r => ?_⟩
  -- `H_r` is the combination of the `K_t` by the adjugate of `A`.
  have hHr : H r = ∑ t, C (A.adjugate r t) * K t := by
    have hAA : A.adjugate * A = 1 := by
      rw [Matrix.adjugate_mul, hA_def, det_shiftMatrix, one_smul]
    simp_rw [hK_def, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have e : ∀ s, ∑ t, A.adjugate r t * A t s = (1 : Matrix (Fin p) (Fin p) P) r s := fun s => by
      rw [← hAA, Matrix.mul_apply]
    simp_rw [e, Matrix.one_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro h
      exact absurd (Finset.mem_univ r) h
  set N : ℝ := unitNorm w
    (∑ t : Fin p, X a ^ (t : ℕ) * subst (artinSchreierSubst p a π) (K t))
  have hN : 0 ≤ N := hmain.1.unitNorm_nonneg
  refine unitNorm_le_of_forall_le hN fun u => ?_
  rw [hHr, map_sum]
  have hle : w (∑ t, coeff u (C (A.adjugate r t) * K t)) ≤ N.toNNReal := by
    refine w.map_sum_le fun t _ => ?_
    rw [coeff_C_mul, map_mul]
    refine (mul_le_of_le_one_left zero_le
      (valuation_adjugate_le_one w A hA1 r t)).trans ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hN]
    exact ((hK t).valuation_coeff_le u).trans (hmain.2 t)
  exact (NNReal.coe_le_coe.2 hle).trans_eq (Real.coe_toNNReal _ hN)

end Shift

section Append

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

open TowerStep

/-- The composite of `l₁ ++ l₂` is the composite of `l₁` after the composite of `l₂`. -/
theorem towerSubst_append (hp : p ≠ 0) {l₁ l₂ : List (TowerStep P j)}
    (h₁ : IsAdmissibleTower w l₁) (h₂ : IsAdmissibleTower w l₂) (m : Fin j) :
    towerSubst p (l₁ ++ l₂) m = subst (towerSubst p l₂) (towerSubst p l₁ m) := by
  have hZ := hasSubst_towerSubst hp h₂
  induction l₁ generalizing m with
  | nil => exact (subst_X hZ m).symm
  | cons s l ih =>
    show subst (towerSubst p (l ++ l₂)) (s.family p m) =
      subst (towerSubst p l₂) (subst (towerSubst p l) (s.family p m))
    rw [subst_comp_subst_apply (hasSubst_towerSubst hp h₁.tail) hZ]
    congr 1
    exact funext fun m' => ih h₁.tail m'

/-- The Frobenius steps `X_m ↦ X_m^p` on the variables in the list `L`. -/
def frobeniusSteps (L : List (Fin j)) : List (TowerStep P j) :=
  L.map fun m => artinSchreier m 0

/-- The Frobenius steps are admissible. -/
theorem isAdmissibleTower_frobeniusSteps (L : List (Fin j)) :
    IsAdmissibleTower w (frobeniusSteps (P := P) L) := by
  intro s hs
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hs
  show w 0 < 1
  rw [map_zero]
  exact zero_lt_one

/-- The composite of the Frobenius steps on `L` raises `X_m` to the power `p^k`, where `k` is the
number of times `m` occurs in `L`. -/
theorem towerSubst_frobeniusSteps [Fact p.Prime] (L : List (Fin j)) (m : Fin j) :
    towerSubst p (frobeniusSteps (P := P) L) m = X m ^ p ^ L.count m := by
  have hp : p.Prime := Fact.out
  induction L generalizing m with
  | nil => simp [frobeniusSteps, towerSubst]
  | cons m' L ih =>
    have hZ : HasSubst (towerSubst p (frobeniusSteps (P := P) L)) :=
      hasSubst_of_constantCoeff_zero fun m => by
        rw [ih, map_pow, constantCoeff_X, zero_pow (pow_ne_zero _ hp.ne_zero)]
    show subst (towerSubst p (frobeniusSteps (P := P) L)) (artinSchreierSubst p m' 0 m) = _
    by_cases hm : m = m'
    · subst hm
      have e : artinSchreierSubst p m (0 : P) m = X m ^ p := by
        simp [artinSchreierSubst, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
      rw [e, subst_pow hZ, subst_X hZ, ih, List.count_cons_self, ← pow_mul, pow_succ]
    · have e : artinSchreierSubst p m' (0 : P) m = X m := by
        simp [artinSchreierSubst, hm]
      rw [e, subst_X hZ, ih, List.count_cons_of_ne (Ne.symm hm)]

variable (P j) in
/-- `a` Frobenius steps on each variable. -/
def frobeniusTower (a : ℕ) : List (TowerStep P j) :=
  frobeniusSteps (List.flatten (List.replicate a (List.finRange j)))

/-- The Frobenius tower is admissible. -/
theorem isAdmissibleTower_frobeniusTower (a : ℕ) : IsAdmissibleTower w (frobeniusTower P j a) :=
  isAdmissibleTower_frobeniusSteps _

/-- After `a` Frobenius steps on each variable, the composite is raised to the power `p^a`. -/
theorem towerSubst_frobeniusTower_append [Fact p.Prime] (a : ℕ) {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (m : Fin j) :
    towerSubst p (frobeniusTower P j a ++ l) m = towerSubst p l m ^ p ^ a := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hZ := hasSubst_towerSubst hp hl
  have hc : (List.flatten (List.replicate a (List.finRange j))).count m = a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ih,
        List.count_eq_one_of_mem (List.nodup_finRange j) (List.mem_finRange m), add_comm]
  rw [towerSubst_append hp (isAdmissibleTower_frobeniusTower a) hl, frobeniusTower,
    towerSubst_frobeniusSteps, hc, subst_pow hZ, subst_X hZ]

end Append

section Translate

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0} {j p : ℕ}

/-- In characteristic `p` the translates of the `p^a`-th powers of a family are the `p^a`-th
powers of the translates. -/
theorem translateFamily_pow_char_pow [Fact p.Prime] [CharP Q p]
    (ψ : unitBoundedSubring (Fin j) w →+* Q) (g : Fin j → unitBoundedSubring (Fin j) w) (a : ℕ)
    (m : Fin j) :
    translateFamily ψ (fun m => g m ^ p ^ a) m = translateFamily ψ g m ^ p ^ a := by
  have : CharP (MvPowerSeries (Fin j) Q) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin j) (R := Q)) p
  rw [translateFamily, translateFamily, map_pow, map_pow, map_pow, sub_pow_char_pow]

open TowerStep

variable [Fact p.Prime] [CharP P p] [PerfectRing P p] [CharP Q p]

/-- **(W'2) for the translates.** Let `l` be an admissible tower over `P` with composite `Z` and
monomials `β_ρ`, and let `ψ` be a contractive point. For bounded series `g_ρ` over `Q`, the sup
norm of `∑_ρ g_ρ(Z') β'_ρ` is at least the sup norm of each `g_ρ`, where `Z'` are the translates
of `Z` and `β'_ρ` the translates of the `β_ρ` at `ψ`. -/
theorem IsContractiveEval.unitNorm_le_sum_translate_towerMonomial
    {ψ : unitBoundedSubring (Fin j) w →+* Q} (hψ : IsContractiveEval v ψ)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    (Z : Fin j → unitBoundedSubring (Fin j) w) (hZ : ∀ m, (Z m).1 = towerSubst p l m)
    (β : (Fin (towerDegree l) → Fin p) → unitBoundedSubring (Fin j) w)
    (hβ : ∀ ρ, (β ρ).1 = towerMonomial p l ρ)
    {g : (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) Q}
    (hg : ∀ ρ, IsUnitBounded v (g ρ)) (ρ : Fin (towerDegree l) → Fin p) :
    unitNorm v (g ρ) ≤
      unitNorm v (∑ ρ, subst (translateFamily ψ Z) (g ρ) * translate ψ (β ρ)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction l generalizing Z with
  | nil =>
    have hZX : translateFamily ψ Z = X := funext fun m => by
      have e : Z m = ⟨X m, Singularity.isUnitBounded_X m⟩ := Subtype.ext (hZ m)
      rw [translateFamily, e, translate_X, add_sub_cancel_left]
    have hβ1 : ∀ ρ, β ρ = 1 := fun ρ => Subtype.ext (hβ ρ)
    simp_rw [hZX, hβ1, map_one, mul_one, subst_X_self]
    have : IsEmpty (Fin (towerDegree ([] : List (TowerStep P j)))) := Fin.isEmpty'
    have : Unique (Fin (towerDegree ([] : List (TowerStep P j))) → Fin p) :=
      Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    exact le_of_eq (congrArg (fun ρ => unitNorm v (g ρ)) (Subsingleton.elim _ _))
  | cons s l ih =>
    have hl0 := hl.tail
    have hW := hasIntegralCoeffs_towerSubst hp hl0
    set Z₀ : Fin j → unitBoundedSubring (Fin j) w :=
      fun m => ⟨towerSubst p l m, (hW m).1.isUnitBounded⟩ with hZ₀_def
    set β₀ : (Fin (towerDegree l) → Fin p) → unitBoundedSubring (Fin j) w :=
      fun ρ => ⟨towerMonomial p l ρ, (hasIntegralCoeffs_towerMonomial hp hl0 ρ).isUnitBounded⟩
      with hβ₀_def
    have ih' := @ih hl0 Z₀ (fun _ => rfl) β₀ (fun _ => rfl)
    set G1 := substBounded (towerSubst p l) hW with hG1_def
    set ψ1 := ψ.comp G1 with hψ1_def
    have hψ1 : IsContractiveEval v ψ1 := hψ.comp_substBounded _ hW
    set Z' := translateFamily ψ Z₀ with hZ'_def
    have hZ'0 : ∀ m, constantCoeff (Z' m) = 0 := constantCoeff_translateFamily ψ Z₀
    have hZ'i : ∀ m, HasIntegralCoeffs v (Z' m) :=
      hψ.hasIntegralCoeffs_translateFamily Z₀ fun m => (hW m).1
    have hZ'S : HasSubst Z' := hasSubst_of_constantCoeff_zero hZ'0
    have hX1 : (fun m => G1 ⟨X m, Singularity.isUnitBounded_X m⟩) = Z₀ := funext fun m =>
      Subtype.ext (substBounded_X _ hW m)
    -- the chain rule for a step with bounded family `F`
    have hchain : ∀ F : Fin j → unitBoundedSubring (Fin j) w,
        (∀ m, (Z m).1 = subst (towerSubst p l) (F m).1) →
          translateFamily ψ Z = fun m => subst Z' (translateFamily ψ1 F m) := by
      intro F hF
      have e : Z = fun m => G1 (F m) := funext fun m => Subtype.ext (by
        rw [hF m, hG1_def, coe_substBounded])
      funext m
      rw [e, translateFamily_substBounded (p := p) ψ _ hW F m, hX1]
    cases s with
    | artinSchreier a π =>
      have hπ : w π < 1 := hl.head
      have hAi := fun m => (hasIntegralCoeffs_artinSchreierSubst (w := w) (p := p) a hπ.le m)
      set F : Fin j → unitBoundedSubring (Fin j) w :=
        fun m => ⟨artinSchreierSubst p a π m, (hAi m).isUnitBounded⟩
      set π' := ψ1 ⟨C π, isUnitBounded_C π⟩
      have hπ' : v π' < 1 := by
        have h1 := hψ1.valuation_le ⟨C π, isUnitBounded_C π⟩
        have h2 : unitNorm w (C π : MvPowerSeries (Fin j) P) ≤ w π :=
          unitNorm_le_of_forall (w π).coe_nonneg fun t => by
            rw [coeff_C]
            split_ifs
            · exact le_rfl
            · simp
        exact_mod_cast h1.trans_lt (h2.trans_lt (by exact_mod_cast hπ))
      have hAS' : HasSubst (artinSchreierSubst p a π') :=
        hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π')
      have hΩ : translateFamily ψ Z = fun m => subst Z' (artinSchreierSubst p a π' m) := by
        rw [hchain F fun m => hZ m]
        exact funext fun m => by
          rw [translateFamily_artinSchreierSubst ψ1 a π F (fun _ => rfl) m]
      set c := ψ (Z₀ a)
      have hc : v c ≤ 1 := by
        have h1 := hψ.valuation_le (Z₀ a)
        exact_mod_cast h1.trans ((hW a).1.unitNorm_le_one)
      have hβ' : ∀ ρ : Fin (towerDegree l + 1) → Fin p, translate ψ (β ρ) =
          subst Z' ((X a + C c) ^ ((ρ 0 : Fin p) : ℕ)) * translate ψ (β₀ (Fin.tail ρ)) := by
        intro ρ
        have e : β ρ = Z₀ a ^ ((ρ 0 : Fin p) : ℕ) * β₀ (Fin.tail ρ) := Subtype.ext (hβ ρ)
        rw [e, map_mul, map_pow, subst_pow hZ'S, subst_add hZ'S, subst_X hZ'S, subst_C]
        congr 2
        rw [hZ'_def, translateFamily, sub_add_cancel]
      have hk := fun ρ' : Fin (towerDegree l) → Fin p =>
        unitNorm_le_unitNorm_sum_add_C_pow_mul_subst_artinSchreierSubst hπ' hc a
          (H := fun r => g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)) fun r => hg _
      have hsum : ∑ ρ, subst (translateFamily ψ Z) (g ρ) * translate ψ (β ρ) =
          ∑ ρ' : Fin (towerDegree l) → Fin p, subst Z' (∑ r : Fin p, (X a + C c) ^ (r : ℕ) *
            subst (artinSchreierSubst p a π') (g (Fin.cons r ρ' :
              Fin (towerDegree l + 1) → Fin p))) * translate ψ (β₀ ρ') := by
        have e : ∀ (ρ' : Fin (towerDegree l) → Fin p) (r : Fin p),
            subst Z' ((X a + C c) ^ (r : ℕ) * subst (artinSchreierSubst p a π')
              (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p))) * translate ψ (β₀ ρ') =
            subst (translateFamily ψ Z) (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)) *
              translate ψ (β (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)) := fun ρ' r => by
          rw [hβ', hΩ, Fin.cons_zero, Fin.tail_cons, subst_mul hZ'S,
            subst_comp_subst_apply hAS' hZ'S]
          ring
        simp_rw [← substAlgHom_apply (R := Q) hZ'S, map_sum, substAlgHom_apply, Finset.sum_mul, e]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin p) _ _ fun _ => rfl).symm
      rw [hsum]
      have hρ : (Fin.cons ((ρ : Fin (towerDegree l + 1) → Fin p) (0 : Fin (towerDegree l + 1)))
          (Fin.tail (ρ : Fin (towerDegree l + 1) → Fin p)) : Fin (towerDegree l + 1) → Fin p) =
            ρ := Fin.cons_self_tail _
      have h1 := (hk (Fin.tail (ρ : Fin (towerDegree l + 1) → Fin p))).2
        ((ρ : Fin (towerDegree l + 1) → Fin p) (0 : Fin (towerDegree l + 1)))
      simp only [hρ] at h1
      exact h1.trans (ih' (g := fun ρ' => ∑ r : Fin p, (X a + C c) ^ (r : ℕ) *
        subst (artinSchreierSubst p a π') (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)))
        (fun ρ' => (hk ρ').1) _)
    | aut V =>
      have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hl.head
      set F : Fin j → unitBoundedSubring (Fin j) w :=
        fun m => ⟨V m, HasIntegralCoeffs.isUnitBounded (hV.1.1 m)⟩
      set TV := translateFamily ψ1 F
      have hTV : IsUnitPolydiscAutomorphism v TV :=
        hψ1.isUnitPolydiscAutomorphism_translateFamily F hV.1
      have hTV0 : ∀ m, constantCoeff (TV m) = 0 := constantCoeff_translateFamily ψ1 F
      have hΩ : translateFamily ψ Z = fun m => subst Z' (TV m) := hchain F fun m => hZ m
      have hβ' : ∀ ρ, β ρ = β₀ ρ := fun ρ => Subtype.ext (hβ ρ)
      have hsum : ∑ ρ, subst (translateFamily ψ Z) (g ρ) * translate ψ (β ρ) =
          ∑ ρ : Fin (towerDegree l) → Fin p, subst Z' (subst TV (g ρ)) * translate ψ (β₀ ρ) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [hΩ, hβ', subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hTV0) hZ'S]
      rw [hsum, ← unitNorm_subst_of_isUnitPolydiscAutomorphism hTV hTV0 (hg ρ)]
      exact ih' (g := fun ρ => subst TV (g ρ))
        (fun ρ => (unitNorm_subst_le (fun m => ⟨fun u => hTV.1 m u, hTV0 m⟩) (hg ρ)).1) ρ

end Translate

end Polydisc

end Singularity
