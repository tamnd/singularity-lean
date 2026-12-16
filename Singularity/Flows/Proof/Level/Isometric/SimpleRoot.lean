/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.Isometric.Hensel
import Singularity.Flows.Proof.Level.Isometric.MaxModulus
import Singularity.Flows.Proof.Level.Isometric.Residue
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# Residues of simple roots at a level

This file is part b2b of step F26-11 of item F26 of the plan for Statement F (issue #1434), and
completes the step `Singularity.Model.TaylorDataHenselApproximation`. It proves the field
`exists_sub_lt_one` of `Singularity.Model.LevelTower.HenselApproximation`: a simple root `x` in
`K'(η'(K))` of an integral polynomial over `K'` is within `1` of an element of `K'`.

Write `κ'` for the residues of `K'`. The residue `x̄` is separable over `κ'`
(`Singularity.Polydisc.isSeparable_res`), and `x^(p^a)` lies in the closed field `KKj` of the level.
The key claim is that every integral `y ∈ KKj` whose residue `ȳ` is algebraic over `κ'` has a
`q^m`-th power of `ȳ` in `κ'`. Lift the minimal polynomial of `ȳ` to a monic integral polynomial `μ`
over `K'` and approximate `y` by a quotient `ζ(f)/ζ(g)` of bounded series over `Kj`. Then
`∑_i μ_i f^i g^(D-i)` has sup norm below `|g|^D`, and the maximum modulus point of
`Singularity.Polydisc.exists_valuation_eval_lt_one` gives `w ∈ Kj` with `|μ(w)| < 1`. The `p^e`-th
power of `w̄` lies in `κ'` by the basis of `Kj` over `K'`, and `w̄` is a root of the minimal
polynomial of `ȳ`.

## Main results

* `Singularity.Model.LevelTower.exists_res_pow_mem_of_isIntegral`: the key claim.
* `Singularity.Model.LevelTower.exists_sub_lt_one`: the field `exists_sub_lt_one` of a level tower
  over a level model.
* `Singularity.Model.taylorDataHenselApproximation`: the step `TaylorDataHenselApproximation`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Generic

variable {Q : Type*} [Field Q] {val : Valuation Q ℝ≥0}

/-- An integral polynomial has integral values at integral points. -/
theorem valuation_eval_le_one_of_coeff {g : Q[X]} (hg : ∀ i, val (g.coeff i) ≤ 1) {x : Q}
    (hx : val x ≤ 1) : val (g.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine val.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hg i) (pow_le_one₀ zero_le hx)

/-- A point where a monic integral polynomial has absolute value less than `1` is integral. -/
theorem valuation_le_one_of_monic {μ : Q[X]} (hμ : μ.Monic) (hc : ∀ i, val (μ.coeff i) ≤ 1)
    {x : Q} (hx : val (μ.eval x) < 1) : val x ≤ 1 := by
  by_contra h
  push Not at h
  have hlt : val (∑ i ∈ Finset.range μ.natDegree, μ.coeff i * x ^ i) < val (x ^ μ.natDegree) := by
    rw [map_pow]
    refine val.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans one_pos h))) fun i hi => ?_
    rw [map_mul, map_pow]
    calc val (μ.coeff i) * val x ^ i ≤ 1 * val x ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = val x ^ i := one_mul _
      _ < val x ^ μ.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : μ.eval x = x ^ μ.natDegree + ∑ i ∈ Finset.range μ.natDegree, μ.coeff i * x ^ i := by
    conv_lhs => rw [hμ.as_sum]
    simp [eval_finsetSum]
  rw [heval, val.map_add_eq_of_lt_left hlt, map_pow] at hx
  exact absurd hx (not_lt.2 (one_le_pow₀ h.le))

/-- If `Q` has exponential characteristic `p`, then either `p = 1` or the residues of a subfield
have exponential characteristic `p`. -/
theorem eq_one_or_ringExpChar_resSubfield (val : Valuation Q ℝ≥0) (K' : Subfield Q) (p : ℕ)
    [hp : ExpChar Q p] : p = 1 ∨ ringExpChar (resSubfield val K') = p := by
  cases hp with
  | zero => exact Or.inl rfl
  | prime hprime =>
    have := Fact.mk hprime
    have := charP_resSubfield (val := val) K' p
    exact Or.inr (ringExpChar.eq _ p)

end Generic

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

namespace LevelTower

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {s j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} {S : PowerSeriesModel p w η t j}
  {W β : Fin j → MvPowerSeries (Fin j) P} {E : BigIsometricExtension k w} [ExpChar E.Q p]
  (L : LevelTower S hj W E)

/-- The field `K'` lies in `Kj`. -/
theorem K'_le_Kj : L.K' ≤ L.Kj := by
  rw [L.Kj_eq]
  exact le_sup_left

/-- The `p^a`-th powers of the elements of `K'(η'(K))` lie in `KKj`. -/
theorem pow_mem_KKj_of_mem_sup {x : E.Q} (hx : x ∈ L.K' ⊔ L.η'.fieldRange.toSubfield) :
    x ^ p ^ S.a ∈ L.KKj := by
  let F : Subfield E.Q := L.KKj.comap (iterateFrobenius E.Q p S.a)
  have hK' : L.K' ≤ F := fun c hc => Subfield.mem_comap.2 (by
    rw [iterateFrobenius_def]
    exact L.Kj_le_KKj (L.K'_le_Kj (pow_mem hc _)))
  have hη : L.η'.fieldRange.toSubfield ≤ F := by
    rintro _ ⟨h, rfl⟩
    refine Subfield.mem_comap.2 ?_
    have hb := S.isVirtualCoordinates.isGaussBounded ⟨h ^ p ^ S.a, S.pow_mem h⟩
    have h1 : L.η' h ^ p ^ S.a = L.ξ ⟨_, hb⟩ :=
      (map_pow L.η' h (p ^ S.a)).symm.trans (L.ξ_Φ ⟨h ^ p ^ S.a, S.pow_mem h⟩ ⟨_, hb⟩ rfl).symm
    show L.η' h ^ p ^ S.a ∈ L.KKj
    rw [h1]
    exact L.ξ_mem_KKj _
  exact Subfield.mem_comap.1 (sup_le hK' hη hx)

/-- The `p^e`-th power of the residue of an integral element of `Kj` is a residue of `K'`, by the
basis of `Kj` over `K'`. -/
theorem exists_res_pow_mem {x : E.Q} (hx : x ∈ L.Kj) (hx1 : E.val x ≤ 1) :
    ∃ e : ℕ, res E.val x ^ p ^ e ∈ resSubfield E.val L.K' := by
  obtain ⟨d, e, b, hb, hspan, hbound⟩ := L.exists_basis
  obtain ⟨c, hc, rfl⟩ := hspan x hx
  have hb1 : ∀ i, E.val (b i) ≤ 1 := fun i => (hb i).2.1
  choose d' hd'K hd'1 using fun i => (hb i).2.2
  refine ⟨e, ?_⟩
  have hc1 : ∀ i, E.val (c i) ≤ 1 := fun i => (hbound c hc i).trans hx1
  have hq : ∀ i, E.val (c i ^ p ^ e) ≤ 1 := fun i => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hc1 i)
  have hbq : ∀ i, E.val (b i ^ p ^ e) ≤ 1 := fun i => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hb1 i)
  have hd1 : ∀ i, E.val (d' i) ≤ 1 := fun i => by
    have h : d' i = b i ^ p ^ e - (b i ^ p ^ e - d' i) := by ring
    rw [h]
    exact (E.val.map_sub _ _).trans (max_le (hbq i) (hd'1 i).le)
  have hfrob : (∑ i, c i * b i) ^ p ^ e = ∑ i, c i ^ p ^ e * b i ^ p ^ e := by
    have h := map_sum (iterateFrobenius E.Q p e) (fun i => c i * b i) Finset.univ
    simp only [iterateFrobenius_def, mul_pow] at h
    exact h
  rw [← res_pow hx1, hfrob, res_sum _ _ fun i _ => by
    rw [map_mul]
    exact mul_le_one' (hq i) (hbq i)]
  refine Subfield.sum_mem _ fun i _ => ?_
  rw [res_mul (hq i) (hbq i), (res_eq_res_iff (hbq i) (hd1 i)).2 (hd'1 i)]
  exact Subfield.mul_mem _ (res_mem_resSubfield (pow_mem (hc i) _) (hq i))
    (res_mem_resSubfield (hd'K i) (hd1 i))

/-- The residue of an integral element of `Kj` has a `q^n`-th power among the residues of `K'`, for
`q` the exponential characteristic of the residues of `K'`. -/
theorem exists_res_pow_ringExpChar_mem {x : E.Q} (hx : x ∈ L.Kj) (hx1 : E.val x ≤ 1) :
    ∃ n : ℕ, res E.val x ^ ringExpChar (resSubfield E.val L.K') ^ n ∈
      (algebraMap (resSubfield E.val L.K') (ResField E.val)).range := by
  obtain ⟨e, he⟩ := L.exists_res_pow_mem hx hx1
  rcases eq_one_or_ringExpChar_resSubfield E.val L.K' p with h | h
  · refine ⟨0, ⟨res E.val x, ?_⟩, ?_⟩
    · subst h
      rw [one_pow, pow_one] at he
      exact he
    · rw [pow_zero]
      exact (pow_one _).symm
  · rw [h]
    exact ⟨e, ⟨_, he⟩, rfl⟩

/-- The sum `∑_i μ_i f^i g^(D-i)` for bounded series `f, g` over `Kj` in the fibre variables, as a
bounded series, and its image under `ζ`. -/
theorem exists_sum_eq (μ : Polynomial L.Kj)
    (f g : {f : MvPowerSeries (FibreIndex n j) L.Kj // IsUnitBounded (E.val.comap L.Kj.subtype) f}) :
    ∃ Θ : {f : MvPowerSeries (FibreIndex n j) L.Kj // IsUnitBounded (E.val.comap L.Kj.subtype) f},
      Θ.1 = ∑ i ∈ Finset.range (μ.natDegree + 1),
        MvPowerSeries.C (μ.coeff i) * f.1 ^ i * g.1 ^ (μ.natDegree - i) ∧
      (L.ζ Θ : E.Q) = ∑ i ∈ Finset.range (μ.natDegree + 1),
        (μ.coeff i : E.Q) * (L.ζ f : E.Q) ^ i * (L.ζ g : E.Q) ^ (μ.natDegree - i) := by
  have hζ : IsIsometricEval (E.val.comap L.Kj.subtype) E.val (fun f => (L.ζ f : E.Q)) :=
    ⟨fun f g h hh => congrArg Subtype.val (L.ζ_add f g h hh),
      fun f g h hh => congrArg Subtype.val (L.ζ_mul f g h hh), L.valuation_ζ⟩
  let F : unitBounded (FibreIndex n j) (E.val.comap L.Kj.subtype) := ⟨f.1, mem_gaussBounded.2 f.2⟩
  let G : unitBounded (FibreIndex n j) (E.val.comap L.Kj.subtype) := ⟨g.1, mem_gaussBounded.2 g.2⟩
  let Cb : L.Kj → unitBounded (FibreIndex n j) (E.val.comap L.Kj.subtype) := fun c =>
    ⟨MvPowerSeries.C c, mem_gaussBounded.2 (isUnitBounded_C c)⟩
  let Θ : unitBounded (FibreIndex n j) (E.val.comap L.Kj.subtype) :=
    ∑ i ∈ Finset.range (μ.natDegree + 1), Cb (μ.coeff i) * F ^ i * G ^ (μ.natDegree - i)
  have hC : ∀ c, hζ.toRingHom (Cb c) = c := fun c => L.ζ_C c _ rfl
  have hF : hζ.toRingHom F = L.ζ f := rfl
  have hG : hζ.toRingHom G = L.ζ g := rfl
  refine ⟨⟨Θ.1, mem_gaussBounded.1 Θ.2⟩, ?_, ?_⟩
  · simp only [Θ, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow]
    exact Finset.sum_congr rfl fun i _ => rfl
  · have h : hζ.toRingHom Θ = ∑ i ∈ Finset.range (μ.natDegree + 1),
        (μ.coeff i : E.Q) * (L.ζ f : E.Q) ^ i * (L.ζ g : E.Q) ^ (μ.natDegree - i) := by
      simp only [Θ, map_sum, map_mul, map_pow, hC, hF, hG]
    exact h

/-- **The key claim.** If `y ∈ KKj` is integral and its residue is integral over the residues `κ'`
of `K'`, then some `q^m`-th power of the residue lies in `κ'`, for `q` the exponential
characteristic of `κ'`. -/
theorem exists_res_pow_mem_of_isIntegral (hS : IsLevelModel k p v w η t s j hj κ S W β)
    {y : E.Q} (hy : y ∈ L.KKj) (hy1 : E.val y ≤ 1)
    (hint : IsIntegral (resSubfield E.val L.K') (res E.val y)) :
    ∃ m : ℕ, res E.val y ^ ringExpChar (resSubfield E.val L.K') ^ m ∈
      (algebraMap (resSubfield E.val L.K') (ResField E.val)).range := by
  set κ' := resSubfield E.val L.K'
  set μb := minpoly κ' (res E.val y)
  obtain ⟨μ', hμ'm, hμ'deg, hμ'c⟩ := exists_lift_monic (minpoly.monic hint)
  have hK'Kj := L.K'_le_Kj
  set vK := E.val.comap L.Kj.subtype
  set μK : Polynomial L.Kj := μ'.map (Subfield.inclusion hK'Kj)
  set μQ : E.Q[X] := μK.map L.Kj.subtype
  have hcK : ∀ i, ((μK.coeff i : L.Kj) : E.Q) = μQ.coeff i := fun i =>
    (show μQ.coeff i = L.Kj.subtype (μK.coeff i) from coeff_map _ _).symm
  have hcQ : ∀ i, μQ.coeff i = (μ'.coeff i : E.Q) := fun i => by
    rw [← hcK, show μK.coeff i = Subfield.inclusion hK'Kj (μ'.coeff i) from coeff_map _ _]
    rfl
  have hdegK : μK.natDegree = μb.natDegree := by
    rw [natDegree_map]
    exact hμ'deg
  have hdegQ : μQ.natDegree = μK.natDegree := natDegree_map _
  have hmQ : μQ.Monic := (hμ'm.map _).map _
  have hQc1 : ∀ i, E.val (μQ.coeff i) ≤ 1 := fun i => by
    rw [hcQ]
    exact (hμ'c i).1
  have hGc : ∀ i, (μb.coeff i : ResField E.val) = res E.val (μQ.coeff i) := fun i => by
    rw [hcQ]
    exact ((hμ'c i).2).symm
  have hres : ∀ z, E.val z ≤ 1 → aeval (res E.val z) μb = res E.val (μQ.eval z) :=
    fun z hz => aeval_res_eq hQc1 hGc hz
  set D := μK.natDegree with hD
  have hD0 : D ≠ 0 := by
    rw [hdegK]
    exact (minpoly.natDegree_pos hint).ne'
  -- the approximation by a quotient of bounded series
  obtain ⟨f, g, hfg⟩ := L.exists_div_ζ ⟨y, hy⟩ 1 one_pos
  change E.val (y - (L.ζ f : E.Q) / (L.ζ g : E.Q)) < 1 at hfg
  by_cases hg0 : (L.ζ g : E.Q) = 0
  · rw [hg0, div_zero, sub_zero] at hfg
    refine ⟨0, 0, ?_⟩
    rw [map_zero, pow_zero, pow_one, (res_eq_zero_iff hy1).2 hfg]
  set a := (L.ζ f : E.Q)
  set b := (L.ζ g : E.Q)
  have hx'1 : E.val (a / b) ≤ 1 := by
    have h : a / b = y - (y - a / b) := by ring
    rw [h]
    exact (E.val.map_sub _ _).trans (max_le hy1 hfg.le)
  have hx'y : res E.val (a / b) = res E.val y := by
    rw [res_eq_res_iff hx'1 hy1, Valuation.map_sub_swap]
    exact hfg
  have hμx' : E.val (μQ.eval (a / b)) < 1 := by
    refine (res_eq_zero_iff (valuation_eval_le_one_of_coeff hQc1 hx'1)).1 ?_
    rw [← hres _ hx'1, hx'y, minpoly.aeval]
  -- the sum `Θ = ∑_i μ_i f^i g^(D-i)` and its sup norm
  obtain ⟨Θ, hΘ1, hΘζ⟩ := L.exists_sum_eq μK f g
  have hbD : b ^ μQ.natDegree ≠ 0 := pow_ne_zero _ hg0
  have hev := eval_div_mul_pow μQ (a := a) hbD
  rw [hdegQ] at hev
  set N₀ : ℝ≥0 := E.val (μQ.eval (a / b)) * E.val b ^ D with hN₀
  have hΘv : E.val (L.ζ Θ : E.Q) = N₀ := by
    rw [hΘζ, hN₀, ← map_pow, ← map_mul, hev]
    simp only [hcK]
    rfl
  have hΘN : ∀ I, vK (MvPowerSeries.coeff I (∑ i ∈ Finset.range (μK.natDegree + 1),
      MvPowerSeries.C (μK.coeff i) * f.1 ^ i * g.1 ^ (μK.natDegree - i))) ≤ N₀ := fun I => by
    rw [← hΘ1, ← hΘv, ← NNReal.coe_le_coe, L.valuation_ζ Θ]
    exact (show IsUnitBounded vK Θ.1 from Θ.2).coeff_le I
  have hb0 : 0 < E.val b := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hg0
  have hN₀b : N₀ < E.val b ^ D := by
    rw [hN₀]
    calc E.val (μQ.eval (a / b)) * E.val b ^ D < 1 * E.val b ^ D :=
          mul_lt_mul_of_pos_right hμx' (pow_pos hb0 _)
      _ = E.val b ^ D := one_mul _
  have hI₀ : ∃ I₀, N₀ < vK (MvPowerSeries.coeff I₀ g.1) ^ μK.natDegree := by
    by_contra hcon
    push Not at hcon
    set r : ℝ≥0 := N₀ ^ ((D : ℝ)⁻¹)
    have hr : ∀ I, vK (MvPowerSeries.coeff I g.1) ≤ r := fun I =>
      (pow_le_pow_iff_left₀ zero_le zero_le hD0).1 (by
        rw [NNReal.rpow_inv_natCast_pow _ hD0]
        exact hcon I)
    have hbr : E.val b ≤ r := by
      have hbv : (E.val b : ℝ) = unitNorm vK g.1 := L.valuation_ζ g
      rw [← NNReal.coe_le_coe, hbv]
      exact unitNorm_le_of_forall r.2 fun I => NNReal.coe_le_coe.2 (hr I)
    have := pow_le_pow_left₀ zero_le hbr D
    rw [NNReal.rpow_inv_natCast_pow _ hD0] at this
    exact absurd hN₀b (not_lt.2 this)
  obtain ⟨I₀, hI₀⟩ := hI₀
  -- the points of absolute value `1` at pairwise distance `1`, from the large field `P`
  obtain ⟨S0, hS0c, hS0⟩ := hS.isLarge.exists_uncountable
  have hiK : ∀ c, E.i c ∈ L.Kj := fun c => hK'Kj (L.i_mem_K' c)
  have hS1 : ∀ c : S0, w c = 1 := fun c => by
    simpa using hS0 (MvPolynomial.X c) (MvPolynomial.X_ne_zero c)
  have hS2 : ∀ c c' : S0, c ≠ c' → w ((c : P) - c') = 1 := fun c c' hne => by
    simpa using hS0 (MvPolynomial.X c - MvPolynomial.X c')
      (sub_ne_zero.2 (MvPolynomial.X_injective.ne hne))
  have hvK : ∀ c : P, vK ⟨E.i c, hiK c⟩ = w c := fun c => E.val_i c
  set T : Set L.Kj := Set.range fun c : S0 => (⟨E.i c, hiK c⟩ : L.Kj)
  have hT : T.Infinite := by
    have : Infinite S0 := Set.Infinite.to_subtype fun h : S0.Finite => hS0c h.countable
    refine Set.infinite_range_of_injective fun c c' h => Subtype.ext ?_
    exact (E.i : P →+* E.Q).injective (congrArg Subtype.val h)
  have hT1 : ∀ z ∈ T, vK z ≤ 1 := by
    rintro _ ⟨c, rfl⟩
    rw [hvK, hS1]
  have hT2 : ∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → vK (z - z') = 1 := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ hne
    have hcc : c ≠ c' := fun h => hne (by rw [h])
    have h : ((⟨E.i c, hiK c⟩ : L.Kj) - ⟨E.i c', hiK c'⟩) = ⟨E.i ((c : P) - c'), hiK _⟩ :=
      Subtype.ext (by simp)
    rw [h, hvK, hS2 c c' hcc]
  have hρ : ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ ρ : L.Kj, vK ρ = r := fun r _ _ => by
    obtain ⟨c, hc⟩ := hS.isLarge.surjective r
    exact ⟨⟨E.i c, hiK c⟩, (hvK c).trans hc⟩
  -- the maximum modulus point
  obtain ⟨Bf, hBf⟩ := Polydisc.IsUnitBounded.exists_le (w := vK) f.2
  obtain ⟨Bg, hBg⟩ := Polydisc.IsUnitBounded.exists_le (w := vK) g.2
  have hμK1 : ∀ i, vK (μK.coeff i) ≤ 1 := fun i => by
    change E.val ((μK.coeff i : L.Kj) : E.Q) ≤ 1
    rw [hcK]
    exact hQc1 i
  obtain ⟨w0, hw0⟩ := exists_valuation_eval_lt_one hT hT1 hT2 hρ
    (B := max Bf Bg) (fun I => (hBf I).trans (le_max_left _ _))
    (fun I => (hBg I).trans (le_max_right _ _)) hμK1 hΘN hI₀
  have hw0Q : E.val (μQ.eval (w0 : E.Q)) < 1 := by
    have h : μQ.eval (w0 : E.Q) = ((μK.eval w0 : L.Kj) : E.Q) := by
      rw [eval_map]
      exact eval₂_at_apply L.Kj.subtype w0
    rw [h]
    exact hw0
  have hw01 : E.val (w0 : E.Q) ≤ 1 := valuation_le_one_of_monic hmQ hQc1 hw0Q
  obtain ⟨n0, hn0⟩ := L.exists_res_pow_ringExpChar_mem w0.2 hw01
  have hroot : aeval (res E.val (w0 : E.Q)) μb = 0 := by
    rw [hres _ hw01]
    exact (res_eq_zero_iff (valuation_eval_le_one_of_coeff hQc1 hw01)).2 hw0Q
  exact exists_pow_mem_of_aeval_minpoly _ hint hroot n0 hn0

/-- **The field `exists_sub_lt_one`** of `HenselApproximation`, for a level tower over a level
model: a simple root `x ∈ K'(η'(K))` of an integral polynomial over `K'` is within `1` of an
element of `K'`. -/
theorem exists_sub_lt_one (hS : IsLevelModel k p v w η t s j hj κ S W β) (x : E.Q)
    (hx : x ∈ L.K' ⊔ L.η'.fieldRange.toSubfield) (g : E.Q[X])
    (hg : ∀ i, g.coeff i ∈ L.K' ∧ E.val (g.coeff i) ≤ 1) (hx1 : E.val x ≤ 1)
    (h0 : E.val (g.eval x) < 1) (h1 : E.val (g.derivative.eval x) = 1) :
    ∃ c ∈ L.K', E.val (x - c) < 1 := by
  set κ' := resSubfield E.val L.K'
  have hsep : IsSeparable κ' (res E.val x) := isSeparable_res hg hx1 h0 h1
  have hy1 : E.val (x ^ p ^ S.a) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le hx1
  have hint : IsIntegral κ' (res E.val (x ^ p ^ S.a)) := by
    rw [res_pow hx1]
    exact hsep.isIntegral.pow _
  obtain ⟨m, hm⟩ := L.exists_res_pow_mem_of_isIntegral hS (L.pow_mem_KKj_of_mem_sup hx) hy1 hint
  rw [res_pow hx1] at hm
  have hn : ∃ n, res E.val x ^ ringExpChar κ' ^ n ∈
      (algebraMap κ' (ResField E.val)).range := by
    rcases eq_one_or_ringExpChar_resSubfield E.val L.K' p with h | h
    · subst h
      refine ⟨m, ?_⟩
      rw [one_pow, pow_one] at hm
      exact hm
    · rw [h] at hm ⊢
      refine ⟨S.a + m, ?_⟩
      rwa [pow_add, pow_mul]
  obtain ⟨n0, hn0⟩ := hn
  obtain ⟨z, hz⟩ := mem_range_of_isSeparable_of_pow_mem (ringExpChar κ') hsep n0 hn0
  obtain ⟨c, hc, hc1, hcz⟩ := mem_resSubfield.1 z.2
  refine ⟨c, hc, ?_⟩
  rw [← res_eq_res_iff hx1 hc1, hcz]
  exact hz.symm

end LevelTower

variable (k : Type u) [Field k] (p : ℕ)

/-- **Hensel approximation** (step F26-11 of item F26). Level towers over level models have the
approximation by the base field and the residues of simple roots. -/
theorem taylorDataHenselApproximation : TaylorDataHenselApproximation k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hS E _ L
  exact ⟨fun h N hh => L.exists_approx hS h N hh,
    fun x hx g hg hx1 h0 h1 => L.exists_sub_lt_one hS x hx g hg hx1 h0 h1⟩

end Model

end Singularity
