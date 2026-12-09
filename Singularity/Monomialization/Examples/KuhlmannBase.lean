/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnPerfect
import Singularity.Charts.IsometricEmbedding
import Singularity.Monomialization.OneVariable.Defect
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.Smallness

/-!
# Kuhlmann's base field

Example 16.1.2 of Volume 10 of the handbook, after Volume 9, Example 14.27.3. Let `G = ℤ[1/p]` and let `H = k((u^G))` be the Hahn field, with `ν(u) = 1`, inside `Ω = κ((t^ℝ))` through `u ↦ t`. For a series `z ∈ H` with support in `{-p^{-m} : m ≥ i}` for some `i ≥ 0` put `ς(z) = ∑_{j ≥ 1} z^{1/p^j}`, where `z^{1/p^j}` takes `p^j`-th roots of the coefficients and divides the exponents by `p^j`. Put `a_0 = -u^{-1}`, `a_i = ς(-a_{i-1})` for `i ≥ 1`, `w = ∑_{i ≥ 1} u^i a_i`, `E_0 = k(u, w)` and `η = u^{-1/p}`.

Fact 1 of the example is proved here: `a_i ∈ H`, with support in `{-p^{-m} : m ≥ i}` (`support_kuhlmannA`, `mapCoeff_kuhlmannA_mem`), `ν(a_i) = -p^{-i}` (`order_kuhlmannA`) and `a_i^p - a_i = -a_{i-1}` (`kuhlmannA_succ_pow_sub`). The proof is the one of Volume 9: the `p`-th power acts on Hahn series in characteristic `p` by `(x^p)_g = (x_{g/p})^p` (`coeff_pow_char`), so it acts on the terms of `ς(z)` and `ς(z)^p = z + ς(z)` (`varsigma_pow`). Facts 2 to 4 are stated.

## Main definitions

* `frobRoot p j z`: the series `z^{1/p^j}`.
* `kExp p m`: the exponent `-p^{-m}`.
* `varsigma p z`: the series `ς(z) = ∑_{j ≥ 1} z^{1/p^j}`.
* `kuhlmannA k p i`: the series `a_i`, and `kuhlmannW k p`: the series `w`.
* `zInvP p`: the subgroup `ℤ[1/p]` of `ℝ`, and `kuhlmannH k κ p`: the field `H` inside `Ω`.
* `kuhlmannBase k κ p`: the field `E_0 = k(u, w)` inside `Ω`, and `kuhlmannEta κ p`: the element `η = u^{-1/p}`.
* `KuhlmannBaseInvariants`, `KuhlmannBaseHenselization`, `KuhlmannBaseDefect`: facts 2, 3 and 4.

## Main results

* `coeff_pow_char`: `(x^p)_g = (x_{g/p})^p` for a Hahn series `x` over a field of characteristic `p`.
* `varsigma_pow`: `ς(z)^p = z + ς(z)`.
* `support_kuhlmannA`, `mapCoeff_kuhlmannA_mem`, `order_kuhlmannA` and `kuhlmannA_succ_pow_sub`: fact 1.
* `mapCoeff_kuhlmannW_mem`: `w ∈ H`, the first claim of fact 2.

## Choices

The field `H` is the set of series of `Ω` that are images of series of `k((t^ℝ))` with support in `ℤ[1/p]`, and the series `a_i` and `w` are built in `k((t^ℝ))`, with `u = t`. The book takes `k` algebraically closed; fact 1 only uses that `k` is perfect of characteristic `p`. The book defines `ς(z)` for `z` with support in `{-p^{-m} : m ≥ i}` for some `i`; `varsigma p z` is `0` for other `z`. The terms `u^i a_i` of `w` are written `t^{i+1} a_{i+1}`, `i ≥ 0`. In fact 4, `ν(η - c) < 0` is `|η - c| > 1` and `sup ν(η - E_0^h) = 0` is `dist(η, E_0^h) = 1`.

## What is not proved

Facts 2 to 4, except `w ∈ H`, are the named hypotheses `KuhlmannBaseInvariants`, `KuhlmannBaseHenselization` and `KuhlmannBaseDefect`. Facts 2 and 3 are proved in `Examples/KuhlmannInvariants.lean` (`kuhlmannBaseInvariants`) and `Examples/KuhlmannField.lean` (`kuhlmannBaseHenselization`), when `Ω` is algebraically closed. Volume 9, Example 14.27.3, proves fact 4 with Krasner's lemma and the theory of the ramification index (Theorems 4.2.9 to 4.2.11), which are not formalized for `Ω`.
-/

open HahnSeries Pointwise

universe u

namespace Singularity.Monomialization

namespace KuhlmannBase

open Charts

section Tower

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- The Frobenius on Hahn series over a field of characteristic `p`: `(x^p)_g = (x_{g/p})^p`. -/
theorem coeff_pow_char (x : HahnSeries ℝ k) (g : ℝ) : (x ^ p).coeff g = x.coeff (g / p) ^ p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← HahnField.coeff_pow_expChar_nsmul, nsmul_eq_mul, mul_div_cancel₀ g hp0]

variable [PerfectRing k p]

variable (p) in
/-- The series `z^{1/p^j}`: the `p^j`-th roots of the coefficients of `z`, with the exponents divided by `p^j`. -/
noncomputable def frobRoot (j : ℕ) : HahnSeries ℝ k → HahnSeries ℝ k :=
  (HahnField.pthRoot p)^[j]

theorem frobRoot_zero (z : HahnSeries ℝ k) : frobRoot p 0 z = z :=
  rfl

theorem frobRoot_succ (j : ℕ) (z : HahnSeries ℝ k) :
    frobRoot p (j + 1) z = HahnField.pthRoot p (frobRoot p j z) :=
  Function.iterate_succ_apply' _ j z

/-- `(z^{1/p^{j+1}})^p = z^{1/p^j}`, coefficientwise. -/
theorem coeff_frobRoot_succ_pow (j : ℕ) (z : HahnSeries ℝ k) (g : ℝ) :
    (frobRoot p (j + 1) z).coeff (g / p) ^ p = (frobRoot p j z).coeff g := by
  rw [frobRoot_succ, HahnField.coeff_pthRoot, frobeniusEquiv_symm_pow_p, nsmul_eq_mul,
    mul_div_cancel₀ g (Nat.cast_ne_zero.2 hp.out.ne_zero)]

variable (p) in
/-- The exponent `-p^{-m}`. -/
noncomputable def kExp (m : ℕ) : ℝ :=
  -((p : ℝ) ^ m)⁻¹

omit hp in
theorem kExp_zero : kExp p 0 = -1 := by
  simp [kExp]

theorem kExp_neg (m : ℕ) : kExp p m < 0 :=
  neg_lt_zero.2 (inv_pos.2 (pow_pos (Nat.cast_pos.2 hp.out.pos) m))

theorem kExp_strictMono : StrictMono (kExp p) := fun m n h => by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  exact neg_lt_neg ((inv_lt_inv₀ (pow_pos (zero_lt_one.trans hp1) n)
    (pow_pos (zero_lt_one.trans hp1) m)).2 (pow_lt_pow_right₀ hp1 h))

theorem natCast_mul_kExp_succ (m : ℕ) : (p : ℝ) * kExp p (m + 1) = kExp p m := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  unfold kExp
  rw [pow_succ, mul_inv, mul_neg, mul_left_comm, mul_inv_cancel₀ this, mul_one]

/-- The support of `z^{1/p^j}` lies in `{-p^{-m} : m ≥ i + j}` if the support of `z` lies in `{-p^{-m} : m ≥ i}`. -/
theorem support_frobRoot_subset {i : ℕ} {z : HahnSeries ℝ k}
    (hz : z.support ⊆ kExp p '' Set.Ici i) :
    ∀ j, (frobRoot p j z).support ⊆ kExp p '' Set.Ici (i + j)
  | 0 => hz
  | j + 1 => fun g hg => by
    rw [frobRoot_succ, mem_support, HahnField.coeff_pthRoot, map_ne_zero, ← mem_support] at hg
    obtain ⟨m, hm, hmg⟩ := support_frobRoot_subset hz j hg
    have h := natCast_mul_kExp_succ (p := p) m
    rw [hmg, nsmul_eq_mul] at h
    refine ⟨m + 1, Set.mem_Ici.2 ?_, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) h⟩
    have := Set.mem_Ici.1 hm
    omega

/-- Each exponent occurs in finitely many of the series `z^{1/p^j}`. -/
theorem exists_lt_of_coeff_frobRoot_ne_zero {i : ℕ} {z : HahnSeries ℝ k}
    (hz : z.support ⊆ kExp p '' Set.Ici i) (g : ℝ) :
    ∃ N, ∀ j, (frobRoot p j z).coeff g ≠ 0 → j < N := by
  by_cases h : ∃ n, kExp p n = g
  · obtain ⟨n, rfl⟩ := h
    refine ⟨n + 1, fun j hj => ?_⟩
    obtain ⟨m, hm, hmn⟩ := support_frobRoot_subset hz j ((mem_support _ _).2 hj)
    rw [kExp_strictMono.injective hmn] at hm
    have := Set.mem_Ici.1 hm
    omega
  · refine ⟨0, fun j hj => (h ?_).elim⟩
    obtain ⟨m, -, hmg⟩ := support_frobRoot_subset hz j ((mem_support _ _).2 hj)
    exact ⟨m, hmg⟩

/-- The summable family `j ↦ z^{1/p^{j+1}}` for `z` with support in `{-p^{-m} : m ≥ i}`. -/
noncomputable def rootFamily {i : ℕ} {z : HahnSeries ℝ k} (hz : z.support ⊆ kExp p '' Set.Ici i) :
    SummableFamily ℝ k ℕ where
  toFun j := frobRoot p (j + 1) z
  isPWO_iUnion_support' :=
    ((Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone
      kExp_strictMono.monotone).mono
      (Set.iUnion_subset fun _ =>
        (support_frobRoot_subset hz _).trans (Set.image_mono (Set.subset_univ _)))
  finite_co_support' g := by
    obtain ⟨N, hN⟩ := exists_lt_of_coeff_frobRoot_ne_zero hz g
    exact (Set.finite_lt_nat N).subset fun j hj => (Nat.lt_succ_self j).trans (hN (j + 1) hj)

variable (p) in
open Classical in
/-- `ς(z) = ∑_{j ≥ 1} z^{1/p^j}` for `z` with support in `{-p^{-m} : m ≥ i}` for some `i`, and `0` for other `z`. -/
noncomputable def varsigma (z : HahnSeries ℝ k) : HahnSeries ℝ k :=
  if h : ∃ i, z.support ⊆ kExp p '' Set.Ici i then (rootFamily h.choose_spec).hsum else 0

theorem coeff_varsigma {i : ℕ} {z : HahnSeries ℝ k} (hz : z.support ⊆ kExp p '' Set.Ici i)
    {g : ℝ} {N : ℕ} (hN : ∀ j, (frobRoot p (j + 1) z).coeff g ≠ 0 → j < N) :
    (varsigma p z).coeff g = ∑ j ∈ Finset.range N, (frobRoot p (j + 1) z).coeff g := by
  have h : ∃ i, z.support ⊆ kExp p '' Set.Ici i := ⟨i, hz⟩
  simp only [varsigma, h, ↓reduceDIte]
  exact SummableFamily.coeff_hsum_eq_sum_of_subset fun j hj => Finset.mem_coe.2 (Finset.mem_range.2 (hN j hj))

/-- The support of `ς(z)` lies in `{-p^{-m} : m ≥ i + 1}` if the support of `z` lies in `{-p^{-m} : m ≥ i}`. -/
theorem support_varsigma_subset {i : ℕ} {z : HahnSeries ℝ k}
    (hz : z.support ⊆ kExp p '' Set.Ici i) :
    (varsigma p z).support ⊆ kExp p '' Set.Ici (i + 1) := by
  have h : ∃ i, z.support ⊆ kExp p '' Set.Ici i := ⟨i, hz⟩
  simp only [varsigma, h, ↓reduceDIte]
  exact SummableFamily.support_hsum_subset.trans (Set.iUnion_subset fun j =>
    (support_frobRoot_subset hz (j + 1)).trans
      (Set.image_mono (Set.Ici_subset_Ici.2 (by omega))))

/-- `ς(z)^p = z + ς(z)`: the `p`-th power acts on the terms, `(z^{1/p^{j+1}})^p = z^{1/p^j}`. -/
theorem varsigma_pow {i : ℕ} {z : HahnSeries ℝ k} (hz : z.support ⊆ kExp p '' Set.Ici i) :
    varsigma p z ^ p = z + varsigma p z := by
  ext g
  obtain ⟨N, hN⟩ := exists_lt_of_coeff_frobRoot_ne_zero hz g
  have h1 : (varsigma p z).coeff (g / p) =
      ∑ j ∈ Finset.range (N + 1), (frobRoot p (j + 1) z).coeff (g / p) :=
    coeff_varsigma hz fun j hj => (hN j (by
      rw [← coeff_frobRoot_succ_pow]
      exact pow_ne_zero p hj)).trans (Nat.lt_succ_self N)
  have h2 : (varsigma p z).coeff g = ∑ j ∈ Finset.range N, (frobRoot p (j + 1) z).coeff g :=
    coeff_varsigma hz fun j hj => (Nat.lt_succ_self j).trans (hN (j + 1) hj)
  rw [coeff_pow_char, h1, sum_pow_char, coeff_add, h2]
  simp_rw [coeff_frobRoot_succ_pow]
  rw [Finset.sum_range_succ', frobRoot_zero, add_comm]

variable (k p) in
/-- The series `a_0 = -u^{-1}` and `a_i = ς(-a_{i-1})` for `i ≥ 1`. -/
noncomputable def kuhlmannA : ℕ → HahnSeries ℝ k
  | 0 => -single (-1) 1
  | i + 1 => varsigma p (-kuhlmannA i)

theorem support_kuhlmannA_and_coeff (i : ℕ) :
    (kuhlmannA k p i).support ⊆ kExp p '' Set.Ici i ∧ (kuhlmannA k p i).coeff (kExp p i) ≠ 0 := by
  induction i with
  | zero =>
    refine ⟨support_neg.trans_subset (support_single_subset.trans
      (Set.singleton_subset_iff.2 ⟨0, Set.mem_Ici.2 le_rfl, kExp_zero⟩)), ?_⟩
    rw [kExp_zero]
    simp [kuhlmannA]
  | succ i ih =>
    have hz : (-kuhlmannA k p i).support ⊆ kExp p '' Set.Ici i := support_neg.trans_subset ih.1
    refine ⟨support_varsigma_subset hz, ?_⟩
    change (varsigma p (-kuhlmannA k p i)).coeff (kExp p (i + 1)) ≠ 0
    rw [coeff_varsigma hz (N := 1) fun j hj => ?_, Finset.sum_range_one]
    · rw [zero_add, frobRoot_succ, frobRoot_zero, HahnField.coeff_pthRoot, map_ne_zero,
        nsmul_eq_mul, natCast_mul_kExp_succ, coeff_neg, neg_ne_zero]
      exact ih.2
    · obtain ⟨m, hm, hmg⟩ := support_frobRoot_subset hz _ ((mem_support _ _).2 hj)
      rw [kExp_strictMono.injective hmg] at hm
      have := Set.mem_Ici.1 hm
      omega

/-- Example 16.1.2, fact 1: the support of `a_i` lies in `{-p^{-m} : m ≥ i}`. -/
theorem support_kuhlmannA (i : ℕ) : (kuhlmannA k p i).support ⊆ kExp p '' Set.Ici i :=
  (support_kuhlmannA_and_coeff i).1

theorem kuhlmannA_ne_zero (i : ℕ) : kuhlmannA k p i ≠ 0 := fun h =>
  (support_kuhlmannA_and_coeff i).2 (by rw [h, coeff_zero])

/-- Example 16.1.2, fact 1: `ν(a_i) = -p^{-i}`. -/
theorem order_kuhlmannA (i : ℕ) : (kuhlmannA k p i).order = kExp p i := by
  obtain ⟨m, hm, hmo⟩ := support_kuhlmannA (k := k) (p := p) i
    ((mem_support _ _).2 (coeff_order_eq_zero.not.2 (kuhlmannA_ne_zero i)))
  refine le_antisymm (order_le_of_coeff_ne_zero (support_kuhlmannA_and_coeff i).2) ?_
  rw [← hmo]
  exact kExp_strictMono.monotone hm

/-- Example 16.1.2, fact 1: `a_i^p - a_i = -a_{i-1}` for `i ≥ 1`. -/
theorem kuhlmannA_succ_pow_sub (i : ℕ) :
    kuhlmannA k p (i + 1) ^ p - kuhlmannA k p (i + 1) = -kuhlmannA k p i := by
  change varsigma p (-kuhlmannA k p i) ^ p - varsigma p (-kuhlmannA k p i) = _
  rw [varsigma_pow (support_neg.trans_subset (support_kuhlmannA i)), add_sub_cancel_right]

variable (k p) in
/-- The summable family `i ↦ u^{i+1} a_{i+1}`: the support of the `i`-th term lies in `[i, i + 1)`. -/
noncomputable def wFamily : SummableFamily ℝ k ℕ where
  toFun i := single ((i : ℝ) + 1) 1 * kuhlmannA k p (i + 1)
  isPWO_iUnion_support' := by
    refine (((Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone
      (f := fun i : ℕ => (i : ℝ) + 1) fun _ _ h => by simpa using h).add
      ((Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone
        (kExp_strictMono (p := p)).monotone)).mono (Set.iUnion_subset fun i => ?_)
    exact support_mul_subset.trans (Set.add_subset_add
      (support_single_subset.trans (Set.singleton_subset_iff.2 ⟨i, Set.mem_univ _, rfl⟩))
      ((support_kuhlmannA (k := k) (p := p) _).trans (Set.image_mono (Set.subset_univ _))))
  finite_co_support' g := by
    have key (i : ℕ) (hi : (single ((i : ℝ) + 1) (1 : k) * kuhlmannA k p (i + 1)).coeff g ≠ 0) :
        (i : ℝ) ≤ g ∧ g < i + 1 := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_mul_subset ((mem_support _ _).2 hi))
      obtain rfl := Set.mem_singleton_iff.1 (support_single_subset ha)
      obtain ⟨m, -, rfl⟩ := support_kuhlmannA _ hb
      have h1 := (kExp_strictMono (p := p)).monotone (Nat.zero_le m)
      rw [kExp_zero] at h1
      have h2 := kExp_neg (p := p) m
      constructor <;> linarith
    refine Set.Subsingleton.finite fun i hi j hj => ?_
    obtain ⟨hi1, hi2⟩ := key i hi
    obtain ⟨hj1, hj2⟩ := key j hj
    have h1 : i < j + 1 := by exact_mod_cast hi1.trans_lt hj2
    have h2 : j < i + 1 := by exact_mod_cast hj1.trans_lt hi2
    omega

variable (k p) in
/-- The series `w = ∑_{i ≥ 1} u^i a_i`. -/
noncomputable def kuhlmannW : HahnSeries ℝ k :=
  (wFamily k p).hsum

variable (p) in
/-- The subgroup `ℤ[1/p]` of `ℝ`, generated by the numbers `p^{-m}`. -/
def zInvP : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range fun m : ℕ => ((p : ℝ) ^ m)⁻¹)

omit hp in
theorem kExp_mem_zInvP (m : ℕ) : kExp p m ∈ zInvP p :=
  neg_mem (AddSubgroup.subset_closure ⟨m, rfl⟩)

omit hp in
theorem natCast_add_one_mem_zInvP (i : ℕ) : (i : ℝ) + 1 ∈ zInvP p := by
  have h : (1 : ℝ) ∈ zInvP p := AddSubgroup.subset_closure ⟨0, by simp⟩
  simpa [nsmul_eq_mul] using nsmul_mem h (i + 1)

theorem support_kuhlmannW_subset : (kuhlmannW k p).support ⊆ zInvP p :=
  SummableFamily.support_hsum_subset.trans (Set.iUnion_subset fun i g hg => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_mul_subset hg)
    obtain rfl := Set.mem_singleton_iff.1 (support_single_subset ha)
    obtain ⟨m, -, rfl⟩ := support_kuhlmannA _ hb
    exact add_mem (natCast_add_one_mem_zInvP i) (kExp_mem_zInvP m))

end Tower

section Fields

variable {k : Type u} [Field k] (κ : Type u) [Field κ] [Algebra k κ] {p : ℕ}

/- The `k`-algebra structure on `Ω` coming from `k → κ`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable (k p) in
/-- The field `H = k((u^{ℤ[1/p]}))` inside `Ω`, through `u ↦ t`: the images of the series of `k((t^ℝ))` with support in `ℤ[1/p]`. -/
def kuhlmannH : Set (HahnSeries ℝ κ) :=
  {f | ∃ h : HahnSeries ℝ k, h.support ⊆ zInvP p ∧ mapCoeff (algebraMap k κ) h = f}

variable (p) in
/-- The element `η = u^{-1/p}` of `Ω`, through `u ↦ t`. -/
noncomputable def kuhlmannEta : HahnSeries ℝ κ :=
  single (-(p : ℝ)⁻¹) 1

variable [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Example 16.1.2, fact 1: `a_i ∈ H`. -/
theorem mapCoeff_kuhlmannA_mem (i : ℕ) :
    mapCoeff (algebraMap k κ) (kuhlmannA k p i) ∈ kuhlmannH k κ p :=
  ⟨kuhlmannA k p i,
    (support_kuhlmannA i).trans (Set.image_subset_iff.2 fun m _ => kExp_mem_zInvP m), rfl⟩

/-- Example 16.1.2, fact 2: `w ∈ H`. -/
theorem mapCoeff_kuhlmannW_mem : mapCoeff (algebraMap k κ) (kuhlmannW k p) ∈ kuhlmannH k κ p :=
  ⟨kuhlmannW k p, support_kuhlmannW_subset, rfl⟩

variable (k p) in
/-- The field `E_0 = k(u, w)` inside `Ω`, through `u ↦ t`. -/
noncomputable def kuhlmannBase : IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k
    {mapCoeff (algebraMap k κ) (single 1 1), mapCoeff (algebraMap k κ) (kuhlmannW k p)}

variable (k p) in
/-- Example 16.1.2, fact 2 (Volume 9, Example 14.27.3, part 4): `w` is transcendental over `k(u)`, so `trdeg_k E_0 = 2`; the value group of `E_0` is `ℤ[1/p]` and its residue field is `k`. So `rr(E_0) = 1`, `s(E_0) = 0` and `cork(E_0) = 1`. -/
def KuhlmannBaseInvariants : Prop :=
  Transcendental (IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (single 1 1)})
      (mapCoeff (algebraMap k κ) (kuhlmannW k p)) ∧
    Algebra.trdeg k (kuhlmannBase k κ p) = 2 ∧ valueGroup (kuhlmannBase k κ p) = zInvP p ∧
    residueField (kuhlmannBase k κ p) = ⊥ ∧ ratRank (kuhlmannBase k κ p) = 1 ∧
    residueTrdeg (kuhlmannBase k κ p) = 0 ∧ corank (kuhlmannBase k κ p) = 1

variable (k p) in
/-- Example 16.1.2, fact 3 (Volume 9, Example 14.27.3, part 4): the henselization `E_0^h` lies in `H`. -/
def KuhlmannBaseHenselization : Prop :=
  (henselizationIn (kuhlmannBase k κ p) : Set (HahnSeries ℝ κ)) ⊆ kuhlmannH k κ p

variable (k p) in
/-- Example 16.1.2, fact 4 (Volume 9, Example 14.27.3, part 5): `η ∉ E_0^h`, the extension `E_0^h(η)/E_0^h` is purely inseparable, immediate and of degree `p`, every `c ∈ E_0^h` has `ν(η - c) < 0`, and `sup ν(η - E_0^h) = 0`. -/
def KuhlmannBaseDefect : Prop :=
  kuhlmannEta κ p ∉ henselizationIn (kuhlmannBase k κ p) ∧
    IsPurelyInseparable (henselizationIn (kuhlmannBase k κ p))
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {kuhlmannEta κ p}) ∧
    IsImmediate (henselizationIn (kuhlmannBase k κ p))
      (absVal.valuationSubring.comap (IntermediateField.adjoin
        (henselizationIn (kuhlmannBase k κ p)) {kuhlmannEta κ p}).val.toRingHom) ∧
    Module.finrank (henselizationIn (kuhlmannBase k κ p))
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {kuhlmannEta κ p}) = p ∧
    (∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (kuhlmannEta κ p - c)) ∧
    distance (henselizationIn (kuhlmannBase k κ p)) (kuhlmannEta κ p) = 1

end Fields

end KuhlmannBase

end Singularity.Monomialization
