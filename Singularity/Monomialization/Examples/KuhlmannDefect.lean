/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Examples.KuhlmannInvariants
import Singularity.Monomialization.Induction.RootNumbering
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.KrasnerValues

/-!
# The defect extension of the henselization of Kuhlmann's base field

Example 16.1.2 of Volume 10 of the handbook, fact 4, after Volume 9, Example 14.27.3, parts 2, 3 and 5: `η = u^{-1/p}` does not lie in `E_0^h`, `E_0^h(η) / E_0^h` is purely inseparable, immediate and of degree `p`, `ν(η - c) < 0` for every `c ∈ E_0^h`, and `sup ν(η - E_0^h) = 0`.

The proof is the one of Volume 9. Put `K_0 = k(u)` and `K_n = K_{n-1}(a_n)` (`kuhlmannK`). The series `a_n` is a root of `X^p - X + a_{n-1}`, so every element of `K_n` has degree at most `p` over `K_{n-1}`, and its values lie in `ℤ[1/p]` as `K_n ⊆ E_0^h ⊆ H`; so the value group of `K_n` lies in `p^{-n} ℤ` (`exists_mul_pow_eq_intCast_of_mem_valueGroup_kuhlmannK`). Put `c_{n+1} = a_1 + ⋯ + a_n`. Then `(η - c_{n+1})^p = -a_n`, so `ν(η - c_{n+1}) = -p^{-(n+1)}` (`order_kuhlmannEta_sub_kuhlmannC`). An element `c ∈ K_n` closer to `η` would give `ν(c - c_{n+1}) = -p^{-(n+1)}` in the value group of `K_n`, which is false. So `|η - c| > 1` for every `c ∈ K_n` (`one_lt_absVal_kuhlmannEta_sub_of_mem_kuhlmannK`). The closure `K̄` of `K = ⋃ K_n` in `Ω` is henselian (Proposition 13.3.2 (H2)) and contains `u` and `w`, which is the limit of the partial sums `∑_{j < n} u^{j+1} a_{j+1} ∈ K_n`; so `E_0^h ⊆ K̄` (`henselizationIn_kuhlmannBase_le_kuhlmannKBar`), and `|η - c| > 1` for every `c ∈ E_0^h`. The elements `c_{n+1}` of `E_0^h` have `|η - c_{n+1}|^{p^{n+1}} = |u^{-1}|`, so `dist(η, E_0^h) = 1`. As `η^p = u^{-1} ∈ E_0^h` and `η ∉ E_0^h`, the polynomial `X^p - u^{-1}` is irreducible over `E_0^h`, so `E_0^h(η) / E_0^h` is purely inseparable of degree `p`. It is immediate because `E_0^h(η) ⊆ H`, whose values and residues are those of `E_0^h` (`isImmediate_adjoin_of_subset_kuhlmannH`).

## Main definitions

* `kuhlmannK k κ p n`: the field `K_n = k(u, a_1, …, a_n)`.
* `kuhlmannKBar k κ p`: the closure in `Ω` of `K = ⋃ K_n`.

## Main results

* `one_lt_absVal_kuhlmannEta_sub_of_mem_kuhlmannK`: `ν(η - c) < 0` for `c ∈ K_n`.
* `henselizationIn_kuhlmannBase_le_kuhlmannKBar`: `E_0^h ⊆ K̄`.
* `kuhlmannBaseDefect`: fact 4 of Example 16.1.2, when `Ω` is algebraically closed.

## Choices

The henselization `E_0^h` is the one inside `Ω` (`henselizationIn`), and its minimality needs `Ω` algebraically closed, as in `OneVariable/Henselian.lean`. The book takes the closure of `K` in `H`; here it is the closure in `Ω`, which is henselian by the same Proposition 13.3.2 (H2).
-/

open HahnSeries NNReal Polynomial

universe u

namespace Singularity.Monomialization

namespace KuhlmannBase

open Charts Charts.CorankOnePoint

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section Lattice

variable [hp : Fact p.Prime]

/-- An element of `ℤ[1/p]` times a power of `p` is an integer. -/
theorem exists_mul_pow_eq_intCast_of_mem_zInvP {γ : ℝ} (hγ : γ ∈ zInvP p) :
    ∃ (N : ℕ) (z : ℤ), γ * (p : ℝ) ^ N = z := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨m, 1, by rw [inv_mul_cancel₀ (pow_ne_zero _ hp0), Int.cast_one]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, z, hz⟩ := hx
    obtain ⟨M, w, hw⟩ := hy
    refine ⟨N + M, z * p ^ M + w * p ^ N, ?_⟩
    push_cast
    rw [pow_add]
    linear_combination (p : ℝ) ^ M * hz + (p : ℝ) ^ N * hw
  | neg x _ hx =>
    obtain ⟨N, z, hz⟩ := hx
    exact ⟨N, -z, by push_cast; linear_combination -hz⟩

/-- Let `γ ∈ ℤ[1/p]` and `1 ≤ m ≤ p` with `m γ p^n ∈ ℤ`. Then `γ p^{n+1} ∈ ℤ`: for `m = p` this is the hypothesis, and for `m < p` the integer `m` is prime to every power of `p`. -/
theorem exists_mul_pow_succ_eq_intCast {γ : ℝ} (hγ : γ ∈ zInvP p) {m n : ℕ} (hm0 : 0 < m)
    (hmp : m ≤ p) {z : ℤ} (hz : m * γ * (p : ℝ) ^ n = z) :
    ∃ z' : ℤ, γ * (p : ℝ) ^ (n + 1) = z' := by
  rcases hmp.lt_or_eq with hlt | rfl
  · obtain ⟨N, w, hw⟩ := exists_mul_pow_eq_intCast_of_mem_zInvP hγ
    have hcop : Nat.Coprime m (p ^ N) :=
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2
        (Nat.not_dvd_of_pos_of_lt hm0 hlt))).pow_right N
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have hab' : (a : ℝ) * m + b * (p : ℝ) ^ N = 1 := by exact_mod_cast hab
    refine ⟨(a * z + b * w * p ^ n) * p, ?_⟩
    push_cast
    linear_combination (-(γ * (p : ℝ) ^ n * p)) * hab' + (a * (p : ℝ)) * hz +
      (b * (p : ℝ) * (p : ℝ) ^ n) * hw
  · exact ⟨z, by rw [pow_succ]; linear_combination hz⟩

end Lattice

/-- Applying `k → κ` to the coefficients of `t^r` gives `t^r`. -/
theorem mapCoeff_single_eq_single (r : ℝ) :
    mapCoeff (algebraMap k κ) (single r (1 : k)) = single r 1 := by
  ext s
  rw [coeff_mapCoeff]
  by_cases h : s = r <;> simp [h]

/-- A finite extension of a subfield `F ⊆ H` with value group `ℤ[1/p]` inside `H` is immediate: an element `y` of it has its value in `ℤ[1/p]` and its leading coefficient in `k`, so some `c ∈ F` has the same leading term, and `|y - c| < |y|`. -/
theorem isImmediate_adjoin_of_subset_kuhlmannH {F : IntermediateField k (HahnSeries ℝ κ)}
    (hFH : (F : Set (HahnSeries ℝ κ)) ⊆ kuhlmannH k κ p) (hF : valueGroup F = zInvP p)
    {U : HahnSeries ℝ κ} (hUH : U ∈ kuhlmannH k κ p) :
    IsImmediate F (absVal.valuationSubring.comap
      (IntermediateField.adjoin F {U}).val.toRingHom) := by
  refine isImmediate_of_forall_exists_absVal_sub_lt fun y hy hy0 => ?_
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hy
  have ha := aeval_mem_kuhlmannH hFH hUH r
  have hb := aeval_mem_kuhlmannH hFH hUH q
  generalize aeval U r = a at ha hy0 ⊢
  generalize aeval U q = b at hb hy0 ⊢
  have hb0 : b ≠ 0 := fun h => hy0 (by rw [h, div_zero])
  obtain ⟨hao, α, hα⟩ := order_mem_zInvP_of_mem_kuhlmannH ha (fun h => hy0 (by rw [h, zero_div]))
  obtain ⟨hbo, β, hβ⟩ := order_mem_zInvP_of_mem_kuhlmannH hb hb0
  have hyb : a / b * b = a := div_mul_cancel₀ a hb0
  have hord : (a / b).order + b.order = a.order := by
    rw [← HahnSeries.order_mul hy0 hb0, hyb]
  have hcoeff := coeff_mul_order_add_order (a / b) b
  rw [hord, hyb, leadingCoeff_eq, leadingCoeff_eq] at hcoeff
  have hb1 : b.coeff b.order ≠ 0 := mt coeff_order_eq_zero.1 hb0
  have hyc : (a / b).coeff (a / b).order = algebraMap k κ (α / β) := by
    rw [map_div₀, hα, hβ, hcoeff, mul_div_cancel_right₀ _ hb1]
  have hyo : (a / b).order ∈ zInvP p := by
    rw [show (a / b).order = a.order - b.order by linarith]
    exact sub_mem hao hbo
  rw [← hF, mem_valueGroup] at hyo
  obtain ⟨c, hc, hc0, hco⟩ := hyo
  obtain ⟨-, γ, hγ⟩ := order_mem_zInvP_of_mem_kuhlmannH (hFH hc) hc0
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hγ
    exact mt coeff_order_eq_zero.1 hc0 hγ.symm
  have hcoeff' : ∀ j, (algebraMap k (HahnSeries ℝ κ) (α / β / γ) * c).coeff j =
      algebraMap k κ (α / β / γ) * c.coeff j := fun j => by
    rw [HahnSeries.algebraMap_apply, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨algebraMap k (HahnSeries ℝ κ) (α / β / γ) * c,
    mul_mem (IntermediateField.algebraMap_mem _ _) hc,
    absVal_sub_lt_of_coeff_eq hy0 (fun j hj => ?_) ?_⟩
  · rw [hcoeff', coeff_eq_zero_of_lt_order (by rw [hco]; exact hj), mul_zero]
  · rw [hcoeff', hyc, ← hco, ← hγ, ← map_mul, div_mul_cancel₀ _ hγ0]

/-- `η ∈ H`. -/
theorem kuhlmannEta_mem_kuhlmannH : kuhlmannEta κ p ∈ kuhlmannH k κ p := by
  refine mem_kuhlmannH_iff.2 fun γ hγ => ?_
  have h : γ = -(p : ℝ)⁻¹ := by
    by_contra h
    exact hγ (by rw [kuhlmannEta, coeff_single_of_ne h])
  subst h
  refine ⟨neg_mem (AddSubgroup.subset_closure ⟨1, by simp⟩), 1, ?_⟩
  rw [kuhlmannEta, coeff_single_same, map_one]

variable [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

section Tower

variable (k κ p) in
/-- The fields `K_0 = k(u)` and `K_{n+1} = K_n(a_{n+1})` of Volume 9, Example 14.27.3. -/
noncomputable def kuhlmannK : ℕ → IntermediateField k (HahnSeries ℝ κ)
  | 0 => IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}
  | n + 1 => (IntermediateField.adjoin (kuhlmannK n)
      {mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1))}).restrictScalars k

theorem kuhlmannK_le_succ (n : ℕ) : kuhlmannK k κ p n ≤ kuhlmannK k κ p (n + 1) := fun x hx =>
  (IntermediateField.adjoin (kuhlmannK k κ p n)
    {mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1))}).algebraMap_mem ⟨x, hx⟩

theorem kuhlmannK_mono : Monotone (kuhlmannK k κ p) :=
  monotone_nat_of_le_succ kuhlmannK_le_succ

/-- `u^{-1} ∈ k(u)`. -/
theorem single_neg_one_mem_kuhlmannK_zero : single (-1 : ℝ) (1 : κ) ∈ kuhlmannK k κ p 0 := by
  have h : single (-1 : ℝ) (1 : κ) = (single (1 : ℝ) (1 : κ))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [single_mul_single, one_mul, neg_add_cancel, single_zero_one]
  rw [h]
  exact inv_mem (IntermediateField.subset_adjoin k _ rfl)

/-- `a_n ∈ K_n`. -/
theorem mapCoeff_kuhlmannA_mem_kuhlmannK (n : ℕ) :
    mapCoeff (algebraMap k κ) (kuhlmannA k p n) ∈ kuhlmannK k κ p n := by
  cases n with
  | zero =>
    rw [kuhlmannA, map_neg, mapCoeff_single_eq_single]
    exact neg_mem single_neg_one_mem_kuhlmannK_zero
  | succ n =>
    exact show _ ∈ IntermediateField.adjoin (kuhlmannK k κ p n)
      {mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1))} from
      IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

/-- `K_n ⊆ E_0^h`, since `a_n ∈ E_0^h` (`kuhlmannR_mem_and_kuhlmannA_mem`). -/
theorem kuhlmannK_le_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)] (n : ℕ) :
    kuhlmannK k κ p n ≤ henselizationIn (kuhlmannBase k κ p) := by
  induction n with
  | zero =>
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ rfl
    exact le_henselizationIn _ single_one_mem_kuhlmannBase
  | succ n ih =>
    intro x hx
    have hα : mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1)) ∈
        IntermediateField.extendScalars ih :=
      (IntermediateField.mem_extendScalars ih).2
        (kuhlmannR_mem_and_kuhlmannA_mem (k := k) (κ := κ) (p := p) (n + 1)).2
    have hx' : x ∈ IntermediateField.adjoin (kuhlmannK k κ p n)
        {mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1))} := hx
    exact IntermediateField.adjoin_simple_le_iff.2 hα hx'

/-- Every element of `K_{n+1}` is a root of a non-zero polynomial over `K_n` of degree at most `p`, as `a_{n+1}` is a root of `X^p - X + a_n`. -/
theorem natDegree_minpoly_le_of_mem_kuhlmannK_succ {n : ℕ} {g : HahnSeries ℝ κ}
    (hg : g ∈ kuhlmannK k κ p (n + 1)) :
    IsIntegral (kuhlmannK k κ p n) g ∧ (minpoly (kuhlmannK k κ p n) g).natDegree ≤ p := by
  set K := kuhlmannK k κ p n
  set α := mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1))
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set a : K := ⟨-mapCoeff (algebraMap k κ) (kuhlmannA k p n),
    neg_mem (mapCoeff_kuhlmannA_mem_kuhlmannK n)⟩
  have hroot : aeval α (artinSchreierPoly p a) = 0 := by
    have h : α ^ p - α = -mapCoeff (algebraMap k κ) (kuhlmannA k p n) := by
      rw [← map_pow, ← map_sub, kuhlmannA_succ_pow_sub, map_neg]
    simp only [artinSchreierPoly, map_sub, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply, h]
    exact sub_self _
  have hαi : IsIntegral K α := ⟨_, artinSchreierPoly_monic p a, by rwa [← aeval_def]⟩
  have : FiniteDimensional K (IntermediateField.adjoin K {α}) :=
    IntermediateField.adjoin.finiteDimensional hαi
  have hgL : g ∈ IntermediateField.adjoin K {α} := hg
  have hgi : IsIntegral K g := IntermediateField.isIntegral_iff.1
    (IsIntegral.of_finite K (⟨g, hgL⟩ : IntermediateField.adjoin K {α}))
  refine ⟨hgi, ?_⟩
  have : Module.Free K (IntermediateField.adjoin K {α}) := Module.Free.of_divisionRing _ _
  have h := minpoly.natDegree_le (A := K) (⟨g, hgL⟩ : IntermediateField.adjoin K {α})
  rw [IntermediateField.minpoly_eq, IntermediateField.adjoin.finrank hαi] at h
  refine h.trans ?_
  rw [← artinSchreierPoly_natDegree p a]
  exact natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero K α (artinSchreierPoly_monic p a).ne_zero hroot)

/-- **Volume 9, Example 14.27.3, part 2.** The value group of `K_n` lies in `p^{-n} ℤ`. -/
theorem exists_mul_pow_eq_intCast_of_mem_valueGroup_kuhlmannK [IsAlgClosed (HahnSeries ℝ κ)]
    (n : ℕ) {γ : ℝ}
    (hγ : γ ∈ valueGroup (kuhlmannK k κ p n)) : ∃ z : ℤ, γ * (p : ℝ) ^ n = z := by
  induction n generalizing γ with
  | zero =>
    obtain ⟨z, rfl⟩ := exists_intCast_of_mem_valueGroup_adjoin_x hγ
    exact ⟨z, by rw [pow_zero, mul_one]⟩
  | succ n ih =>
    obtain ⟨g, hg, hg0, rfl⟩ := mem_valueGroup.1 hγ
    obtain ⟨hgi, hdeg⟩ := natDegree_minpoly_le_of_mem_kuhlmannK_succ hg
    obtain ⟨m, hm0, hmd, hmem⟩ :=
      exists_nsmul_order_mem_valueGroup hg0 (minpoly.ne_zero hgi) (minpoly.aeval _ g)
    obtain ⟨z, hz⟩ := ih hmem
    rw [nsmul_eq_mul] at hz
    exact exists_mul_pow_succ_eq_intCast (order_mem_zInvP_of_mem_kuhlmannH
      (kuhlmannBaseHenselization (kuhlmannK_le_henselizationIn _ hg)) hg0).1 hm0
      (hmd.trans hdeg) hz

end Tower

section Eta

variable (k κ p) in
/-- The partial sum `c_{n+1} = a_1 + ⋯ + a_n`. -/
noncomputable def kuhlmannC (n : ℕ) : HahnSeries ℝ κ :=
  ∑ j ∈ Finset.range n, mapCoeff (algebraMap k κ) (kuhlmannA k p (j + 1))

theorem kuhlmannC_mem_kuhlmannK (n : ℕ) : kuhlmannC k κ p n ∈ kuhlmannK k κ p n :=
  sum_mem fun j hj => kuhlmannK_mono (Finset.mem_range.1 hj)
    (mapCoeff_kuhlmannA_mem_kuhlmannK (j + 1))

/-- `η^p = u^{-1}`. -/
theorem kuhlmannEta_pow : kuhlmannEta κ p ^ p = single (-1 : ℝ) 1 := by
  rw [kuhlmannEta, single_pow, one_pow, nsmul_eq_mul, mul_neg,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]

/-- **Volume 9, Example 14.27.3, part 3.** `(η - c_{n+1})^p = -a_n`. -/
theorem kuhlmannEta_sub_kuhlmannC_pow (n : ℕ) :
    (kuhlmannEta κ p - kuhlmannC k κ p n) ^ p = -mapCoeff (algebraMap k κ) (kuhlmannA k p n) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have h : ∀ j : ℕ, mapCoeff (algebraMap k κ) (kuhlmannA k p (j + 1)) ^ p =
      mapCoeff (algebraMap k κ) (kuhlmannA k p (j + 1)) -
        mapCoeff (algebraMap k κ) (kuhlmannA k p j) := fun j => by
    rw [← map_pow, ← map_sub]
    congr 1
    linear_combination kuhlmannA_succ_pow_sub (k := k) (p := p) j
  rw [sub_pow_char, kuhlmannEta_pow, kuhlmannC, sum_pow_char]
  simp_rw [h]
  rw [Finset.sum_range_sub (fun j => mapCoeff (algebraMap k κ) (kuhlmannA k p j)), kuhlmannA,
    map_neg, mapCoeff_single_eq_single]
  ring

theorem kuhlmannEta_sub_kuhlmannC_ne_zero (n : ℕ) :
    kuhlmannEta κ p - kuhlmannC k κ p n ≠ 0 := by
  intro h
  have h2 := kuhlmannEta_sub_kuhlmannC_pow (k := k) (κ := κ) (p := p) n
  rw [h, zero_pow hp.out.ne_zero, eq_comm, neg_eq_zero] at h2
  exact (_root_.map_ne_zero _).2 (kuhlmannA_ne_zero (k := k) (p := p) n) h2

/-- **Volume 9, Example 14.27.3, part 3.** `ν(η - c_{n+1}) = -p^{-(n+1)}`. -/
theorem order_kuhlmannEta_sub_kuhlmannC (n : ℕ) :
    (kuhlmannEta κ p - kuhlmannC k κ p n).order = kExp p (n + 1) := by
  have h := congrArg HahnSeries.order (kuhlmannEta_sub_kuhlmannC_pow (k := k) (κ := κ) (p := p) n)
  rw [order_pow, order_neg, order_mapCoeff _ (kuhlmannA_ne_zero n), order_kuhlmannA, nsmul_eq_mul,
    ← natCast_mul_kExp_succ] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) h

/-- **Volume 9, Example 14.27.3, part 3.** For `c ∈ K_n`, `ν(η - c) ≤ ν(η - c_{n+1})`: an element of `K_n` closer to `η` would put `-p^{-(n+1)}` in the value group of `K_n`, which lies in `p^{-n} ℤ`. -/
theorem absVal_kuhlmannEta_sub_kuhlmannC_le [IsAlgClosed (HahnSeries ℝ κ)] {n : ℕ}
    {c : HahnSeries ℝ κ} (hc : c ∈ kuhlmannK k κ p n) :
    absVal (kuhlmannEta κ p - kuhlmannC k κ p n) ≤ absVal (kuhlmannEta κ p - c) := by
  set D := kuhlmannEta κ p - kuhlmannC k κ p n
  by_contra hlt
  push Not at hlt
  have hD0 : D ≠ 0 := kuhlmannEta_sub_kuhlmannC_ne_zero n
  have he : kuhlmannC k κ p n - c = (kuhlmannEta κ p - c) + -D := by
    simp only [D]
    ring
  have habs : absVal (kuhlmannC k κ p n - c) = absVal D := by
    rw [he, absVal.map_add_eq_of_lt_right (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h0 : kuhlmannC k κ p n - c ≠ 0 := fun h => hD0 (absVal.zero_iff.1 (by rw [← habs, h,
    map_zero]))
  have hord : (kuhlmannC k κ p n - c).order = D.order := by
    have h1 := absVal_le_iff.1 habs.le
    have h2 := absVal_le_iff.1 habs.ge
    have h3 := le_antisymm h2 h1
    rw [← order_eq_orderTop_of_ne_zero h0, ← order_eq_orderTop_of_ne_zero hD0] at h3
    exact WithTop.coe_injective h3
  have hmem : kExp p (n + 1) ∈ valueGroup (kuhlmannK k κ p n) := by
    rw [← order_kuhlmannEta_sub_kuhlmannC (k := k) (κ := κ) n, ← hord]
    exact mem_valueGroup.2 ⟨_, sub_mem (kuhlmannC_mem_kuhlmannK n) hc, h0, rfl⟩
  obtain ⟨z, hz⟩ :=
    exists_mul_pow_eq_intCast_of_mem_valueGroup_kuhlmannK (k := k) (κ := κ) n hmem
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hz' : (z : ℝ) = -(p : ℝ)⁻¹ := by
    rw [← hz, kExp, pow_succ, mul_inv, neg_mul, mul_assoc, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero _ hp0.ne'), mul_one]
  have h1 : (z : ℝ) < 0 := by
    rw [hz']
    exact neg_lt_zero.2 (inv_pos.2 hp0)
  have h2 : (-1 : ℝ) < z := by
    rw [hz']
    exact neg_lt_neg (inv_lt_one_of_one_lt₀ hp1)
  have h1' : z < 0 := by exact_mod_cast h1
  have h2' : -1 < z := by exact_mod_cast h2
  omega

/-- `|η - c_{n+1}| > 1`, as `ν(η - c_{n+1}) < 0`. -/
theorem one_lt_absVal_kuhlmannEta_sub_kuhlmannC (n : ℕ) :
    1 < absVal (kuhlmannEta κ p - kuhlmannC k κ p n) :=
  lt_of_not_ge fun h => (order_nonneg_of_absVal_le_one (kuhlmannEta_sub_kuhlmannC_ne_zero n)
    h).not_gt (by rw [order_kuhlmannEta_sub_kuhlmannC]; exact kExp_neg _)

/-- **Volume 9, Example 14.27.3, part 3.** `ν(η - c) < 0` for every `c ∈ K_n`. -/
theorem one_lt_absVal_kuhlmannEta_sub_of_mem_kuhlmannK [IsAlgClosed (HahnSeries ℝ κ)] {n : ℕ}
    {c : HahnSeries ℝ κ} (hc : c ∈ kuhlmannK k κ p n) : 1 < absVal (kuhlmannEta κ p - c) :=
  (one_lt_absVal_kuhlmannEta_sub_kuhlmannC n).trans_le (absVal_kuhlmannEta_sub_kuhlmannC_le hc)

/-- `|η - c_{n+1}|^{p^{n+1}} = |u^{-1}|`. -/
theorem absVal_kuhlmannEta_sub_kuhlmannC_pow (n : ℕ) :
    absVal (kuhlmannEta κ p - kuhlmannC k κ p n) ^ (p ^ (n + 1)) =
      absVal (single (-1 : ℝ) (1 : κ)) := by
  rw [← map_pow, absVal_of_ne_zero (pow_ne_zero _ (kuhlmannEta_sub_kuhlmannC_ne_zero n)),
    absVal_of_ne_zero (single_ne_zero one_ne_zero), order_pow, order_kuhlmannEta_sub_kuhlmannC,
    order_single one_ne_zero, nsmul_eq_mul, kExp, Nat.cast_pow,
    mul_neg, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))]

end Eta

section Closure

/-- The fields `K_n` form a directed family. -/
theorem directed_kuhlmannK :
    Directed (· ≤ ·) fun n => (kuhlmannK k κ p n).toSubfield :=
  Monotone.directed_le fun _ _ h _ hx => kuhlmannK_mono h hx

variable (k κ p) in
/-- The closure `K̄` in `Ω` of `K = ⋃ K_n`. -/
noncomputable def kuhlmannKBar : IntermediateField k (HahnSeries ℝ κ) :=
  Subfield.toIntermediateField
    (valuationClosureSubfield (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0)
      (⨆ n, (kuhlmannK k κ p n).toSubfield))
    fun c ε hε => ⟨algebraMap k _ c,
      le_iSup (fun n => (kuhlmannK k κ p n).toSubfield) 0 ((kuhlmannK k κ p 0).algebraMap_mem c),
      by rwa [sub_self, map_zero]⟩

/-- `z ∈ K̄` if and only if `z` is a limit of elements of the fields `K_n`. -/
theorem mem_kuhlmannKBar_iff {z : HahnSeries ℝ κ} :
    z ∈ kuhlmannKBar k κ p ↔
      ∀ ε : ℝ≥0, 0 < ε → ∃ n, ∃ c ∈ kuhlmannK k κ p n, absVal (z - c) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨c, hc, hzc⟩ := h ε hε
    obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed directed_kuhlmannK).1 hc
    exact ⟨n, c, hn, hzc⟩
  · intro h ε hε
    obtain ⟨n, c, hc, hzc⟩ := h ε hε
    exact ⟨c, le_iSup (fun n => (kuhlmannK k κ p n).toSubfield) n hc, hzc⟩

/-- `K̄` is closed in `Ω`, so it is henselian (Proposition 13.3.2 (H2)). -/
theorem isHenselianIn_kuhlmannKBar [IsAlgClosed (HahnSeries ℝ κ)] :
    IsHenselianIn absVal (kuhlmannKBar k κ p) :=
  isHenselianIn_of_isClosed fun z hz => mem_kuhlmannKBar_iff.2 fun ε hε => by
    obtain ⟨c, hc, hzc⟩ := hz ε hε
    obtain ⟨n, d, hd, hcd⟩ := mem_kuhlmannKBar_iff.1 hc ε hε
    refine ⟨n, d, hd, ?_⟩
    rw [← sub_add_sub_cancel z c d]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hzc hcd)

/-- **Volume 9, Example 14.27.3, part 4.** `w ∈ K̄`: the partial sums `∑_{j < n} u^{j+1} a_{j+1}` lie in `K_n` and `|w - ∑_{j < n} u^{j+1} a_{j+1}| = |u^n r_n| < |u|^n`. -/
theorem mapCoeff_kuhlmannW_mem_kuhlmannKBar :
    mapCoeff (algebraMap k κ) (kuhlmannW k p) ∈ kuhlmannKBar k κ p := by
  refine mem_kuhlmannKBar_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hε (absVal_x_lt_one (κ := k))
  refine ⟨n, mapCoeff (algebraMap k κ) (∑ j ∈ Finset.range n, wFamily k p j), ?_, ?_⟩
  · rw [map_sum]
    refine sum_mem fun j hj => ?_
    have h : mapCoeff (algebraMap k κ) (wFamily k p j) =
        single (1 : ℝ) (1 : κ) ^ (j + 1) * mapCoeff (algebraMap k κ) (kuhlmannA k p (j + 1)) := by
      rw [show wFamily k p j = single ((j : ℝ) + 1) 1 * kuhlmannA k p (j + 1) from rfl, map_mul,
        mapCoeff_single_eq_single, single_pow, one_pow, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    rw [h]
    refine mul_mem (pow_mem ?_ _) ?_
    · exact kuhlmannK_mono (Nat.zero_le n) (IntermediateField.subset_adjoin k _ rfl)
    · exact kuhlmannK_mono (Finset.mem_range.1 hj) (mapCoeff_kuhlmannA_mem_kuhlmannK (j + 1))
  · have h : kuhlmannW k p - ∑ j ∈ Finset.range n, wFamily k p j =
        single (n : ℝ) 1 * kuhlmannR k p n := by
      rw [kuhlmannR, ← mul_assoc, single_mul_single, one_mul, add_neg_cancel, single_zero_one,
        one_mul]
    have hpow : absVal (single (n : ℝ) (1 : k)) = absVal (single (1 : ℝ) (1 : k)) ^ n := by
      rw [← map_pow, single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [← map_sub, absVal_mapCoeff, h, map_mul, hpow]
    exact (mul_lt_of_lt_one_right (pow_pos (absVal_single_pos (κ := k) _) n)
      (absVal_kuhlmannR_lt_one n)).trans hn

/-- **Volume 9, Example 14.27.3, part 4.** `E_0^h ⊆ K̄`. -/
theorem henselizationIn_kuhlmannBase_le_kuhlmannKBar [IsAlgClosed (HahnSeries ℝ κ)] :
    henselizationIn (kuhlmannBase k κ p) ≤ kuhlmannKBar k κ p := by
  refine henselizationIn_le_of_isHenselianIn isHenselianIn_kuhlmannKBar ?_
  rw [kuhlmannBase_eq k κ p]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ (rfl | rfl)
  · exact mem_kuhlmannKBar_iff.2 fun ε hε =>
      ⟨0, _, IntermediateField.subset_adjoin k _ rfl, by rwa [sub_self, map_zero]⟩
  · exact mapCoeff_kuhlmannW_mem_kuhlmannKBar

/-- **Volume 9, Example 14.27.3, part 3.** `ν(η - z) < 0` for every `z ∈ K̄`. -/
theorem one_lt_absVal_kuhlmannEta_sub_of_mem_kuhlmannKBar [IsAlgClosed (HahnSeries ℝ κ)]
    {z : HahnSeries ℝ κ} (hz : z ∈ kuhlmannKBar k κ p) : 1 < absVal (kuhlmannEta κ p - z) := by
  by_contra h
  push Not at h
  obtain ⟨n, c, hc, hzc⟩ := mem_kuhlmannKBar_iff.1 hz 1 one_pos
  refine (one_lt_absVal_kuhlmannEta_sub_of_mem_kuhlmannK hc).not_ge ?_
  rw [← sub_add_sub_cancel _ z c]
  exact (Valuation.map_add _ _ _).trans (max_le h hzc.le)

end Closure

/-- **Example 16.1.2 of Volume 10, fact 4** (Volume 9, Example 14.27.3, part 5): let `Ω` be algebraically closed. `η = u^{-1/p} ∉ E_0^h`, the extension `E_0^h(η) / E_0^h` is purely inseparable, immediate and of degree `p`, `ν(η - c) < 0` for every `c ∈ E_0^h`, and `sup ν(η - E_0^h) = 0`. -/
theorem kuhlmannBaseDefect [IsAlgClosed (HahnSeries ℝ κ)] : KuhlmannBaseDefect k κ p := by
  set F := henselizationIn (kuhlmannBase k κ p)
  set η := kuhlmannEta κ p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hgt : ∀ c ∈ F, 1 < absVal (η - c) := fun c hc =>
    one_lt_absVal_kuhlmannEta_sub_of_mem_kuhlmannKBar
      (henselizationIn_kuhlmannBase_le_kuhlmannKBar hc)
  have hη : η ∉ F := fun h => (hgt η h).not_ge (by rw [sub_self, map_zero]; exact zero_le_one)
  have hv : single (-1 : ℝ) (1 : κ) ∈ F := by
    rw [← mapCoeff_single_eq_single (k := k)]
    exact le_henselizationIn _ mapCoeff_single_neg_one_mem
  set a : F := ⟨single (-1 : ℝ) (1 : κ), hv⟩
  have haeval : aeval η (X ^ p - Polynomial.C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply, kuhlmannEta_pow,
      sub_self]
  have hirr : Irreducible (X ^ p - Polynomial.C a) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hη (by
      have hb' : (b : HahnSeries ℝ κ) ^ p = η ^ p := by
        rw [kuhlmannEta_pow]
        exact congrArg Subtype.val hb
      have h0 : ((b : HahnSeries ℝ κ) - η) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
      rw [← sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 h0)]
      exact b.2)
  have hmon : (X ^ p - Polynomial.C a).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hmin : minpoly F η = X ^ p - Polynomial.C a :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  have hint : IsIntegral F η := ⟨_, hmon, by rwa [← aeval_def]⟩
  refine ⟨hη, ?_, ?_, ?_, hgt, ?_⟩
  · exact (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem F
      (HahnSeries ℝ κ) p).2
      ⟨1, by rw [pow_one, kuhlmannEta_pow]; exact ⟨a, rfl⟩⟩
  · refine isImmediate_adjoin_of_subset_kuhlmannH (fun c hc => kuhlmannBaseHenselization hc) ?_
      kuhlmannEta_mem_kuhlmannH
    rw [valueGroup_henselizationIn, valueGroup_kuhlmannBase]
  · rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  · refine le_antisymm ?_ (le_ciInf fun c => (hgt c c.2).le)
    by_contra hlt
    push Not at hlt
    set d := distance F η
    have hle : ∀ n, d ≤ absVal (η - kuhlmannC k κ p n) := fun n =>
      ciInf_le (OrderBot.bddBelow _)
        (⟨kuhlmannC k κ p n, kuhlmannK_le_henselizationIn n (kuhlmannC_mem_kuhlmannK n)⟩ : F)
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (absVal (single (-1 : ℝ) (1 : κ))) hlt
    have hMN : M ≤ p ^ (M + 1) :=
      (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ M))
    have h1 : d ^ M ≤ d ^ (p ^ (M + 1)) := pow_le_pow_right₀ hlt.le hMN
    have h2 : d ^ (p ^ (M + 1)) ≤ absVal (η - kuhlmannC k κ p M) ^ (p ^ (M + 1)) :=
      pow_le_pow_left₀ zero_le (hle M) _
    rw [absVal_kuhlmannEta_sub_kuhlmannC_pow] at h2
    exact (h1.trans h2).not_gt hM

end KuhlmannBase

end Singularity.Monomialization
