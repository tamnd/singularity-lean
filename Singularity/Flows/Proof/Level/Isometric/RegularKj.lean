/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OrthonormalPoly

/-!
# Orthonormality over the field of the level for bounded series

This file proves the regular orthonormality step over the field `Kj` of the level, item F26-7d of
the plan for Statement F (issue #1434), given the residue core of the level in sum form
(`Singularity.Model.LevelTower.RelativeCoreSum`). It follows Section 19.3, subsection "The
descent on levels".

Let `Y` be Taylor data of a level tower, and let `w_l` in `KKj` have absolute value `1` and be
orthonormal over `Kj`. Over every big isometric extension and for bounded series `h_l` in the base
variables, the sup norm of `∑_l h_l T(w_l)` is at least the sup norm of each `h_k`.

## Main results

* `Singularity.Model.LevelTower.RelativeCoreSum`: the residue core of the level in sum form.
* `Singularity.Model.LevelTower.relativeCoreSum`: it holds, by `exists_sub_Kj_lt_one_of_sum` in
  `PerfectCore.lean`.
* `Singularity.Model.LevelTower.exists_frc`: the orthonormality over the fields
  `Kj^(p^M)(u)`, with a loss `ρ < 1`, for `M` large.
* `Singularity.Model.LevelTower.TaylorData.unitNorm_le_sum_tayj`: the orthonormality step over
  `Kj` for bounded series.

## Proof

Write `q = p^N` and `K_N = KKj^q(u)` for the sums `∑_e u^e A_e^q` with `A_e ∈ KKj`, where `u` is
the orthonormal `p`-basis of `Kj`. The fields `K_N` decrease with `N`.

First, for every `ρ < 1` there is `M` with `ρ |c_k| ≤ |∑_l c_l w_l|` for all `c_l ∈ K_M`. This is
an induction on the number of members. If it fails, then for every `M` some combination with a
coefficient `1` at a fixed place `k_0` has value below `ρ`. Two such combinations differ by a
combination without the place `k_0`, so by induction their coefficients are within `ρ / ρ' < 1`
of each other. The residue core in sum form then puts every coefficient `g_k` of one of them
within less than `1` of some `c_k ∈ Kj`, and `|∑_k c_k w_l| < 1 = |c_(k_0)|` contradicts the
orthonormality over `Kj`.

Second, fix an exponent `I` of `h_k`, take `N` with `M ≤ N` and `I < q`, and write
`w_l = ∑_f v_(l,f) ε^f` with `v_(l,f) ∈ K_N`, where `f` runs over the exponents below `q` in the
fibre variables only. Then `∑_l h_l T(w_l) = ∑_f G_f ∏_m (ε_m + X_m)^(f_m)` with
`G_f = ∑_l h_l T(v_(l,f))`. Below `q`, the coefficients of `h_l T(v)` for `v ∈ K_N` vanish off the
base variables, since `T(v) = ∑_e (ε + X)^e T(A_e)^q` in the base variables. So the box lemma bounds
the coefficients of every `G_f` at base exponents below `q` by the sup norm `δ`. A large minor
`D = det(v_(l, f_t))` of value at least `ρ^s` inverts `G_(f_t) = ∑_l h_l T(v_(l, f_t))`, and the
coefficient of `h_k` at `I` is at most `δ / |D|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section BoxField

variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] (K : Subfield F) {ι : Type*} [Fintype ι]
  [DecidableEq ι] (u : ι → F) (N : ℕ)

/-- The additive group of the sums `∑_e u^e A_e^(p^N)` with `A_e ∈ K`, over the exponents `e`
with entries below `p^N`. -/
def boxGroup : AddSubgroup F where
  carrier := {x | ∃ A : (ι → Fin (p ^ N)) → F, (∀ e, A e ∈ K) ∧
    x = ∑ e, (∏ i, u i ^ (e i : ℕ)) * A e ^ p ^ N}
  zero_mem' := ⟨fun _ => 0, fun _ => K.zero_mem, by
    simp [zero_pow (expChar_pow_pos F p N).ne']⟩
  add_mem' := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    refine ⟨fun e => A e + B e, fun e => K.add_mem (hA e) (hB e), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [add_pow_expChar_pow]
    ring
  neg_mem' := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨fun e => -A e, fun e => K.neg_mem (hA e), ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    rw [neg_eq_neg_one_mul (A e), mul_pow, neg_one_pow_expChar_pow]
    ring

variable {p K u N} in
theorem mem_boxGroup {x : F} : x ∈ boxGroup p K u N ↔ ∃ A : (ι → Fin (p ^ N)) → F,
    (∀ e, A e ∈ K) ∧ x = ∑ e, (∏ i, u i ^ (e i : ℕ)) * A e ^ p ^ N :=
  Iff.rfl

/-- A monomial `u^e a^(p^N)` with `a ∈ K` lies in the group, for every exponent `e`. -/
theorem prod_pow_mul_pow_mem_boxGroup (hu : ∀ i, u i ∈ K) (e : ι → ℕ) {a : F} (ha : a ∈ K) :
    (∏ i, u i ^ e i) * a ^ p ^ N ∈ boxGroup p K u N := by
  classical
  have hq := expChar_pow_pos F p N
  obtain ⟨r, hr⟩ : ∃ r : ι → Fin (p ^ N), ∀ i, (r i : ℕ) = e i % p ^ N :=
    ⟨fun i => ⟨e i % p ^ N, Nat.mod_lt _ hq⟩, fun _ => rfl⟩
  refine ⟨fun e' => if e' = r then a * ∏ i, u i ^ (e i / p ^ N) else 0, fun e' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact K.mul_mem ha (K.prod_mem fun i _ => K.pow_mem (hu i) _)
    · exact K.zero_mem
  · rw [Finset.sum_eq_single r (fun e' _ he' => by simp [he', zero_pow hq.ne']) (by simp)]
    dsimp only
    rw [ite_eq_left rfl]
    have h1 : ∀ i, u i ^ e i = u i ^ (r i : ℕ) * (u i ^ (e i / p ^ N)) ^ p ^ N := fun i => by
      rw [← pow_mul, ← pow_add, hr i, Nat.mod_add_div']
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
    ring

/-- The group is closed under products. -/
theorem mul_mem_boxGroup (hu : ∀ i, u i ∈ K) {x y : F} (hx : x ∈ boxGroup p K u N)
    (hy : y ∈ boxGroup p K u N) : x * y ∈ boxGroup p K u N := by
  obtain ⟨A, hA, rfl⟩ := hx
  obtain ⟨B, hB, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem fun e _ => sum_mem fun e' _ => ?_
  have := prod_pow_mul_pow_mem_boxGroup p K u N hu (fun i => (e i : ℕ) + e' i)
    (K.mul_mem (hA e) (hB e'))
  convert this using 1
  simp only [pow_add, Finset.prod_mul_distrib, mul_pow]
  ring

/-- The group contains `1`. -/
theorem one_mem_boxGroup (hu : ∀ i, u i ∈ K) : (1 : F) ∈ boxGroup p K u N := by
  simpa using prod_pow_mul_pow_mem_boxGroup p K u N hu (fun _ => 0) K.one_mem

/-- The group is closed under multiplication by `a^(p^N)` for `a ∈ K`. -/
theorem pow_mul_mem_boxGroup {a y : F} (ha : a ∈ K) (hy : y ∈ boxGroup p K u N) :
    a ^ p ^ N * y ∈ boxGroup p K u N := by
  obtain ⟨A, hA, rfl⟩ := hy
  refine ⟨fun e => a * A e, fun e => K.mul_mem ha (hA e), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_pow]
  ring

/-- The group lies in `K`. -/
theorem mem_of_mem_boxGroup (hu : ∀ i, u i ∈ K) {x : F} (hx : x ∈ boxGroup p K u N) : x ∈ K := by
  obtain ⟨A, hA, rfl⟩ := hx
  exact K.sum_mem fun e _ =>
    K.mul_mem (K.prod_mem fun i _ => K.pow_mem (hu i) _) (K.pow_mem (hA e) _)

/-- The group is closed under inverses. -/
theorem inv_mem_boxGroup (hu : ∀ i, u i ∈ K) {x : F} (hx : x ∈ boxGroup p K u N) :
    x⁻¹ ∈ boxGroup p K u N := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero]
    exact (boxGroup p K u N).zero_mem
  obtain ⟨m, hm⟩ : ∃ m, p ^ N = m + 1 :=
    ⟨p ^ N - 1, by have := expChar_pow_pos F p N; omega⟩
  have hpow : ∀ i : ℕ, x ^ i ∈ boxGroup p K u N := fun i => by
    induction i with
    | zero => rw [pow_zero]; exact one_mem_boxGroup p K u N hu
    | succ i ih => rw [pow_succ]; exact mul_mem_boxGroup p K u N hu ih hx
  have e : x⁻¹ = x⁻¹ ^ p ^ N * x ^ m := by
    rw [hm, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
  rw [e]
  exact pow_mul_mem_boxGroup p K u N (K.inv_mem (mem_of_mem_boxGroup p K u N hu hx)) (hpow m)

/-- The group for `N` lies in the group for every `M ≤ N`. -/
theorem boxGroup_anti (hu : ∀ i, u i ∈ K) {M : ℕ} (hMN : M ≤ N) {x : F}
    (hx : x ∈ boxGroup p K u N) : x ∈ boxGroup p K u M := by
  obtain ⟨A, hA, rfl⟩ := hx
  refine sum_mem fun e _ => ?_
  have h1 : (A e ^ p ^ (N - M)) ^ p ^ M = A e ^ p ^ N := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hMN]
  have := prod_pow_mul_pow_mem_boxGroup p K u M hu (fun i => (e i : ℕ))
    (K.pow_mem (hA e) (p ^ (N - M)))
  rwa [h1] at this

/-- **The field `K^(p^N)(u)`.** For `u` in `K`, the sums `∑_e u^e A_e^(p^N)` with `A_e ∈ K` form a
subfield of `K`. -/
def boxField (hu : ∀ i, u i ∈ K) : Subfield F where
  carrier := boxGroup p K u N
  zero_mem' := (boxGroup p K u N).zero_mem
  add_mem' := (boxGroup p K u N).add_mem
  neg_mem' := (boxGroup p K u N).neg_mem
  one_mem' := one_mem_boxGroup p K u N hu
  mul_mem' := mul_mem_boxGroup p K u N hu
  inv_mem' := fun _ => inv_mem_boxGroup p K u N hu

end BoxField

section Series

variable {F : Type*} [Field F] {v : Valuation F ℝ≥0}

/-- If the coefficients of `f` and `g` below `a` are at most `α` and `β`, then the coefficient of
`f g` at `a` is at most `α β`. -/
theorem valuation_coeff_mul_le_of_le {σ : Type*} {f g : MvPowerSeries σ F} {a : σ →₀ ℕ}
    {α β : ℝ≥0} (hf : ∀ b ≤ a, v (coeff b f) ≤ α) (hg : ∀ b ≤ a, v (coeff b g) ≤ β) :
    v (coeff a (f * g)) ≤ α * β := by
  classical
  rw [coeff_mul]
  refine v.map_sum_le fun x hx => ?_
  rw [map_mul]
  exact mul_le_mul' (hf _ (Finset.HasAntidiagonal.antidiagonal.fst_le hx)) (hg _ (Finset.HasAntidiagonal.antidiagonal.snd_le hx))

end Series

/-- **Products split along the base and the fibre.** Let `P` have coefficients only at exponents
without base entries, `a` have only base entries and `c` only fibre entries, and let the
coefficients of `G` below `a + c` vanish at exponents with a fibre entry. Then the coefficient of
`G P` at `a + c` is the coefficient of `G` at `a` times that of `P` at `c`. -/
theorem coeff_add_mul_of_split {R : Type*} [CommSemiring R] {n j : ℕ}
    (G P : MvPowerSeries (Fin n) R) {a c : Fin n →₀ ℕ}
    (hP : ∀ b, coeff b P ≠ 0 → ∀ m : Fin n, (m : ℕ) < j → b m = 0)
    (ha : ∀ m : Fin n, j ≤ (m : ℕ) → a m = 0) (hc : ∀ m : Fin n, (m : ℕ) < j → c m = 0)
    (hG : ∀ b, b ≤ a + c → (∃ m : Fin n, j ≤ (m : ℕ) ∧ b m ≠ 0) → coeff b G = 0) :
    coeff (a + c) (G * P) = coeff a G * coeff c P := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (a, c)]
  · rintro ⟨b, d⟩ hbd hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbd
    by_cases hd : coeff d P = 0
    · rw [hd, mul_zero]
    by_cases hb : ∃ m : Fin n, j ≤ (m : ℕ) ∧ b m ≠ 0
    · rw [hG b (by rw [← hbd]; exact le_self_add) hb, zero_mul]
    push Not at hb
    have h1 := hP d hd
    have e : ∀ m, b m + d m = a m + c m := fun m => by
      rw [← Finsupp.add_apply, hbd, Finsupp.add_apply]
    have hba : b = a := Finsupp.ext fun m => by
      by_cases hm : (m : ℕ) < j
      · have := e m
        rw [h1 m hm, hc m hm] at this
        simpa using this
      · rw [hb m (not_lt.1 hm), ha m (not_lt.1 hm)]
    subst hba
    exact absurd (by rw [show d = c from add_left_cancel hbd]) hne
  · intro h
    simp at h

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

/-- A series in the `j` base variables has no coefficient at an exponent with a fibre entry. -/
theorem coeff_extendVars_eq_zero {P : Type*} [Field P] {n j : ℕ} (hj : j ≤ n)
    (f : MvPowerSeries (Fin j) P) {b : Fin n →₀ ℕ} (hb : ∃ m : Fin n, j ≤ (m : ℕ) ∧ b m ≠ 0) :
    coeff b (extendVars hj f) = 0 := by
  obtain ⟨m, hm, hbm⟩ := hb
  rw [extendVars_eq_rename]
  refine coeff_rename_eq_zero _ _ ?_
  rintro ⟨d, rfl⟩
  refine hbm (Finsupp.mapDomain_of_notMem_range _ _ ?_)
  rintro ⟨i, rfl⟩
  exact absurd i.2 (not_lt.2 hm)

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p]

namespace LevelTower

variable (L : LevelTower S hj W E)

/-- **The residue core of the level in sum form.** An element `z` of `KKj` that is within `δ < 1`
of a sum `∑_e u^e A_e^(p^N)` with `A_e ∈ KKj`, for every `N`, is within less than `1` of `Kj`. -/
def RelativeCoreSum : Prop :=
  ∀ z ∈ L.KKj, ∀ δ < 1, (∀ N, ∃ A : (Fin j → Fin (p^N)) → E.Q, (∀ e, A e ∈ L.KKj) ∧ E.val (z - ∑ e, (∏ i, (L.uj i : E.Q)^(e i : ℕ)) * A e ^ p ^ N) ≤ δ) → ∃ c ∈ L.Kj, E.val (z - c) < 1

/-- **The residue core of the level in sum form holds** (item F26-7d), by
`Singularity.Model.LevelTower.exists_sub_Kj_lt_one_of_sum` in `PerfectCore.lean`. -/
theorem relativeCoreSum [Fact p.Prime] : L.RelativeCoreSum :=
  L.exists_sub_Kj_lt_one_of_sum

/-- The field `KKj^(p^N)(u)` of the sums `∑_e u^e A_e^(p^N)` with `A_e ∈ KKj`, where `u` is the
orthonormal `p`-basis of `Kj`. -/
def boxField (N : ℕ) : Subfield E.Q :=
  Polydisc.boxField p L.KKj (fun i => (L.uj i : E.Q)) N fun i => L.Kj_le_KKj (L.uj i).2

theorem mem_boxField (N : ℕ) {x : E.Q} : x ∈ L.boxField N ↔
    ∃ A : (Fin j → Fin (p ^ N)) → E.Q, (∀ e, A e ∈ L.KKj) ∧
      x = ∑ e, (∏ i, (L.uj i : E.Q) ^ (e i : ℕ)) * A e ^ p ^ N :=
  Iff.rfl

theorem boxField_le_KKj (N : ℕ) : L.boxField N ≤ L.KKj := fun _ hx =>
  mem_of_mem_boxGroup p L.KKj _ N (fun i => L.Kj_le_KKj (L.uj i).2) hx

theorem boxField_anti {M N : ℕ} (h : M ≤ N) : L.boxField N ≤ L.boxField M := fun _ hx =>
  boxGroup_anti p L.KKj _ N (fun i => L.Kj_le_KKj (L.uj i).2) h hx

/-- **The decomposition over the fibre.** Every `y ∈ KKj` is a sum `∑_f v_f ε^f` over the
exponents `f` with entries below `p^N` and without base entries, with `v_f ∈ KKj^(p^N)(u)` and
`|v_f| ≤ |y|`. -/
theorem exists_boxField_decomp (N : ℕ) (y : L.KKj) :
    ∃ v : (Fin n → Fin (p ^ N)) → E.Q, (∀ f, v f ∈ L.boxField N) ∧
      (∀ f, (∃ m : Fin n, (m : ℕ) < j ∧ (f m : ℕ) ≠ 0) → v f = 0) ∧
      (∀ f, E.val (v f) ≤ E.val (y : E.Q)) ∧
      (y : E.Q) = ∑ f, v f * ∏ m, (L.εj m : E.Q) ^ (f m : ℕ) := by
  classical
  have hq : 0 < p ^ N := expChar_pow_pos E.Q p N
  have huj : ∀ i, (L.uj i : E.Q) = L.εj (Fin.castLE hj i) := fun i =>
    (L.uj_eq i ⟨X (Fin.castLE hj i), isUnitBounded_X _⟩ rfl).trans
      (L.εj_eq _ ⟨X (Fin.castLE hj i), isUnitBounded_X _⟩ rfl).symm
  have huj1 : ∀ i, E.val (L.uj i : E.Q) = 1 := fun i => L.isOrthonormalPBasis_uj.2 i
  obtain ⟨z, hz⟩ := IsAbsolutePBasis.exists_eq_sum_pow_mul_prod L.isOrthonormalPBasis_εj.1.1 N y
  have hy := L.isOrthonormalPBasis_εj.valuation_sum_pow N z
  rw [← hz] at hy
  have hz' : (y : E.Q) = ∑ J, (z J : E.Q) ^ p ^ N * ∏ m, (L.εj m : E.Q) ^ (J m : ℕ) := by
    rw [hz]
    norm_cast
  let fib : (Fin n → Fin (p ^ N)) → Fin n → Fin (p ^ N) := fun J m =>
    if (m : ℕ) < j then ⟨0, hq⟩ else J m
  let a : (Fin n → Fin (p ^ N)) → E.Q := fun J =>
    (∏ i : Fin j, (L.uj i : E.Q) ^ (J (Fin.castLE hj i) : ℕ)) * (z J : E.Q) ^ p ^ N
  have hsplit : ∀ J, a J * ∏ m, (L.εj m : E.Q) ^ (fib J m : ℕ) =
      (z J : E.Q) ^ p ^ N * ∏ m, (L.εj m : E.Q) ^ (J m : ℕ) := fun J => by
    have h1 : ∏ i : Fin j, (L.uj i : E.Q) ^ (J (Fin.castLE hj i) : ℕ) =
        ∏ m : Fin n, if (m : ℕ) < j then (L.εj m : E.Q) ^ (J m : ℕ) else 1 := by
      refine Fintype.prod_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ _
        (fun m hm => ?_) (fun i => ?_)
      · refine ite_eq_right fun hmj => absurd ⟨⟨m, hmj⟩, Fin.ext rfl⟩ hm
      · simp [huj, i.2]
    have h2 : ∀ m, (L.εj m : E.Q) ^ (J m : ℕ) = (if (m : ℕ) < j then (L.εj m : E.Q) ^ (J m : ℕ)
        else 1) * (L.εj m : E.Q) ^ (fib J m : ℕ) := fun m => by
      by_cases hm : (m : ℕ) < j <;> simp [fib, hm]
    simp only [a, h1]
    rw [Finset.prod_congr rfl fun m _ => h2 m, Finset.prod_mul_distrib]
    ring
  refine ⟨fun f => ∑ J ∈ Finset.univ.filter (fun J => fib J = f), a J, fun f => ?_,
    fun f hf => ?_, fun f => ?_, ?_⟩
  · exact sum_mem fun J _ => prod_pow_mul_pow_mem_boxGroup p L.KKj _ N
      (fun i => L.Kj_le_KKj (L.uj i).2) (fun i => (J (Fin.castLE hj i) : ℕ)) (z J).2
  · refine Finset.sum_eq_zero fun J hJ => ?_
    obtain ⟨m, hm, hfm⟩ := hf
    rw [Finset.mem_filter] at hJ
    refine absurd ?_ hfm
    rw [← hJ.2]
    simp [fib, hm]
  · refine E.val.map_sum_le fun J _ => ?_
    simp only [a, map_mul, map_prod, map_pow, huj1, one_pow, Finset.prod_const_one, one_mul]
    change _ ≤ (E.val.comap L.KKj.subtype) y
    rw [hy]
    exact Finset.le_sup (f := fun f => (E.val.comap L.KKj.subtype) (z f) ^ p ^ N)
      (Finset.mem_univ J)
  · rw [hz']
    refine (Finset.sum_fiberwise Finset.univ fib _).symm.trans
      (Finset.sum_congr rfl fun f _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mem_filter] at hJ
    rw [← hsplit J, hJ.2]

/-- **The orthonormality over `KKj^(p^M)(u)`** (item F26-7d). Given the residue core in sum form,
let `w_l` have absolute value `1` and be orthonormal over `Kj`. For every `ρ < 1` there is `M`
with `ρ |c_k| ≤ |∑_l c_l w_l|` for all `c_l ∈ KKj^(p^M)(u)`. -/
theorem exists_frc (hRC : L.RelativeCoreSum) : ∀ (s : ℕ) (wv : Fin s → E.Q),
    (∀ k, E.val (wv k) = 1) →
    (∀ d : Fin s → E.Q, (∀ k, d k ∈ L.Kj) → ∀ k, E.val (d k) ≤ E.val (∑ l, d l * wv l)) →
    ∀ ρ : ℝ≥0, ρ < 1 → ∃ M, ∀ c : Fin s → E.Q, (∀ k, c k ∈ L.boxField M) →
      ∀ k, ρ * E.val (c k) ≤ E.val (∑ l, c l * wv l) := by
  intro s
  induction s with
  | zero => exact fun _ _ _ _ _ => ⟨0, fun _ _ k => k.elim0⟩
  | succ s ih =>
  intro wv hw1 hwo ρ hρ
  by_contra hcon
  push Not at hcon
  -- Normalised combinations with value below `ρ`.
  have hnorm : ∀ M, ∃ k₀, ∃ l : Fin (s + 1) → E.Q, (∀ k, l k ∈ L.boxField M) ∧ l k₀ = 1 ∧
      E.val (∑ i, l i * wv i) < ρ := fun M => by
    obtain ⟨c, hc, k₀, hk₀⟩ := hcon M
    have hc0 : c k₀ ≠ 0 := by
      rintro h0
      rw [h0, map_zero, mul_zero] at hk₀
      exact (not_lt.2 zero_le) hk₀
    have hv0 : 0 < E.val (c k₀) := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
      exact hc0
    refine ⟨k₀, fun i => c i * (c k₀)⁻¹, fun i => (L.boxField M).mul_mem (hc i)
      ((L.boxField M).inv_mem (hc k₀)), mul_inv_cancel₀ hc0, ?_⟩
    have e : ∑ i, c i * (c k₀)⁻¹ * wv i = (∑ i, c i * wv i) * (c k₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, map_mul, map_inv₀, mul_inv_lt_iff₀ hv0]
    exact hk₀
  -- One place serves for every `M`.
  have hk₀ : ∃ k₀, ∀ M, ∃ l : Fin (s + 1) → E.Q, (∀ k, l k ∈ L.boxField M) ∧ l k₀ = 1 ∧
      E.val (∑ i, l i * wv i) < ρ := by
    by_contra hno
    push Not at hno
    choose Mk hMk using hno
    obtain ⟨k₀, l, hl, hl1, hlt⟩ := hnorm (Finset.univ.sup Mk)
    exact (not_lt.2 (hMk k₀ l (fun k => L.boxField_anti
      (Finset.le_sup (f := Mk) (Finset.mem_univ k₀)) (hl k)) hl1)) hlt
  obtain ⟨k₀, hk₀⟩ := hk₀
  -- The induction hypothesis without the place `k₀`.
  obtain ⟨ρ', hρρ', hρ'1⟩ := exists_between hρ
  have hρ'0 : 0 < ρ' := lt_of_le_of_lt zero_le hρρ'
  have hwo' : ∀ d : Fin s → E.Q, (∀ k, d k ∈ L.Kj) →
      ∀ k, E.val (d k) ≤ E.val (∑ l, d l * wv (k₀.succAbove l)) := by
    intro d hd i
    have hd' : ∀ k, Fin.insertNth (α := fun _ => E.Q) k₀ 0 d k ∈ L.Kj := fun k => by
      rcases Fin.eq_self_or_eq_succAbove k₀ k with rfl | ⟨i, rfl⟩
      · rw [Fin.insertNth_apply_same]
        exact L.Kj.zero_mem
      · rw [Fin.insertNth_apply_succAbove]
        exact hd i
    simpa [Fin.sum_univ_succAbove _ k₀] using hwo _ hd' (k₀.succAbove i)
  obtain ⟨M₁, hM₁⟩ := ih (fun i => wv (k₀.succAbove i)) (fun i => hw1 _) hwo' ρ' hρ'1
  obtain ⟨g, hg, hg1, hglt⟩ := hk₀ M₁
  -- The coefficients of `g` are near the fields `KKj^(p^N)(u)`.
  have hclose : ∀ N k, ∃ A : (Fin j → Fin (p ^ N)) → E.Q, (∀ e, A e ∈ L.KKj) ∧
      E.val (g k - ∑ e, (∏ i, (L.uj i : E.Q) ^ (e i : ℕ)) * A e ^ p ^ N) ≤ ρ / ρ' := by
    intro N k
    obtain ⟨l, hl, hl1, hllt⟩ := hk₀ (max N M₁)
    obtain ⟨A, hA, hlA⟩ := (L.mem_boxField N).1 (L.boxField_anti (le_max_left N M₁) (hl k))
    refine ⟨A, hA, ?_⟩
    rw [← hlA, le_div_iff₀ hρ'0]
    have hsum : E.val (∑ i, (g i - l i) * wv i) < ρ := by
      have e : ∑ i, (g i - l i) * wv i = ∑ i, g i * wv i - ∑ i, l i * wv i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      exact lt_of_le_of_lt (E.val.map_sub _ _) (max_lt hglt hllt)
    have hsum' : ∑ i, (g i - l i) * wv i =
        ∑ i, (g (k₀.succAbove i) - l (k₀.succAbove i)) * wv (k₀.succAbove i) := by
      rw [Fin.sum_univ_succAbove _ k₀, hg1, hl1, sub_self, zero_mul, zero_add]
    rcases Fin.eq_self_or_eq_succAbove k₀ k with rfl | ⟨i, rfl⟩
    · rw [hg1, hl1, sub_self, map_zero, zero_mul]
      exact zero_le
    · have h1 : ρ' * E.val (g (k₀.succAbove i) - l (k₀.succAbove i)) ≤
          E.val (∑ i, (g (k₀.succAbove i) - l (k₀.succAbove i)) * wv (k₀.succAbove i)) :=
        hM₁ _ (fun i => (L.boxField M₁).sub_mem (hg _)
          (L.boxField_anti (le_max_right N M₁) (hl _))) i
      rw [← hsum', mul_comm] at h1
      exact h1.trans hsum.le
  -- The residue core and the contradiction.
  choose c hcK hc using fun k => hRC (g k) (L.boxField_le_KKj M₁ (hg k)) (ρ / ρ')
    ((div_lt_one₀ hρ'0).2 hρρ') (fun N => hclose N k)
  have hck₀ : E.val (c k₀) = 1 := by
    have h1 := hc k₀
    rw [hg1, Valuation.map_sub_swap] at h1
    rw [show c k₀ = (c k₀ - 1) + 1 by ring, E.val.map_add_eq_of_lt_right (by rwa [map_one]),
      map_one]
  have hsumc : E.val (∑ i, c i * wv i) < 1 := by
    have e : ∑ i, c i * wv i = ∑ i, g i * wv i - ∑ i, (g i - c i) * wv i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine lt_of_le_of_lt (E.val.map_sub _ _) (max_lt (hglt.trans hρ) ?_)
    refine E.val.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, hw1, mul_one]
    exact hc i
  have := hwo c hcK k₀
  rw [hck₀] at this
  exact absurd (this.trans_lt hsumc) (lt_irrefl 1)

variable {L}

namespace TaylorData

variable (Y : L.TaylorData)

/-- **Products with the Taylor map of `KKj^(p^N)(u)`** (item F26-7d). For `x ∈ KKj^(p^N)(u)` and a
series `g` in the base variables, the coefficients of `g T(x)` at the exponents below `p^N` with a
fibre entry vanish. -/
theorem coeff_extendVars_mul_tayj_eq_zero (E' : BigIsometricExtension k E.val) {N : ℕ} (x : L.KKj) (hx : (x : E.Q) ∈ L.boxField N)
    (g : MvPowerSeries (Fin j) E'.Q) {b : Fin n →₀ ℕ} (hbq : ∀ m, b m < p ^ N)
    (hbf : ∃ m : Fin n, j ≤ (m : ℕ) ∧ b m ≠ 0) :
    coeff b (extendVars hj g * MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) = 0 := by
  classical
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have : ExpChar E'.Q p := expChar_of_injective_ringHom φ.injective p
  have huj : ∀ i, (L.uj i : E.Q) = L.εj (Fin.castLE hj i) := fun i =>
    (L.uj_eq i ⟨X (Fin.castLE hj i), isUnitBounded_X _⟩ rfl).trans
      (L.εj_eq _ ⟨X (Fin.castLE hj i), isUnitBounded_X _⟩ rfl).symm
  obtain ⟨A, hA, hxA⟩ := (L.mem_boxField N).1 hx
  have hx' : x = ∑ e, (∏ i, L.εj (Fin.castLE hj i) ^ (e i : ℕ)) *
      (⟨A e, hA e⟩ : L.KKj) ^ p ^ N := by
    apply Subtype.ext
    rw [hxA]
    simp [huj]
  rw [hx', map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  have e1 : extendVars hj g * MvPowerSeries.map φ (Y.tayj ((∏ i, L.εj (Fin.castLE hj i) ^
      (e i : ℕ)) * (⟨A e, hA e⟩ : L.KKj) ^ p ^ N)) =
      (MvPowerSeries.map φ (Y.tayj ⟨A e, hA e⟩)) ^ p ^ N * extendVars hj
        (g * ∏ i, (C (φ (L.εj (Fin.castLE hj i) : E.Q)) + X i) ^ (e i : ℕ)) := by
    simp only [map_mul, map_prod, map_pow, Y.tayj_εj, extendVars_eq_rename, map_add,
      MvPowerSeries.map_C, MvPowerSeries.map_X, rename_C, rename_X, Fin.castLEEmb_apply]
    ring
  rw [e1, coeff_pow_mul_of_lt _ _ N hbq, coeff_extendVars_eq_zero hj _ hbf, mul_zero]

/-- **The regular orthonormality step over `Kj`** (item F26-7d). Given the residue core of the level
in sum form, let `w_l ∈ KKj` have absolute value `1` and be orthonormal over `Kj`. For every big
isometric extension and bounded series `h_l` in the base variables, the sup norm of
`∑_l h_l T(w_l)` is at least the sup norm of each `h_k`. -/
theorem unitNorm_le_sum_tayj [Fact p.Prime] (hRC : L.RelativeCoreSum)
    (E' : BigIsometricExtension k E.val) {s : ℕ} (wv : Fin s → L.KKj)
    (hw1 : ∀ k, E.val (wv k) = 1)
    (hwo : ∀ d : Fin s → E.Q, (∀ k, d k ∈ L.Kj) → ∀ k, E.val (d k) ≤ E.val (∑ l, d l * wv l))
    (h : Fin s → MvPowerSeries (Fin j) E'.Q) (hb : ∀ k, IsUnitBounded E'.val (h k)) :
    ∀ k, unitNorm E'.val (h k) ≤ unitNorm E'.val (∑ l, extendVars hj (h l) *
      MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.tayj (wv l))) := by
  classical
  intro k0
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have hφ : ∀ x, E'.val (φ x) = E.val x := E'.val_i
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hεj1 : ∀ m, E.val (L.εj m : E.Q) = 1 := fun m => L.isOrthonormalPBasis_εj.2 m
  have hε : ∀ m, E'.val (φ (L.εj m : E.Q)) ≤ 1 := fun m => by rw [hφ, hεj1]
  set F := ∑ l, extendVars hj (h l) * MvPowerSeries.map φ (Y.tayj (wv l)) with hFdef
  -- The sum is bounded.
  choose Cb hCb using fun l => (unitNorm_extendVars hj (hb l)).1.exists_le
  have hFb : IsUnitBounded E'.val F := isUnitBounded_of_forall
      (M := ((∑ l, Cb l : ℝ≥0) : ℝ)) fun m => by
    refine NNReal.coe_le_coe.2 ?_
    rw [hFdef, map_sum]
    refine E'.val.map_sum_le fun l _ => ?_
    refine (valuation_coeff_mul_le_mul (b := 1) (hCb l) (fun m => ?_) m).trans ?_
    · rw [coeff_map, hφ]
      exact (Y.valuation_coeff_tayj_le _ m).trans (hw1 l).le
    · rw [mul_one]
      exact Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ l)
  set δ : ℝ≥0 := (unitNorm E'.val F).toNNReal with hδdef
  have hδ : (δ : ℝ) = unitNorm E'.val F := Real.coe_toNNReal _ hFb.unitNorm_nonneg
  have hδF : ∀ m, E'.val (coeff m F) ≤ δ := fun m => by
    rw [← NNReal.coe_le_coe, hδ]
    exact hFb.coeff_le m
  rw [← hδ]
  refine unitNorm_le_of_forall δ.2 fun I₀ => NNReal.coe_le_coe.2 ?_
  refine NNReal.le_of_forall_lt_one_mul_le fun κ hκ => ?_
  -- The level `N`.
  obtain ⟨ρ, hρ1, hκρ⟩ := exists_lt_one_lt_pow hκ s
  obtain ⟨M, hM⟩ := L.exists_frc hRC s (fun l => (wv l : E.Q)) hw1 hwo ρ hρ1
  obtain ⟨N, hMN, hI₀⟩ : ∃ N, M ≤ N ∧ ∀ i, I₀ i < p ^ N :=
    ⟨M + ∑ i, I₀ i, Nat.le_add_right _ _, fun i =>
      ((Finset.single_le_sum (fun i _ => Nat.zero_le (I₀ i)) (Finset.mem_univ i)).trans
        (Nat.le_add_left _ M)).trans_lt (Nat.lt_pow_self hp1)⟩
  have hq : 0 < p ^ N := expChar_pow_pos E.Q p N
  -- The decompositions over the fibre.
  choose vv hvvK hvv0 hvvle hvveq using fun l => L.exists_boxField_decomp N (wv l)
  have hK₀ := L.boxField_le_KKj N
  obtain ⟨vvK, hvvKdef⟩ : ∃ vvK : Fin s → (Fin n → Fin (p ^ N)) → L.boxField N,
      ∀ l f, (vvK l f : E.Q) = vv l f := ⟨fun l f => ⟨vv l f, hvvK l f⟩, fun _ _ => rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : L.boxField N →+* MvPowerSeries (Fin n) E'.Q,
      ∀ x, T x = MvPowerSeries.map φ (Y.tayj (Subfield.inclusion hK₀ x)) :=
    ⟨(MvPowerSeries.map φ).comp (Y.tayj.comp (Subfield.inclusion hK₀)), fun _ => rfl⟩
  obtain ⟨vK, hvK⟩ : ∃ vK : Valuation (L.boxField N) ℝ≥0, ∀ x, vK x = E.val (x : E.Q) :=
    ⟨E.val.comap (L.boxField N).subtype, fun _ => rfl⟩
  have hTle : ∀ x b, E'.val (coeff b (T x)) ≤ vK x := fun x b => by
    rw [hTdef, coeff_map, hφ, hvK]
    exact Y.valuation_coeff_tayj_le _ b
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin n → Fin (p ^ N)) → MvPowerSeries (Fin n) E'.Q,
      ∀ f, G f = ∑ l, extendVars hj (h l) * T (vvK l f) := ⟨_, fun _ => rfl⟩
  have hTwv : ∀ l, MvPowerSeries.map φ (Y.tayj (wv l)) =
      ∑ f, T (vvK l f) * ∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ) := fun l => by
    have hwl : wv l = ∑ f, Subfield.inclusion hK₀ (vvK l f) * ∏ m, L.εj m ^ (f m : ℕ) := by
      apply Subtype.ext
      rw [hvveq l]
      push_cast
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← hvvKdef]
      rfl
    rw [hwl]
    simp only [map_sum, map_mul, map_prod, map_pow, Y.tayj_εj, map_add, MvPowerSeries.map_C,
      MvPowerSeries.map_X, hTdef]
  have hFG : F = ∑ f, G f * ∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ) := by
    rw [hFdef]
    simp only [hTwv, hGdef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hG0 : ∀ f, (∃ m : Fin n, (m : ℕ) < j ∧ (f m : ℕ) ≠ 0) → G f = 0 := fun f hf => by
    rw [hGdef]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : vvK l f = 0 := Subtype.ext ((hvvKdef l f).trans (hvv0 l f hf))
    rw [this, map_zero, mul_zero]
  have hGB : ∀ f b, (∀ m, b m < p ^ N) → (∃ m : Fin n, j ≤ (m : ℕ) ∧ b m ≠ 0) →
      coeff b (G f) = 0 := fun f b hbq hbf => by
    rw [hGdef, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hTdef]
    exact Y.coeff_extendVars_mul_tayj_eq_zero E' (Subfield.inclusion hK₀ (vvK l f)) (vvK l f).2
      (h l) hbq hbf
  have hPsupp : ∀ (f : Fin n → Fin (p ^ N)) c,
      coeff c (∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ)) ≠ 0 → ∀ m, c m ≤ (f m : ℕ) :=
    fun f c hc m => by
      have h1 := Finsupp.le_def.mp ((isIntegralMonic_prod (v := E'.val)
        (fun m => φ (L.εj m : E.Q)) hε fun m => (f m : ℕ)).1 c hc) m
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using h1
  -- The box lemma bounds the coefficients of `G_f` at base exponents below `p^N`.
  have hGbound : ∀ f (a : Fin n →₀ ℕ), (∀ m, a m < p ^ N) → (∀ m : Fin n, j ≤ (m : ℕ) → a m = 0) →
      E'.val (coeff a (G f)) ≤ δ := fun f a haq ha => by
    have hH : ∀ c, E'.val (coeff c (∑ f, C (coeff a (G f)) *
        ∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ))) ≤ δ := fun c => by
      simp only [map_sum, coeff_C_mul]
      by_cases hc : (∀ m : Fin n, (m : ℕ) < j → c m = 0) ∧ ∀ m, c m < p ^ N
      · have e : ∑ f, coeff a (G f) * coeff c (∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ)) =
            coeff (a + c) F := by
          rw [hFG, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hf : ∃ m : Fin n, (m : ℕ) < j ∧ (f m : ℕ) ≠ 0
          · simp [hG0 f hf]
          push Not at hf
          refine (coeff_add_mul_of_split (G f) _ (fun b hb m hm => ?_) ha hc.1
            (fun b hb hbf => hGB f b (fun m => ?_) hbf)).symm
          · have := hPsupp f b hb m
            have := hf m hm
            omega
          · have h1 := Finsupp.le_def.mp hb m
            rw [Finsupp.add_apply] at h1
            have := haq m
            have := hc.2 m
            by_cases hm : (m : ℕ) < j
            · have := hc.1 m hm
              omega
            · have := ha m (not_lt.1 hm)
              omega
        rw [e]
        exact hδF _
      · have e : ∀ f, coeff a (G f) *
            coeff c (∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ)) = 0 := fun f => by
          by_cases hf : ∃ m : Fin n, (m : ℕ) < j ∧ (f m : ℕ) ≠ 0
          · simp [hG0 f hf]
          push Not at hf
          by_cases hcf : coeff c (∏ m, (C (φ (L.εj m : E.Q)) + X m) ^ (f m : ℕ)) = 0
          · rw [hcf, mul_zero]
          refine absurd ⟨fun m hm => ?_, fun m => ?_⟩ hc
          · have := hPsupp f c hcf m
            have := hf m hm
            omega
          · exact (hPsupp f c hcf m).trans_lt (f m).2
        simp [e]
    have := valuation_constantCoeff_le_of_coeff_le (v := E'.val) (fun m => φ (L.εj m : E.Q)) hε
      (fun f => C (coeff a (G f))) (fun f m i hm => by
        rw [coeff_C, ite_eq_right]
        rintro rfl
        exact hm (dvd_zero _)) hH f
    simpa using this
  -- The large minor.
  have hu : ∀ c : Fin s → L.boxField N, ∃ I, ρ * Finset.univ.sup (fun b => vK (c b)) ≤
      vK (∑ b, c b * vvK b I) := fun c => by
    obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ
      (fun f => E.val (∑ b, (c b : E.Q) * vv b f)) ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _⟩
    refine ⟨I, ?_⟩
    have hcoe : vK (∑ b, c b * vvK b I) = E.val (∑ b, (c b : E.Q) * vv b I) := by
      rw [hvK]
      push_cast
      simp only [hvvKdef]
    rw [hcoe, NNReal.mul_finset_sup]
    refine Finset.sup_le fun b _ => ?_
    rw [hvK]
    refine (hM (fun b => (c b : E.Q)) (fun b => L.boxField_anti hMN (c b).2) b).trans ?_
    have e : ∑ b, (c b : E.Q) * (wv b : E.Q) =
        ∑ f, (∑ b, (c b : E.Q) * vv b f) * ∏ m, (L.εj m : E.Q) ^ (f m : ℕ) := by
      simp only [hvveq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [e]
    refine E.val.map_sum_le fun f _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, hεj1, one_pow, Finset.prod_const_one, mul_one]
    exact hI f (Finset.mem_univ f)
  obtain ⟨I, hI⟩ := exists_pow_le_valuation_det vK vvK hu
  let B : Matrix (Fin s) (Fin s) (L.boxField N) := Matrix.of fun k b => vvK b (I k)
  set D := B.det with hDdef
  have hκD : κ ≤ vK D := hκρ.le.trans hI
  have hD0 : 0 < vK D := lt_of_le_of_lt zero_le (hκρ.trans_le hI)
  have hD : D ≠ 0 := fun h0 => by rw [h0, map_zero] at hD0; exact hD0.false
  have hB : ∀ k b, vK (B k b) ≤ 1 := fun k b => by
    simp only [B, Matrix.of_apply, hvK, hvvKdef]
    exact (hvvle b (I k)).trans (hw1 b).le
  set A := B.adjugate with hAdef
  have hadj : ∀ b b', ∑ k, A b k * B k b' = if b = b' then D else 0 := fun b b' => by
    have := congrFun (congrFun (Matrix.adjugate_mul B) b) b'
    simpa [Matrix.mul_apply, Matrix.one_apply, hAdef] using this
  have hkey : extendVars hj (h k0) * T D = ∑ k, T (A k0 k) * G (I k) := by
    have e1 : ∑ k, T (A k0 k) * G (I k) =
        ∑ b, extendVars hj (h b) * T (∑ k, A k0 k * B k b) := by
      simp only [hGdef, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [B, Matrix.of_apply]
      ring
    rw [e1]
    simp only [hadj, apply_ite T, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hH : extendVars hj (h k0) = T D⁻¹ * ∑ k, T (A k0 k) * G (I k) := by
    have h1 : T D⁻¹ * T D = 1 := by rw [← map_mul, inv_mul_cancel₀ hD, map_one]
    rw [← hkey, mul_left_comm, h1, mul_one]
  -- The coefficient of `h_k` at `I₀`.
  set a₀ := Finsupp.mapDomain (Fin.castLE hj) I₀ with ha₀def
  have ha₀q : ∀ m, a₀ m < p ^ N := fun m => by
    by_cases hm : (m : ℕ) < j
    · obtain ⟨i, rfl⟩ : ∃ i : Fin j, Fin.castLE hj i = m := ⟨⟨m, hm⟩, Fin.ext rfl⟩
      rw [ha₀def, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj)]
      exact hI₀ i
    · rw [ha₀def, Finsupp.mapDomain_of_notMem_range _ _ ?_]
      · exact hq
      · rintro ⟨i, rfl⟩
        exact hm i.2
  have ha₀f : ∀ m : Fin n, j ≤ (m : ℕ) → a₀ m = 0 := fun m hm => by
    rw [ha₀def, Finsupp.mapDomain_of_notMem_range _ _ ?_]
    rintro ⟨i, rfl⟩
    exact absurd i.2 (not_lt.2 hm)
  have hGa : ∀ f b, b ≤ a₀ → E'.val (coeff b (G f)) ≤ δ := fun f b hb =>
    hGbound f b (fun m => lt_of_le_of_lt (Finsupp.le_def.mp hb m) (ha₀q m)) fun m hm => by
      have := Finsupp.le_def.mp hb m
      rw [ha₀f m hm] at this
      omega
  have hR : ∀ b, b ≤ a₀ → E'.val (coeff b (∑ k, T (A k0 k) * G (I k))) ≤ δ := fun b hb => by
    rw [map_sum]
    refine E'.val.map_sum_le fun k _ => ?_
    refine (valuation_coeff_mul_le_of_le (fun b' _ => (hTle _ b').trans
      (valuation_adjugate_le_one vK B hB k0 k)) (fun b' hb' => hGa (I k) b' (hb'.trans hb))).trans_eq
      (one_mul δ)
  have hfinal : E'.val (coeff a₀ (extendVars hj (h k0))) ≤ (vK D)⁻¹ * δ := by
    rw [hH]
    refine valuation_coeff_mul_le_of_le (fun b _ => (hTle _ b).trans_eq ?_) hR
    rw [map_inv₀]
  rw [← coeff_extendVars hj (h k0) I₀]
  calc κ * E'.val (coeff a₀ (extendVars hj (h k0))) ≤ vK D * ((vK D)⁻¹ * δ) :=
        mul_le_mul' hκD hfinal
    _ = δ := by rw [← mul_assoc, mul_inv_cancel₀ hD0.ne', one_mul]

end TaylorData

end LevelTower

end Model

end Singularity
