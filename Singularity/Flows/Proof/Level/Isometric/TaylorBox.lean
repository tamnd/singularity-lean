/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.PerfectCore

/-!
# The box lemma for Taylor maps

This file is item F26-7b of the plan for Statement F (issue #1434), a step towards the
orthonormality step over the base `Singularity.Model.TaylorDataOrthonormalPreserved`. Let `Y` be
Taylor data of a level tower `L`, with orthonormal `p`-basis `ε` of `KK` and Taylor map `T`. For
every `N`, each `y ∈ KK` is a sum `∑_e z_e^(p^N) ε^e` over the exponents `e` with entries below
`p^N`. Let `y_b ∈ KK` have such decompositions with components `z_(b,e)`, and let `λ_b` be scalars
in a field `F` reached from `E` by a ring map `φ` that does not increase absolute values. If every
coefficient of `∑_b λ_b T(y_b)` is at most `δ`, then `|∑_b λ_b z_(b,e)^(p^N)| ≤ δ` for every `e`.

## Main definitions

* `Singularity.Polydisc.IsIntegralMonic`: a series with coefficients at most `1`, coefficient `1`
  at `d` and every other exponent of its support below `d`.

## Main results

* `Singularity.Polydisc.isIntegralMonic_prod`: the product `∏_i (ε_i + X_i)^(d_i)` with
  `|ε_i| ≤ 1` is integral and monic at `d`.
* `Singularity.Polydisc.valuation_constantCoeff_le_of_coeff_le`: if `G_e` has coefficients only at
  exponents divisible by `q` and every coefficient of `∑_e G_e ∏_i (ε_i + X_i)^(e_i)`, over the
  exponents `e` with entries below `q`, is at most `δ`, then every `|G_e(0)|` is at most `δ`.
* `Singularity.IsAbsolutePBasis.exists_eq_sum_pow_mul_prod`: an absolute `p`-basis `τ` gives
  `x = ∑_e z_e^(p^N) τ^e` over the exponents with entries below `p^N`.
* `Singularity.Model.LevelTower.TaylorData.valuation_sum_pow_le`: the box lemma.
* `Singularity.Model.LevelTower.TaylorData.exists_box`: the box lemma with the decompositions.

## Proof

Since `T` is a ring map with `T(ε_i) = ε_i + X_i`, the sum `∑_b λ_b T(y_b)` is
`∑_e G_e ∏_i (ε_i + X_i)^(e_i)` with `G_e = ∑_b λ_b T(z_(b,e))^(p^N)`. In characteristic `p`, the
series `G_e` has coefficients only at exponents divisible by `q = p^N` in every variable, and its
constant term is `∑_b λ_b z_(b,e)^(p^N)`. For an exponent `m` with entries below `q`, the
coefficient of the sum at `m` is therefore `∑_e G_e(0) c_(e,m)` with `c_(e,m)` the coefficient of
`∏_i (ε_i + X_i)^(e_i)` at `m`. These coefficients are at most `1`, `c_(m,m) = 1`, and `c_(e,m) = 0`
unless `m ≤ e`. Suppose some `|G_e(0)|` exceeds `δ`, let `M` be the largest of them, and choose `m`
with `|G_m(0)| = M` and the largest total degree. Every other `e` with `c_(e,m) ≠ 0` has larger
total degree, so `|G_e(0)| < M`, and the coefficient at `m` has absolute value `M > δ`.

The decomposition comes from iterating the `p`-basis: `x = ∑_α a_α^p τ^α` with `α` below `p`, and
`a_α = ∑_f z_(α,f)^(p^N) τ^f` give `x = ∑_(α,f) z_(α,f)^(p^(N+1)) τ^(α + p f)`, and the map
`(f, α) ↦ α + p f` is a bijection onto the exponents below `p^(N+1)`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Monic

variable {σ F : Type*} [Field F] (v : Valuation F ℝ≥0)

/-- A series with coefficients at most `1`, coefficient `1` at `d` and every other exponent of its
support below `d`. -/
def IsIntegralMonic (P : MvPowerSeries σ F) (d : σ →₀ ℕ) : Prop :=
  (∀ m, coeff m P ≠ 0 → m ≤ d) ∧ coeff d P = 1 ∧ ∀ m, v (coeff m P) ≤ 1

variable {v}

theorem coeff_mul_C_add_X [DecidableEq σ] (P : MvPowerSeries σ F) (a : F) (i : σ)
    (m : σ →₀ ℕ) : coeff m (P * (C a + X i)) =
      coeff m P * a + if Finsupp.single i 1 ≤ m then coeff (m - Finsupp.single i 1) P else 0 := by
  rw [mul_add, map_add, coeff_mul_C, X_def, coeff_mul_monomial]
  simp only [mul_one]

theorem IsIntegralMonic.mul_C_add_X [DecidableEq σ] {P : MvPowerSeries σ F} {d : σ →₀ ℕ}
    (hP : IsIntegralMonic v P d) {a : F} (ha : v a ≤ 1) (i : σ) :
    IsIntegralMonic v (P * (C a + X i)) (d + Finsupp.single i 1) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨fun m hm => ?_, ?_, fun m => ?_⟩
  · rw [coeff_mul_C_add_X] at hm
    by_cases hPm : coeff m P = 0
    · rw [hPm, zero_mul, zero_add] at hm
      split_ifs at hm with hs
      · exact tsub_le_iff_right.1 (h1 _ hm)
      · exact absurd rfl hm
    · exact (h1 m hPm).trans le_self_add
  · have hd : coeff (d + Finsupp.single i 1) P = 0 := by
      by_contra hne
      have := Finsupp.le_def.1 (h1 _ hne) i
      simp at this
    rw [coeff_mul_C_add_X, hd, zero_mul, zero_add, ite_eq_left le_add_self, add_tsub_cancel_right,
      h2]
  · rw [coeff_mul_C_add_X]
    refine v.map_add_le ?_ ?_
    · rw [map_mul]
      exact mul_le_one' (h3 m) ha
    · split_ifs
      · exact h3 _
      · rw [map_zero]
        exact zero_le

theorem IsIntegralMonic.mul_C_add_X_pow [DecidableEq σ] {P : MvPowerSeries σ F} {d : σ →₀ ℕ}
    (hP : IsIntegralMonic v P d) {a : F} (ha : v a ≤ 1) (i : σ) (k : ℕ) :
    IsIntegralMonic v (P * (C a + X i) ^ k) (d + Finsupp.single i k) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Finsupp.single_add, ← add_assoc]
    exact ih.mul_C_add_X ha i

theorem isIntegralMonic_one [DecidableEq σ] : IsIntegralMonic v (1 : MvPowerSeries σ F) 0 := by
  refine ⟨fun m hm => ?_, ?_, fun m => ?_⟩
  · rw [coeff_one] at hm
    split_ifs at hm with h
    · exact h.le
    · exact absurd rfl hm
  · rw [coeff_one, ite_eq_left rfl]
  · rw [coeff_one]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
      exact zero_le

/-- **Shifted monomials.** The product `∏_i (ε_i + X_i)^(d_i)` with `|ε_i| ≤ 1` is integral and
monic at `d`. -/
theorem isIntegralMonic_prod [Fintype σ] [DecidableEq σ] (ε : σ → F) (hε : ∀ i, v (ε i) ≤ 1)
    (d : σ → ℕ) :
    IsIntegralMonic v (∏ i, (C (ε i) + X i) ^ d i) (∑ i, Finsupp.single i (d i)) := by
  suffices h : ∀ s : Finset σ, IsIntegralMonic v (∏ i ∈ s, (C (ε i) + X i) ^ d i)
      (∑ i ∈ s, Finsupp.single i (d i)) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isIntegralMonic_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_comm ((C (ε i) + X i) ^ d i),
      add_comm (Finsupp.single i (d i))]
    exact ih.mul_C_add_X_pow (hε i) i (d i)

/-- **The box lemma for shifted monomials.** Let `G_f` be series with coefficients only at exponents
divisible by `q`, for the exponents `f` with entries below `q`, and let `|ε_i| ≤ 1`. If every
coefficient of `∑_f G_f ∏_i (ε_i + X_i)^(f_i)` is at most `δ`, then every constant term `G_f(0)`
is at most `δ`. -/
theorem valuation_constantCoeff_le_of_coeff_le [Fintype σ] [DecidableEq σ] {q : ℕ} (ε : σ → F)
    (hε : ∀ i, v (ε i) ≤ 1) (G : (σ → Fin q) → MvPowerSeries σ F)
    (hG : ∀ f (m : σ →₀ ℕ) (s : σ), ¬q ∣ m s → coeff m (G f) = 0) {δ : ℝ≥0}
    (hH : ∀ m, v (coeff m (∑ f, G f * ∏ i, (C (ε i) + X i) ^ (f i : ℕ))) ≤ δ)
    (f : σ → Fin q) : v (constantCoeff (G f)) ≤ δ := by
  obtain ⟨D, hD⟩ : ∃ D : (σ → Fin q) → σ →₀ ℕ, ∀ f i, D f i = f i :=
    ⟨fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), fun _ _ => rfl⟩
  have hP : ∀ f, IsIntegralMonic v (∏ i, (C (ε i) + X i) ^ (f i : ℕ)) (D f) := fun f => by
    have h := isIntegralMonic_prod (v := v) ε hε fun i => (f i : ℕ)
    have e : (∑ i, Finsupp.single i (f i : ℕ)) = D f := Finsupp.ext fun i => by
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hD]
    rwa [e] at h
  have hcoeff : ∀ f', coeff (D f') (∑ f, G f * ∏ i, (C (ε i) + X i) ^ (f i : ℕ)) =
      ∑ f, constantCoeff (G f) * coeff (D f') (∏ i, (C (ε i) + X i) ^ (f i : ℕ)) := by
    intro f'
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [coeff_mul, Finset.sum_eq_single ((0 : σ →₀ ℕ), D f'), coeff_zero_eq_constantCoeff_apply]
    · rintro ⟨a, b⟩ hab hne
      replace hab : a + b = D f' := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_add] at hab
        exact hne (by rw [hab])
      obtain ⟨s, hs⟩ : ∃ s, a s ≠ 0 := by
        by_contra hn
        simp only [not_exists, not_not] at hn
        exact ha0 (Finsupp.ext hn)
      have hle : a s ≤ D f' s := by
        rw [← hab, Finsupp.add_apply]
        exact Nat.le_add_right _ _
      show coeff a (G f) * _ = 0
      rw [hG f a s (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hs)
        ((hle.trans_eq (hD f' s)).trans_lt (f' s).2)), zero_mul]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _)) hn
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨f0, -, hf0⟩ := Finset.exists_max_image Finset.univ
    (fun f => v (constantCoeff (G f))) ⟨f, Finset.mem_univ _⟩
  have hf0' : ∀ g, v (constantCoeff (G g)) ≤ v (constantCoeff (G f0)) :=
    fun g => hf0 g (Finset.mem_univ _)
  have hMδ : δ < v (constantCoeff (G f0)) := hlt.trans_le (hf0' f)
  have hM0 : v (constantCoeff (G f0)) ≠ 0 := (zero_le.trans_lt hMδ).ne'
  obtain ⟨f1, hf1T, hf1⟩ := Finset.exists_max_image
    (Finset.univ.filter fun g => v (constantCoeff (G g)) = v (constantCoeff (G f0)))
    (fun g => ∑ i, (g i : ℕ)) ⟨f0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hf1M : v (constantCoeff (G f1)) = v (constantCoeff (G f0)) := (Finset.mem_filter.1 hf1T).2
  have hrest : v (∑ g ∈ Finset.univ.erase f1,
      constantCoeff (G g) * coeff (D f1) (∏ i, (C (ε i) + X i) ^ (g i : ℕ))) <
        v (constantCoeff (G f0)) := by
    refine v.map_sum_lt hM0 fun g hg => ?_
    by_cases hc : coeff (D f1) (∏ i, (C (ε i) + X i) ^ (g i : ℕ)) = 0
    · rw [hc, mul_zero, map_zero]
      exact zero_le.trans_lt hMδ
    have hle : ∀ i, (f1 i : ℕ) ≤ g i := fun i => by
      have := Finsupp.le_def.1 ((hP g).1 _ hc) i
      rwa [hD, hD] at this
    have hne : g ≠ f1 := (Finset.mem_erase.1 hg).1
    have hsum : ∑ i, (f1 i : ℕ) < ∑ i, (g i : ℕ) := by
      obtain ⟨i, hi⟩ : ∃ i, f1 i ≠ g i := by
        by_contra hn
        simp only [not_exists, not_not] at hn
        exact hne (funext fun i => (hn i).symm)
      exact Finset.sum_lt_sum (fun i _ => hle i)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) fun h => hi (Fin.ext h)⟩
    have hgM : v (constantCoeff (G g)) < v (constantCoeff (G f0)) := by
      refine lt_of_le_of_ne (hf0' g) fun h => ?_
      exact absurd (hf1 g (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hsum)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ((hP g).2.2 _)).trans_lt hgM
  have key : v (coeff (D f1) (∑ g, G g * ∏ i, (C (ε i) + X i) ^ (g i : ℕ))) =
      v (constantCoeff (G f0)) := by
    rw [hcoeff, ← Finset.add_sum_erase _ _ (Finset.mem_univ f1), (hP f1).2.1, mul_one,
      v.map_add_eq_of_lt_left (hrest.trans_eq hf1M.symm), hf1M]
  exact absurd (key.symm.trans_le (hH _)) (not_le.2 hMδ)

end Monic

end Polydisc

/-- **Iterated `p`-bases.** If `τ` is an absolute `p`-basis of `K`, then for every `N` each `x ∈ K`
is a sum `∑_f z_f^(p^N) ∏_i τ_i^(f_i)` over the exponents `f` with entries below `p^N`. -/
theorem IsAbsolutePBasis.exists_eq_sum_pow_mul_prod {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    {σ : Type*} [Fintype σ] [DecidableEq σ] {τ : σ → K} (h : IsAbsolutePBasis p τ) (N : ℕ)
    (x : K) :
    ∃ z : (σ → Fin (p ^ N)) → K, x = ∑ f, z f ^ p ^ N * ∏ i, τ i ^ (f i : ℕ) := by
  induction N generalizing x with
  | zero =>
    refine ⟨fun _ => x, ?_⟩
    have h0 : ∀ f : σ → Fin (p ^ 0), f = fun _ => ⟨0, by simp⟩ := fun f => funext fun i =>
      Fin.ext (by have := (f i).2; simp only [pow_zero, Nat.lt_one_iff] at this; exact this)
    rw [Fintype.sum_eq_single (fun _ => ⟨0, by simp⟩) fun f hf => absurd (h0 f) hf]
    simp
  | succ N ih =>
    have hx : x ∈ Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
      rw [h.2]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hx
    choose a ha using fun α => RingHom.mem_fieldRange.1 (c α).2
    choose z hz using fun α => ih (a α)
    let e : (σ → Fin (p ^ N)) × (σ → Fin p) ≃ (σ → Fin (p ^ (N + 1))) :=
      (Equiv.arrowProdEquivProdArrow σ (fun _ => Fin (p ^ N)) fun _ => Fin p).symm.trans
        (Equiv.piCongrRight fun _ => finProdFinEquiv.trans (finCongr (pow_succ p N).symm))
    have he : ∀ y i, (e y i : ℕ) = y.2 i + p * y.1 i := fun _ _ => rfl
    refine ⟨fun F => z (e.symm F).2 (e.symm F).1, ?_⟩
    rw [← Fintype.sum_equiv e
      (fun y => z y.2 y.1 ^ p ^ (N + 1) * ∏ i, τ i ^ ((y.2 i : ℕ) + p * y.1 i))
      (fun F => z (e.symm F).2 (e.symm F).1 ^ p ^ (N + 1) * ∏ i, τ i ^ (F i : ℕ))
      fun y => by simp only [Equiv.symm_apply_apply, he]]
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← hc]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hfrob := map_sum (frobenius K p)
      (fun f => z α f ^ p ^ N * ∏ i, τ i ^ (f i : ℕ)) Finset.univ
    simp only [frobenius_def] at hfrob
    rw [Subfield.smul_def, smul_eq_mul, ← ha α, frobenius_def, hz α, hfrob, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_succ, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul', mul_comm]

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace LevelTower.TaylorData

variable (Y : L.TaylorData) {F : Type*} [Field F] [ExpChar F p] (v : Valuation F ℝ≥0)
  (φ : E.Q →+* F)

/-- **The box lemma** (item F26-7b). Let `y_b = ∑_f z_(b,f)^(p^N) ε^f` in `KK`, over the exponents
`f` with entries below `p^N`, and let `φ : E → F` not increase absolute values. If every
coefficient of `∑_b λ_b φ(T(y_b))` is at most `δ`, then `|∑_b λ_b φ(z_(b,f))^(p^N)| ≤ δ` for
every `f`. -/
theorem valuation_sum_pow_le (hφ : ∀ x, v (φ x) ≤ E.val x) {r N : ℕ} (y : Fin r → L.KK)
    (z : Fin r → (Fin n ⊕ Fin 0 → Fin (p ^ N)) → L.KK)
    (hz : ∀ b, y b = ∑ f, z b f ^ p ^ N * ∏ i, Y.ε i ^ (f i : ℕ)) (l : Fin r → F) {δ : ℝ≥0}
    (h : ∀ m, v (coeff m (∑ b, C (l b) * map φ (Y.taylor (y b)))) ≤ δ)
    (f : Fin n ⊕ Fin 0 → Fin (p ^ N)) : v (∑ b, l b * φ (z b f) ^ p ^ N) ≤ δ := by
  have hε : ∀ i, v (φ (Y.ε i)) ≤ 1 := fun i => (hφ _).trans (Y.isOrthonormalPBasis_ε.2 i).le
  have hT : ∀ b, map φ (Y.taylor (y b)) = ∑ f, map φ (Y.taylor (z b f)) ^ p ^ N *
      ∏ i, (C (φ (Y.ε i)) + X i) ^ (f i : ℕ) := fun b => by
    rw [hz b]
    simp only [map_sum, map_mul, map_pow, map_prod, Y.taylor_ε, map_add, map_C, map_X]
  have hsum : ∑ b, C (l b) * map φ (Y.taylor (y b)) =
      ∑ f, (∑ b, C (l b) * map φ (Y.taylor (z b f)) ^ p ^ N) *
        ∏ i, (C (φ (Y.ε i)) + X i) ^ (f i : ℕ) := by
    simp only [hT, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hG : ∀ f (m : (Fin n ⊕ Fin 0) →₀ ℕ) (s : Fin n ⊕ Fin 0), ¬p ^ N ∣ m s →
      coeff m (∑ b, C (l b) * map φ (Y.taylor (z b f)) ^ p ^ N) = 0 := fun f m s hs => by
    simp only [map_sum, coeff_C_mul, coeff_pow_eq_zero _ N hs, mul_zero, Finset.sum_const_zero]
  have := valuation_constantCoeff_le_of_coeff_le (v := v) (fun i => φ (Y.ε i)) hε
    (fun f => ∑ b, C (l b) * map φ (Y.taylor (z b f)) ^ p ^ N) hG
    (fun m => by rw [← hsum]; exact h m) f
  simpa only [map_sum, map_mul, constantCoeff_C, map_pow, constantCoeff_map,
    Y.constantCoeff_taylor] using this

/-- **The box lemma with the decompositions** (item F26-7b). For every `N`, the elements `y_b` of
`KK` are sums `∑_f z_(b,f)^(p^N) ε^f` over the exponents `f` with entries below `p^N`, and if every
coefficient of `∑_b λ_b φ(T(y_b))` is at most `δ`, then `|∑_b λ_b φ(z_(b,f))^(p^N)| ≤ δ` for every
`f`. -/
theorem exists_box (hφ : ∀ x, v (φ x) ≤ E.val x) {r : ℕ} (y : Fin r → L.KK) (l : Fin r → F)
    {δ : ℝ≥0} (h : ∀ m, v (coeff m (∑ b, C (l b) * map φ (Y.taylor (y b)))) ≤ δ) (N : ℕ) :
    ∃ z : Fin r → (Fin n ⊕ Fin 0 → Fin (p ^ N)) → L.KK,
      (∀ b, y b = ∑ f, z b f ^ p ^ N * ∏ i, Y.ε i ^ (f i : ℕ)) ∧
        ∀ f, v (∑ b, l b * φ (z b f) ^ p ^ N) ≤ δ := by
  choose z hz using fun b =>
    IsAbsolutePBasis.exists_eq_sum_pow_mul_prod Y.isOrthonormalPBasis_ε.1.1 N (y b)
  exact ⟨z, hz, Y.valuation_sum_pow_le v φ hφ y z hz l h⟩

end LevelTower.TaylorData

end Model

end Singularity
