/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.HasseSchmidt
import Singularity.Monomialization.PBasis.Taylor

/-!
# Translations along a `p`-basis

This file proves part 1 of Lemma 11.1.11 of Volume 10 of the handbook. Let `K` be a field of characteristic `p` with a finite `p`-basis `B`, and let `y ∈ B`. There is a unique Hasse-Schmidt map `θ` of `K` with `θ(y) = y + ε` and `θ(b) = b` for the other `b ∈ B`. If `B` contains the image of a `p`-basis of a subfield `k` and `y` is not in it, then `θ` fixes `k`.

The limit of truncations is Theorem 3.3.5(c), `Singularity.IsRingPBasis.existsUnique_ringHom_mvPowerSeries`, applied with one variable `ε`.

## Main results

* `Singularity.exists_hasseSchmidt_of_pBasis`: Lemma 11.1.11 (1), existence and uniqueness of `θ`.
* `Singularity.map_algebraMap_eq_C_of_isPBasis`: a ring map `θ : K → K[[T]]` with constant term the identity that fixes the image of a finite `p`-basis of `k` fixes `k`.
-/

open Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Lemma 11.1.11 (1)** of the handbook. Let `B` be a finite `p`-basis of `K` and `y ∈ B`. There is exactly one Hasse-Schmidt map `θ` of `K` with `θ(y) = y + X` and `θ(b) = b` for `b ∈ B`, `b ≠ y`. If `B` contains the image of a `p`-basis of a subfield `k` and `y` is not in it, then `θ` fixes `k` by `Singularity.map_algebraMap_eq_C_of_isPBasis`. -/
theorem exists_hasseSchmidt_of_pBasis [DecidableEq K] {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) {y : K} (hy : y ∈ B) :
    ∃! θ : HasseSchmidtMap K, θ.toRingHom y = PowerSeries.C y + PowerSeries.X ∧
      ∀ b ∈ B, b ≠ y → θ.toRingHom b = PowerSeries.C b := by
  let P : B → PowerSeries K := fun b => if (b : K) = y then PowerSeries.C y + PowerSeries.X
    else PowerSeries.C (b : K)
  obtain ⟨θ, ⟨h₀, h₁⟩, hu⟩ := (IsPBasis.isRingPBasis hB).existsUnique_ringHom_mvPowerSeries (σ := Unit) P
    fun b => show PowerSeries.constantCoeff (P b) = b by by_cases h : (b : K) = y <;> simp [P, h]
  refine ⟨⟨θ, h₀⟩, ⟨by simpa [P] using h₁ ⟨y, hy⟩, fun b hb hby => by simpa [P, hby] using h₁ ⟨b, hb⟩⟩,
    fun θ' ⟨h₂, h₃⟩ => ?_⟩
  have h : θ'.toRingHom = θ := hu _ ⟨θ'.constantCoeff_apply', fun b => by
    by_cases hby : (b : K) = y
    · simp only [P, hby, ite_true]
      exact h₂
    · simp only [P, hby]
      exact h₃ b b.2 hby⟩
  cases θ'
  cases h
  rfl

open MvPowerSeries in
/-- A ring map `θ : K → K[[T]]` with constant term the identity that fixes the image of a finite `p`-basis of a subfield `k` fixes `k`. This is the last claim of Lemma 11.1.11 (1) of the handbook, and it extends Theorem 3.3.5(d) (`Singularity.map_eq_C_of_perfectRing`), the case of the empty `p`-basis. Write `a = ∑_c g_c ^ p x^c`: if `θ` agrees with `C` modulo `(T)^n` on `k`, then it agrees modulo `(T)^{p n}`. -/
theorem map_algebraMap_eq_C_of_isPBasis {σ k : Type*} [Field k] [Algebra k K] {Bk : Finset k}
    (hk : IsPBasis (⊥ : Subfield k) p Bk) (θ : K →+* MvPowerSeries σ K)
    (hθ : ∀ f, constantCoeff (θ f) = f)
    (h : ∀ b ∈ Bk, θ (algebraMap k K b) = C (algebraMap k K b)) (a : k) :
    θ (algebraMap k K a) = C (algebraMap k K a) := by
  classical
  have : CharP k p := (RingHom.charP_iff (algebraMap k K) (algebraMap k K).injective p).mpr ‹_›
  have : CharP (MvPowerSeries σ K) p := charP_of_injective_ringHom (C : K →+* _).injective p
  let f := θ.comp (algebraMap k K)
  let g := (C : K →+* MvPowerSeries σ K).comp (algebraMap k K)
  have key (n : ℕ) : ∀ a, f a - g a ∈ orderIdeal σ K (n + 1) := by
    induction n with
    | zero => exact fun a => by simp [mem_orderIdeal_one, f, g, hθ]
    | succ n ih =>
      intro a
      obtain ⟨c, rfl⟩ := mem_frobeniusAdjoin.mp ((IsPBasis.isRingPBasis hk).mem a)
      have hfg : ∀ e, f (taylorMonomial ((↑) : Bk → k) e) = g (taylorMonomial ((↑) : Bk → k) e) :=
        fun e => by
          rw [map_taylorMonomial, map_taylorMonomial]
          exact congrArg (taylorMonomial · e) (funext fun i => h _ i.2)
      simp only [map_sum, map_mul, map_pow, hfg, ← Finset.sum_sub_distrib, ← sub_mul,
        ← sub_pow_char]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (orderIdeal_anti ?_
        (pow_mem_orderIdeal (ih _) p))
      nlinarith [hp.out.two_le]
  exact sub_eq_zero.mp (eq_zero_of_forall_mem_orderIdeal fun n =>
    orderIdeal_anti (Nat.le_succ n) (key n a))

end Singularity
