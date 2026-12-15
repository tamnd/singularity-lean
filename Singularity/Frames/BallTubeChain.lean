/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeWitness

/-!
# The chain of a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`), with chain the chain of `A`, the cube translations and the ball of amount `T = t_(iT)`. On the function field of `A`, the iterated coefficients of the chain of `C` are those of the chain of `A` applied to those of the ball of amount `1`, times a binomial coefficient and a power of `T`.

## Main results

* `Singularity.LinkFrame.iterCoeff_append`: along a chain of length `m + n`, the iterated coefficient is that of the first `m` flows applied to that of the last `n` flows.
* `Singularity.LinkFrame.iterCoeff_mul_map`, `Singularity.LinkFrame.iterCoeff_pow_mul`: a chain carried along a ring map and rescaled, and a chain that translates one element.
* `Singularity.LinkFrame.BallTube.iterCoeff_ι`: the iterated coefficient of `ι(F)` along the chain of `C`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame


section Word

variable {K : Type*} [CommRing K]

/-- The defining step of `iterCoeff`: the flow `θ_0` is applied last. -/
private theorem iterCoeff_succ {r : ℕ} (θ : Fin (r + 1) → (K →+* PowerSeries K)) (α : Fin (r + 1) → ℕ)
    (f : K) : iterCoeff θ α f = PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) f)) :=
  rfl

/-- `iterCoeff` along a chain of length `r = r'` read through `Fin.cast`. -/
private theorem iterCoeff_cast {r r' : ℕ} (h : r = r') (θ : Fin r' → (K →+* PowerSeries K))
    (α : Fin r' → ℕ) (f : K) :
    iterCoeff (fun i => θ (Fin.cast h i)) (fun i => α (Fin.cast h i)) f = iterCoeff θ α f := by
  subst h
  rfl

/-- **Splitting a chain.** Along a chain of length `m + n`, the iterated coefficient is that of the first `m` flows applied to the iterated coefficient of the last `n` flows. -/
theorem iterCoeff_append : ∀ (m : ℕ) {n r : ℕ} (h : r = m + n) (θ : Fin r → (K →+* PowerSeries K))
    (α : Fin r → ℕ) (f : K), iterCoeff θ α f =
      iterCoeff (fun i => θ (Fin.cast h.symm (Fin.castAdd n i)))
        (fun i => α (Fin.cast h.symm (Fin.castAdd n i)))
        (iterCoeff (fun j => θ (Fin.cast h.symm (Fin.natAdd m j)))
          (fun j => α (Fin.cast h.symm (Fin.natAdd m j))) f)
  | 0, n, r, h, θ, α, f => by
    have e : ∀ j : Fin n, Fin.cast h.symm (Fin.natAdd 0 j) = Fin.cast (by omega) j :=
      fun j => Fin.ext (by simp)
    simp only [e]
    exact (iterCoeff_cast (by omega) θ α f).symm
  | m + 1, n, 0, h, _, _, _ => by omega
  | m + 1, n, r + 1, h, θ, α, f => by
    have h' : r = m + n := by omega
    have e0 : Fin.cast h.symm (Fin.castAdd n (0 : Fin (m + 1))) = 0 := Fin.ext (by simp)
    have e1 : ∀ i : Fin m, (Fin.cast h'.symm (Fin.castAdd n i)).succ =
        Fin.cast h.symm (Fin.castAdd n i.succ) := fun i => Fin.ext (by simp)
    have e2 : ∀ j : Fin n, (Fin.cast h'.symm (Fin.natAdd m j)).succ =
        Fin.cast h.symm (Fin.natAdd (m + 1) j) := fun j => Fin.ext (by simp; omega)
    rw [iterCoeff_succ, iterCoeff_append m h' (Fin.tail θ) (Fin.tail α), iterCoeff_succ]
    simp only [Fin.tail, e0, e1, e2]
    rfl

/-- `iterCoeff` of `0` is `0`. -/
theorem iterCoeff_zero {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (α : Fin r → ℕ) :
    iterCoeff θ α 0 = 0 := by
  rw [iterCoeff_of_forall_eq_C θ (fun i => by rw [map_zero, map_zero]) α, ite_self]

/-- **A carried chain.** Let `ι : K → L` be a ring map and `θ'` a chain on `L` with `θ'_j ∘ ι = rescale c_j ∘ map ι ∘ θ_j` that fixes `x` and the `c_i`. Then the iterated coefficient of `x ι(g)` at `e` is `x ∏ c_j^(e_j) ι(θ^(e)(g))`. -/
theorem iterCoeff_mul_map {L : Type*} [CommRing L] (ι : K →+* L) (x : L) :
    ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (θ' : Fin r → (L →+* PowerSeries L))
      (c : Fin r → L), (∀ j g, θ' j (ι g) = PowerSeries.rescale (c j) (PowerSeries.map ι (θ j g))) →
      (∀ j, θ' j x = PowerSeries.C x) → (∀ j i, θ' j (c i) = PowerSeries.C (c i)) →
      ∀ (e : Fin r → ℕ) (g : K),
      iterCoeff θ' e (x * ι g) = x * (∏ j, c j ^ e j) * ι (iterCoeff θ e g)
  | 0, _, _, _, _, _, _, _, _ => by
    show x * ι _ = x * (∏ j : Fin 0, _) * ι _
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  | r + 1, θ, θ', c, hmap, hx, hc, e, g => by
    have hP : θ' 0 (∏ j, Fin.tail c j ^ Fin.tail e j) =
        PowerSeries.C (∏ j, Fin.tail c j ^ Fin.tail e j) := by
      rw [map_prod, map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [map_pow, map_pow, Fin.tail, hc]
    rw [iterCoeff_succ, iterCoeff_mul_map ι x (Fin.tail θ) (Fin.tail θ') (Fin.tail c)
      (fun j => hmap j.succ) (fun j => hx j.succ) (fun j i => hc j.succ i.succ),
      map_mul (θ' 0), map_mul (θ' 0), hx, hP, hmap, ← map_mul PowerSeries.C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_map, iterCoeff_succ θ,
      Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

/-- The coefficients of `(T + X)^k`. -/
private theorem coeff_C_add_X_pow (T : K) (k s : ℕ) :
    PowerSeries.coeff s ((PowerSeries.C T + PowerSeries.X) ^ k) = (k.choose s : K) * T ^ (k - s) := by
  have h : (PowerSeries.C T + PowerSeries.X : PowerSeries K) =
      ((Polynomial.X + Polynomial.C T : Polynomial K) : PowerSeries K) := by
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]
  rw [h, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow, mul_comm]

/-- **A translated element.** Let every flow of a chain fix `c`, and fix `T` except the flow `θ_j`, which sends it to `T + X`. Then the iterated coefficient of `T^k c` at `β` is `C(k, β_j) T^(k - β_j) c` if `β` vanishes off `j`, and `0` otherwise. -/
theorem iterCoeff_pow_mul : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) {T c : K} (j : Fin r),
    (∀ i, θ i c = PowerSeries.C c) →
    (∀ i, θ i T = PowerSeries.C T + if i = j then PowerSeries.X else 0) → ∀ (β : Fin r → ℕ) (k : ℕ),
    iterCoeff θ β (T ^ k * c) =
      if ∀ i, i ≠ j → β i = 0 then (k.choose (β j) : K) * T ^ (k - β j) * c else 0
  | 0, _, _, _, j, _, _, _, _ => j.elim0
  | r + 1, θ, T, c, j, hc, hT, β, k => by
    rw [iterCoeff_succ]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · have hfix : ∀ i : Fin r, Fin.tail θ i (T ^ k * c) = PowerSeries.C (T ^ k * c) := fun i => by
        show θ i.succ _ = _
        rw [map_mul, map_pow, hT, hc, ite_eq_right (Fin.succ_ne_zero i), add_zero, map_mul, map_pow]
      rw [iterCoeff_of_forall_eq_C _ hfix]
      have hcond : (∀ i, i ≠ 0 → β i = 0) ↔ Fin.tail β = 0 := by
        rw [funext_iff]
        exact ⟨fun h i => h _ (Fin.succ_ne_zero i), fun h i hi => by
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
          exact h i⟩
      by_cases ht : Fin.tail β = 0
      · rw [ite_eq_left ht, ite_eq_left (hcond.2 ht), map_mul, map_pow, hT, ite_eq_left rfl, hc,
          PowerSeries.coeff_mul_C, coeff_C_add_X_pow]
      · rw [ite_eq_right ht, ite_eq_right (mt hcond.1 ht), map_zero, map_zero]
    · have hT0 : θ 0 T = PowerSeries.C T := by
        rw [hT, ite_eq_right (Fin.succ_ne_zero j).symm, add_zero]
      rw [iterCoeff_pow_mul (Fin.tail θ) j (fun i => hc i.succ)
        (fun i => by rw [Fin.tail, hT, if_congr Fin.succ_inj rfl rfl]) (Fin.tail β) k]
      have hcond : (∀ i, i ≠ j.succ → β i = 0) ↔ β 0 = 0 ∧ ∀ i, i ≠ j → Fin.tail β i = 0 :=
        ⟨fun h => ⟨h 0 (Fin.succ_ne_zero j).symm, fun i hi => h _ (mt Fin.succ_inj.1 hi)⟩,
          fun h i hi => by
            cases i using Fin.cases with
            | zero => exact h.1
            | succ i => exact h.2 i (mt (congrArg Fin.succ) hi)⟩
      have hθx : ∀ x : ℕ, θ 0 ((k.choose x : K) * T ^ (k - x) * c) =
          PowerSeries.C ((k.choose x : K) * T ^ (k - x) * c) := fun x => by
        rw [map_mul, map_mul, map_pow, map_natCast, hT0, hc, map_mul, map_mul, map_pow, map_natCast]
      by_cases h2 : ∀ i, i ≠ j → Fin.tail β i = 0
      · rw [ite_eq_left h2, hθx, PowerSeries.coeff_C]
        by_cases h0 : β 0 = 0
        · rw [ite_eq_left h0, ite_eq_left (hcond.2 ⟨h0, h2⟩)]
          rfl
        · rw [ite_eq_right h0, ite_eq_right fun h => h0 (hcond.1 h).1]
      · rw [ite_eq_right h2, map_zero, map_zero, ite_eq_right fun h => h2 (hcond.1 h).2]

/-- Two chains that agree at every index where `α` is positive, and have constant term the identity at the other indices, have the same iterated coefficient at `α`. -/
theorem iterCoeff_congr : ∀ {r : ℕ} {θ θ' : Fin r → (K →+* PowerSeries K)} {α : Fin r → ℕ},
    (∀ i, θ i = θ' i ∨ (α i = 0 ∧ (∀ g, PowerSeries.constantCoeff (θ i g) = g) ∧
      ∀ g, PowerSeries.constantCoeff (θ' i g) = g)) → ∀ f, iterCoeff θ α f = iterCoeff θ' α f
  | 0, _, _, _, _, _ => rfl
  | r + 1, θ, θ', α, h, f => by
    rw [iterCoeff_succ, iterCoeff_succ, iterCoeff_congr (θ := Fin.tail θ) (θ' := Fin.tail θ')
      (α := Fin.tail α) (fun i => h i.succ) f]
    rcases h 0 with h0 | ⟨h0, hc, hc'⟩
    · rw [h0]
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, hc']

/-- If the flow `θ_j` of a chain is the constant embedding and `α_j ≠ 0`, the iterated coefficient at `α` is `0`. -/
theorem iterCoeff_eq_zero_of_eq_C : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (j : Fin r),
    θ j = PowerSeries.C → ∀ (α : Fin r → ℕ), α j ≠ 0 → ∀ f, iterCoeff θ α f = 0
  | 0, _, j, _, _, _, _ => j.elim0
  | r + 1, θ, j, hj, α, hα, f => by
    rw [iterCoeff_succ]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · rw [hj, PowerSeries.coeff_C, ite_eq_right hα]
    · rw [iterCoeff_eq_zero_of_eq_C (Fin.tail θ) j hj (Fin.tail α) hα, map_zero, map_zero]

end Word

variable {k : Type u} [Field k]

open Classical in
/-- **The chain read at a point.** The iterated coefficient at `α` along `chainAt z` is that along the flows if `α` vanishes at every index whose flow is not read at `z`, and `0` otherwise. -/
theorem iterCoeff_chainAt {A : LinkFrame.{u} k} (z : A.X) (α : Fin A.chainLength → ℕ)
    (f : A.X.functionField) : iterCoeff (A.chainAt z) α f =
      if ∀ i, ¬InDom A.flowDomain i z → α i = 0 then iterCoeff A.flow α f else 0 := by
  split_ifs with h
  · refine iterCoeff_congr (fun i => ?_) f
    by_cases hi : InDom A.flowDomain i z
    · exact Or.inl (chainAt_apply_of_inDom hi)
    · exact Or.inr ⟨h i hi, A.constantCoeff_chainAt z i, A.constantCoeff_flow i⟩
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact iterCoeff_eq_zero_of_eq_C _ i (chainAt_apply_of_not_inDom (not_imp.1 hi).1) α
      (not_imp.1 hi).2 f

namespace BallTube

section Sum

variable {a q r c : ℕ} (hlen : c = a + (q + 1) + r)

/-- A sum over the chain `old ++ cube ++ ball` splits into the three parts. -/
theorem sum_idx {M : Type*} [AddCommMonoid M] (g : Fin c → M) :
    ∑ i, g i = ∑ i, g (oldIdx hlen i) + ∑ w, g (cubeIdx hlen w) + ∑ j, g (ballIdx hlen j) := by
  rw [← (finCongr hlen.symm).sum_comp, Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

end Sum

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The iterated coefficient along the chain of `C` is that of the old flows, of the cube translations and of the ball, in this order of application from the outside. -/
private theorem iterCoeff_flow (α : Fin C.chainLength → ℕ) (f : C.X.functionField) :
    iterCoeff C.flow α f = iterCoeff (fun i => C.flow (oldIdx Tb.hlen i)) (fun i => α (oldIdx Tb.hlen i))
      (iterCoeff (fun w => C.flow (cubeIdx Tb.hlen w)) (fun w => α (cubeIdx Tb.hlen w))
        (iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) (fun j => α (ballIdx Tb.hlen j)) f)) := by
  rw [iterCoeff_append _ Tb.hlen, iterCoeff_append A.chainLength (n := Tb.q + 1) rfl]
  rfl

/-- **The chain of `C` on the old field.** The iterated coefficient of `ι(F)` at `α` is `0` if `α` has a positive entry at the translation of a cube coordinate other than `T = t_(iT)`, and otherwise `C(E, s) T^(E - s) ι(Θ_A^(α_old)(Δ^(α_ball)(F)))`, where `E` is the total ball exponent, `s` the exponent of the translation of `T`, and `Δ` the ball of amount `1` of `A`. -/
theorem iterCoeff_ι (α : Fin C.chainLength → ℕ) (F : A.X.functionField) :
    iterCoeff C.flow α (Tb.ι F) =
      if ∀ w, w ≠ Tb.iT → α (cubeIdx Tb.hlen w) = 0 then
        ((∑ j, α (ballIdx Tb.hlen j)).choose (α (cubeIdx Tb.hlen Tb.iT)) : C.X.functionField) *
          Tb.t Tb.iT ^ (∑ j, α (ballIdx Tb.hlen j) - α (cubeIdx Tb.hlen Tb.iT)) *
          Tb.ι (iterCoeff A.flow (fun i => α (oldIdx Tb.hlen i))
            (iterCoeff Tb.baseBall (fun j => α (ballIdx Tb.hlen j)) F))
      else 0 := by
  have hb := iterCoeff_mul_map Tb.ι 1 Tb.baseBall (fun j => C.flow (ballIdx Tb.hlen j))
    (fun _ => Tb.t Tb.iT) (fun j g => RingHom.congr_fun (Tb.ball_comp j) g)
    (fun j => by rw [map_one, map_one]) (fun j _ => Tb.ball_t j Tb.iT) (fun j => α (ballIdx Tb.hlen j)) F
  rw [one_mul, one_mul, Finset.prod_pow_eq_pow_sum] at hb
  rw [Tb.iterCoeff_flow, hb, iterCoeff_pow_mul (fun w => C.flow (cubeIdx Tb.hlen w)) Tb.iT
    (fun w => Tb.cube_old w _)
    (fun w => by
      rw [Tb.flow_t, if_congr (cubeIdx_injective Tb.hlen).eq_iff rfl rfl])]
  split_ifs
  · have ho := iterCoeff_mul_map Tb.ι
      (((∑ j, α (ballIdx Tb.hlen j)).choose (α (cubeIdx Tb.hlen Tb.iT)) : C.X.functionField) *
        Tb.t Tb.iT ^ (∑ j, α (ballIdx Tb.hlen j) - α (cubeIdx Tb.hlen Tb.iT)))
      A.flow (fun i => C.flow (oldIdx Tb.hlen i)) (fun _ => 1)
      (fun i g => by
        rw [Tb.flow_old, PowerSeries.rescale_one, RingHom.id_apply])
      (fun i => by
        rw [map_mul, map_natCast, map_pow, Tb.flow_old_t, map_mul, map_natCast, map_pow])
      (fun _ _ => by rw [map_one, map_one]) (fun i => α (oldIdx Tb.hlen i))
      (iterCoeff Tb.baseBall (fun j => α (ballIdx Tb.hlen j)) F)
    rw [ho, Finset.prod_eq_one fun _ _ => one_pow _, mul_one]
  · exact iterCoeff_zero _ _

/-- The old flows of `C` have the levels of the flows of `A`. -/
theorem level_oldIdx (i : Fin A.chainLength) : C.level (oldIdx Tb.hlen i) = A.level i := by
  rw [level, level, Tb.radius_old]

/-- The ball flows of `C` have level `0`. -/
theorem level_ballIdx (j : Fin Tb.r) : C.level (ballIdx Tb.hlen j) = 0 := by
  rw [level, Tb.radius_ball]
  simp

end BallTube

end LinkFrame

end Singularity
