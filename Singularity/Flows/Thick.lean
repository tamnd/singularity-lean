/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Singularity.Algebra.PBasisExistence
import Singularity.Statements.Flow

/-!
# Thick valuations

This file states the relative form of thickness, Definition 17.1.1 of Volume 10. Let `K` be a field over `k` with a rank one valuation `v`, written multiplicatively. A derivation `D` of `K` over `k` is bounded if `|D g| ≤ C |g|` for a constant `C` and all `g ∈ K`, and `v` is thick over `k` if every derivation of `K` over `k` is bounded.

The absolute form, Definitions 8.3.2, 17.6.1 and 18.4.3, asks the same for every additive derivation of `K`. It is `Singularity.IsAbsolutelyThick` of `Singularity/Statements/Flow.lean`, and it implies the relative form (`Singularity.IsAbsolutelyThick.isThick`). Over a perfect field `k` the two forms agree, because every additive derivation of `K` kills `k`.

The file also proves the forms (i), (ii) and (iii) of Proposition 18.4.4, relative to `k`. Let `p` be the characteristic of `K`, let `B` be a finite `p`-basis of `K` over `k` and let `L = k K^p`. Every `g ∈ K` is `g = ∑_α c_α B^α` with `c_α ∈ L` and `0 ≤ α_b < p`. Then `v` is thick over `k` exactly when the partial derivatives `∂_b`, `b ∈ B`, are bounded, and exactly when `|c_α B^α| ≤ C |g|` for a constant `C`. For `k = ℤ` or `k = 𝔽_p` the ring `L` is `K^p`, a derivation over `k` is an additive derivation, and these are the forms (i), (ii) and (iii) of Proposition 18.4.4 for absolute thickness.

* (i) implies (ii): `∂_b` is a derivation over `k`.
* (ii) implies (i): every derivation over `k` is `D = ∑_b D(b) ∂_b` (Theorem 6.2.3).
* (iii) implies (ii): the Euler identity `b ∂_b(c B^α) = α_b c B^α` for `c ∈ L`.
* (ii) implies (iii): the Euler operators `E_b = b ∂_b` act on `c B^β` by the scalar `β_b ∈ 𝔽_p`, so by Fermat the operator `P_α = ∏_b (1 - (E_b - α_b)^{p-1})` sends `g` to `c_α B^α`, and `P_α` is bounded because the bounded additive endomorphisms of `K` form a subring (`Singularity.boundedEnd`).

The forms (iv) to (vii), about the completion of `K`, are not formalized here.

## Main definitions

* `Singularity.IsThick k v`: Definition 17.1.1, every derivation of `K` over `k` is bounded for `v`.
* `Singularity.pBasisPartial hB b`: the partial derivative `∂_b` of a finite `p`-basis `B`.
* `Singularity.boundedEnd v`: the subring of bounded additive endomorphisms of `K`.

## Main results

* `Singularity.IsAbsolutelyThick.isThick`: an absolutely thick valuation is thick over every `k`.
* `Singularity.isThick_tfae`: Proposition 18.4.4, forms (i), (ii) and (iii), relative to `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

variable {K : Type*} [Field K]

/-- Definition 17.1.1, the rank one valuation `v` of `K` is thick over `k`, or has bounded derivations: every derivation `D` of `K` over `k` is bounded, `|D g| ≤ C |g|` for a constant `C` and all `g ∈ K`. -/
def IsThick (k : Type*) [CommRing k] [Algebra k K] (v : Valuation K ℝ≥0) : Prop :=
  ∀ D : Derivation k K K, ∃ C : ℝ≥0, ∀ g : K, v (D g) ≤ C * v g

/-- An absolutely thick valuation is thick over every `k`: a derivation over `k` is an additive derivation. -/
theorem IsAbsolutelyThick.isThick (k : Type*) [CommRing k] [Algebra k K] {v : Valuation K ℝ≥0}
    (h : IsAbsolutelyThick v) : IsThick k v := fun D =>
  h (D.restrictScalars ℤ)

/-- The additive endomorphisms `T` of `K` that are bounded for `v`, `|T g| ≤ C |g|` for a constant `C` and all `g`. They form a subring of `End(K)`. -/
def boundedEnd (v : Valuation K ℝ≥0) : Subring (AddMonoid.End K) where
  carrier := {T | ∃ C : ℝ≥0, ∀ g, v (T g) ≤ C * v g}
  mul_mem' := by
    rintro S T ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C * C', fun g => ?_⟩
    show v (S (T g)) ≤ C * C' * v g
    rw [mul_assoc]
    exact (hC (T g)).trans (by gcongr; exact hC' g)
  one_mem' := ⟨1, fun g => by
    show v g ≤ 1 * v g
    rw [one_mul]⟩
  add_mem' := by
    rintro S T ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun g => ?_⟩
    show v (S g + T g) ≤ (C + C') * v g
    exact v.map_add_le ((hC g).trans (mul_le_mul_of_nonneg_right le_self_add zero_le))
      ((hC' g).trans (mul_le_mul_of_nonneg_right le_add_self zero_le))
  zero_mem' := ⟨0, fun g => by
    show v 0 ≤ 0 * v g
    rw [v.map_zero, zero_mul]⟩
  neg_mem' := by
    rintro T ⟨C, hC⟩
    refine ⟨C, fun g => ?_⟩
    show v (-(T g)) ≤ C * v g
    rw [v.map_neg]
    exact hC g

theorem mem_boundedEnd {v : Valuation K ℝ≥0} {T : AddMonoid.End K} :
    T ∈ boundedEnd v ↔ ∃ C : ℝ≥0, ∀ g, v (T g) ≤ C * v g :=
  Iff.rfl

/-- If each additive endomorphism in a list fixes `y`, then so does their product. -/
theorem list_prod_apply_of_forall_eq {M : Type*} [AddCommGroup M] {l : List (AddMonoid.End M)}
    {y : M} (h : ∀ T ∈ l, T y = y) : l.prod y = y := by
  induction l with
  | nil => rfl
  | cons T l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons]
    show T (l.prod y) = y
    rw [ih h.2, h.1]

/-- If each additive endomorphism in a list fixes `y` or kills it, and one of them kills it, then their product kills `y`. -/
theorem list_prod_apply_eq_zero {M : Type*} [AddCommGroup M] {l : List (AddMonoid.End M)}
    {y : M} (h : ∀ T ∈ l, T y = y ∨ T y = 0) (h0 : ∃ T ∈ l, T y = 0) : l.prod y = 0 := by
  induction l with
  | nil =>
    obtain ⟨T, hT, -⟩ := h0
    simp at hT
  | cons T l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons]
    show T (l.prod y) = 0
    by_cases hl : ∃ T' ∈ l, T' y = 0
    · rw [ih h.2 hl, map_zero]
    · simp only [not_exists, not_and] at hl
      rw [list_prod_apply_of_forall_eq fun T' hT' => (h.2 T' hT').resolve_right (hl T' hT')]
      obtain ⟨T'', hT'', h''⟩ := h0
      rcases List.mem_cons.1 hT'' with rfl | hT''
      · exact h''
      · exact absurd h'' (hl T'' hT'')

section PBasis

open Singularity.Algebra

variable {k : Type*} [Field k] [Algebra k K] {p : ℕ} [CharP K p] [NeZero p] {B : Finset K}
  (hB : IsPBasis k p B)

include hB in
/-- An element of a finite `p`-basis is nonzero. -/
theorem Algebra.IsPBasis.coe_ne_zero (b : B) : (b : K) ≠ 0 := by
  classical
  have hp := (CharP.char_is_prime_of_pos K p).out
  have : Nontrivial (pSubring (K := K) k p) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  intro h0
  refine hB.1.ne_zero (fun c => if c = b then ⟨1, hp.one_lt⟩ else 0) ?_
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [h0])

omit [CharP K p] [NeZero p] in
open Classical in
/-- Each `g ∈ K` is `g = ∑_α c_α B^α`, with the coordinates `c_α ∈ L = k K^p` of `g` in the basis of `p`-monomials. -/
theorem sum_pBasis_repr (g : K) :
    ∑ α, ((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α = g := by
  conv_rhs => rw [← (Module.Basis.mk hB.1 hB.2).sum_repr g]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Module.Basis.mk_apply, Subring.smul_def, smul_eq_mul]

open Classical in
/-- The partial derivative `∂_b` for `b` in a finite `p`-basis `B` of `K` over `k`: the derivation of `K` over `k` with `∂_b b = 1` and `∂_b c = 0` for the other `c ∈ B` (Theorem 6.2.3). -/
noncomputable def pBasisPartial (b : B) : Derivation k K K :=
  pBasisDerivation hB (Pi.single b 1)

theorem pBasisPartial_apply_self (b : B) : pBasisPartial hB b b = 1 := by
  classical
  rw [pBasisPartial, pBasisDerivation_apply, Pi.single_eq_same]

theorem pBasisPartial_apply_of_ne {b c : B} (h : c ≠ b) : pBasisPartial hB b c = 0 := by
  classical
  rw [pBasisPartial, pBasisDerivation_apply, Pi.single_eq_of_ne h]

/-- The Euler identity `b ∂_b(c B^α) = α_b c B^α` for a `p`-monomial `B^α` and `c ∈ L = k K^p`. -/
theorem mul_pBasisPartial_mul_pMonomial (b : B) (c : pSubring (K := K) k p) (α : B → Fin p) :
    (b : K) * pBasisPartial hB b ((c : K) * pMonomial B α) =
      ((α b : ℕ) : K) * ((c : K) * pMonomial B α) := by
  classical
  have key : ∀ s : Finset B, (b : K) * pBasisPartial hB b (∏ a ∈ s, (a : K) ^ (α a : ℕ)) =
      (if b ∈ s then ((α b : ℕ) : K) else 0) * ∏ a ∈ s, (a : K) ^ (α a : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hA : (b : K) * pBasisPartial hB b ((a : K) ^ (α a : ℕ)) =
          (if a = b then ((α a : ℕ) : K) else 0) * (a : K) ^ (α a : ℕ) := by
        rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
        by_cases hab : a = b
        · rw [ite_eq_left hab, ← hab, pBasisPartial_apply_self, mul_one]
          rcases eq_or_ne (α a : ℕ) 0 with h0 | h0
          · simp [h0]
          · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
        · rw [pBasisPartial_apply_of_ne hB hab, mul_zero, mul_zero, mul_zero, ite_eq_right hab,
            zero_mul]
      have hc : (if b ∈ insert a s then ((α b : ℕ) : K) else 0) =
          (if b ∈ s then ((α b : ℕ) : K) else 0) + (if a = b then ((α a : ℕ) : K) else 0) := by
        by_cases hab : a = b
        · simp [← hab, ha]
        · simp [hab, Ne.symm hab]
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc]
      linear_combination (a : K) ^ (α a : ℕ) * ih + (∏ a ∈ s, (a : K) ^ (α a : ℕ)) * hA
  have k1 := key Finset.univ
  rw [ite_eq_left (Finset.mem_univ b)] at k1
  rw [derivation_map_pSubring_mul, smul_eq_mul]
  unfold pMonomial
  linear_combination (c : K) * k1

/-- Proposition 18.4.4, (ii) implies (i): if the partial derivatives `∂_b` are bounded, then `v` is thick over `k`, because every derivation over `k` is `D = ∑_b D(b) ∂_b`. -/
theorem isThick_of_pBasisPartial (v : Valuation K ℝ≥0)
    (h : ∀ b : B, ∃ C : ℝ≥0, ∀ g, v (pBasisPartial hB b g) ≤ C * v g) : IsThick k v := by
  classical
  intro D
  choose C hC using h
  have heval : ∀ g, (∑ b : B, D b • pBasisPartial hB b) g =
      ∑ b : B, D b * pBasisPartial hB b g := fun g => by
    change Derivation.coeFnAddMonoidHom (∑ b : B, D b • pBasisPartial hB b) g = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hD : D = ∑ b : B, D b • pBasisPartial hB b := by
    refine derivation_ext_pBasis hB fun c hc => ?_
    have h1 := pBasisPartial_apply_self hB ⟨c, hc⟩
    have h0 : ∀ b : B, b ≠ ⟨c, hc⟩ → pBasisPartial hB b c = 0 := fun b hb =>
      pBasisPartial_apply_of_ne hB (c := ⟨c, hc⟩) (Ne.symm hb)
    rw [heval, Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => by rw [h0 b hb, mul_zero])
      (by simp)]
    exact ((congrArg (D c * ·) h1).trans (mul_one _)).symm
  refine ⟨∑ b : B, v (D b) * C b, fun g => ?_⟩
  rw [(DFunLike.congr_fun hD g).trans (heval g)]
  refine v.map_sum_le fun b _ => ?_
  rw [v.map_mul]
  calc v (D b) * v (pBasisPartial hB b g) ≤ v (D b) * (C b * v g) := by gcongr; exact hC b g
    _ = v (D b) * C b * v g := by rw [mul_assoc]
    _ ≤ (∑ b : B, v (D b) * C b) * v g := by
      gcongr
      exact Finset.single_le_sum (f := fun b : B => v (D b) * C b) (fun _ _ => zero_le)
        (Finset.mem_univ b)

/-- Proposition 18.4.4, (iii) implies (ii): if `|c_α B^α| ≤ C |g|` for all `g` and `α`, then each partial derivative `∂_b` is bounded, by the Euler identity. -/
theorem pBasisPartial_bounded_of_coeff_le (v : Valuation K ℝ≥0) {C : ℝ≥0}
    (h : ∀ (g : K) (α : B → Fin p),
      v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * v g) (b : B) :
    ∃ C' : ℝ≥0, ∀ g, v (pBasisPartial hB b g) ≤ C' * v g := by
  have hb : 0 < v (b : K) := pos_iff_ne_zero.2 (v.ne_zero_iff.2 (hB.coe_ne_zero b))
  have hn : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih v.map_one.le
  refine ⟨C / v b, fun g => ?_⟩
  conv_lhs => rw [← sum_pBasis_repr hB g]
  rw [map_sum]
  refine v.map_sum_le fun α _ => ?_
  have key : v (b : K) * v (pBasisPartial hB b
      (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α)) ≤ C * v g := by
    rw [← v.map_mul, mul_pBasisPartial_mul_pMonomial, v.map_mul]
    calc _ ≤ 1 * (C * v g) := mul_le_mul' (hn _) (h g α)
      _ = C * v g := one_mul _
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).2 ((mul_comm _ _).trans_le key)

/-- Proposition 18.4.4, (ii) implies (iii): if the partial derivatives `∂_b` are bounded, then `|c_α B^α| ≤ C |g|` for all `g` and `α`. The operator `P_α = ∏_b (1 - (b ∂_b - α_b)^{p-1})` sends `g` to `c_α B^α` and is bounded. -/
theorem coeff_le_of_pBasisPartial (v : Valuation K ℝ≥0)
    (h : ∀ b : B, ∃ C : ℝ≥0, ∀ g, v (pBasisPartial hB b g) ≤ C * v g) :
    ∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
      v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * v g := by
  classical
  have hp := (CharP.char_is_prime_of_pos K p).out
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨E, hE⟩ : ∃ E : B → AddMonoid.End K, ∀ b g, E b g = (b : K) * pBasisPartial hB b g :=
    ⟨fun b => AddMonoidHom.mk' (fun g => (b : K) * pBasisPartial hB b g) fun g g' => by
      rw [map_add, mul_add], fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : B → Fin p → AddMonoid.End K,
      ∀ b a, Q b a = 1 - (E b - ((a : ℕ) : AddMonoid.End K)) ^ (p - 1) := ⟨_, fun _ _ => rfl⟩
  -- The Euler operator `E_b` acts on `c B^β` by the scalar `β_b`.
  have hEa : ∀ (b : B) (a : Fin p) (c : pSubring (K := K) k p) (β : B → Fin p),
      (E b - ((a : ℕ) : AddMonoid.End K)) ((c : K) * pMonomial B β) =
        (((β b : ℕ) : K) - ((a : ℕ) : K)) * ((c : K) * pMonomial B β) := fun b a c β => by
    show E b _ - ((a : ℕ) : AddMonoid.End K) _ = _
    rw [hE, AddMonoid.End.natCast_apply, nsmul_eq_mul, mul_pBasisPartial_mul_pMonomial, sub_mul]
  have hpow : ∀ (b : B) (a : Fin p) (β : B → Fin p) (m : ℕ) (c : pSubring (K := K) k p),
      ((E b - ((a : ℕ) : AddMonoid.End K)) ^ m) ((c : K) * pMonomial B β) =
        (((β b : ℕ) : K) - ((a : ℕ) : K)) ^ m * ((c : K) * pMonomial B β) := by
    intro b a β m
    induction m with
    | zero => intro c; rw [pow_zero, pow_zero, one_mul, AddMonoid.End.one_apply]
    | succ m ih =>
      intro c
      have hs : ((β b : ℕ) : K) - ((a : ℕ) : K) ∈ pSubring (K := K) k p :=
        sub_mem (natCast_mem _ _) (natCast_mem _ _)
      have := ih (⟨_, hs⟩ * c)
      simp only [Subring.coe_mul, mul_assoc] at this
      rw [pow_succ (E b - ((a : ℕ) : AddMonoid.End K)) m]
      show ((E b - ((a : ℕ) : AddMonoid.End K)) ^ m) ((E b - ((a : ℕ) : AddMonoid.End K))
        ((c : K) * pMonomial B β)) = _
      rw [hEa, this]
      ring
  -- Fermat: `(β_b - a)^{p-1} = 1` for `β_b ≠ a` in `𝔽_p`.
  have hferm : ∀ a a' : Fin p, a ≠ a' → (((a : ℕ) : K) - ((a' : ℕ) : K)) ^ (p - 1) = 1 := by
    intro a a' haa
    have hz : ((a : ℕ) : ZMod p) - ((a' : ℕ) : ZMod p) ≠ 0 := by
      rw [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.2,
        Nat.mod_eq_of_lt a'.2]
      exact fun h => haa (Fin.ext h)
    have := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card_sub_one_eq_one hz)
    rwa [map_pow, map_sub, map_natCast, map_natCast, map_one] at this
  have hQy : ∀ (b : B) (a : Fin p) (c : pSubring (K := K) k p) (β : B → Fin p),
      Q b a ((c : K) * pMonomial B β) = if β b = a then (c : K) * pMonomial B β else 0 := by
    intro b a c β
    have : Q b a ((c : K) * pMonomial B β) = (c : K) * pMonomial B β -
        (((β b : ℕ) : K) - ((a : ℕ) : K)) ^ (p - 1) * ((c : K) * pMonomial B β) := by
      rw [hQ]
      show (c : K) * pMonomial B β - ((E b - ((a : ℕ) : AddMonoid.End K)) ^ (p - 1))
        ((c : K) * pMonomial B β) = _
      rw [hpow]
    rw [this]
    split_ifs with hba
    · rw [hba, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_mul, sub_zero]
    · rw [hferm _ _ hba, one_mul, sub_self]
  obtain ⟨P, hP⟩ : ∃ P : (B → Fin p) → AddMonoid.End K,
      ∀ α, P α = ((Finset.univ : Finset B).toList.map fun b => Q b (α b)).prod :=
    ⟨_, fun _ => rfl⟩
  -- The operator `P_α` sends `c B^β` to itself if `β = α` and to `0` otherwise.
  have hPy : ∀ (α : B → Fin p) (c : pSubring (K := K) k p) (β : B → Fin p),
      P α ((c : K) * pMonomial B β) = if β = α then (c : K) * pMonomial B β else 0 := by
    intro α c β
    rw [hP]
    split_ifs with hβ
    · subst hβ
      refine list_prod_apply_of_forall_eq fun T hT => ?_
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hT
      rw [hQy, ite_eq_left rfl]
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 hβ
      refine list_prod_apply_eq_zero (fun T hT => ?_) ⟨Q b (α b), List.mem_map.2
        ⟨b, Finset.mem_toList.2 (Finset.mem_univ b), rfl⟩, by rw [hQy, ite_eq_right hb]⟩
      obtain ⟨b', -, rfl⟩ := List.mem_map.1 hT
      rw [hQy]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  -- The operator `P_α` is bounded.
  have hPb : ∀ α, ∃ C : ℝ≥0, ∀ g, v (P α g) ≤ C * v g := by
    intro α
    refine mem_boundedEnd.1 ?_
    rw [hP]
    refine list_prod_mem fun T hT => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hT
    rw [hQ]
    refine sub_mem (one_mem _) (pow_mem (sub_mem ?_ (natCast_mem _ _)) _)
    obtain ⟨C, hC⟩ := h b
    refine mem_boundedEnd.2 ⟨v (b : K) * C, fun g => ?_⟩
    rw [hE, v.map_mul, mul_assoc]
    gcongr
    exact hC g
  choose C hC using hPb
  refine ⟨∑ α, C α, fun g α => ?_⟩
  have hg : P α g = ((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α := by
    conv_lhs => rw [← sum_pBasis_repr hB g]
    rw [map_sum, Finset.sum_eq_single α (fun β _ hβ => by rw [hPy, ite_eq_right hβ]) (by simp), hPy,
      ite_eq_left rfl]
  rw [← hg]
  refine (hC α g).trans ?_
  gcongr
  exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ α)

/-- Proposition 18.4.4, forms (i), (ii) and (iii), relative to `k`. Let `B` be a finite `p`-basis of `K` over `k` and write `g = ∑_α c_α B^α` with `c_α ∈ L = k K^p`. The following are equivalent: (i) `v` is thick over `k`; (ii) the partial derivatives `∂_b`, `b ∈ B`, are bounded; (iii) there is a constant `C` with `|c_α B^α| ≤ C |g|` for all `g` and `α`. -/
theorem isThick_tfae (v : Valuation K ℝ≥0) :
    List.TFAE [IsThick k v,
      ∀ b : B, ∃ C : ℝ≥0, ∀ g, v (pBasisPartial hB b g) ≤ C * v g,
      ∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
        v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * v g] := by
  tfae_have 1 → 2 := fun h b => h (pBasisPartial hB b)
  tfae_have 2 → 1 := isThick_of_pBasisPartial hB v
  tfae_have 2 → 3 := coeff_le_of_pBasisPartial hB v
  tfae_have 3 → 2 := fun ⟨_, hC⟩ => pBasisPartial_bounded_of_coeff_le hB v hC
  tfae_finish

end PBasis
end Singularity
