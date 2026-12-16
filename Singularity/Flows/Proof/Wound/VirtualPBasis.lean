/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.VirtualBase
import Singularity.Monomialization.PBasis.Perfect

/-!
# The linear parts of virtual coordinates and `p`-bases

Part of the leaf route to `Singularity.Model.ExistsFibreSystem` in the plan for Statement F (issue
#1434), step E3a. Let `Φ : F → P[[X_0, ..., X_{n-1}]]` be virtual coordinates over `η`, where `P`
has characteristic `p` and `F` has relative `p`-degree at most `n` over `k`. Write `D_b(h)` for the
coefficient of `X_b` in `Φ(h)`.

* The linear parts `(D_0(h), ..., D_{n-1}(h))` span `P^n`. Every variable `X_m` agrees with a
  combination `∑_s a_s Φ(h_s)` at the monomials of exponents less than `p`, in particular at the
  monomials of degree `1`.
* If `z_0, ..., z_{n-1}` in `F` have an invertible matrix `(D_b(z_a))`, then `z` is a `p`-basis.
  Each `D_b` is a `k`-linear derivation over `η`, so it vanishes on `k F^p`. Combining the `D_b`
  by the inverse matrix gives derivations `E_c` over `η` with `E_c(z_a) = δ_{ac}`. The kernel of
  `E_c` is closed under sums and products and contains `k F^p` and the `z_a` with `a ≠ c`, so it
  contains `k F^p(z_a : a ≠ c)`, and `z_c` is not there. So `z` is `p`-independent over `k`, and
  `[k F^p(z) : k F^p] = p^n ≥ [F : k F^p]` by the `p`-degree bound. Over a perfect field `k`,
  `k F^p = F^p`, so `z` is an absolute `p`-basis.

## Main results

* `Singularity.Model.IsVirtualCoordinates.span_range_linearCoeff_eq_top`
* `Singularity.Model.IsVirtualCoordinates.isPBasis_image_of_det_ne_zero`
* `Singularity.Model.IsVirtualCoordinates.isAbsolutePBasis_of_det_ne_zero`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Module Singularity.Algebra

universe u

namespace Singularity

namespace Model

namespace IsVirtualCoordinates

variable {k F P : Type u} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p n : ℕ}
  {w : Valuation P ℝ≥0} {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries (Fin n) P}

/-- The coefficient of `X_i` in a product only sees the constant terms and the coefficients of
`X_i` of the factors. -/
private theorem linearCoeff_mul (i : Fin n) (f g : MvPowerSeries (Fin n) P) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        coeff (Finsupp.single i 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

/-- **The linear parts of virtual coordinates span.** The vectors of the coefficients of
`X_0, ..., X_{n-1}` in the `Φ(h)`, `h ∈ F`, span `P^n`. -/
theorem span_range_linearCoeff_eq_top [Fact p.Prime] (hΦ : IsVirtualCoordinates p w η Φ) :
    Submodule.span P (Set.range fun h : F => fun i : Fin n => coeff (Finsupp.single i 1) (Φ h)) =
      ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  refine eq_top_iff.2 ((Pi.basisFun P (Fin n)).span_eq.symm.le.trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun m => ?_)))
  obtain ⟨r, h, a, -, hsum⟩ := hΦ.exists_sum 1 m 2 one_lt_two
  have hrow : Pi.basisFun P (Fin n) m =
      ∑ s, a s • fun i : Fin n => coeff (Finsupp.single i 1) (Φ (h s)) := by
    funext i
    have hi := hsum (Finsupp.single i 1) fun l => by
      have := hp.two_le
      rw [pow_one, Finsupp.single_apply]
      split_ifs <;> omega
    rw [map_sum, coeff_X] at hi
    simp only [coeff_smul] at hi
    rw [Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hi]
    by_cases him : i = m
    · simp [him]
    · simp [him, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  rw [SetLike.mem_coe, hrow]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h s, rfl⟩)

/-- **An invertible linear part gives a `p`-basis over `k`.** If the matrix of the coefficients of
`X_b` in the `Φ(z_a)` has nonzero determinant, then the `z_a` are distinct and form a `p`-basis of
`F` over `k`. -/
theorem isPBasis_image_of_det_ne_zero [Fact p.Prime] [CharP P p] [DecidableEq F]
    (hΦ : IsVirtualCoordinates p w η Φ) (hdeg : PDegreeLE k F p n) {z : Fin n → F}
    (hz : (Matrix.of fun a b => coeff (Finsupp.single b 1) (Φ (z a))).det ≠ 0) :
    Function.Injective z ∧ IsPBasis k p (Finset.univ.image z) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p := (η : F →+* P).charP (η : F →+* P).injective p
  have hinj : Function.Injective z := fun a a' h => by
    by_contra hne
    exact hz (Matrix.det_zero_of_row_eq hne (funext fun b => by simp only [Matrix.of_apply, h]))
  -- each `D_b` is a derivation over `η` that vanishes on `k` and on `p`-th powers
  have hLb : ∀ b (g h : F), coeff (Finsupp.single b 1) (Φ (g * h)) =
      η g * coeff (Finsupp.single b 1) (Φ h) + η h * coeff (Finsupp.single b 1) (Φ g) := by
    intro b g h
    rw [map_mul, linearCoeff_mul, hΦ.constantCoeff_eq, hΦ.constantCoeff_eq]
    ring
  have hK : ∀ b (c : k), coeff (Finsupp.single b 1) (Φ (algebraMap k F c)) = 0 := by
    intro b c
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
  have hpow : ∀ b (g : F) (m : ℕ), coeff (Finsupp.single b 1) (Φ (g ^ (m + 1))) =
      (m + 1 : P) * η g ^ m * coeff (Finsupp.single b 1) (Φ g) := by
    intro b g m
    induction m with
    | zero => rw [zero_add, pow_one, pow_zero, Nat.cast_zero, zero_add, one_mul, one_mul]
    | succ m ih =>
      rw [pow_succ, hLb, ih, map_pow]
      push_cast
      ring
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hP : ∀ b (g : F), coeff (Finsupp.single b 1) (Φ (g ^ p)) = 0 := by
    intro b g
    have h0 : ((m + 1 : ℕ) : P) = 0 := by
      rw [← hm]
      exact CharP.cast_eq_zero P p
    push_cast at h0
    rw [hm, hpow, h0, zero_mul, zero_mul]
  -- the derivations `E_c` dual to `z`
  let G := (Matrix.of fun a b => coeff (Finsupp.single b 1) (Φ (z a)))⁻¹
  let E : Fin n → F → P := fun c x => ∑ b, coeff (Finsupp.single b 1) (Φ x) * G b c
  have hE : ∀ a c, E c (z a) = if a = c then 1 else 0 := fun a c => by
    rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hz),
      Matrix.mul_apply]
    rfl
  have hEadd : ∀ c x y, E c (x + y) = E c x + E c y := fun c x y => by
    simp only [E, map_add, add_mul, Finset.sum_add_distrib]
  have hEneg : ∀ c x, E c (-x) = -E c x := fun c x => by
    simp only [E, map_neg, neg_mul, Finset.sum_neg_distrib]
  have hEmul : ∀ c x y, E c (x * y) = η x * E c y + η y * E c x := fun c x y => by
    simp only [E, hLb, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hEL : ∀ c, ∀ r ∈ pSubring (K := F) k p, E c r = 0 := by
    intro c r hr
    unfold pSubring at hr
    induction hr using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨g, rfl⟩
      · simp only [E, hK, zero_mul, Finset.sum_const_zero]
      · simp only [E, hP, zero_mul, Finset.sum_const_zero]
    | zero => simp only [E, map_zero, zero_mul, Finset.sum_const_zero]
    | one => simp [E, coeff_one]
    | add x y _ _ hx hy => rw [hEadd, hx, hy, add_zero]
    | neg x _ hx => rw [hEneg, hx, neg_zero]
    | mul x y _ _ hx hy => rw [hEmul, hx, hy, mul_zero, mul_zero, add_zero]
  -- so `z` is `p`-independent over `k`
  have hind : IsPIndependent k p (Finset.univ.image z) := by
    rw [isPIndependent_iff]
    intro x hx hmem
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← IntermediateField.mem_toSubalgebra, adjoin_toSubalgebra_pSubring] at hmem
    suffices H : ∀ y ∈ Algebra.adjoin (pSubring (K := F) k p)
        (((Finset.univ.image z).erase (z c) : Finset F) : Set F), E c y = 0 by
      have h1 := H _ hmem
      rw [hE, if_pos rfl] at h1
      exact one_ne_zero h1
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨hxc, hx⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hE, if_neg fun h => hxc (congrArg z h)]
    | algebraMap r => exact hEL c r r.2
    | add x y _ _ hx hy => rw [hEadd, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [hEmul, hx, hy, mul_zero, mul_zero, add_zero]
  -- the `p`-degree bound `[F : k F^p] ≤ p^n`
  have hL : ∀ x ∈ Algebra.adjoin k (Set.range fun g : F => g ^ p ^ 1),
      x ∈ pSubring (K := F) k p := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [pow_one]
      exact pow_mem_pSubring g
    | algebraMap c => exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨d, bb, hd, hspan⟩ := hdeg 1
  have htop : Submodule.span (pSubring (K := F) k p) (Set.range bb) = ⊤ := by
    refine eq_top_iff.2 fun h _ => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := hspan h
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : ℓ i * bb i = (⟨ℓ i, hL _ (hℓ i)⟩ : pSubring (K := F) k p) • bb i := rfl
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite (pSubring (K := F) k p) F :=
    ⟨⟨Finset.univ.image bb, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩⟩
  have hFle : finrank (pSubring (K := F) k p) F ≤ p ^ n := by
    have h1 := finrank_range_le_card (R := pSubring (K := F) k p) bb
    rw [Set.finrank, htop, finrank_top, Fintype.card_fin] at h1
    rw [mul_one] at hd
    exact h1.trans hd
  -- so the `p`-monomials of `z` span `F`
  have hcard : (Finset.univ.image z).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfin := (isPIndependent_iff_finrank (k := k) _).1 hind
  rw [finrank_adjoin_eq, hcard, Set.finrank] at hfin
  refine ⟨hinj, hind, (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
    (by rw [hfin]; exact hFle))).ge⟩

/-- **An invertible linear part gives an absolute `p`-basis.** Over a perfect field `k`, if the
matrix of the coefficients of `X_b` in the `Φ(z_a)` has nonzero determinant, then `z` is a
`p`-basis of `F`. -/
theorem isAbsolutePBasis_of_det_ne_zero [Fact p.Prime] [CharP F p] [CharP P p] [PerfectField k]
    (hΦ : IsVirtualCoordinates p w η Φ) (hdeg : PDegreeLE k F p n) {z : Fin n → F}
    (hz : (Matrix.of fun a b => coeff (Finsupp.single b 1) (Φ (z a))).det ≠ 0) :
    IsAbsolutePBasis p z := by
  classical
  obtain ⟨hinj, hB⟩ := hΦ.isPBasis_image_of_det_ne_zero hdeg hz
  have h := (isAbsolutePBasis_iff_isPBasis p _).2
    ((isPBasis_bot_iff_of_perfectField (k := k) _).2 hB)
  let e : Fin n ≃ Finset.univ.image z := Equiv.ofBijective
    (fun a => ⟨z a, Finset.mem_image_of_mem z (Finset.mem_univ a)⟩)
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun x => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 x.2
      exact ⟨a, Subtype.ext ha⟩⟩
  have hze : ((↑) : Finset.univ.image z → F) ∘ e = z := funext fun _ => rfl
  rw [← hze]
  exact h.comp_equiv e

end IsVirtualCoordinates

end Model

end Singularity
