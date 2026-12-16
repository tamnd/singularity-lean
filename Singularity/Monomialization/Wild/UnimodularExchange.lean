/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Outside
import Singularity.Monomialization.Wild.UnimodularExchangeOut

/-!
# The unimodular exchange

The exchange of the outside case of Section 16.5 of Volume 10 of the handbook, in unimodular form, for any number `r` of monomial coordinates. Let `S` be a monomial chart of `l` with monomial coordinates `z_1, …, z_r`, and let `u ≠ 0` with `|u| < 1` and `|u|^n ∈ |l^×|` for some `n > 0`. Then the kernel of `a ↦ |(u, z)^a|` on `ℤ × ℤ^r` is `ℤ(e, -g)` with `e > 0`, and `ℤ × ℤ^r` has a basis `(e, -g), b_1, …, b_r` with these properties:

* the unit monomial `ζ = u^e z^{-g}` has `|ζ| = 1`, and the new variables `w_j = (u, z)^{b_j}` have `|w_j| < 1`;
* the coordinates of `u` and of each `z_i` in the basis are all `≥ 0`, and those along the `b_j` are all `≥ 1`.

So `u = ζ^{c_0} w^{α}` and `z_i = ζ^{c_i} w^{α_i}` with exponents `≥ 0` (`adjMonomial_basis`). The matrix of the change of variables is unimodular, since it comes from a basis. This is item O6x of the plan for Statement M. It replaces the single index exchange `x' = u^A x_m^B` of `OneVariable/Outside.lean` and `Wild/ToricUnit.lean`. That exchange needs some `g_m` prime to `e`, which holds in an adapted chart (`exists_unitMonomial`) but not in general, and even then it can fail the sign conditions above, for example for `e = 2` and `g = (1, 1, -1)`. It discharges the input `IsUnimodularExchange` of `Wild/UnimodularExchangeOut.lean` (`exists_isUnimodularExchange`).

The proof is lattice theory. The value `|u|^n` is `|f|` for some `f ∈ l`, and the orders of the `z_i` span the orders of `l` over `ℚ`, so `N ord(u) ∈ ∑_i ℤ ord(z_i)` for some `N ≠ 0` (`exists_zsmul_order_eq_of_mem`). Proposition 13.2.3(a) then gives the kernel (`exists_ker_adjOrder_of_zsmul_order_eq`). The Perron-Zariski lattice basis of Proposition 13.2.2(a) on the quotient by the kernel (`exists_adjBasis`) gives the `b_j`, with the coordinates of `u` and the `z_i` along them at least `1`. Replacing each `b_j` by `b_j - t(e, -g)` for a large `t` keeps the values and these coordinates, and it makes the coordinates along `(e, -g)` nonnegative (`exists_basis_shift`).

## Main results

* `exists_basis_shift`: the basis `ν, b_j - tν` from a basis `ν, b_j`, with its coordinates.
* `exists_ker_adjOrder_of_pow_mem_valueSet`: the kernel of `adjOrder S u` is `ℤν` with `ν_0 > 0` when `|u|^n ∈ |l^×|` for some `n > 0`.
* `exists_unimodularExchange`: item O6x, the unimodular exchange.
* `exists_isUnimodularExchange`: the same in the form `IsUnimodularExchange` of `Wild/UnimodularExchangeOut.lean`, the input O6x of the charts up and down of the outside case.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {l : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {u : HahnSeries ℝ κ}

/-- The basis `ν, b_1 - tν, …, b_m - tν` from a basis `ν, b_1, …, b_m`: the coordinates along the `b_j - tν` are those along the `b_j`, and the coordinate along `ν` gains `t ∑_j α_j`. -/
theorem exists_basis_shift {Λ : Type*} [AddCommGroup Λ] {ι : Type*} [Fintype ι]
    (B : Module.Basis (Option ι) ℤ Λ) (t : ℤ) :
    ∃ B' : Module.Basis (Option ι) ℤ Λ, (∀ a j, B'.repr a (some j) = B.repr a (some j)) ∧
      ∀ a, B'.repr a none = B.repr a none + t * ∑ j, B.repr a (some j) := by
  classical
  let s : (Option ι → ℤ) →ₗ[ℤ] ℤ := ∑ j, LinearMap.proj (some j)
  have hs : ∀ c, s c = ∑ j, c (some j) := fun c => by simp [s]
  have hs1 : s (Pi.single none 1) = 0 := by simp [hs]
  let f : (Option ι → ℤ) →ₗ[ℤ] (Option ι → ℤ) := LinearMap.id + (t • s).smulRight (Pi.single none 1)
  let g : (Option ι → ℤ) →ₗ[ℤ] (Option ι → ℤ) := LinearMap.id - (t • s).smulRight (Pi.single none 1)
  have hf : ∀ c, f c = c + (t * s c) • Pi.single none 1 := fun c => by simp [f]
  have hg : ∀ c, g c = c - (t * s c) • Pi.single none 1 := fun c => by simp [g]
  have hsf : ∀ c, s (c + (t * s c) • Pi.single none 1) = s c := fun c => by
    rw [map_add, map_smul, hs1, smul_zero, add_zero]
  have hsg : ∀ c, s (c - (t * s c) • Pi.single none 1) = s c := fun c => by
    rw [map_sub, map_smul, hs1, smul_zero, sub_zero]
  let φ : (Option ι → ℤ) ≃ₗ[ℤ] (Option ι → ℤ) := LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hf, hg, hsg, sub_add_cancel])
    (LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hf, hg, hsf, add_sub_cancel_right])
  let B' := Module.Basis.ofEquivFun (B.equivFun.trans φ)
  have hB' : ∀ a o, B'.repr a o = B.repr a o + (t * ∑ j, B.repr a (some j)) * (Pi.single none (1 : ℤ) : Option ι → ℤ) o := by
    intro a o
    have hE : B'.equivFun = B.equivFun.trans φ := Module.Basis.equivFun_ofEquivFun _
    rw [← Module.Basis.equivFun_apply, hE]
    simp only [LinearEquiv.trans_apply, φ, LinearEquiv.coe_ofLinearMap, hf, hs, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
  refine ⟨B', fun a j => ?_, fun a => ?_⟩
  · rw [hB', Pi.single_eq_of_ne (Option.some_ne_none j), mul_zero, add_zero]
  · rw [hB', Pi.single_eq_same, mul_one]

/-- If `|u|^n` is the value of an element of `l` for some `n > 0`, then the kernel of `a ↦ |(u, z)^a|`, that is of `adjOrder C u`, on `ℤ × ℤ^r` is `ℤν` for a vector `ν` with `ν_0 > 0` (Proposition 13.2.3(a)). -/
theorem exists_ker_adjOrder_of_pow_mem_valueSet (hC : IsMonomialChart l C) (hu0 : u ≠ 0)
    (hval : ∃ n : ℕ, 0 < n ∧ absVal u ^ n ∈ valueSet l) :
    ∃ ν : ℤ × (Fin C.r → ℤ), 0 < ν.1 ∧ ∀ a, adjOrder C u a = 0 ↔ ∃ t : ℤ, a = t • ν := by
  obtain ⟨n, hn, f, hf, hf0, hfu⟩ := hval
  obtain ⟨N, hN, γ, hγ⟩ := exists_zsmul_order_eq_of_mem hC le_rfl rfl hf hf0
  have hord : f.order = (n : ℤ) • u.order := by
    rw [← map_pow] at hfu
    rw [order_eq_of_absVal_eq hf0 (pow_ne_zero n hu0) hfu, HahnSeries.order_pow, natCast_zsmul]
  refine exists_ker_adjOrder_of_zsmul_order_eq hC (N := N * n)
    (mul_ne_zero hN (by exact_mod_cast hn.ne')) (γ := γ) ?_
  rw [mul_smul, ← hord, hγ]

/-- An element `x ≠ 0` has `|x| < 1` exactly when `ord(x) > 0`. -/
theorem absVal_lt_one_iff_order_pos {x : HahnSeries ℝ κ} (hx : x ≠ 0) :
    absVal x < 1 ↔ 0 < x.order := by
  rw [absVal_of_ne_zero hx, Real.toNNReal_lt_one, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]

/-- Item O6x of the plan for Statement M, the unimodular exchange of the outside case. Let `C` be a monomial chart of `l` with monomial coordinates `z_1, …, z_r`, and let `u ≠ 0` with `|u| < 1` and `|u|^n ∈ |l^×|` for some `n > 0`. Then there are `e > 0`, `g ∈ ℤ^r` and a basis `B` of `ℤ × ℤ^r` with `B none = (e, -g)` such that:

* `|u^m z^α| = 1` exactly for the multiples of `(e, -g)`, so `(e, -g)` is primitive and `e` is the least `n > 0` with `|u|^n ∈ |z|^{ℤ^r}`;
* the new variables `w_j = (u, z)^{B_j}` have `|w_j| < 1`, and the unit monomial `ζ = u^e z^{-g}` has `|ζ| = 1`;
* the coordinates of `u = (u, z)^{(1, 0)}` and of `z_i = (u, z)^{(0, δ_i)}` in `B` are all `≥ 0`, and those along the `w_j` are all `≥ 1`.

By `adjMonomial_basis`, `u` and each `z_i` are then monomials in `ζ` and the `w_j` with exponents `≥ 0`. The basis comes from the Perron-Zariski lattice basis (`exists_adjBasis`), not from a sequence of blow-ups. -/
theorem exists_unimodularExchange (hC : IsMonomialChart l C) (hu0 : u ≠ 0) (hu1 : absVal u < 1)
    (hval : ∃ n : ℕ, 0 < n ∧ absVal u ^ n ∈ valueSet l) :
    ∃ (e : ℕ) (g : Fin C.r → ℤ) (B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))),
      0 < e ∧ B none = ((e : ℤ), -g) ∧
      (∀ a, absVal (adjMonomial C u a) = 1 ↔ ∃ t : ℤ, a = t • ((e : ℤ), -g)) ∧
      (∀ j, absVal (adjMonomial C u (B (some j))) < 1) ∧
      (∀ o, 0 ≤ B.repr (1, 0) o) ∧ (∀ i o, 0 ≤ B.repr (0, Pi.single i 1) o) ∧
      (∀ j, 1 ≤ B.repr (1, 0) (some j)) ∧ (∀ i j, 1 ≤ B.repr (0, Pi.single i 1) (some j)) := by
  classical
  have hz := hC.z_ne_zero
  obtain ⟨ν, hν0, hker⟩ := exists_ker_adjOrder_of_pow_mem_valueSet hC hu0 hval
  have hν : ν ≠ 0 := fun h => by simp [h] at hν0
  let T : Finset (ℤ × (Fin C.r → ℤ)) :=
    insert (1, 0) (Finset.univ.image fun i => ((0 : ℤ), (Pi.single i 1 : Fin C.r → ℤ)))
  have hT : ∀ a ∈ T, 0 < adjOrder C u a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [adjOrder_apply, one_smul, map_zero, add_zero]
      exact (absVal_lt_one_iff_order_pos hu0).1 hu1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      rw [adjOrder_apply, zero_smul, zero_add, ← order_zMonomial hz]
      refine (absVal_lt_one_iff_order_pos (zMonomial_ne_zero hz _)).1 ?_
      simpa [zMonomial, Pi.single_apply] using hC.absVal_z_lt_one i
  obtain ⟨B, hBν, hBpos, hBT⟩ := exists_adjBasis hν hker T hT
  -- the value of `a` is read off its coordinates along the `b_j`, since `ν` lies in the kernel
  have hω : ∀ a, adjOrder C u a = ∑ j, B.repr a (some j) • adjOrder C u (B (some j)) := by
    intro a
    conv_lhs => rw [← B.sum_repr a]
    rw [map_sum, Fintype.sum_option, map_zsmul, hBν, (hker ν).2 ⟨1, (one_smul ℤ ν).symm⟩,
      smul_zero, zero_add]
    simp only [map_zsmul]
  have hsum : ∀ a ∈ T, 1 ≤ ∑ j, B.repr a (some j) := by
    intro a ha
    rcases isEmpty_or_nonempty (Fin C.r) with hr | ⟨⟨j⟩⟩
    · have h := hT a ha
      rw [hω, Finset.univ_eq_empty, Finset.sum_empty] at h
      exact absurd h (lt_irrefl 0)
    · exact (hBT a ha j).trans (Finset.single_le_sum (fun j _ => (zero_le_one.trans (hBT a ha j)))
        (Finset.mem_univ j))
  let t : ℤ := ∑ a ∈ T, |B.repr a none|
  obtain ⟨B', hB'some, hB'none⟩ := exists_basis_shift B t
  have hB'T : ∀ a ∈ T, 0 ≤ B'.repr a none := by
    intro a ha
    have ht : |B.repr a none| ≤ t :=
      Finset.single_le_sum (f := fun a => |B.repr a none|) (fun _ _ => abs_nonneg _) ha
    have h1 : t ≤ t * ∑ j, B.repr a (some j) :=
      le_mul_of_one_le_right ((abs_nonneg _).trans ht) (hsum a ha)
    rw [hB'none]
    linarith [neg_abs_le (B.repr a none)]
  have hB'ν : B' none = ν := by
    refine B'.repr.injective (Finsupp.ext fun o => ?_)
    rw [B'.repr_self]
    cases o with
    | none => rw [hB'none, ← hBν, B.repr_self]; simp
    | some j => rw [hB'some, ← hBν, B.repr_self]
  have hB'pos : ∀ j, 0 < adjOrder C u (B' (some j)) := by
    intro j
    rw [hω]
    simp only [← hB'some, B'.repr_self]
    simpa [Finsupp.single_apply] using hBpos j
  have hu1T : ((1 : ℤ), (0 : Fin C.r → ℤ)) ∈ T := Finset.mem_insert_self _ _
  have hzT : ∀ i, ((0 : ℤ), (Pi.single i 1 : Fin C.r → ℤ)) ∈ T := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hν' : ν = ((ν.1.toNat : ℤ), -(-ν.2)) := by
    rw [Int.toNat_of_nonneg hν0.le, neg_neg]
  refine ⟨ν.1.toNat, -ν.2, B', by omega, hB'ν.trans hν', fun a => ?_, fun j => ?_,
    fun o => ?_, fun i o => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [absVal_adjMonomial_eq_one_iff hu0 hz, hker, ← hν']
  · rw [absVal_lt_one_iff_order_pos (adjMonomial_ne_zero hu0 hz _), order_adjMonomial hu0 hz]
    exact hB'pos j
  · cases o with
    | none => exact hB'T _ hu1T
    | some j => rw [hB'some]; exact zero_le_one.trans (hBT _ hu1T j)
  · cases o with
    | none => exact hB'T _ (hzT i)
    | some j => rw [hB'some]; exact zero_le_one.trans (hBT _ (hzT i) j)
  · rw [hB'some]; exact hBT _ hu1T j
  · rw [hB'some]; exact hBT _ (hzT i) j

/-- Item O6x of the plan for Statement M in the form used by the charts up and down of the outside case (`Wild/ChartsUpDownOut.lean`): under the hypotheses of `exists_unimodularExchange`, there is a unimodular exchange `IsUnimodularExchange C u e g B`, with `e > 0` and with `|u^m z^α| = 1` exactly for the multiples of `(e, -g)`. -/
theorem exists_isUnimodularExchange (hC : IsMonomialChart l C) (hu0 : u ≠ 0)
    (hu1 : absVal u < 1) (hval : ∃ n : ℕ, 0 < n ∧ absVal u ^ n ∈ valueSet l) :
    ∃ (e : ℕ) (g : Fin C.r → ℤ) (B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))),
      0 < e ∧ IsUnimodularExchange C u e g B ∧
      ∀ a, absVal (adjMonomial C u a) = 1 ↔ ∃ t : ℤ, a = t • ((e : ℤ), -g) := by
  obtain ⟨e, g, B, he, hB, hker, hlt, hu, hz, -, -⟩ := exists_unimodularExchange hC hu0 hu1 hval
  exact ⟨e, g, B, he, ⟨hB, (hker _).2 ⟨1, (one_smul ℤ _).symm⟩, hlt, fun j => hu (some j),
    fun i j => hz i (some j)⟩, hker⟩

end Singularity.Monomialization
