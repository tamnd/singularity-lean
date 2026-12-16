/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting
import Singularity.Monomialization.Chart.Refinement

/-!
# Toric adjunction

Proposition 13.2.3 of Volume 10 of the handbook, toric adjunction, parts (a) and (b). Let `C = (R_C; x; y; W)` be a monomial chart of `l` and `U ≠ 0` an element of `Ω` with `|U| < 1` and `rr(l(U)) = rr(l)`. Then `r ≥ 1`, and the kernel of `a ↦ |(U, x)^a|` on `ℤ × ℤ^r` is `ℤν` for a vector `ν` with `ν_0 > 0`. Since the kernel of a map to `ℝ` is saturated, `ν` is primitive. The element `ζ = (U, x)^ν` then has `|ζ| = 1`, and if also `s(l(U)) = s(l)`, its residue is algebraic over the residue field of `R_C`.

The proof follows Step 1 of the book. The orders of the `x_i` are linearly independent over `ℚ` by (C2), and there are `r = rr(l(U))` of them, so the order of `U` lies in their span over `ℚ`. Clearing denominators gives `N ord(U) = ∑_i γ_i ord(x_i)` with `N ≠ 0`. Two elements of the kernel with the same first coordinate are equal by (C2), and `ν` is the element of the kernel with the least positive first coordinate. Step 2: the residues of the `W` are algebraically independent and there are `s(l(U))` of them, so `ζ̄`, a residue of `l(U)`, is algebraic over them.

## Main definitions

* `adjMonomial C U a`: the Laurent monomial `(U, x)^a = U^{a_0} x^{a'}` for `a = (a_0, a')`.
* `adjOrder C U`: the additive map `a ↦ a_0 ord(U) + ∑_i a'_i ord(x_i)`, which is `a ↦ ord((U, x)^a)`.

## Main results

* `exists_zsmul_order_eq`: `N ord(U) = ∑_i γ_i ord(x_i)` for some `N ≠ 0` and `γ ∈ ℤ^r`, and `exists_zsmul_order_eq_of_mem` for `U` in any field `L ⊇ l` with `rr(L) = rr(l)`.
* `one_le_r_of_ratRank_eq`: `r ≥ 1`.
* `exists_ker_adjOrder`: Proposition 13.2.3(a), the kernel of `adjOrder C U` is `ℤν` with `ν_0 > 0`, and `exists_ker_adjOrder_of_zsmul_order_eq` from any relation `N ord(U) = ∑_i γ_i ord(x_i)` with `N ≠ 0`.
* `absVal_adjMonomial_eq_one_iff`: `|(U, x)^a| = 1` exactly when `a` lies in the kernel of `adjOrder C U`.
* `isAlgebraic_residue_adjMonomial`: Proposition 13.2.3(b), the residue of `ζ = (U, x)^ν` is algebraic over `k(W̄) ⊆ κ(R_C)`.
* `exists_adjBasis`: Step 3 of the proof of Proposition 13.2.3(c), a basis `ν, b_1, …, b_r` of `ℤ × ℤ^r` with `|(U, x)^{b_j}| < 1` in which a given finite set of positive exponents has coordinates at least `1` along the `b_j`, from the lattice statement `exists_basis_option_one_le_repr`.
* `adjMonomial_basis`: `(U, x)^a` factors along any basis of `ℤ × ℤ^r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {C : Chart k κ} {U : HahnSeries ℝ κ}

/-- The order of an integer power: `ord(U^n) = n ord(U)` for `U ≠ 0`. -/
theorem order_zpow (hU : U ≠ 0) (n : ℤ) : (U ^ n).order = n • U.order := by
  have hpow : ∀ m : ℕ, (U ^ m).order = m • U.order := fun m => HahnSeries.order_pow U m
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hpow, natCast_zsmul]
  · have h0 : U ^ m ≠ 0 := pow_ne_zero m hU
    have h := HahnSeries.order_mul h0 (inv_ne_zero h0)
    rw [mul_inv_cancel₀ h0, HahnSeries.order_one, hpow] at h
    rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]
    linarith

/-- The Laurent monomial `(U, x)^a = U^{a_0} x^{a'}` for `a = (a_0, a') ∈ ℤ × ℤ^r` (Proposition 13.2.3). -/
noncomputable def adjMonomial (C : Chart k κ) (U : HahnSeries ℝ κ) (a : ℤ × (Fin C.r → ℤ)) :
    HahnSeries ℝ κ :=
  U ^ a.1 * zMonomial C a.2

/-- The additive map `ω(a) = a_0 ord(U) + ∑_i a'_i ord(x_i)` on `ℤ × ℤ^r`, which is `ord((U, x)^a) = -log |(U, x)^a|` (`order_adjMonomial`), the map `ω` of the proof of Proposition 13.2.3. -/
noncomputable def adjOrder (C : Chart k κ) (U : HahnSeries ℝ κ) : ℤ × (Fin C.r → ℤ) →+ ℝ :=
  (zmultiplesHom ℝ U.order).coprod (zOrder C)

theorem adjOrder_apply (a : ℤ × (Fin C.r → ℤ)) : adjOrder C U a = a.1 • U.order + zOrder C a.2 :=
  rfl

theorem adjMonomial_ne_zero (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0) (a : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C U a ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hU) (zMonomial_ne_zero hz a.2)

theorem order_adjMonomial (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0) (a : ℤ × (Fin C.r → ℤ)) :
    (adjMonomial C U a).order = adjOrder C U a := by
  rw [adjMonomial, HahnSeries.order_mul (zpow_ne_zero _ hU) (zMonomial_ne_zero hz _),
    order_zMonomial hz, order_zpow hU, adjOrder_apply]

/-- `|(U, x)^a| = 1` exactly when `ω(a) = ord((U, x)^a) = 0`. -/
theorem absVal_adjMonomial_eq_one_iff (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0)
    (a : ℤ × (Fin C.r → ℤ)) : absVal (adjMonomial C U a) = 1 ↔ adjOrder C U a = 0 := by
  rw [absVal_of_ne_zero (adjMonomial_ne_zero hU hz a), Real.toNNReal_eq_one, Real.exp_eq_one_iff,
    order_adjMonomial hU hz, neg_eq_zero]

theorem adjMonomial_zero : adjMonomial C U 0 = 1 := by
  simp [adjMonomial, zMonomial_zero]

theorem adjMonomial_add (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0) (a a' : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C U (a + a') = adjMonomial C U a * adjMonomial C U a' := by
  simp only [adjMonomial, Prod.fst_add, Prod.snd_add, zpow_add₀ hU, zMonomial_add hz]
  ring

theorem adjMonomial_zsmul (n : ℤ) (a : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C U (n • a) = adjMonomial C U a ^ n := by
  simp only [adjMonomial, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zMonomial_zsmul, mul_zpow,
    zpow_mul']

theorem adjMonomial_sum (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0) {ι : Type*} (s : Finset ι)
    (a : ι → ℤ × (Fin C.r → ℤ)) :
    adjMonomial C U (∑ j ∈ s, a j) = ∏ j ∈ s, adjMonomial C U (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjMonomial_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, adjMonomial_add hU hz, ih]

/-- In a basis `B` of `ℤ × ℤ^r`, `(U, x)^a = ∏_o ((U, x)^{B_o})^{c_o}` with `c` the coordinates of `a`. -/
theorem adjMonomial_basis (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0) {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (ℤ × (Fin C.r → ℤ))) (a : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C U a = ∏ o, adjMonomial C U (B o) ^ B.repr a o := by
  conv_lhs => rw [← B.sum_repr a]
  rw [adjMonomial_sum hU hz]
  simp only [adjMonomial_zsmul]

variable {l : IntermediateField k (HahnSeries ℝ κ)}

/-- Proof of Proposition 13.2.3, Step 1, for any field `L ⊇ l` with `rr(L) = rr(l)`: every `U ≠ 0` of `L` has `N ord(U) = ∑_i γ_i ord(x_i)` for some integer `N ≠ 0` and some `γ ∈ ℤ^r`, so `|U|^N = |x^γ|`. -/
theorem exists_zsmul_order_eq_of_mem {L : IntermediateField k (HahnSeries ℝ κ)}
    (hC : IsMonomialChart l C) (hlL : l ≤ L) (hrr : ratRank L = ratRank l) (hUL : U ∈ L)
    (hU : U ≠ 0) : ∃ N : ℤ, N ≠ 0 ∧ ∃ γ : Fin C.r → ℤ, N • U.order = zOrder C γ := by
  set v : Fin C.r → ℝ := fun i => (C.z i).order
  have hv : LinearIndependent ℚ v :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hC.order_linearIndependent
  have hmem : U.order ∈ Submodule.span ℚ (Set.range v) := by
    by_contra h
    have hli := linearIndependent_option'.2 ⟨hv, h⟩
    have hle : Submodule.span ℚ
        (Set.range (fun o => Option.casesOn' o U.order v : Option (Fin C.r) → ℝ)) ≤
        Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := by
      refine Submodule.span_mono ?_
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact ⟨U, hUL, hU, rfl⟩
      | some i =>
        exact ⟨C.z i, hlL (hC.model.localRing_subset (hC.z_mem i)), hC.z_ne_zero i, rfl⟩
    have hrank := Submodule.rank_mono hle
    rw [rank_span hli, Cardinal.mk_range_eq _ hli.injective, Cardinal.mk_option,
      Cardinal.mk_fin] at hrank
    change _ ≤ ratRank L at hrank
    rw [hrr, ← hC.r_eq] at hrank
    have : C.r + 1 ≤ C.r := by exact_mod_cast hrank
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  obtain ⟨⟨b, hb⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ c
  choose m hm using fun i => RingHom.mem_rangeS.1 (hint i (Finset.mem_univ i))
  refine ⟨b, nonZeroDivisors.ne_zero hb, m, ?_⟩
  rw [← hc, Finset.smul_sum]
  simp only [zOrder, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hm i
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  rw [zsmul_eq_mul, Rat.smul_def, ← mul_assoc, ← Rat.cast_intCast (m i), h]
  push_cast
  rfl

/-- Proof of Proposition 13.2.3, Step 1: if `rr(l(U)) = rr(l)`, then `N ord(U) = ∑_i γ_i ord(x_i)` for some integer `N ≠ 0` and some `γ ∈ ℤ^r`, so `|U|^N = |x^γ|`. -/
theorem exists_zsmul_order_eq (hC : IsMonomialChart l C) (hU : U ≠ 0)
    (hrr : ratRank (adjoinOne l U) = ratRank l) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ γ : Fin C.r → ℤ, N • U.order = zOrder C γ :=
  exists_zsmul_order_eq_of_mem hC (fun _ hf => IntermediateField.subset_adjoin k _ (Or.inl hf)) hrr
    (IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)) hU

/-- Proposition 13.2.3, Step 1: if `|U| < 1` and `rr(l(U)) = rr(l)`, then the chart has at least one monomial coordinate. -/
theorem one_le_r_of_ratRank_eq (hC : IsMonomialChart l C) (hU : U ≠ 0) (hU1 : absVal U < 1)
    (hrr : ratRank (adjoinOne l U) = ratRank l) : 1 ≤ C.r := by
  obtain ⟨N, hN, γ, hγ⟩ := exists_zsmul_order_eq hC hU hrr
  by_contra h
  have : IsEmpty (Fin C.r) := by
    rw [show C.r = 0 by omega]
    infer_instance
  have h0 : zOrder C γ = 0 := by simp [zOrder]
  rw [h0, zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at hγ
  rcases hγ with hγ | hγ
  · exact hN hγ
  · rw [absVal_of_ne_zero hU, hγ] at hU1
    simp at hU1

/-- Proof of Proposition 13.2.3(a): if `N ord(U) = ∑_i γ_i ord(x_i)` for some integer `N ≠ 0`, then the kernel of `ω = adjOrder C U` on `ℤ × ℤ^r` is `ℤν` for a vector `ν` with `ν_0 > 0`. -/
theorem exists_ker_adjOrder_of_zsmul_order_eq (hC : IsMonomialChart l C) {N : ℤ} (hN : N ≠ 0)
    {γ : Fin C.r → ℤ} (hγ : N • U.order = zOrder C γ) :
    ∃ ν : ℤ × (Fin C.r → ℤ), 0 < ν.1 ∧ ∀ a, adjOrder C U a = 0 ↔ ∃ t : ℤ, a = t • ν := by
  classical
  have hinj := zOrder_injective hC.order_linearIndependent
  have huniq : ∀ a a' : ℤ × (Fin C.r → ℤ), adjOrder C U a = 0 → adjOrder C U a' = 0 →
      a.1 = a'.1 → a = a' := by
    intro a a' ha ha' h1
    rw [adjOrder_apply] at ha ha'
    rw [h1] at ha
    exact Prod.ext h1 (hinj (by linarith))
  have hker : adjOrder C U (N, -γ) = 0 := by
    rw [adjOrder_apply, map_neg, hγ, add_neg_cancel]
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ a, adjOrder C U a = 0 ∧ a.1 = n := by
    refine ⟨N.natAbs, Int.natAbs_pos.2 hN, ?_⟩
    rcases Int.natAbs_eq N with h | h
    · exact ⟨(N, -γ), hker, h⟩
    · exact ⟨-(N, -γ), by rw [map_neg, hker, neg_zero], by simp only [Prod.fst_neg]; omega⟩
  obtain ⟨hn0, ν, hν, hν1⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬(0 < m ∧ ∃ a, adjOrder C U a = 0 ∧ a.1 = m) :=
    fun m => Nat.find_min hex
  generalize Nat.find hex = n at hn0 hν1 hmin
  refine ⟨ν, by omega, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · have hn : (0 : ℤ) < n := by omega
    have hb : adjOrder C U (a - (a.1 / n) • ν) = 0 := by
      rw [map_sub, map_zsmul, ha, hν, smul_zero, sub_zero]
    have hb1 : (a - (a.1 / n) • ν).1 = a.1 % n := by
      rw [Prod.fst_sub, Prod.smul_fst, hν1, smul_eq_mul, Int.emod_def, mul_comm]
    have hr0 : a.1 % n = 0 := by
      by_contra hr
      have hpos : 0 < a.1 % n := lt_of_le_of_ne (Int.emod_nonneg _ hn.ne') (Ne.symm hr)
      have hlt : a.1 % n < n := Int.emod_lt_of_pos _ hn
      exact hmin (a.1 % n).toNat (by omega)
        ⟨by omega, a - (a.1 / n) • ν, hb, by rw [hb1]; omega⟩
    refine ⟨a.1 / n, sub_eq_zero.1 (huniq _ 0 hb (map_zero _) ?_)⟩
    rw [hb1, hr0]
    rfl
  · rintro ⟨t, rfl⟩
    rw [map_zsmul, hν, smul_zero]

/-- Proposition 13.2.3(a): if `|U| < 1` and `rr(l(U)) = rr(l)`, then the kernel of `a ↦ |(U, x)^a|`, that is of `ω = adjOrder C U`, on `ℤ × ℤ^r` is `ℤν` for a vector `ν` with `ν_0 > 0`. -/
theorem exists_ker_adjOrder (hC : IsMonomialChart l C) (hU : U ≠ 0)
    (hrr : ratRank (adjoinOne l U) = ratRank l) :
    ∃ ν : ℤ × (Fin C.r → ℤ), 0 < ν.1 ∧ ∀ a, adjOrder C U a = 0 ↔ ∃ t : ℤ, a = t • ν := by
  obtain ⟨N, hN, γ, hγ⟩ := exists_zsmul_order_eq hC hU hrr
  exact exists_ker_adjOrder_of_zsmul_order_eq hC hN hγ

/-- The monomial `(U, x)^a` lies in `l(U)`. -/
theorem adjMonomial_mem (hC : IsMonomialChart l C) (a : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C U a ∈ adjoinOne l U := by
  have hl : ∀ f ∈ l, f ∈ adjoinOne l U := fun f hf => IntermediateField.subset_adjoin k _ (Or.inl hf)
  have hU : U ∈ adjoinOne l U := IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)
  refine mul_mem (zpow_mem hU _) ?_
  exact prod_mem fun i _ => zpow_mem (hl _ (hC.model.localRing_subset (hC.z_mem i))) _

/-- Proposition 13.2.3(b): if `s(l(U)) = s(l)` and `|(U, x)^ν| = 1`, then the residue of `ζ = (U, x)^ν` is algebraic over `k(W̄)`, so over the residue field `κ(R_C)`. The residues `W̄` of the residue coordinates are algebraically independent, there are `s = s(l(U))` of them, and they lie in the residue field of `l(U)`, like `ζ̄`. -/
theorem isAlgebraic_residue_adjMonomial (hC : IsMonomialChart l C)
    (hs : residueTrdeg (adjoinOne l U) = residueTrdeg l) {ν : ℤ × (Fin C.r → ℤ)}
    (hζ : absVal (adjMonomial C U ν) = 1) :
    IsAlgebraic (Algebra.adjoin k (Set.range fun j => residue (C.w j)))
      (residue (adjMonomial C U ν)) := by
  set K := IntermediateField.adjoin k (residueSet (adjoinOne l U))
  have hmem : ∀ f ∈ adjoinOne l U, absVal f ≤ 1 → residue f ∈ K := fun f hf h1 =>
    IntermediateField.subset_adjoin k _ ⟨f, ⟨hf, h1⟩, rfl⟩
  have hw : ∀ j, residue (C.w j) ∈ K := fun j =>
    hmem _ (IntermediateField.subset_adjoin k _ (Or.inl (hC.model.localRing_subset (hC.w_mem j))))
      (hC.model.absVal_le_one (hC.w_mem j))
  have hz : residue (adjMonomial C U ν) ∈ K := hmem _ (adjMonomial_mem hC ν) hζ.le
  by_contra h
  have hind := (hC.residue_algebraicIndependent.option_iff_transcendental _).2 h
  let x : Option (Fin C.s) → K := fun o => o.elim ⟨_, hz⟩ fun j => ⟨_, hw j⟩
  have hx : AlgebraicIndependent k x := by
    refine AlgebraicIndependent.of_comp K.val ?_
    convert hind using 1
    funext o
    cases o <;> rfl
  have hle := hx.lift_cardinalMk_le_trdeg
  change _ ≤ lift (residueTrdeg (adjoinOne l U)) at hle
  rw [hs, ← hC.s_eq, Cardinal.mk_option, Cardinal.mk_fin] at hle
  simp at hle

/-- Proof of Proposition 13.2.3, Step 3, on the lattice: let `Λ` be a free abelian group of finite rank, `ω : Λ → ℝ` a homomorphism with kernel `ℤν` for some `ν ≠ 0`, and `S ⊆ Λ` a finite set with `ω > 0` on `S`. Then there is a basis `ν, b_1, …, b_m` of `Λ` with `ω(b_j) > 0` in which every `a ∈ S` has coordinates at least `1` along the `b_j`. It comes from Proposition 13.2.2(a) on `Λ / ℤν`, where `ω` is injective, by lifting the basis. -/
theorem exists_basis_option_one_le_repr {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (ω : Λ →+ ℝ) {ν : Λ} (hν : ν ≠ 0)
    (hker : ∀ a, ω a = 0 ↔ ∃ t : ℤ, a = t • ν) (S : Finset Λ) (hS : ∀ a ∈ S, 0 < ω a) :
    ∃ (m : ℕ) (B : Module.Basis (Option (Fin m)) ℤ Λ), B none = ν ∧
      (∀ j, 0 < ω (B (some j))) ∧ ∀ a ∈ S, ∀ j, 1 ≤ B.repr a (some j) := by
  classical
  let N : Submodule ℤ Λ := Submodule.span ℤ {ν}
  have hN : N = LinearMap.ker ω.toIntLinearMap := by
    ext a
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, hker]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
  let f : (Λ ⧸ N) →ₗ[ℤ] ℝ := N.liftQ ω.toIntLinearMap hN.le
  have hf : Function.Injective f := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ hN)
  have hfa : ∀ a, f (N.mkQ a) = ω a := fun a => rfl
  have : Module.IsTorsionFree ℤ (Λ ⧸ N) := hf.moduleIsTorsionFree _ fun c x => f.map_smul c x
  obtain ⟨b, hbpos, hbS⟩ := exists_basis_one_le_repr f.toAddMonoidHom hf (S.image N.mkQ) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (hfa a).symm ▸ hS a ha)
  choose c hc using fun j => N.mkQ_surjective (b j)
  let v : Option (Fin (Module.finrank ℤ (Λ ⧸ N))) → Λ := fun o => o.elim ν c
  have hπν : N.mkQ ν = 0 :=
    (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self ν)
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hπ := congrArg N.mkQ hg
    rw [map_sum, Fintype.sum_option, map_zero] at hπ
    simp only [v, Option.elim, LinearMap.map_smul, hπν, smul_zero, zero_add, hc] at hπ
    have hsome : ∀ j, g (some j) = 0 :=
      Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => g (some j)) hπ
    rw [Fintype.sum_option] at hg
    simp only [v, Option.elim, hsome, zero_smul, Finset.sum_const_zero, add_zero] at hg
    intro o
    cases o with
    | none => exact (smul_eq_zero.1 hg).resolve_right hν
    | some j => exact hsome j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro a -
    have h1 : a - ∑ j, b.repr (N.mkQ a) j • c j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply, map_sub, map_sum]
      simp only [LinearMap.map_smul, hc]
      rw [b.sum_repr, sub_self]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
    have ha : a = t • v none + ∑ j, b.repr (N.mkQ a) j • v (some j) := by
      show a = t • ν + ∑ j, b.repr (N.mkQ a) j • c j
      rw [ht, sub_add_cancel]
    rw [ha]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some j, rfl⟩))
  let B := Module.Basis.mk hli hsp
  have hB : ∀ o, B o = v o := fun o => Module.Basis.mk_apply hli hsp o
  have hrepr : ∀ a j, B.repr a (some j) = b.repr (N.mkQ a) j := by
    intro a j
    have h : N.mkQ a = b.equivFun.symm fun j => B.repr a (some j) := by
      conv_lhs => rw [← B.sum_repr a]
      rw [map_sum, Fintype.sum_option, b.equivFun_symm_apply]
      simp only [hB, v, Option.elim, LinearMap.map_smul, hπν, smul_zero, zero_add, hc]
    rw [← b.equivFun_apply, h, LinearEquiv.apply_symm_apply]
  refine ⟨_, B, hB none, fun j => ?_, fun a ha j => ?_⟩
  · rw [hB, ← hfa]
    show 0 < f (N.mkQ (c j))
    rw [hc]
    exact hbpos j
  · rw [hrepr]
    exact hbS _ (Finset.mem_image_of_mem _ ha) j

/-- Proof of Proposition 13.2.3, Step 3: if the kernel of `ω = adjOrder C U` is `ℤν` with `ν ≠ 0`, and `S ⊆ ℤ × ℤ^r` is a finite set with `ω > 0` on `S`, then `ℤ × ℤ^r` has a basis `ν, b_1, …, b_r` with `|(U, x)^{b_j}| < 1` in which every `a ∈ S` has coordinates at least `1` along the `b_j`. With `x'_j = (U, x)^{b_j}` and `ζ = (U, x)^ν`, each `(U, x)^a` is `x'^α ζ^β` (`adjMonomial_basis`). -/
theorem exists_adjBasis {ν : ℤ × (Fin C.r → ℤ)} (hν : ν ≠ 0)
    (hker : ∀ a, adjOrder C U a = 0 ↔ ∃ t : ℤ, a = t • ν) (S : Finset (ℤ × (Fin C.r → ℤ)))
    (hS : ∀ a ∈ S, 0 < adjOrder C U a) :
    ∃ B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ)), B none = ν ∧
      (∀ j, 0 < adjOrder C U (B (some j))) ∧ ∀ a ∈ S, ∀ j, 1 ≤ B.repr a (some j) := by
  obtain ⟨m, B, h1, h2, h3⟩ := exists_basis_option_one_le_repr (adjOrder C U) hν hker S hS
  have hm : m = C.r := by
    have h := Module.finrank_eq_card_basis B
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Fintype.card_option,
      Fintype.card_fin] at h
    omega
  subst hm
  exact ⟨B, h1, h2, h3⟩

end Singularity.Monomialization
