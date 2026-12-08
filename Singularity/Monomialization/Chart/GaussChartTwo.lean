/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.AdjunctionCentre
import Singularity.Monomialization.Chart.GaussChart
import Singularity.Monomialization.Valuation.Henselization

/-!
# Gauss extensions in Case 2

Proposition 13.2.4 of Volume 10 of the handbook (Gauss extensions), the chart of `F(a)` in Case 2. Let `S = (R_S; x; y; W)` be a monomial chart of `F` and `a ≠ 0` a Gauss element over `F` of radius `|a|`, with `rr(F(a)) = rr(F)` and `s(F(a)) = s(F) + 1`. The kernel of `ω(n, γ) = ord(a^n x^γ)` on `ℤ × ℤ^r` is `ℤν` with `ν_0 > 0` (`exists_ker_adjOrder`), and `ζ = (a, x)^ν` has absolute value `1`. Let `ν, b_1, …, b_r` be a basis of `ℤ × ℤ^r` with `|x'_j| < 1` for `x'_j = (a, x)^{b_j}`, in which each `x_i` and `a` have nonnegative coordinates along the `b_j`, and the `x_i` positive ones (`exists_adjBasis`). The chart `gaussChartTwo S a B` is `(R'; x'; y; W, ζ)`, where `R'` is the local ring at its centre of the model `B[x', ζ, ζ^{-1}]` for the model `B` of `S`. It has the model of the chart of toric adjunction `adjChart S a B 0 W` of Proposition 13.2.3, but `ζ` is a residue coordinate instead of a factor of a non-monomial one.

Steps 5 and 6 of the book: this is a monomial chart of `F(a)` (`isMonomialChart_gaussChartTwo`).

* (C1): an element of the model is, up to a power of `ζ`, congruent modulo `(x', y)` to a polynomial `ψ(ζ)` over `R_S` (`exists_isInCoordIdeal_adjChart_sub_aeval`). If `|ψ(ζ)| < 1`, then all coefficients of `ψ` have absolute value less than `1` by the Gauss property (`absVal_coeff_lt_one_of_isGaussTuple`), so they lie in `(x, y) ⊆ (x', y)`. This is the case `h = 0` of `adjChart_maximalIdeal`.
* (C2): the orders of the `x'_j` are independent because the kernel of `ω` is `ℤν` (`linearIndependent_order_adjChart`), and `r = rr(F) = rr(F(a))`.
* (C3): `ζ̄` is transcendental over `κ_F` (`transcendental_residue_of_isGaussTuple`), so `W̄, ζ̄` are algebraically independent; there are `s(F) + 1 = s(F(a))` of them; and the residue of every element of `R'` is a rational function of `ζ̄` with coefficients residues of `R_S`, separable algebraic over `k(W̄)`, so it is separable algebraic over `k(W̄, ζ̄)` (`isSeparable_residue_gaussChartTwo`).
* (C4): `trdeg_k F(a) = trdeg_k F + 1`.

## Main definitions

* `gaussChartTwo S a B`: the chart `(R'; x'; y; W, ζ)` of `F(a)` in Case 2.

## Main results

* `absVal_coeff_lt_one_of_isGaussTuple`: for `ζ = g₀ a^N` of absolute value `1`, `|ψ(ζ)| < 1` forces every coefficient of `ψ` to have absolute value less than `1`.
* `isInCoordIdeal_gaussChartTwo_of_absVal_lt_one`: (C1) for `gaussChartTwo S a B`.
* `isSeparable_residue_gaussChartTwo`: (C3) for `gaussChartTwo S a B`, separability of the residue field.
* `isMonomialChart_gaussChartTwo`: in Case 2, `(R'; x'; y; W, ζ)` is a monomial chart of `F(a)`.
* `isMonomial_gaussChartTwo`, `isMonomial_self_gaussChartTwo`: monomials of `S` and `a` are monomials of `gaussChartTwo S a B`.
* `hasMonomialDenominators_gaussChartTwo`: Step 8 in Case 2, `gaussChartTwo S a B` has monomial denominators over `A_F[a]`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The chart `(R'; x'; y; W, ζ)` of `F(a)` in Case 2 of Proposition 13.2.4, for a chart `S = (R_S; x; y; W)` of `F` and a basis `B` of `ℤ × ℤ^r`, with `ζ = (a, x)^{B none}` and `x'_j = (a, x)^{B (some j)}`. Its model is `B[x', ζ, ζ^{-1}]` for the model `B` of `S`, the model of `adjChart S a B 0 W`, and `ζ` is its first residue coordinate. -/
noncomputable def gaussChartTwo (S : Chart k κ) (a : HahnSeries ℝ κ)
    (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) : Chart k κ where
  model := (adjChart S a B 0 S.w).model
  r := S.r
  c := S.c
  s := S.s + 1
  z j := adjMonomial S a (B (some j))
  y := S.y
  w := Fin.cons (α := fun _ => HahnSeries ℝ κ) (adjMonomial S a (B none)) S.w

variable {S : Chart k κ} {a : HahnSeries ℝ κ}
  {B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))}

/-- An element of the ideal `(x', θ, y)` of the chart of toric adjunction with `θ = 0` lies in the ideal `(x', y)` of `gaussChartTwo S a B`, which has the same ring. -/
theorem isInCoordIdeal_gaussChartTwo_of_adjChart {θ : HahnSeries ℝ κ} (hθ : θ = 0)
    {w' : Fin S.s → HahnSeries ℝ κ} {f : HahnSeries ℝ κ}
    (hf : IsInCoordIdeal (adjChart S a B θ w') f) : IsInCoordIdeal (gaussChartTwo S a B) f := by
  obtain ⟨g, h, hg, hh, hf⟩ := hf
  refine ⟨g, fun j => h j.succ, hg, fun j => hh j.succ, ?_⟩
  have h' : ∑ j : Fin (S.c + 1), h j * Fin.cons (α := fun _ => HahnSeries ℝ κ) θ S.y j =
      ∑ j : Fin S.c, h j.succ * S.y j := by
    rw [Fin.sum_univ_succ, Fin.cons_zero, hθ, mul_zero, zero_add]
    simp only [Fin.cons_succ]
  rw [hf]
  exact congrArg (fun x => ∑ i, g i * adjMonomial S a (B (some i)) + x) h'

variable {F : IntermediateField k (HahnSeries ℝ κ)}

/-- Proposition 13.2.4 of Volume 10, Step 5 in Case 2: let `a` be a Gauss element over `F` and `ζ = g₀ a^N` with `g₀ ∈ F`, `N > 0` and `|ζ| = 1`. If `ψ` is a polynomial over a subalgebra `R ⊆ F` with `|ψ(ζ)| < 1`, then every coefficient of `ψ` has absolute value less than `1`: by the Gauss property `|ψ(ζ)| = max_i |ψ_i g₀^i| |a|^{iN} = max_i |ψ_i|`. So `ζ̄` is transcendental over the residues of `R`. -/
theorem absVal_coeff_lt_one_of_isGaussTuple
    (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
    {R : Subalgebra k (HahnSeries ℝ κ)} (hR : ∀ f ∈ R, f ∈ F) {g₀ : HahnSeries ℝ κ}
    (hg₀ : g₀ ∈ F) {N : ℕ} (hN : 0 < N) (hζ : absVal (g₀ * a ^ N) = 1) {ψ : Polynomial R}
    (hψ : absVal (aeval (g₀ * a ^ N) ψ) < 1) (i : ℕ) :
    absVal (ψ.coeff i : HahnSeries ℝ κ) < 1 := by
  classical
  by_contra hi
  rw [not_lt] at hi
  have hi0 : ψ.coeff i ≠ 0 := fun h => by simp [h] at hi
  have hid : i < ψ.natDegree + 1 := Nat.lt_succ_of_le (le_natDegree_of_ne_zero hi0)
  let c : ℕ → F := fun j => ⟨ψ.coeff j, hR _ (ψ.coeff j).2⟩ * ⟨g₀, hg₀⟩ ^ j
  let q : F[X] := ∑ j ∈ Finset.range (ψ.natDegree + 1), monomial j (c j)
  have hqa : aeval a (expand F N q) = aeval (g₀ * a ^ N) ψ := by
    rw [expand_aeval, map_sum, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial, IntermediateField.algebraMap_apply, Subalgebra.smul_def, smul_eq_mul]
    simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, mul_pow, ← pow_mul]
    ring
  have hqi : q.coeff i = c i := by
    simp [q, coeff_monomial, hid]
  have hle := absVal_coeff_mul_le_of_isGaussTuple hG (expand F N q) (i * N)
  rw [coeff_expand_mul hN, hqa, hqi] at hle
  have hci : absVal ((c i : F) : HahnSeries ℝ κ) * absVal a ^ (i * N) =
      absVal (ψ.coeff i : HahnSeries ℝ κ) := by
    rw [show ((c i : F) : HahnSeries ℝ κ) = ψ.coeff i * g₀ ^ i from rfl, map_mul, map_pow,
      mul_assoc, mul_comm i N, pow_mul, ← mul_pow, ← map_pow, ← map_mul, hζ, one_pow, mul_one]
  rw [hci] at hle
  exact absurd (hle.trans_lt hψ) (not_lt.2 hi)

section Chart

variable (hS : IsMonomialChart F S) (ha : a ≠ 0)
  (hx' : ∀ j, absVal (adjMonomial S a (B (some j))) < 1)
  (hζ : absVal (adjMonomial S a (B none)) = 1)
include hS ha hx' hζ

omit ha in
/-- The model `B[x', ζ, ζ^{-1}]` of `gaussChartTwo S a B` has absolute values at most `1`. -/
theorem absVal_le_one_gaussChartTwo {b : HahnSeries ℝ κ} (hb : b ∈ (gaussChartTwo S a B).model) :
    absVal b ≤ 1 :=
  absVal_le_one_adjChart (θ := 0) (w' := S.w) hS.model.2.2.2 (fun j => (hx' j).le) hζ hb

omit ha in
/-- (C3) for `gaussChartTwo S a B`, separability: the residue of every element of `R'` is separable over `k(W̄, ζ̄)`. The residues of the generators `ζ^{±1}`, `x'` and of the model of `S` are `ζ̄^{±1}`, `0` and elements separable over `k(W̄)`, and the residues of the elements of `R'` are built from them by field operations. -/
theorem isSeparable_residue_gaussChartTwo {f : HahnSeries ℝ κ}
    (hf : f ∈ (gaussChartTwo S a B).ring) :
    IsSeparable (IntermediateField.adjoin k
      (Set.range fun l => residue ((gaussChartTwo S a B).w l))) (residue f) := by
  set K := IntermediateField.adjoin k (Set.range fun l => residue ((gaussChartTwo S a B).w l))
  have hK0 : IntermediateField.adjoin k (Set.range fun l => residue (S.w l)) ≤ K :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun l =>
      IntermediateField.subset_adjoin k _ ⟨l.succ, rfl⟩)
  have hζK : residue (adjMonomial S a (B none)) ∈ separableClosure K κ :=
    (separableClosure K κ).algebraMap_mem
      ⟨_, IntermediateField.subset_adjoin k _ ⟨(0 : Fin (S.s + 1)), rfl⟩⟩
  have hSK : ∀ x ∈ S.ring, residue x ∈ separableClosure K κ := fun x hx =>
    mem_separableClosure_of_le hK0 (mem_separableClosure_iff.2 (hS.residue_isSeparable x hx))
  have hA' : ∀ b ∈ (gaussChartTwo S a B).model, absVal b ≤ 1 := fun b hb =>
    absVal_le_one_gaussChartTwo hS hx' hζ hb
  have hmodel : ∀ b ∈ (gaussChartTwo S a B).model, residue b ∈ separableClosure K κ := by
    intro b hb
    have hb' : b ∈ Algebra.adjoin k (insert (adjMonomial S a (B none))
        (insert (adjMonomial S a (B none))⁻¹ ((S.model : Set (HahnSeries ℝ κ)) ∪
          Set.range fun j => adjMonomial S a (B (some j))))) := hb
    clear hb
    induction hb' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | hx | ⟨j, rfl⟩
      · exact hζK
      · rw [← zpow_neg_one, residue_zpow hζ]
        exact zpow_mem hζK _
      · exact hSK x (mem_localRing_of_mem hx)
      · rw [residue_eq_zero_of_absVal_lt_one (hx' j)]
        exact zero_mem _
    | algebraMap c => exact hSK _ (mem_localRing_of_mem (S.model.algebraMap_mem c))
    | add x y _ _ hx hy =>
      rw [residue_add]
      exact add_mem hx hy
    | mul x y hx₀ hy₀ hx hy =>
      rw [residue_mul (hA' x hx₀) (hA' y hy₀)]
      exact mul_mem hx hy
  obtain ⟨b, hb, s, hs, hs1, rfl⟩ := hf
  rw [← mem_separableClosure_iff, residue_div (hA' b hb) hs1]
  exact div_mem (hmodel b hb) (hmodel s hs)

/-- (C1) for `gaussChartTwo S a B` in Case 2 (Step 5 of the proof of Proposition 13.2.4): let `a` be a Gauss element over `F`, let `ζ = (a, x)^{B none}` have `|ζ| = 1` and `(a, x)^{B none} = g₀ a^N` with `g₀ ∈ F` and `N > 0`, and let each `x_i` have coordinates at least `1` along the `b_j`. Then every `f ∈ R'` with `|f| < 1` lies in `(x', y)`. -/
theorem isInCoordIdeal_gaussChartTwo_of_absVal_lt_one
    (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a) {g₀ : HahnSeries ℝ κ}
    (hg₀ : g₀ ∈ F) {N : ℕ} (hN : 0 < N) (hζN : adjMonomial S a (B none) = g₀ * a ^ N)
    (hx : ∀ i j, 1 ≤ B.repr (0, Pi.single i 1) (some j)) {f : HahnSeries ℝ κ}
    (hf : f ∈ (gaussChartTwo S a B).ring) (hf1 : absVal f < 1) :
    IsInCoordIdeal (gaussChartTwo S a B) f := by
  have hh : ∀ ψ : Polynomial S.ring, absVal (aeval (adjMonomial S a (B none)) ψ) < 1 →
      ∃ q : Polynomial S.ring, ∀ i, absVal ((ψ - 0 * q).coeff i : HahnSeries ℝ κ) < 1 := by
    intro ψ hψ
    rw [hζN] at hψ hζ
    have hc := absVal_coeff_lt_one_of_isGaussTuple (R := S.ring) hG
      (fun f hf => hS.model.localRing_subset hf) hg₀ hN hζ hψ
    exact ⟨0, fun i => by simpa using hc i⟩
  refine isInCoordIdeal_gaussChartTwo_of_adjChart (by rw [map_zero])
    (isInCoordIdeal_adjChart_of_absVal_lt_one (w' := S.w) hS.toIsRegularLocalChart ha hx' hζ hx
      (h := 0) (by rw [map_zero, map_zero]; exact zero_lt_one) hh hf hf1)

omit ha hx' hζ in
/-- The residue coordinates `W, ζ` of `gaussChartTwo S a B` lie in `R'`. -/
theorem w_mem_gaussChartTwo (l : Fin (S.s + 1)) :
    (gaussChartTwo S a B).w l ∈ (gaussChartTwo S a B).ring := by
  refine Fin.cases ?_ (fun l => ?_) l
  · exact mem_localRing_of_mem (zeta_mem_adjChart_model (θ := 0) (w' := S.w))
  · exact ring_le_adjChart (θ := 0) (w' := S.w) (hS.w_mem l)

omit ha hx' hζ in
/-- (C3) for `gaussChartTwo S a B`, algebraic independence: if `ζ̄` is transcendental over the residue field of `F`, the residues of `W, ζ` are algebraically independent over `k`. -/
theorem algebraicIndependent_residue_gaussChartTwo
    (ht : Transcendental (IntermediateField.adjoin k (residueSet F))
      (residue (adjMonomial S a (B none)))) :
    AlgebraicIndependent k fun l : Fin (S.s + 1) => residue ((gaussChartTwo S a B).w l) := by
  have hW : Algebra.adjoin k (Set.range fun l => residue (S.w l)) ≤
      (IntermediateField.adjoin k (residueSet F)).toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun l => IntermediateField.subset_adjoin k _
      ⟨S.w l, ⟨hS.model.localRing_subset (hS.w_mem l), hS.model.absVal_le_one (hS.w_mem l)⟩,
        rfl⟩)
  have hind := (hS.residue_algebraicIndependent.option_iff_transcendental _).2
    (Transcendental.of_tower_top_of_subalgebra_le hW ht)
  convert hind.comp (finSuccEquiv S.s) (finSuccEquiv S.s).injective using 1
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [gaussChartTwo]

/-- Proposition 13.2.4 of Volume 10, Steps 5 and 6 in Case 2: let `S = (R_S; x; y; W)` be a monomial chart of `F` and `a ≠ 0` a Gauss element over `F` with `rr(F(a)) = rr(F)` and `s(F(a)) = s(F) + 1`. Let the kernel of `ω = adjOrder S a` be `ℤν` with `ν_0 > 0`, and let `B` be a basis of `ℤ × ℤ^r` with `B none = ν` and `|x'_j| < 1`, in which `a` has nonnegative and each `x_i` positive coordinates along the `b_j`. Then `(R'; x'; y; W, ζ)` is a monomial chart of `F(a)`. -/
theorem isMonomialChart_gaussChartTwo
    (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
    (hrr : ratRank (adjoinOne F a) = ratRank F)
    (hs : residueTrdeg (adjoinOne F a) = residueTrdeg F + 1) {ν : ℤ × (Fin S.r → ℤ)}
    (hν : 0 < ν.1) (hBν : B none = ν) (hker : ∀ x, adjOrder S a x = 0 ↔ ∃ t : ℤ, x = t • ν)
    (hx : ∀ i j, 1 ≤ B.repr (0, Pi.single i 1) (some j))
    (ha' : ∀ j, 0 ≤ B.repr (1, 0) (some j)) :
    IsMonomialChart (adjoinOne F a) (gaussChartTwo S a B) := by
  have hz := hS.z_ne_zero
  have hzF : ∀ i, S.z i ∈ F := fun i => hS.model.localRing_subset (hS.z_mem i)
  have hg₀ : zMonomial S ν.2 ∈ F := prod_mem fun i _ => zpow_mem (hzF i) _
  have hN : 0 < ν.1.toNat := by omega
  have hζN : adjMonomial S a (B none) = zMonomial S ν.2 * a ^ ν.1.toNat := by
    rw [hBν, adjMonomial, mul_comm, ← zpow_natCast, Int.toNat_of_nonneg hν.le]
  have hA' : ∀ b ∈ (gaussChartTwo S a B).model, absVal b ≤ 1 := fun b hb =>
    absVal_le_one_gaussChartTwo hS hx' hζ hb
  have htF : Transcendental (IntermediateField.adjoin k (residueSet F))
      (residue (adjMonomial S a (B none))) := by
    rw [hζN]
    exact transcendental_residue_of_isGaussTuple hG hg₀ hN (by rw [← hζN]; exact hζ)
  exact
    { model := isAffineModelIn_adjChart (θ := 0) (w' := S.w) hS ha (fun j => (hx' j).le) hζ ha'
      z_mem := fun j => mem_localRing_of_mem (z_mem_adjChart_model (θ := 0) (w' := S.w) j)
      y_mem := fun j => ring_le_adjChart (θ := 0) (w' := S.w) (hS.y_mem j)
      w_mem := w_mem_gaussChartTwo hS
      z_ne_zero := fun j => adjMonomial_ne_zero ha hz _
      absVal_z_lt_one := hx'
      absVal_y_lt_one := hS.absVal_y_lt_one
      maximalIdeal := fun f hf => ⟨fun hf1 => isInCoordIdeal_gaussChartTwo_of_absVal_lt_one hS ha
        hx' hζ hG hg₀ hN hζN hx hf hf1, fun hI => IsInCoordIdeal.absVal_lt_one
          (C := gaussChartTwo S a B) hA' hx' hS.absVal_y_lt_one hI⟩
      residue_algebraicIndependent :=
        algebraicIndependent_residue_gaussChartTwo (S := S) (a := a) (B := B) hS htF
      residue_isSeparable := fun f hf =>
        isSeparable_residue_gaussChartTwo (S := S) (a := a) (B := B) hS hx' hζ hf
      card_eq_trdeg := by
        show ((S.r + S.c + (S.s + 1) : ℕ) : Cardinal) = _
        rw [trdeg_adjoinOne_of_transcendental (transcendental_of_isGaussTuple hG ha),
          ← hS.card_eq_trdeg]
        push_cast
        ring
      order_linearIndependent :=
        linearIndependent_order_adjChart (C := S) (U := a) (B := B) ha hz hker hBν
      r_eq := by
        show (S.r : Cardinal) = _
        rw [hrr]
        exact hS.r_eq
      s_eq := by
        show ((S.s + 1 : ℕ) : Cardinal) = _
        rw [hs, ← hS.s_eq, Nat.cast_add, Nat.cast_one] }

/-- Every Laurent monomial `(a, x)^e` is a monomial of `gaussChartTwo S a B`: in the basis `B` it is `ζ^β x'^α`, and `ζ` is a unit of `R'`. -/
theorem isMonomial_adjMonomial_gaussChartTwo (e : ℤ × (Fin S.r → ℤ)) :
    IsMonomial (gaussChartTwo S a B) (adjMonomial S a e) := by
  have hz : ∀ j, (gaussChartTwo S a B).z j ≠ 0 := fun j => adjMonomial_ne_zero ha hS.z_ne_zero _
  have hA' : ∀ b ∈ (gaussChartTwo S a B).model, absVal b ≤ 1 := fun b hb =>
    absVal_le_one_gaussChartTwo hS hx' hζ hb
  rw [adjMonomial_basis ha hS.z_ne_zero B e, Fintype.prod_option]
  exact isMonomial_mul hz (isMonomial_zpow hz (isMonomial_of_isUnitIn
    ((isUnitIn_localRing_iff hA').2 ⟨mem_localRing_of_mem
      (zeta_mem_adjChart_model (θ := 0) (w' := S.w)), hζ⟩)) _)
    (isMonomial_prod hz _ fun j _ =>
      isMonomial_zpow hz (isMonomial_z (C := gaussChartTwo S a B) j) _)

omit hx' hζ in
/-- Every Laurent monomial `(a, x)^e` times `(a x_1 ⋯ x_r)^N` lies in `R_S[a]` for all large `N`. -/
theorem exists_adjMonomial_mul_pow_mem (e : ℤ × (Fin S.r → ℤ)) :
    ∃ M : ℕ, ∀ N, M ≤ N → adjMonomial S a e * (a * ∏ i, S.z i) ^ N ∈
      Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))) := by
  have hz := hS.z_ne_zero
  refine ⟨e.1.natAbs + ∑ i, (e.2 i).natAbs, fun N hN => ?_⟩
  have h : adjMonomial S a e * (a * ∏ i, S.z i) ^ N =
      a ^ (e.1 + N) * ∏ i, S.z i ^ (e.2 i + N) := by
    simp only [adjMonomial, zMonomial, mul_pow, ← Finset.prod_pow, zpow_add₀ ha,
      zpow_add₀ (hz _), zpow_natCast, Finset.prod_mul_distrib]
    ring
  have hpow : ∀ x ∈ Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))), ∀ n : ℤ,
      0 ≤ n → x ^ n ∈ Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))) :=
    fun x hx n hn => by
      rw [← Int.toNat_of_nonneg hn, zpow_natCast]
      exact pow_mem hx _
  rw [h]
  refine mul_mem (hpow _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _ (by omega))
    (prod_mem fun i _ => hpow _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hS.z_mem i)))
      _ ?_)
  have hi : (e.2 i).natAbs ≤ ∑ i, (e.2 i).natAbs :=
    Finset.single_le_sum (f := fun i => (e.2 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- A monomial of `S` is a monomial of `gaussChartTwo S a B`, since `R_S ⊆ R'` and each `x_i = (a, x)^{e_i}` is a monomial. -/
theorem isMonomial_gaussChartTwo {d : HahnSeries ℝ κ} (hd : IsMonomial S d) :
    IsMonomial (gaussChartTwo S a B) d :=
  isMonomial_of_subchart hS.model.2.2.2 (fun b hb => absVal_le_one_gaussChartTwo hS hx' hζ hb)
    (fun j => adjMonomial_ne_zero ha hS.z_ne_zero _) (ring_le_adjChart (θ := 0) (w' := S.w))
    (fun i => by
      have h := isMonomial_adjMonomial_gaussChartTwo hS ha hx' hζ (B := B) (0, Pi.single i 1)
      rwa [show adjMonomial S a (0, Pi.single i 1) = S.z i by
        simp [adjMonomial, zMonomial_single]] at h) hd

/-- The element `a = (a, x)^{(1, 0)}` is a monomial of `gaussChartTwo S a B`. -/
theorem isMonomial_self_gaussChartTwo : IsMonomial (gaussChartTwo S a B) a := by
  have h := isMonomial_adjMonomial_gaussChartTwo hS ha hx' hζ (B := B) (1, 0)
  rwa [show adjMonomial S a (1, 0) = a by simp [adjMonomial, zMonomial_zero]] at h

/-- Proposition 13.2.4 of Volume 10, Step 8 in Case 2: if `S` has monomial denominators over an affine model `A_F` of `F`, and `a` and the `x_i` have nonnegative coordinates along the `b_j`, then `gaussChartTwo S a B` has monomial denominators over `A_F[a]`. An element of `R'` is `t / u` with `t, u ∈ B[x', ζ, ζ^{-1}]` and `|u| = 1`. For `m = a x_1 ⋯ x_r` and `M` large, `t m^M` and `u m^M` lie in `R_S[a]`, so `t m^M d` and `u m^M d'` lie in `A_F[a]` for monomials `d, d'` of `S` in `A_F`; then `b = u m^M d' d` is a monomial of `gaussChartTwo S a B` in `A_F[a]` with `(t / u) b ∈ A_F[a]`. -/
theorem hasMonomialDenominators_gaussChartTwo {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : HasMonomialDenominators S A) (ha' : ∀ j, 0 ≤ B.repr (1, 0) (some j)) :
    HasMonomialDenominators (gaussChartTwo S a B)
      (Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ)))) := by
  have hz := hS.z_ne_zero
  have hz' : ∀ j, (gaussChartTwo S a B).z j ≠ 0 := fun j => adjMonomial_ne_zero ha hz _
  have hA' : ∀ b ∈ (gaussChartTwo S a B).model, absVal b ≤ 1 := fun b hb =>
    absVal_le_one_gaussChartTwo hS hx' hζ hb
  have ha1 : adjMonomial S a (1, 0) = a := by simp [adjMonomial, zMonomial_zero]
  have haR : a ∈ (gaussChartTwo S a B).ring := by
    have h := adjMonomial_mem_adjChart_model (θ := 0) (w' := S.w) ha hz ha'
    rw [ha1] at h
    exact mem_localRing_of_mem h
  have hm : IsMonomial (gaussChartTwo S a B) (a * ∏ i, S.z i) :=
    isMonomial_mul hz' (isMonomial_self_gaussChartTwo hS ha hx' hζ)
      (isMonomial_gaussChartTwo hS ha hx' hζ (isMonomial_prod hz _ fun i _ => isMonomial_z i))
  have hRa : ∀ x ∈ S.ring, x ∈ Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hP : ∀ N, (a * ∏ i, S.z i) ^ N ∈
      Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))) := fun N =>
    pow_mem (mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (prod_mem fun i _ => hRa _ (hS.z_mem i))) N
  have key : ∀ t ∈ (gaussChartTwo S a B).model, ∃ M : ℕ, ∀ N, M ≤ N →
      t * (a * ∏ i, S.z i) ^ N ∈ Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))) := by
    intro t ht
    have ht' : t ∈ Algebra.adjoin k (insert (adjMonomial S a (B none))
        (insert (adjMonomial S a (B none))⁻¹ ((S.model : Set (HahnSeries ℝ κ)) ∪
          Set.range fun j => adjMonomial S a (B (some j))))) := ht
    clear ht
    induction ht' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | hx | ⟨j, rfl⟩
      · exact exists_adjMonomial_mul_pow_mem hS ha _
      · rw [← zpow_neg_one, ← adjMonomial_zsmul]
        exact exists_adjMonomial_mul_pow_mem hS ha _
      · exact ⟨0, fun N _ => mul_mem (hRa _ (mem_localRing_of_mem hx)) (hP N)⟩
      · exact exists_adjMonomial_mul_pow_mem hS ha _
    | algebraMap c => exact ⟨0, fun N _ => mul_mem (Subalgebra.algebraMap_mem _ c) (hP N)⟩
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨M', hM'⟩ := hy
      refine ⟨max M M', fun N hN => ?_⟩
      rw [add_mul]
      exact add_mem (hM N (le_of_max_le_left hN)) (hM' N (le_of_max_le_right hN))
    | mul x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨M', hM'⟩ := hy
      refine ⟨M + M', fun N hN => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [show x * y * (a * ∏ i, S.z i) ^ (M + M' + d) =
        (x * (a * ∏ i, S.z i) ^ (M + d)) * (y * (a * ∏ i, S.z i) ^ M') by ring]
      exact mul_mem (hM _ (by omega)) (hM' _ le_rfl)
  have hAa : ∀ x ∈ A, x ∈ Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ))) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  refine ⟨fun x hx => (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨haR,
    fun y hy => ring_le_adjChart (θ := 0) (w' := S.w) (hA.1 hy)⟩)) hx, fun f hf => ?_⟩
  obtain ⟨t, ht, u, hu, hu1, rfl⟩ := hf
  obtain ⟨M, hM⟩ := key t ht
  obtain ⟨M', hM'⟩ := key u hu
  obtain ⟨d, hd, hdm, htd⟩ := exists_mul_mem_adjoin_insert hz hA (hM _ (le_max_left M M'))
  obtain ⟨d', hd', hdm', hud'⟩ := exists_mul_mem_adjoin_insert hz hA (hM' _ (le_max_right M M'))
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  refine ⟨u * (a * ∏ i, S.z i) ^ max M M' * d' * d, mul_mem hud' (hAa _ hd),
    isMonomial_mul hz' (isMonomial_mul hz' (isMonomial_mul hz' (isMonomial_of_isUnitIn
      ((isUnitIn_localRing_iff hA').2 ⟨mem_localRing_of_mem hu, hu1⟩))
      (isMonomial_pow hz' hm _)) (isMonomial_gaussChartTwo hS ha hx' hζ hdm'))
    (isMonomial_gaussChartTwo hS ha hx' hζ hdm), ?_⟩
  rw [show t / u * (u * (a * ∏ i, S.z i) ^ max M M' * d' * d) =
    t * (a * ∏ i, S.z i) ^ max M M' * d * d' by field_simp]
  exact mul_mem htd (hAa _ hd')

end Chart

end Singularity.Monomialization
