/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LiftPoint

/-!
# Closeness of points of a curve and composition of flows

This file is part 2b of item F37 of the plan for Statement F (issue #1434). It gives two tools
for the group law of the arc of a lift. All statements are written with a real valuation `w` of
a field `P`, and `A ⊆ P` is a ring with an affinoid presentation over a field `K'`.

* Closeness from the generators. Let `x, x' : A → P` be ring maps bounded and close to the
  inclusion on `K'`, and suppose that `|x(a_ν) - x'(a_ν)| < 1` for the generators `a_ν` of the
  presentation. Then `x` and `x'` are uniformly close: `|x(y) - x'(y)| ≤ c |y|` for some `c < 1`
  (`Singularity.Arc.exists_isClose_of_gen`). Each `y` is the value at `a` of a restricted series
  with coefficients in `K'` bounded by `|y|`; both maps nearly fix these coefficients and nearly
  agree on the monomials in `a`. In particular two such maps at which the flow `D` has the same
  value are uniformly close (`Singularity.Arc.exists_isClose_of_hasResidueFlowAt`).
* Composition of flows. Suppose that `D` has the value `t` at `x` and the value `s` at `z`, and
  that `g` is an isometric ring map of `P` that agrees with `x` on `A` and sends `s` to `t''`.
  Then `D` has the value `t + t''` at `g ∘ z` (`Singularity.Arc.hasResidueFlowAt_comp`). Modulo
  the open unit ball, `g(z(y)) ≡ ∑_m x(D_m y) t''^m ≡ ∑_{l, m} D_l D_m y t^l t''^m`, the iteration
  rule turns this into `∑_{l, m} binom(l + m, l) D_{l+m} y t^l t''^m`, and the binomial theorem
  gives `∑_n D_n y (t + t'')^n`, since `D_n y` is small for large `n`.

## Main results

* `Singularity.Arc.exists_isClose_of_gen` and
  `Singularity.Arc.exists_isClose_of_hasResidueFlowAt`.
* `Singularity.Arc.hasResidueFlowAt_comp`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Filter Topology

noncomputable section

namespace Singularity

namespace Arc

open Polydisc Hull

section Residue

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Congruence modulo the open unit ball is transitive. -/
theorem valuation_sub_lt_one_trans {a b c : P} (h₁ : w (a - b) < 1) (h₂ : w (b - c) < 1) :
    w (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact w.map_add_lt h₁ h₂

/-- Congruence modulo the open unit ball is compatible with finite sums. -/
theorem valuation_sum_sub_sum_lt_one {ι : Type*} {s : Finset ι} {f g : ι → P}
    (h : ∀ i ∈ s, w (f i - g i) < 1) : w (∑ i ∈ s, f i - ∑ i ∈ s, g i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  exact w.map_sum_lt one_ne_zero h

/-- A small element times an element of the closed unit ball is small. -/
theorem valuation_mul_lt_one {a b : P} (ha : w a < 1) (hb : w b ≤ 1) : w (a * b) < 1 := by
  rw [Valuation.map_mul]
  exact (mul_le_of_le_one_right zero_le hb).trans_lt ha

/-- The closed unit ball is closed under products. -/
theorem valuation_mul_le_one {a b : P} (ha : w a ≤ 1) (hb : w b ≤ 1) : w (a * b) ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' ha hb

/-- The closed unit ball is closed under powers. -/
theorem valuation_pow_le_one {a : P} (ha : w a ≤ 1) (n : ℕ) : w (a ^ n) ≤ 1 := by
  rw [Valuation.map_pow]
  exact pow_le_one₀ zero_le ha

/-- The integers lie in the closed unit ball. -/
theorem valuation_natCast_le_one (n : ℕ) : w (n : P) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih w.map_one.le)

/-- Products of elements of the closed unit ball that are pairwise within `d` are within `d`. -/
theorem valuation_prod_sub_prod_le {ι : Type*} (s : Finset ι) {α β : ι → P} {d : ℝ≥0}
    (hα : ∀ i ∈ s, w (α i) ≤ 1) (hβ : ∀ i ∈ s, w (β i) ≤ 1) (h : ∀ i ∈ s, w (α i - β i) ≤ d) :
    w (∏ i ∈ s, α i - ∏ i ∈ s, β i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hα i (Finset.mem_insert_of_mem hi))
      (fun i hi => hβ i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hprod : w (∏ i ∈ s, α i) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i hi =>
        hα i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      show α j * ∏ i ∈ s, α i - β j * ∏ i ∈ s, β i =
        (α j - β j) * ∏ i ∈ s, α i + β j * (∏ i ∈ s, α i - ∏ i ∈ s, β i) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right zero_le hprod).trans (h j (Finset.mem_insert_self j s))
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left zero_le (hβ j (Finset.mem_insert_self j s))).trans ih'

/-- Powers of elements of the closed unit ball within `d` are within `d`. -/
theorem valuation_pow_sub_pow_le {a b : P} {d : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1)
    (h : w (a - b) ≤ d) (e : ℕ) : w (a ^ e - b ^ e) ≤ d := by
  have := valuation_prod_sub_prod_le (w := w) (Finset.range e) (α := fun _ => a) (β := fun _ => b)
    (fun _ _ => ha) (fun _ _ => hb) fun _ _ => h
  simpa using this

/-- Monomials at points of the closed unit polydisc that are coordinatewise within `d` are
within `d`. -/
theorem valuation_finsuppProd_sub_le {σ : Type*} {α β : σ → P} {d : ℝ≥0} (hα : ∀ i, w (α i) ≤ 1)
    (hβ : ∀ i, w (β i) ≤ 1) (h : ∀ i, w (α i - β i) ≤ d) (u : σ →₀ ℕ) :
    w ((u.prod fun i e => α i ^ e) - u.prod fun i e => β i ^ e) ≤ d :=
  valuation_prod_sub_prod_le u.support (fun i _ => valuation_pow_le_one (hα i) _)
    (fun i _ => valuation_pow_le_one (hβ i) _) fun i _ =>
      valuation_pow_sub_pow_le (hα i) (hβ i) (h i) _

end Residue

section Closeness

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {A : Subring P}

/-- Two ring maps `A → P` bounded and close to the inclusion on `K'` that nearly agree on the
generators of an affinoid presentation are uniformly close. -/
theorem exists_isClose_of_gen {r : ℕ} {a : Fin r → P} (haff : IsAffinoidPresentation w K' A a)
    {x x' : A →+* P} (hx : IsBoundedCloseToInclusion w K' A x)
    (hx' : IsBoundedCloseToInclusion w K' A x')
    (hgen : ∀ ν, w (x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩) < 1) :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ y : A, w (x y - x' y) ≤ c * w y := by
  classical
  obtain ⟨c₁, hc₁, h₁⟩ := hx.2
  obtain ⟨c₂, hc₂, h₂⟩ := hx'.2
  set ag : Fin r → A := fun ν => ⟨a ν, (haff.1 ν).1⟩ with hag
  set c₃ : ℝ≥0 := Finset.univ.sup fun ν => w (x (ag ν) - x' (ag ν)) with hc₃def
  have hc₃ : c₃ < 1 := (Finset.sup_lt_iff one_pos).2 fun ν _ => hgen ν
  set C : ℝ≥0 := max (max c₁ c₂) (max c₃ (1 / 2)) with hCdef
  have hC : C < 1 := max_lt (max_lt hc₁ hc₂) (max_lt hc₃ (by norm_num))
  have hC0 : 0 < C :=
    (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le ((le_max_right c₃ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun y => ?_⟩
  by_cases hy : y = 0
  · subst hy
    simp
  have hwy : 0 < w y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun h => hy (Subtype.ext h))
  obtain ⟨c, -, hcK, hval⟩ := haff.2.2.2 y y.2
  obtain ⟨S, hS⟩ := hval (C * w y) (mul_pos hC0 hwy)
  have hmem : ∀ u, MvPowerSeries.coeff u c ∈ A := fun u => haff.2.2.1 (hcK u).1
  set cA : (Fin r →₀ ℕ) → A := fun u => ⟨MvPowerSeries.coeff u c, hmem u⟩ with hcA
  set sA : A := ∑ u ∈ S, cA u * u.prod fun i e => ag i ^ e with hsA
  have hsA' : (sA : P) = ∑ u ∈ S, MvPowerSeries.coeff u c * u.prod fun i e => a i ^ e := by
    change A.subtype sA = _
    simp only [sA, map_sum, map_mul, map_finsuppProd, map_pow]
    rfl
  have hxs : ∀ z : A →+* P, z sA = ∑ u ∈ S, z (cA u) * u.prod fun i e => z (ag i) ^ e := by
    intro z
    simp only [sA, map_sum, map_mul, map_finsuppProd, map_pow]
  have hy₁ : ∀ z : A →+* P, (∀ y : A, w (z y) ≤ w y) → w (z y - z sA) ≤ C * w y := by
    intro z hz
    rw [← map_sub]
    refine ((hz _).trans ?_).trans (hS S subset_rfl).le
    rw [AddSubgroupClass.coe_sub, hsA']
  have hgenle : ∀ ν, w (x (ag ν) - x' (ag ν)) ≤ C := fun ν =>
    (Finset.le_sup (f := fun ν => w (x (ag ν) - x' (ag ν))) (Finset.mem_univ ν)).trans
      ((le_max_left c₃ _).trans (le_max_right _ _))
  have hmid : w (x sA - x' sA) ≤ C * w y := by
    rw [hxs x, hxs x', ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun u _ => ?_
    have hcu : w (cA u : P) ≤ w y := (hcK u).2
    have hcu' : w (x (cA u) - x' (cA u)) ≤ C * w y := by
      rw [show x (cA u) - x' (cA u) = (x (cA u) - cA u) - (x' (cA u) - cA u) by ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · exact (h₁ _ (hcK u).1).trans (mul_le_mul' ((le_max_left _ _).trans (le_max_left _ _)) hcu)
      · exact (h₂ _ (hcK u).1).trans (mul_le_mul' ((le_max_right _ _).trans (le_max_left _ _)) hcu)
    have hxa : ∀ ν, w (x (ag ν)) ≤ 1 := fun ν => (hx.1 _).trans (haff.1 ν).2
    have hxa' : ∀ ν, w (x' (ag ν)) ≤ 1 := fun ν => (hx'.1 _).trans (haff.1 ν).2
    have hX : w (u.prod fun i e => x (ag i) ^ e) ≤ 1 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_le_one fun i _ => valuation_pow_le_one (hxa i) _
    rw [show x (cA u) * (u.prod fun i e => x (ag i) ^ e) -
        x' (cA u) * (u.prod fun i e => x' (ag i) ^ e) =
        (x (cA u) - x' (cA u)) * (u.prod fun i e => x (ag i) ^ e) +
          x' (cA u) * ((u.prod fun i e => x (ag i) ^ e) - u.prod fun i e => x' (ag i) ^ e) by
      ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right zero_le hX).trans hcu'
    · rw [Valuation.map_mul, mul_comm (C : ℝ≥0)]
      exact mul_le_mul' ((hx'.1 _).trans hcu) (valuation_finsuppProd_sub_le hxa hxa' hgenle u)
  rw [show x y - x' y = (x y - x sA) - (x' y - x' sA) + (x sA - x' sA) by ring]
  refine (w.map_add _ _).trans (max_le ((w.map_sub _ _).trans (max_le ?_ ?_)) hmid)
  · exact hy₁ x hx.1
  · exact hy₁ x' hx'.1

/-- Two ring maps at which the flow `D` has the same value `t` nearly agree on the closed unit
ball. -/
theorem valuation_sub_lt_one_of_hasResidueFlowAt {D : ℕ → A → A} {t : P} {x x' : A →+* P}
    (h : HasResidueFlowAt w D t x) (h' : HasResidueFlowAt w D t x') (y : A) (hy : w y ≤ 1) :
    w (x y - x' y) < 1 := by
  obtain ⟨M, hM⟩ := h y hy
  obtain ⟨M', hM'⟩ := h' y hy
  refine valuation_sub_lt_one_trans (hM (max M M') (le_max_left M M')) ?_
  rw [Valuation.map_sub_swap]
  exact hM' (max M M') (le_max_right M M')

/-- Two ring maps bounded and close to the inclusion at which the flow `D` has the same value
are uniformly close. -/
theorem exists_isClose_of_hasResidueFlowAt {r : ℕ} {a : Fin r → P}
    (haff : IsAffinoidPresentation w K' A a) {D : ℕ → A → A} {t : P} {x x' : A →+* P}
    (hx : IsBoundedCloseToInclusion w K' A x) (hx' : IsBoundedCloseToInclusion w K' A x')
    (h : HasResidueFlowAt w D t x) (h' : HasResidueFlowAt w D t x') :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ y : A, w (x y - x' y) ≤ c * w y :=
  exists_isClose_of_gen haff hx hx' fun ν =>
    valuation_sub_lt_one_of_hasResidueFlowAt h h' _ (haff.1 ν).2

end Closeness

section Composition

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {A : Subring P}
  {D : ℕ → A → A}

/-- The double sum `∑_{l < L, m < M'} binom(l + m, l) D_{l+m} y t^l t''^m` is congruent to
`∑_{n ≤ M_f} D_n y (t + t'')^n` when `D_n y` is small for `n > M_f` and `L, M' > M_f`. -/
theorem valuation_doubleSum_sub_lt_one (y : A) {t t'' : P} (ht : w t ≤ 1) (ht'' : w t'' ≤ 1)
    {Mf L M' : ℕ} (hMf : ∀ n, Mf < n → w (D n y : P) < 1) (hL : Mf < L) (hM' : Mf < M') :
    w (∑ m ∈ Finset.range M', ∑ l ∈ Finset.range L,
        ((l + m).choose l : P) * D (l + m) y * t ^ l * t'' ^ m -
      ∑ n ∈ Finset.range (Mf + 1), (D n y : P) * (t + t'') ^ n) < 1 := by
  classical
  set F : ℕ × ℕ → P := fun q => ((q.1 + q.2).choose q.1 : P) * D (q.1 + q.2) y * t ^ q.1 *
    t'' ^ q.2 with hF
  have hsmall : ∀ q : ℕ × ℕ, Mf < q.1 + q.2 → w (F q) < 1 := fun q hq => by
    rw [show F q = (D (q.1 + q.2) y : P) * (((q.1 + q.2).choose q.1 : P) * t ^ q.1 * t'' ^ q.2)
      by simp only [F]; ring]
    exact valuation_mul_lt_one (hMf _ hq) (valuation_mul_le_one (valuation_mul_le_one
      (valuation_natCast_le_one _) (valuation_pow_le_one ht _)) (valuation_pow_le_one ht'' _))
  have hL1 : ∑ m ∈ Finset.range M', ∑ l ∈ Finset.range L,
      ((l + m).choose l : P) * D (l + m) y * t ^ l * t'' ^ m =
      ∑ q ∈ Finset.range L ×ˢ Finset.range M', F q := by
    rw [Finset.sum_product_right]
  have hR : ∑ n ∈ Finset.range (Mf + 1), (D n y : P) * (t + t'') ^ n =
      ∑ n ∈ Finset.range (Mf + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, F q := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [(Commute.all t t'').add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    simp only [F, hq, nsmul_eq_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range L ×ˢ Finset.range M')
    (fun q : ℕ × ℕ => q.1 + q.2 < Mf + 1) F
  have hfib : ∑ q ∈ Finset.range L ×ˢ Finset.range M' with q.1 + q.2 < Mf + 1, F q =
      ∑ n ∈ Finset.range (Mf + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, F q := by
    refine (Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => q.1 + q.2)
      (t := Finset.range (Mf + 1)) (fun q hq => ?_) _).symm.trans ?_
    · simp only [Finset.mem_filter] at hq
      exact Finset.mem_range.2 hq.2
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [hL1, hR, ← hsplit, hfib, add_sub_cancel_left]
  refine w.map_sum_lt one_ne_zero fun q hq => hsmall q ?_
  simp only [Finset.mem_filter] at hq
  omega

/-- Composition of flows: if `D` has the value `t` at `x` and the value `s` at `z`, and `g` is an
isometric ring map of `P` agreeing with `x` on `A` and sending `s` to `t''`, then `D` has the value
`t + t''` at `g ∘ z`. -/
theorem hasResidueFlowAt_comp (hD : IsLiftOfGaAction w K' A D) {t s t'' : P} (ht : w t ≤ 1)
    (ht'' : w t'' ≤ 1) {x z : A →+* P} (hx : HasResidueFlowAt w D t x)
    (hz : HasResidueFlowAt w D s z) (g : P →+* P) (hg : ∀ q, w (g q) = w q)
    (hgA : ∀ y : A, g y = x y) (hgs : g s = t'') :
    HasResidueFlowAt w D (t + t'') (g.comp z) := by
  intro y hy
  obtain ⟨Mf, hMf⟩ := hD.fin y hy
  obtain ⟨M₁, hM₁⟩ := hz y hy
  set Mz := max M₁ (Mf + 1) with hMz
  have hDle : ∀ m, w (D m y : P) ≤ 1 := fun m => (hD.le m y hy).1
  choose L hL using fun m => hx (D m y) (hDle m)
  set Lb := max (Mf + 1) ((Finset.range Mz).sup L) with hLb
  refine ⟨Mf + 1, fun M hM => ?_⟩
  -- Step 1: apply `g` to the residue flow of `z`.
  have s1 : w (g (z y) - ∑ m ∈ Finset.range Mz, x (D m y) * t'' ^ m) < 1 := by
    have e : ∑ m ∈ Finset.range Mz, x (D m y) * t'' ^ m =
        g (∑ m ∈ Finset.range Mz, (D m y : P) * s ^ m) := by
      simp only [map_sum, map_mul, map_pow, hgA, hgs]
    rw [e, ← map_sub, hg]
    exact hM₁ Mz (le_max_left _ _)
  -- Step 2: expand `x(D_m y)` by the residue flow of `x`.
  have s2 : w (∑ m ∈ Finset.range Mz, x (D m y) * t'' ^ m -
      ∑ m ∈ Finset.range Mz, ∑ l ∈ Finset.range Lb, (D l (D m y) : P) * t ^ l * t'' ^ m) < 1 := by
    refine valuation_sum_sub_sum_lt_one fun m hm => ?_
    rw [← Finset.sum_mul, ← sub_mul]
    exact valuation_mul_lt_one (hL m Lb (le_max_of_le_right (Finset.le_sup hm)))
      (valuation_pow_le_one ht'' _)
  -- Step 3: the iteration rule.
  have s3 : w (∑ m ∈ Finset.range Mz, ∑ l ∈ Finset.range Lb, (D l (D m y) : P) * t ^ l * t'' ^ m -
      ∑ m ∈ Finset.range Mz, ∑ l ∈ Finset.range Lb,
        ((l + m).choose l : P) * D (l + m) y * t ^ l * t'' ^ m) < 1 := by
    refine valuation_sum_sub_sum_lt_one fun m _ => valuation_sum_sub_sum_lt_one fun l _ => ?_
    have hit := hD.iter l m y hy
    push_cast at hit
    rw [show (D l (D m y) : P) * t ^ l * t'' ^ m -
        ((l + m).choose l : P) * D (l + m) y * t ^ l * t'' ^ m =
        ((D l (D m y) : P) - ((l + m).choose l : P) * D (l + m) y) * (t ^ l * t'' ^ m) by ring]
    exact valuation_mul_lt_one hit
      (valuation_mul_le_one (valuation_pow_le_one ht _) (valuation_pow_le_one ht'' _))
  -- Step 4: the binomial theorem.
  have s4 := valuation_doubleSum_sub_lt_one (L := Lb) (M' := Mz) y ht ht'' hMf
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self Mf) (le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self Mf) (le_max_right M₁ _))
  -- Step 5: the tail of the flow at `t + t''`.
  have hst : w (t + t'') ≤ 1 := (w.map_add _ _).trans (max_le ht ht'')
  have s5 : w (∑ n ∈ Finset.range (Mf + 1), (D n y : P) * (t + t'') ^ n -
      ∑ n ∈ Finset.range M, (D n y : P) * (t + t'') ^ n) < 1 := by
    rw [← Finset.sum_range_add_sum_Ico _ hM, sub_add_cancel_left, Valuation.map_neg]
    refine w.map_sum_lt one_ne_zero fun n hn => ?_
    exact valuation_mul_lt_one (hMf n (Finset.mem_Ico.1 hn).1) (valuation_pow_le_one hst _)
  rw [RingHom.comp_apply]
  exact valuation_sub_lt_one_trans s1 (valuation_sub_lt_one_trans s2
    (valuation_sub_lt_one_trans s3 (valuation_sub_lt_one_trans s4 s5)))

end Composition

end Arc

end Singularity
