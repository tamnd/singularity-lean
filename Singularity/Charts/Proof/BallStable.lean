/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPoint
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.Proof.TorusRefine

/-!
# Ball points and stable flows

Item L5-2 of the ball map descent in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Ball points of `H(C, a)` (`Charts.IsBallPoint`) see stability through norms, toric refinements, and generators.

## Main results

* `Charts.IsStableAt.map_div_self_mem`: if an isometric flow `g` is stable at `C` and `μ` is a monomial of `C`, then `g(μ) / μ` lies in `H(C, a)` and has absolute value `1`.
* `Charts.IsStableAt.absVal_ballPoint`: let `g` be isometric and stable at the regular local chart `C`, and `π` a ball point of `H(C, a)`. For a monomial `μ ∈ R` of `C` and `m` with `m / μ ∈ R`, `|π(g μ)| = |μ|` and `|π(g m)| ≤ |μ|`.
* `Charts.IsBallPoint.of_eq_prod_pow`: a ball point for coordinates `z'` is a ball point for coordinates `z_i = ∏_j z'_j ^ M_ij`.
* `Charts.IsBallPoint.restrict_toricRefinement`: a ball point of `H(C', a)` for a toric refinement `C'` of `C` restricts to a ball point of `H(C, a)`.
* `Charts.map_model_mem_chartHensel`: an isometric `g` that fixes `a` and maps `A` and `v` into `H(C, a)` maps the model of `C` into `H(C, a)` when the model lies in the Hensel closure of the local ring of `k[A ∪ v ∪ a]`.

## The proofs

Write `μ = e z^m` with `e` a unit of `R`. Then `g(μ) / μ = (g(e) / e) ∏_i (g(z_i) / z_i) ^ m_i`. Each factor lies in `H(C, a)` and has absolute value `1`, and the non-zero `x` with `g(x) / x ∈ H(C, a)` form a group, since `H(C, a)` is Hensel closed. With `q = g(μ) / μ`, `π(g μ) = π(q) π(μ)`, where `|π(q)| = 1` and `|π(μ)| = |μ|` for a ball point. Also `g(m) = g(m / μ) g(μ)` with `|g(m / μ)| = |m / μ| ≤ 1`.

For the coordinate change, the pairs `(x, y)` with `|x - y| < |y|` are closed under products, by the ultrametric inequality. So `|π(z_i) - z_i| < |z_i|` follows from the same bound for each `z'_j`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {η : ℝ≥0}

/-- The ring `R` of `C` lies in `H(C, a)`, as subrings. -/
theorem ring_le_chartHenselSubring (C : Chart k κ) (a : Fin N → HahnSeries ℝ κ) :
    C.ring.toSubring ≤ chartHenselSubring C a := fun _ hf =>
  le_hensClosure _ (Subring.subset_closure (Or.inl hf))

/-- A stable flow maps `H(C, a)` into itself. -/
theorem IsStableAt.map_mem_chartHensel (h : IsStableAt C a g) {f : HahnSeries ℝ κ}
    (hf : f ∈ chartHensel C a) : g f ∈ chartHensel C a := by
  rw [← h.1]
  exact Set.mem_image_of_mem _ hf

/-! ## Stability gives the ball norm bounds -/

/-- **A stable flow moves monomials by units.** If the isometric automorphism `g` is stable at
`C` and `μ` is a monomial of `C`, then `g(μ) / μ` lies in `H(C, a)` and has absolute value `1`. -/
theorem IsStableAt.map_div_self_mem (hz : ∀ i, C.z i ≠ 0) (hg : IsIsometric g)
    (h : IsStableAt C a g) {μ : HahnSeries ℝ κ} (hμ : IsMonomial C μ) :
    g μ / μ ∈ chartHensel C a ∧ absVal (g μ / μ) = 1 := by
  have hμ0 := hμ.ne_zero hz
  refine ⟨?_, by rw [map_div₀, hg, div_self ((Valuation.ne_zero_iff _).2 hμ0)]⟩
  have hHc := isHenselClosed_hensClosure
    (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  let S : Subgroup (HahnSeries ℝ κ)ˣ :=
    { carrier := {v | g (v : HahnSeries ℝ κ) / v ∈ chartHensel C a}
      mul_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at hu hv ⊢
        rw [mul_div_mul_comm]
        exact (chartHenselSubring C a).mul_mem hu hv
      one_mem' := by
        simp only [Set.mem_ofPred_eq, Units.val_one, map_one, div_one]
        exact (chartHenselSubring C a).one_mem
      inv_mem' := fun {v} hv => by
        simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at hv ⊢
        rw [inv_div_inv, ← inv_div]
        refine hHc.1 _ hv ?_
        rw [map_div₀, hg, div_self ((Valuation.ne_zero_iff _).2 v.ne_zero)] }
  have hmem : ∀ v ∈ S, g (v : HahnSeries ℝ κ) / v ∈ chartHensel C a := fun _ hv => hv
  obtain ⟨e, ⟨heR, he0, heinv⟩, m, rfl⟩ := hμ
  have heS : Units.mk0 e he0 ∈ S := by
    change g e / e ∈ chartHensel C a
    rw [div_eq_mul_inv]
    exact (chartHenselSubring C a).mul_mem
      (h.map_mem_chartHensel (ring_le_chartHenselSubring C a heR))
      (ring_le_chartHenselSubring C a heinv)
  have hzS : ∀ i, Units.mk0 (C.z i) (hz i) ∈ S := h.2
  have := hmem (Units.mk0 e he0 * ∏ i, Units.mk0 (C.z i) (hz i) ^ m i)
    (S.mul_mem heS (S.prod_mem fun i _ => S.zpow_mem (hzS i) (m i)))
  simpa only [Units.val_mul, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0] using this

/-- **Stability gives the ball norm bounds.** Let `g` be isometric and stable at the regular
local chart `C`, and let `π` be a ball point of `H(C, a)` with the coordinates `C.z`. For a
monomial `μ ∈ R` of `C` and an `m` with `m / μ ∈ R`, `|π(g μ)| = |μ|` and `|π(g m)| ≤ |μ|`. -/
theorem IsStableAt.absVal_ballPoint (hC : IsRegularLocalChart L C) (hg : IsIsometric g)
    (h : IsStableAt C a g) {π : chartHenselSubring C a →+* HahnSeries ℝ κ}
    (hπ : IsBallPoint k (chartHenselSubring C a) C.z η π) {m μ : HahnSeries ℝ κ}
    (hμ : IsMonomial C μ) (hμR : μ ∈ C.ring) (hmμ : m / μ ∈ C.ring)
    (hgμ : g μ ∈ chartHenselSubring C a) (hgm : g m ∈ chartHenselSubring C a) :
    absVal (π ⟨g μ, hgμ⟩) = absVal μ ∧ absVal (π ⟨g m, hgm⟩) ≤ absVal μ := by
  have hRS := ring_le_chartHenselSubring C a
  have hμ0 := hμ.ne_zero hC.z_ne_zero
  obtain ⟨hq, hq1⟩ := h.map_div_self_mem hC.z_ne_zero hg hμ
  have e1 : (⟨g μ, hgμ⟩ : chartHenselSubring C a) = ⟨g μ / μ, hq⟩ * ⟨μ, hRS hμR⟩ :=
    Subtype.ext <| by
      change g μ = g μ / μ * μ
      rw [div_mul_cancel₀ _ hμ0]
  have h1 : absVal (π ⟨g μ, hgμ⟩) = absVal μ := by
    rw [e1, map_mul, map_mul, hπ.absVal_map_of_absVal_eq_one hq1, one_mul]
    exact IsBallPoint.absVal_map_of_isMonomial hC hRS hπ (μ := ⟨μ, hRS hμR⟩) hμ
  have hx : g (m / μ) ∈ chartHenselSubring C a := h.map_mem_chartHensel (hRS hmμ)
  have e2 : (⟨g m, hgm⟩ : chartHenselSubring C a) = ⟨g (m / μ), hx⟩ * ⟨g μ, hgμ⟩ :=
    Subtype.ext <| by
      change g m = g (m / μ) * g μ
      rw [← map_mul, div_mul_cancel₀ _ hμ0]
  refine ⟨h1, ?_⟩
  have hx1 : absVal (g (m / μ)) ≤ 1 := by
    rw [hg]
    exact Monomialization.absVal_le_one_of_mem_localRing hC.model.2.2.2 hmμ
  rw [e2, map_mul, map_mul, h1]
  exact mul_le_of_le_one_left zero_le (hπ.absVal_map_le_one (f := ⟨g (m / μ), hx⟩) hx1)

/-! ## Ball points of a toric refinement -/

/-- The pairs `(x, y)` with `|x - y| < |y|` are closed under products. -/
theorem absVal_mul_sub_mul_lt_absVal {x y x' y' : HahnSeries ℝ κ} (h : absVal (x - y) < absVal y)
    (h' : absVal (x' - y') < absVal y') : absVal (x * x' - y * y') < absVal (y * y') := by
  have hx' : absVal x' = absVal y' := by
    have := Valuation.map_add_eq_of_lt_left absVal h'
    rwa [show y' + (x' - y') = x' by ring] at this
  rw [show x * x' - y * y' = (x - y) * x' + y * (x' - y') by ring]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, map_mul, hx']
    exact mul_lt_mul_of_pos_right h (zero_le.trans_lt h')
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left h' (zero_le.trans_lt h)

/-- If `|x_j - y_j| < |y_j|` for all `j`, then `|∏ x_j ^ n_j - ∏ y_j ^ n_j| < |∏ y_j ^ n_j|`. -/
theorem absVal_prod_pow_sub_prod_pow_lt {ι : Type*} (s : Finset ι) {x y : ι → HahnSeries ℝ κ}
    (n : ι → ℕ) (h : ∀ j ∈ s, absVal (x j - y j) < absVal (y j)) :
    absVal (∏ j ∈ s, x j ^ n j - ∏ j ∈ s, y j ^ n j) < absVal (∏ j ∈ s, y j ^ n j) := by
  have hpow : ∀ j ∈ s, ∀ e : ℕ, absVal (x j ^ e - y j ^ e) < absVal (y j ^ e) := by
    intro j hj e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, pow_succ]
      exact absVal_mul_sub_mul_lt_absVal ih (h j hj)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact absVal_mul_sub_mul_lt_absVal (hpow j (Finset.mem_cons_self j s) (n j))
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi))
        fun i hi => hpow i (Finset.mem_cons_of_mem hi))

/-- **Coordinate change.** If every `z_i` is a product `∏_j z'_j ^ M_ij` of elements `z'_j` of
`S`, a ball point of `S` for the coordinates `z'` is a ball point for the coordinates `z`. -/
theorem IsBallPoint.of_eq_prod_pow {S : Subring (HahnSeries ℝ κ)} {r r' : ℕ}
    {z : Fin r → HahnSeries ℝ κ} {z' : Fin r' → HahnSeries ℝ κ}
    {M : Matrix (Fin r) (Fin r') ℕ} {π : S →+* HahnSeries ℝ κ} (hπ : IsBallPoint k S z' η π)
    (hz' : ∀ j, z' j ∈ S) (hz : ∀ i, z i = ∏ j, z' j ^ M i j) : IsBallPoint k S z η π where
  near := hπ.near
  ground := hπ.ground
  coord i hi := by
    have e : (⟨z i, hi⟩ : S) = ∏ j, (⟨z' j, hz' j⟩ : S) ^ M i j := Subtype.ext (by simp [hz i])
    rw [e, map_prod]
    simp only [map_pow]
    rw [hz i]
    exact absVal_prod_pow_sub_prod_pow_lt _ _ fun j _ => hπ.coord j (hz' j)

/-- `H(C, a) ⊆ H(C.refine z' w', a)`, as subrings. -/
theorem chartHenselSubring_le_refine (C : Chart k κ) (z' : Fin C.r → HahnSeries ℝ κ)
    (w' : Fin C.s → HahnSeries ℝ κ) (a : Fin N → HahnSeries ℝ κ) :
    chartHenselSubring C a ≤ chartHenselSubring (C.refine z' w') a :=
  hensClosure_mono (Subring.closure_mono
    (Set.union_subset_union_left _ (C.ring_subset_refine z' w')))

/-- **Ball points of a toric refinement.** A ball point of `H(C', a)` for a toric refinement
`C' = C.refine z' w'` of `C`, with the coordinates `z'`, restricts to a ball point of `H(C, a)`
with the coordinates `C.z` and the same ground bound. -/
theorem IsBallPoint.restrict_toricRefinement {z' : Fin C.r → HahnSeries ℝ κ}
    {w' : Fin C.s → HahnSeries ℝ κ} {M : Matrix (Fin C.r) (Fin C.r) ℕ}
    (hT : IsToricRefinement L C z' w' M)
    {π : chartHenselSubring (C.refine z' w') a →+* HahnSeries ℝ κ}
    (hπ : IsBallPoint k (chartHenselSubring (C.refine z' w') a) (C.refine z' w').z η π) :
    IsBallPoint k (chartHenselSubring C a) C.z η
      (π.comp (Subring.inclusion (chartHenselSubring_le_refine C z' w' a))) := by
  have hz' : ∀ j, z' j ∈ chartHenselSubring (C.refine z' w') a := fun j =>
    ring_le_chartHenselSubring _ a
      ⟨z' j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩), 1, Subalgebra.one_mem _, by simp, by simp⟩
  exact (hπ.of_eq_prod_pow (z := C.z) (M := M) hz' hT.z_eq).comp_inclusion _

/-! ## Generators -/

/-- An isometric automorphism that maps the subring `T` into `H(C, a)` maps the Hensel closure
of `T` into `H(C, a)`. -/
theorem map_mem_chartHensel_of_mem_hensClosure (hg : IsIsometric g)
    {T : Subring (HahnSeries ℝ κ)} (hT : ∀ x ∈ T, g x ∈ chartHensel C a) {f : HahnSeries ℝ κ}
    (hf : f ∈ hensClosure T) : g f ∈ chartHensel C a := by
  have hH := isHenselClosed_hensClosure
    (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hcl : T ≤ (chartHenselSubring C a).map (g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) :=
    fun x hx => by
      rw [Subring.mem_map_equiv, RingEquiv.symm_symm]
      exact hT x hx
  have := hensClosure_le hcl (hH.map hg.symm) hf
  rwa [Subring.mem_map_equiv, RingEquiv.symm_symm] at this

/-- **Generators.** Let `g` be isometric, fix every `a_i`, and map the subalgebra `A` and each
`v_j` into `H(C, a)`. If every element of the model of `C` lies in the Hensel closure of the
local ring of `k[A ∪ v ∪ a]`, then `g` maps the model of `C` into `H(C, a)`. -/
theorem map_model_mem_chartHensel (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i)
    {A : Subalgebra k (HahnSeries ℝ κ)} {d : ℕ} {v : Fin d → HahnSeries ℝ κ}
    (hA : ∀ x ∈ A, g x ∈ chartHensel C a) (hv : ∀ j, g (v j) ∈ chartHensel C a)
    (hmodel : ∀ f ∈ C.model, f ∈ hensClosure (localRing (Algebra.adjoin k
      ((A : Set (HahnSeries ℝ κ)) ∪ Set.range v ∪ Set.range a))).toSubring) :
    ∀ f ∈ C.model, g f ∈ chartHensel C a := by
  have hH := isHenselClosed_hensClosure
    (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hD : ∀ x ∈ Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range v ∪ Set.range a),
      g x ∈ chartHensel C a := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | ⟨j, rfl⟩) | ⟨i, rfl⟩
      · exact hA x hx
      · exact hv j
      · rw [ha i]
        exact le_hensClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
    | algebraMap c => exact hA _ (A.algebraMap_mem c)
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (chartHenselSubring C a).add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact (chartHenselSubring C a).mul_mem hx hy
  exact fun f hf => map_mem_chartHensel_of_mem_hensClosure hg
    (fun _ hx => map_mem_of_mem_localRing hg hH hD hx) (hmodel f hf)

end Charts

end Singularity
