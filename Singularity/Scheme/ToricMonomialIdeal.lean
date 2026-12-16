/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricAffine
import Singularity.Frames.Toric.StarFan
import Singularity.Algebra.IntegralClosurePow
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Algebra.Ring.GeomSum

/-!
# Proposition 6.4.6(1): the integral closure of a monomial ideal

Proposition 6.4.6(1) of Volume 10 of the handbook. Let `A` be a domain, `σ = ⟨s⟩` a rational polyhedral cone, `a_1, ..., a_q ∈ S_σ`, and `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ A[S_σ]` (`Singularity.Toric.monomialIdeal`). The Newton polyhedron is `P = conv(a_1, ..., a_q) + σ^∨` (`Singularity.Toric.newtonPolyhedron`), and `m` satisfies `m(u) ≥ h(u) = min_j a_j(u)` for all `u ∈ σ` exactly when `Singularity.Toric.IsNewtonPoint σ a m` holds.

* `P = {m ∈ M_ℝ : m(u) ≥ h(u) for all u ∈ σ}` (`Singularity.Toric.mem_newtonPolyhedron_iff`). The inclusion `⊆` is `Singularity.Toric.exists_le_of_mem_newtonPolyhedron`. For `⊇`, `P` is closed and convex (`Singularity.Toric.isClosed_newtonPolyhedron`), so the separation theorem gives a linear form `u` with `u(m) < inf_P u`, and `u ∈ σ` by duality (`Singularity.Toric.mem_cone_of_forall_dual`). At lattice points the equality is also `Singularity.Toric.toReal_mem_newtonPolyhedron_iff`.
* A lattice point `m` with `m(u) ≥ h(u)` on `σ` has `d m = ∑_j n_j a_j + w` with `n_j ∈ ℕ`, `∑_j n_j = d ≥ 1` and `w ∈ S_σ` (`Singularity.Toric.exists_nsmul_sub_sum_mem_monoid`), so `χ^m` is a root of `X^d - χ^{dm}` with `χ^{dm} ∈ I^d`.
* `Ī = ⊕_{m ∈ P ∩ M} A χ^m`: an element lies in the integral closure of `I` if and only if all its exponents lie in `P` (`Singularity.Toric.mem_integralClosure_monomialIdeal_iff`).

The integral closure is `Singularity.Algebra.integralClosurePow I 1`, Definition 6.2.1 read through the Rees algebra.

## The proof

The book finds a rational vertex of a polyhedron and uses the monomial valuations `v_u` for `u ∈ σ ∩ N` and a density argument. Here both steps go through Farkas' lemma over `ℚ` (`Singularity.Toric.farkas_finset`) in `ℚ^{1+r}`, applied to the vectors `(1, a_j)` and `(0, w)` for `w` in a finite generating set of `S_σ` (Gordan's lemma, `Singularity.Toric.fg_monoid`) and to the point `(1, m)`. Either `(1, m)` is a nonnegative rational combination of them, which after clearing denominators is the representation above, or there are `U ∈ ℤ^r` and `τ ∈ ℤ` with `⟨w, U⟩ ≥ 0` on `S_σ`, `τ + ⟨a_j, U⟩ ≥ 0` for all `j` and `τ + ⟨m, U⟩ < 0` (`Singularity.Toric.exists_rep_or_exists_weight`). A second use of Farkas' lemma shows that such a `U` lies in `σ` (`Singularity.Toric.toReal_mem_cone_of_forall_monoid`).

For the converse the integer `U` gives the weight `v_U(f) = min {⟨m, U⟩ : m an exponent of f}`, recorded through the ideals `{f : v_U(f) ≥ c}` (`Singularity.Toric.weightIdeal`). The lowest weight part of `f` has nonzero powers since `A[S_σ]` is a domain (`Singularity.Toric.isDomain_toricRing`), so `v_U(f^n) = n v_U(f)` (`Singularity.Toric.pow_not_mem_weightIdeal`), while `v_U(I^i) ≥ -i τ` (`Singularity.Toric.monomialIdeal_pow_le`).

## What is not proved

Part 1 is proved in full.

* Part 2: `Bl^ν_I U_σ ≅ X_{Σ_I}`. Step 1, that `Σ_I` is a fan subdividing `σ`, is `Singularity.Toric.isFan_normalFan` and `Singularity.Toric.subdivides_normalFan`, through the theorem of Weyl `Singularity.Toric.IsRationalPolyhedral.dual`. Step 2 on exponents, that the monomials of `C_j' = {g/χ^{n a_j} : g ∈ closure(I^n)}` are the `χ^m` with `m ∈ S_{τ_j}`, is `Singularity.Toric.mem_monoid_normalCone_iff` in `Singularity.Scheme.ToricNormalChart`. When all powers of `I` are integrally closed, the chart `A[S_σ][I/χ^{a_j}]` of the blowup is `A[S_{τ_j}]`, by `Singularity.Toric.idealChartEquivMonoidAlgebra` in `Singularity.Scheme.ToricBlowupChart`. The toric variety `X_Σ` of any fan is `Singularity.Fan.toricVariety`. Over a field, the toric morphism `X_{Σ_I} → U_σ` is the normalized blowup of `U_σ` along `I`: this is `Singularity.Toric.isNormalizedBlowup_toricMorphism_monomialIdeal` in `Singularity.Scheme.ToricNormalizedBlowup`, where each chart `U_{τ_j} → Spec A[S_σ][I/χ^{a_j}]` is a normalization.
* Part 3: the first claim, that every power of an integrally closed monomial ideal of `A[x, y]` is integrally closed, is `Singularity.Toric.integralClosurePow_monomialIdeal_eq_pow` in `Singularity.Scheme.ToricMonomialIdealPow`, proved directly for monomial ideals in place of Zariski's theorem [ZS2, Appendix 5], [HS, Theorem 14.4.4]. The second claim, `Bl_I A² = X_{Σ_I}` over a field, is `Singularity.Toric.planeBlowupIso` in `Singularity.Scheme.ToricPlaneBlowup`, from Step 3 of part 2 for the blowup, `Singularity.Toric.blowupMonomialIdealIso`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix NNReal Pointwise

universe u

namespace Singularity

namespace Toric

variable {r q : ℕ}

section Polyhedron

/-- The lattice or real point `m` lies above the order function: for every `u ∈ σ` some `a_j` has `a_j(u) ≤ m(u)`, that is `m(u) ≥ h(u) = min_j a_j(u)`. -/
def IsNewtonPoint (σ : PointedCone ℝ (Fin r → ℝ)) (a : Fin q → Fin r → ℤ) (m : Fin r → ℤ) :
    Prop :=
  ∀ u ∈ σ, ∃ j, toReal (a j) ⬝ᵥ u ≤ toReal m ⬝ᵥ u

/-- The Newton polyhedron `P = conv(a_1, ..., a_q) + σ^∨` of the monomial ideal `(χ^{a_1}, ..., χ^{a_q})`. -/
def newtonPolyhedron (σ : PointedCone ℝ (Fin r → ℝ)) (a : Fin q → Fin r → ℤ) :
    Set (Fin r → ℝ) :=
  convexHull ℝ (Set.range fun j => toReal (a j)) + (dual σ : Set (Fin r → ℝ))

/-- **Proposition 6.4.6(1)**, `P ⊆ P'`: a point `m` of the Newton polyhedron has `m(u) ≥ h(u)` for every `u ∈ σ`. -/
theorem exists_le_of_mem_newtonPolyhedron {σ : PointedCone ℝ (Fin r → ℝ)}
    {a : Fin q → Fin r → ℤ} {m : Fin r → ℝ} (hm : m ∈ newtonPolyhedron σ a) {u : Fin r → ℝ}
    (hu : u ∈ σ) : ∃ j, toReal (a j) ⬝ᵥ u ≤ m ⬝ᵥ u := by
  obtain ⟨x, hx, w, hw, rfl⟩ := hm
  by_contra! h
  have hconv : Convex ℝ {y : Fin r → ℝ | (x + w) ⬝ᵥ u < y ⬝ᵥ u} :=
    convex_halfSpace_gt ⟨fun y z => add_dotProduct y z u, fun c y => smul_dotProduct c y u⟩ _
  have hsub : Set.range (fun j => toReal (a j)) ⊆ {y : Fin r → ℝ | (x + w) ⬝ᵥ u < y ⬝ᵥ u} :=
    Set.range_subset_iff.2 h
  have hxu : (x + w) ⬝ᵥ u < x ⬝ᵥ u := convexHull_min hsub hconv hx
  have hwu : 0 ≤ w ⬝ᵥ u := hw u hu
  rw [add_dotProduct] at hxu
  linarith

/-- **Proposition 6.4.6(1)**, the easy half at lattice points: if `d m = ∑_j n_j a_j + w` with `∑_j n_j = d ≥ 1` and `w ∈ S_σ`, then `m` lies in the Newton polyhedron. -/
theorem mem_newtonPolyhedron_of_nsmul_sub_sum_mem_monoid {σ : PointedCone ℝ (Fin r → ℝ)}
    {a : Fin q → Fin r → ℤ} {m : Fin r → ℤ} {d : ℕ} (hd : 0 < d) (n : Fin q → ℕ)
    (hn : ∑ j, n j = d) (hw : d • m - ∑ j, n j • a j ∈ monoid σ) :
    toReal m ∈ newtonPolyhedron σ a := by
  set w := d • m - ∑ j, n j • a j with hw_def
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine ⟨∑ j, ((n j : ℝ) / d) • toReal (a j), ?_, (1 / (d : ℝ)) • toReal w, ?_, ?_⟩
  · refine (convex_convexHull ℝ _).sum_mem (fun j _ => by positivity) ?_
      fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, hn, div_self hd'.ne']
  · intro u hu
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_nonneg (by positivity) (hw u hu)
  · funext i
    have hwi : (toReal w i : ℝ) = d * m i - ∑ j, (n j : ℝ) * a j i := by
      simp [w, toReal, Finset.sum_apply]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hwi]
    simp only [toReal, div_mul_eq_mul_div, one_mul]
    rw [← Finset.sum_div, ← add_div, div_eq_iff hd'.ne']
    ring

/-- A nonnegative rational combination of the generators of `σ = ⟨s⟩` lies in `σ`. -/
theorem toReal_mem_cone_of_eq_sum {s : Finset (Fin r → ℤ)} {U : Fin r → ℤ}
    (c : (Fin r → ℤ) → ℚ) (hc : ∀ v ∈ s, 0 ≤ c v) (h : toRat U = ∑ v ∈ s, c v • toRat v) :
    toReal U ∈ cone s := by
  have hreal : toReal U = ∑ v ∈ s, (c v : ℝ) • toReal v := by
    funext i
    have h' := congrArg (fun w : Fin r → ℚ => ((w i : ℚ) : ℝ)) h
    simp only [toRat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast] at h'
    simpa [toReal, Finset.sum_apply] using h'
  rw [hreal]
  exact Submodule.sum_mem _ fun v hv =>
    (cone s).smul_mem (by exact_mod_cast hc v hv : (0 : ℝ) ≤ c v) (toReal_mem_cone hv)

/-- Duality at lattice points: an integer vector that is nonnegative on `S_σ`, `σ = ⟨s⟩`, lies in `σ`. Otherwise Farkas' lemma gives a rational form, and after clearing denominators a lattice point of `S_σ`, negative at it. -/
theorem toReal_mem_cone_of_forall_monoid {s : Finset (Fin r → ℤ)} {U : Fin r → ℤ}
    (hU : ∀ w ∈ monoid (cone s), 0 ≤ w ⬝ᵥ U) : toReal U ∈ cone s := by
  classical
  by_contra hns
  obtain ⟨M, hM, hMU⟩ := farkas_finset s toRat (toRat U) fun c hc hcU =>
    hns (toReal_mem_cone_of_eq_sum c hc hcU)
  obtain ⟨d, hd, Z, hZ⟩ := exists_intCast_eq_nat_mul Finset.univ M
  have hcast : ∀ v : Fin r → ℤ, ((Z ⬝ᵥ v : ℤ) : ℚ) = d * (M ⬝ᵥ toRat v) := fun v => by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hZ _ (Finset.mem_univ _), toRat,
      Finset.mul_sum, mul_assoc]
  have hZs : Z ∈ monoid (cone s) := mem_monoid_cone_iff.2 fun v hv => by
    have : (0 : ℚ) ≤ ((Z ⬝ᵥ v : ℤ) : ℚ) := by
      rw [hcast]
      exact mul_nonneg (Nat.cast_nonneg _) (hM v hv)
    exact_mod_cast this
  have h1 : ((Z ⬝ᵥ U : ℤ) : ℚ) < 0 := by
    rw [hcast]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 hd) hMU
  have h2 : (0 : ℚ) ≤ ((Z ⬝ᵥ U : ℤ) : ℚ) := by exact_mod_cast hU Z hZs
  linarith

/-- Farkas' lemma for the Newton polyhedron at a lattice point `m`. Either `d m = ∑_j n_j a_j + w` with `∑_j n_j = d ≥ 1` and `w ∈ S_σ`, or there are `U ∈ ℤ^r` and `τ ∈ ℤ` with `⟨w, U⟩ ≥ 0` on `S_σ`, `τ + ⟨a_j, U⟩ ≥ 0` for all `j` and `τ + ⟨m, U⟩ < 0`. -/
theorem exists_rep_or_exists_weight (s : Finset (Fin r → ℤ)) (a : Fin q → Fin r → ℤ)
    (m : Fin r → ℤ) :
    (∃ d : ℕ, 0 < d ∧ ∃ n : Fin q → ℕ, ∑ j, n j = d ∧
      d • m - ∑ j, n j • a j ∈ monoid (cone s)) ∨
    ∃ (U : Fin r → ℤ) (τ : ℤ), (∀ w ∈ monoid (cone s), 0 ≤ w ⬝ᵥ U) ∧
      (∀ j, 0 ≤ τ + a j ⬝ᵥ U) ∧ τ + m ⬝ᵥ U < 0 := by
  classical
  obtain ⟨G₀, hG, hG₀⟩ := AddMonoid.fg_iff.1 (fg_monoid s)
  set G := hG₀.toFinset
  set T : Finset (Fin q ⊕ monoid (cone s)) := Finset.univ.disjSum G with hT
  let S : Fin q ⊕ monoid (cone s) → Fin (r + 1) → ℚ :=
    Sum.elim (fun j => Matrix.vecCons 1 (toRat (a j))) fun w => Matrix.vecCons 0 (toRat w)
  have hinl : ∀ j, Sum.inl j ∈ T := fun j => Finset.inl_mem_disjSum.2 (Finset.mem_univ j)
  have hinr : ∀ w ∈ G, Sum.inr w ∈ T := fun w hw => Finset.inr_mem_disjSum.2 hw
  by_cases h : ∃ c : Fin q ⊕ monoid (cone s) → ℚ, (∀ i ∈ T, 0 ≤ c i) ∧
      Matrix.vecCons 1 (toRat m) = ∑ i ∈ T, c i • S i
  · left
    obtain ⟨c, hc, hcm⟩ := h
    rw [hT, Finset.sum_disjSum] at hcm
    have h0 : (1 : ℚ) = ∑ j, c (Sum.inl j) := by
      have := congrFun hcm 0
      simpa [S, Finset.sum_apply] using this
    have hs : ∀ i : Fin r, (m i : ℚ) = ∑ j, c (Sum.inl j) * a j i +
        ∑ w ∈ G, c (Sum.inr w) * (w : Fin r → ℤ) i := fun i => by
      have := congrFun hcm i.succ
      simpa [S, Finset.sum_apply, toRat] using this
    obtain ⟨d, hd, z, hz⟩ := exists_intCast_eq_nat_mul T c
    have hzn : ∀ i ∈ T, (((z i).toNat : ℕ) : ℚ) = d * c i := fun i hi => by
      have h0z : 0 ≤ z i := by
        have : (0 : ℚ) ≤ z i := by
          rw [hz i hi]
          exact mul_nonneg (Nat.cast_nonneg _) (hc i hi)
        exact_mod_cast this
      rw [← hz i hi, ← Int.cast_natCast, Int.toNat_of_nonneg h0z]
    have hzl : ∀ j, (((z (Sum.inl j)).toNat : ℕ) : ℚ) = d * c (Sum.inl j) := fun j =>
      hzn _ (hinl j)
    refine ⟨d, hd, fun j => (z (Sum.inl j)).toNat, ?_, ?_⟩
    · have : ((∑ j, (z (Sum.inl j)).toNat : ℕ) : ℚ) = d := by
        rw [Nat.cast_sum]
        simp only [hzl]
        rw [← Finset.mul_sum, ← h0, mul_one]
      exact_mod_cast this
    · have key : d • m - ∑ j, (z (Sum.inl j)).toNat • a j =
          ∑ w ∈ G, (z (Sum.inr w)).toNat • (w : Fin r → ℤ) := by
        funext i
        apply Int.cast_injective (α := ℚ)
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, hzl]
        have h2 : ∑ w ∈ G, (((z (Sum.inr w)).toNat : ℕ) : ℚ) * (((w : Fin r → ℤ) i : ℤ) : ℚ) =
            ∑ w ∈ G, d * c (Sum.inr w) * (((w : Fin r → ℤ) i : ℤ) : ℚ) :=
          Finset.sum_congr rfl fun w hw => by rw [hzn _ (hinr w hw)]
        rw [h2, hs i, mul_add, Finset.mul_sum, Finset.mul_sum]
        simp only [mul_assoc]
        ring
      rw [key]
      exact sum_mem fun w _ => nsmul_mem w.2 _
  · right
    obtain ⟨Y, hY, hYm⟩ := farkas_finset T S _ fun c hc heq => h ⟨c, hc, heq⟩
    obtain ⟨d, hd, Z, hZ⟩ := exists_intCast_eq_nat_mul Finset.univ Y
    set U : Fin r → ℤ := fun i => Z i.succ
    have hcast : ∀ (e : ℤ) (v : Fin r → ℤ),
        ((e * Z 0 + v ⬝ᵥ U : ℤ) : ℚ) = d * (Y ⬝ᵥ Matrix.vecCons (e : ℚ) (toRat v)) := by
      intro e v
      rw [Matrix.dotProduct_cons, mul_add]
      simp only [Int.cast_add, Int.cast_mul, dotProduct, Int.cast_sum, U,
        hZ _ (Finset.mem_univ _), Matrix.vecHead, Matrix.vecTail, Function.comp_apply, toRat,
        Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hd' : (0 : ℚ) < d := Nat.cast_pos.2 hd
    have hG' : ∀ w ∈ G, 0 ≤ (w : Fin r → ℤ) ⬝ᵥ U := fun w hw => by
      have := hY _ (hinr w hw)
      have h' : (0 : ℚ) ≤ ((0 * Z 0 + (w : Fin r → ℤ) ⬝ᵥ U : ℤ) : ℚ) := by
        rw [hcast, Int.cast_zero]
        exact mul_nonneg hd'.le this
      rw [zero_mul, zero_add] at h'
      exact_mod_cast h'
    refine ⟨U, Z 0, fun w hw => ?_, fun j => ?_, ?_⟩
    · have key : ∀ y ∈ AddSubmonoid.closure G₀, 0 ≤ (y : Fin r → ℤ) ⬝ᵥ U := fun y hy => by
        induction hy using AddSubmonoid.closure_induction with
        | mem x hx => exact hG' x (hG₀.mem_toFinset.2 hx)
        | zero => simp
        | add x y _ _ hx hy =>
          rw [AddSubmonoid.coe_add, add_dotProduct]
          exact add_nonneg hx hy
      exact key ⟨w, hw⟩ (by rw [hG]; exact AddSubmonoid.mem_top _)
    · have := hY _ (hinl j)
      have h' : (0 : ℚ) ≤ ((1 * Z 0 + a j ⬝ᵥ U : ℤ) : ℚ) := by
        rw [hcast, Int.cast_one]
        exact mul_nonneg hd'.le this
      rw [one_mul] at h'
      exact_mod_cast h'
    · have h' : ((1 * Z 0 + m ⬝ᵥ U : ℤ) : ℚ) < 0 := by
        rw [hcast, Int.cast_one]
        exact mul_neg_of_pos_of_neg hd' hYm
      rw [one_mul] at h'
      exact_mod_cast h'

/-- **Proposition 6.4.6(1)**, the rational vertex step: a lattice point `m` with `m(u) ≥ h(u)` on `σ = ⟨s⟩` has `d m = ∑_j n_j a_j + w` with `n_j ∈ ℕ`, `∑_j n_j = d ≥ 1` and `w ∈ S_σ`. -/
theorem exists_nsmul_sub_sum_mem_monoid {s : Finset (Fin r → ℤ)} {a : Fin q → Fin r → ℤ}
    {m : Fin r → ℤ} (hm : IsNewtonPoint (cone s) a m) :
    ∃ d : ℕ, 0 < d ∧ ∃ n : Fin q → ℕ, ∑ j, n j = d ∧
      d • m - ∑ j, n j • a j ∈ monoid (cone s) := by
  refine (exists_rep_or_exists_weight s a m).resolve_right ?_
  rintro ⟨U, τ, hU, ha, hmU⟩
  obtain ⟨j, hj⟩ := hm _ (toReal_mem_cone_of_forall_monoid hU)
  rw [toReal_dotProduct, toReal_dotProduct] at hj
  have hj' : a j ⬝ᵥ U ≤ m ⬝ᵥ U := by exact_mod_cast hj
  linarith [ha j]

/-- **Proposition 6.4.6(1)** at lattice points: `m ∈ P` if and only if `m(u) ≥ h(u)` for all `u ∈ σ`. -/
theorem toReal_mem_newtonPolyhedron_iff {s : Finset (Fin r → ℤ)} {a : Fin q → Fin r → ℤ}
    {m : Fin r → ℤ} : toReal m ∈ newtonPolyhedron (cone s) a ↔ IsNewtonPoint (cone s) a m := by
  refine ⟨fun h u hu => exists_le_of_mem_newtonPolyhedron h hu, fun h => ?_⟩
  obtain ⟨d, hd, n, hn, hw⟩ := exists_nsmul_sub_sum_mem_monoid h
  exact mem_newtonPolyhedron_of_nsmul_sub_sum_mem_monoid hd n hn hw

/-- A continuous linear form `f` on `ℝ^r` is `y ↦ ⟨y, g⟩` with `g_i = f(e_i)`. -/
theorem exists_dotProduct_eq_strongDual (f : StrongDual ℝ (Fin r → ℝ)) :
    ∃ g : Fin r → ℝ, ∀ y, y ⬝ᵥ g = f y :=
  ⟨fun i => f fun j => if i = j then 1 else 0, fun y => by
    rw [show f y = (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) y from rfl, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; rfl⟩

/-- If `u < a + t b` for all `t ≥ 0`, then `b ≥ 0`. -/
theorem nonneg_of_forall_lt_add_mul {u a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → u < a + t * b) : 0 ≤ b := by
  by_contra! hb
  have e : |a - u| / -b * b = -|a - u| := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hb.ne, mul_neg, mul_one]
  have := h _ (div_nonneg (abs_nonneg (a - u)) (neg_nonneg.2 hb.le))
  linarith [le_abs_self (a - u)]

/-- The dual cone `σ^∨` is closed. -/
theorem isClosed_dual (σ : PointedCone ℝ (Fin r → ℝ)) : IsClosed (dual σ : Set (Fin r → ℝ)) := by
  have e : (dual σ : Set (Fin r → ℝ)) = ⋂ u ∈ σ, {m | 0 ≤ m ⬝ᵥ u} := by
    ext m
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_dual
  rw [e]
  exact isClosed_biInter fun u _ =>
    isClosed_le continuous_const (continuous_id.dotProduct continuous_const)

/-- Duality (C1) for `σ = ⟨s⟩`: a point that is nonnegative on `σ^∨` lies in `σ`, by the separation theorem, since `σ` is closed. -/
theorem mem_cone_of_forall_dual {s : Finset (Fin r → ℤ)} {x : Fin r → ℝ}
    (hx : ∀ m ∈ dual (cone s), 0 ≤ m ⬝ᵥ x) : x ∈ cone s := by
  by_contra hxσ
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_point_closed (cone s).convex (isClosed_cone s) hxσ
  obtain ⟨g, hg⟩ := exists_dotProduct_eq_strongDual f
  have hgσ : g ∈ dual (cone s) := fun y hy => by
    rw [dotProduct_comm, hg]
    refine nonneg_of_forall_lt_add_mul (u := u) (a := 0) fun t ht => ?_
    rw [zero_add, ← smul_eq_mul, ← f.map_smul]
    exact hux _ ((cone s).smul_mem ht hy)
  have hu : u < 0 := by simpa using hux 0 (zero_mem _)
  have := hx g hgσ
  rw [dotProduct_comm, hg] at this
  linarith

/-- The Newton polyhedron is convex. -/
theorem convex_newtonPolyhedron (σ : PointedCone ℝ (Fin r → ℝ)) (a : Fin q → Fin r → ℤ) :
    Convex ℝ (newtonPolyhedron σ a) :=
  (convex_convexHull ℝ _).add (dual σ).convex

/-- The Newton polyhedron is closed, as the sum of a compact convex set and a closed cone. -/
theorem isClosed_newtonPolyhedron (σ : PointedCone ℝ (Fin r → ℝ)) (a : Fin q → Fin r → ℤ) :
    IsClosed (newtonPolyhedron σ a) :=
  (isClosed_dual σ).add_left_of_isCompact ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ))

/-- **Proposition 6.4.6(1)**: `P = {m ∈ M_ℝ : m(u) ≥ h(u) for all u ∈ σ}` for `σ = ⟨s⟩`. If `m ∉ P`, the separation theorem for the closed convex set `P` gives a linear form `u` with `u(m) < inf_P u`; since `P + σ^∨ = P`, `u ≥ 0` on `σ^∨`, so `u ∈ σ` by duality, and `m(u) < min_j a_j(u) = h(u)`. -/
theorem mem_newtonPolyhedron_iff {s : Finset (Fin r → ℤ)} {a : Fin q → Fin r → ℤ}
    {m : Fin r → ℝ} :
    m ∈ newtonPolyhedron (cone s) a ↔ ∀ u ∈ cone s, ∃ j, toReal (a j) ⬝ᵥ u ≤ m ⬝ᵥ u := by
  refine ⟨fun h u hu => exists_le_of_mem_newtonPolyhedron h hu, fun h => ?_⟩
  by_contra hm
  obtain ⟨f, c, hfc, hcf⟩ := geometric_hahn_banach_point_closed
    (convex_newtonPolyhedron _ a) (isClosed_newtonPolyhedron _ a) hm
  obtain ⟨g, hg⟩ := exists_dotProduct_eq_strongDual f
  have ha : ∀ j, toReal (a j) ∈ newtonPolyhedron (cone s) a := fun j =>
    ⟨_, subset_convexHull ℝ _ (Set.mem_range_self j), 0, (dual (cone s)).zero_mem, add_zero _⟩
  obtain ⟨j₀, -⟩ := h 0 (zero_mem _)
  have hgσ : g ∈ cone s := mem_cone_of_forall_dual fun w hw => by
    rw [hg]
    refine nonneg_of_forall_lt_add_mul (u := c) (a := f (toReal (a j₀))) fun t ht => ?_
    rw [← smul_eq_mul, ← f.map_smul, ← map_add]
    exact hcf _ ⟨_, subset_convexHull ℝ _ (Set.mem_range_self j₀), t • w,
      (dual (cone s)).smul_mem ht hw, rfl⟩
  obtain ⟨j, hj⟩ := h g hgσ
  rw [hg, hg] at hj
  linarith [hcf _ (ha j)]

end Polyhedron

section Weight

variable (A : Type u) [CommRing A] {σ : PointedCone ℝ (Fin r → ℝ)} {U : Fin r → ℤ}
  (hU : ∀ w ∈ monoid σ, 0 ≤ w ⬝ᵥ U)

/-- The elements of `A[S_σ]` of weight at least `c` for the monomial valuation `v_U`: all their exponents `m` have `⟨m, U⟩ ≥ c`. It is an ideal since `U` is nonnegative on `S_σ`. -/
def weightIdeal (c : ℤ) : Ideal (AddMonoidAlgebra A (monoid σ)) where
  carrier := {f | ∀ x ∈ f.coeff.support, c ≤ (x : Fin r → ℤ) ⬝ᵥ U}
  add_mem' {f g} hf hg x hx := by
    classical
    rw [AddMonoidAlgebra.coeff_add] at hx
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    exacts [hf x h, hg x h]
  zero_mem' x hx := by simp at hx
  smul_mem' b f hf x hx := by
    classical
    rw [smul_eq_mul] at hx
    obtain ⟨y, -, z, hz, rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset b f hx)
    rw [AddSubmonoid.coe_add, add_dotProduct]
    linarith [hU y y.2, hf z hz]

variable {A hU}

theorem weightIdeal_zero : weightIdeal A hU 0 = ⊤ :=
  eq_top_iff.2 fun _ _ x _ => hU x x.2

theorem weightIdeal_anti {c c' : ℤ} (h : c ≤ c') : weightIdeal A hU c' ≤ weightIdeal A hU c :=
  fun _ hf x hx => h.trans (hf x hx)

theorem single_mem_weightIdeal {c : ℤ} {x : monoid σ} (b : A)
    (hx : c ≤ (x : Fin r → ℤ) ⬝ᵥ U) : AddMonoidAlgebra.single x b ∈ weightIdeal A hU c :=
  fun y hy => by
    classical
    rw [AddMonoidAlgebra.coeff_single] at hy
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
    exact hx

/-- The weight `v_U` is superadditive: `v_U(f g) ≥ v_U(f) + v_U(g)`. -/
theorem mul_mem_weightIdeal {c c' : ℤ} {f g : AddMonoidAlgebra A (monoid σ)} (hf : f ∈ weightIdeal A hU c)
    (hg : g ∈ weightIdeal A hU c') : f * g ∈ weightIdeal A hU (c + c') := fun x hx => by
  classical
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hx)
  rw [AddSubmonoid.coe_add, add_dotProduct]
  linarith [hf y hy, hg z hz]

theorem pow_mem_weightIdeal {c : ℤ} {f : AddMonoidAlgebra A (monoid σ)} (hf : f ∈ weightIdeal A hU c) (n : ℕ) :
    f ^ n ∈ weightIdeal A hU (n * c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, weightIdeal_zero]; trivial
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightIdeal ih hf

/-- If all exponents of `f` have weight at most `c`, all exponents of `f ^ n` have weight at most `n c`. -/
theorem le_of_mem_support_pow {c : ℤ} {f : AddMonoidAlgebra A (monoid σ)}
    (hf : ∀ x ∈ f.coeff.support, (x : Fin r → ℤ) ⬝ᵥ U ≤ c) (n : ℕ) :
    ∀ x ∈ (f ^ n).coeff.support, (x : Fin r → ℤ) ⬝ᵥ U ≤ n * c := by
  classical
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    rw [Finset.mem_zero.1 (AddMonoidAlgebra.support_coeff_one_subset hx)]
    simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ f hx)
    rw [AddSubmonoid.coe_add, add_dotProduct, Nat.cast_succ, add_mul, one_mul]
    linarith [ih y hy, hf z hz]

/-- The weight `v_U` is multiplicative on powers, since `A[S_σ]` is a domain: if `v_U(f) = c`, then `v_U(f ^ n) = n c`. The part of `f` of weight `c` has nonzero powers, of weight exactly `n c`, and the rest of `f ^ n` has weight above `n c`. -/
theorem pow_not_mem_weightIdeal [IsDomain A] {c : ℤ} {f : AddMonoidAlgebra A (monoid σ)} (hf : f ∈ weightIdeal A hU c)
    {x₀ : monoid σ} (hx₀ : x₀ ∈ f.coeff.support) (hc : (x₀ : Fin r → ℤ) ⬝ᵥ U = c) (n : ℕ) :
    f ^ n ∉ weightIdeal A hU (n * c + 1) := by
  classical
  set f₀ := ∑ x ∈ f.coeff.support.filter (fun x : monoid σ => (x : Fin r → ℤ) ⬝ᵥ U = c),
    AddMonoidAlgebra.single x (f.coeff x)
  set f₁ := ∑ x ∈ f.coeff.support.filter (fun x : monoid σ => ¬ (x : Fin r → ℤ) ⬝ᵥ U = c),
    AddMonoidAlgebra.single x (f.coeff x)
  have hsum : f₀ + f₁ = f := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact AddMonoidAlgebra.sum_coeff_single f
  have hf₁ : f₁ ∈ weightIdeal A hU (c + 1) := Ideal.sum_mem _ fun x hx => by
    obtain ⟨hx, hne⟩ := Finset.mem_filter.1 hx
    exact single_mem_weightIdeal _ (lt_of_le_of_ne (hf x hx) (Ne.symm hne))
  have hf₀ : f₀ ∈ weightIdeal A hU c := Ideal.sum_mem _ fun x hx =>
    single_mem_weightIdeal _ (Finset.mem_filter.1 hx).2.ge
  have hf₀le : ∀ x ∈ f₀.coeff.support, (x : Fin r → ℤ) ⬝ᵥ U ≤ c := by
    intro x hx
    rw [AddMonoidAlgebra.coeff_sum] at hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [AddMonoidAlgebra.coeff_single] at hxy
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hxy)]
    exact (Finset.mem_filter.1 hy).2.le
  have hf₀0 : f₀ ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hsum
    have := (hsum ▸ hf₁) x₀ hx₀
    omega
  intro hn
  have hgeom : f ^ n - f₀ ^ n ∈ weightIdeal A hU (n * c + 1) := by
    rw [← geom_sum₂_mul, show f - f₀ = f₁ by rw [← hsum, add_sub_cancel_left]]
    have hs : (∑ i ∈ Finset.range n, f ^ i * f₀ ^ (n - 1 - i)) ∈
        weightIdeal A hU (((n : ℤ) - 1) * c) := Ideal.sum_mem _ fun i hi => by
      have hi := Finset.mem_range.1 hi
      have e : ((n : ℤ) - 1) * c = i * c + ((n - 1 - i : ℕ) : ℤ) * c := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + i ≤ n)]
        push_cast
        ring
      rw [e]
      exact mul_mem_weightIdeal (pow_mem_weightIdeal hf i) (pow_mem_weightIdeal hf₀ _)
    have e : (n : ℤ) * c + 1 = ((n : ℤ) - 1) * c + (c + 1) := by ring
    rw [e]
    exact mul_mem_weightIdeal hs hf₁
  have h₀ : f₀ ^ n ∈ weightIdeal A hU (n * c + 1) := by
    have := sub_mem hn hgeom
    rwa [sub_sub_cancel] at this
  obtain ⟨x, hx⟩ : (f₀ ^ n).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => pow_ne_zero n hf₀0
      (by rw [← AddMonoidAlgebra.coeff_inj, h, AddMonoidAlgebra.coeff_zero])
  linarith [h₀ x hx, le_of_mem_support_pow hf₀le n x hx]

end Weight

section MonomialIdeal

variable (A : Type u) [CommRing A] {s : Finset (Fin r → ℤ)}

/-- The monomial ideal `I = (χ^{a_1}, ..., χ^{a_q})` of `A[S_σ]`. -/
noncomputable def monomialIdeal (a : Fin q → monoid (cone s)) : Ideal (AddMonoidAlgebra A (monoid (cone s))) :=
  Ideal.span (Set.range fun j => AddMonoidAlgebra.single (a j) (1 : A))

variable {A}

/-- If `τ + ⟨a_j, U⟩ ≥ 0` for all `j`, then `v_U(I^i) ≥ -i τ`. -/
theorem monomialIdeal_pow_le {U : Fin r → ℤ} (hU : ∀ w ∈ monoid (cone s), 0 ≤ w ⬝ᵥ U)
    (a : Fin q → monoid (cone s)) {τ : ℤ} (ha : ∀ j, 0 ≤ τ + (a j : Fin r → ℤ) ⬝ᵥ U) (i : ℕ) :
    monomialIdeal A a ^ i ≤ weightIdeal A hU (i * -τ) := by
  have hle : monomialIdeal A a ≤ weightIdeal A hU (-τ) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => single_mem_weightIdeal 1 (by linarith [ha j]))
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, weightIdeal_zero, Ideal.one_eq_top]
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact Ideal.mul_le.2 fun x hx y hy => mul_mem_weightIdeal (ih hx) (hle hy)

/-- **Proposition 6.4.6(1)**: for a lattice point `x ∈ S_σ` of the Newton polyhedron, `χ^x` is integral over `I`. With `d x = ∑_j n_j a_j + w`, `χ^x` is a root of `X^d - χ^{d x}` and `χ^{d x} = χ^w ∏_j (χ^{a_j})^{n_j} ∈ I^d`. -/
theorem single_mem_integralClosure_of_isNewtonPoint (a : Fin q → monoid (cone s))
    {x : monoid (cone s)} (hx : IsNewtonPoint (cone s) (fun j => (a j : Fin r → ℤ)) x) :
    AddMonoidAlgebra.single x (1 : A) ∈ Algebra.integralClosurePow (monomialIdeal A a) 1 := by
  classical
  obtain ⟨d, hd, n, hn, hw⟩ := exists_nsmul_sub_sum_mem_monoid hx
  set w : monoid (cone s) := ⟨_, hw⟩
  have hdx : d • x = w + ∑ j, n j • a j := Subtype.ext (by
    simp only [w, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, AddSubmonoid.coe_finsetSum,
      sub_add_cancel])
  have hprod : ∀ t : Finset (Fin q), AddMonoidAlgebra.single (∑ j ∈ t, n j • a j) (1 : A) =
      ∏ j ∈ t, AddMonoidAlgebra.single (a j) (1 : A) ^ n j := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddMonoidAlgebra.one_def]
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ih, AddMonoidAlgebra.single_pow, one_pow,
        AddMonoidAlgebra.single_mul_single, one_mul]
  have hpow : AddMonoidAlgebra.single x (1 : A) ^ d ∈ monomialIdeal A a ^ d := by
    rw [AddMonoidAlgebra.single_pow, one_pow, hdx, ← mul_one (1 : A),
      ← AddMonoidAlgebra.single_mul_single, hprod, ← hn, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.mul_mem_left _ _
      (Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _)
  refine Algebra.mem_integralClosurePow_of_eq_zero d
    (fun j => if j = 0 then -AddMonoidAlgebra.single x (1 : A) ^ d else 0) (fun j _ => ?_) ?_
  · split_ifs with h
    · rw [h, Nat.sub_zero, one_mul]
      exact neg_mem (Algebra.pow_le_integralClosurePow _ _ hpow)
    · exact zero_mem _
  · rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [ite_eq_right hj, zero_mul])
      (fun h => absurd (Finset.mem_range.2 hd) h), ite_eq_left rfl, pow_zero, mul_one, add_neg_cancel]

/-- **Proposition 6.4.6(1)**: every exponent of an element of `Ī` lies in the Newton polyhedron. Otherwise Farkas' lemma gives a weight `U ≥ 0` on `S_σ` and `τ` with `v_U(I) ≥ -τ > v_U(f)`, which contradicts an equation of integral dependence `f^N + ∑_{j < N} c_j f^j = 0` with `c_j ∈ I^{N - j}`. -/
theorem isNewtonPoint_of_mem_integralClosure [IsDomain A] (a : Fin q → monoid (cone s))
    {f : AddMonoidAlgebra A (monoid (cone s))} (hf : f ∈ Algebra.integralClosurePow (monomialIdeal A a) 1)
    {x : monoid (cone s)} (hx : x ∈ f.coeff.support) :
    IsNewtonPoint (cone s) (fun j => (a j : Fin r → ℤ)) x := by
  classical
  by_contra hnot
  obtain ⟨U, τ, hU, ha, hxU⟩ := id (exists_rep_or_exists_weight s (fun j => (a j : Fin r → ℤ)) x)
    |>.resolve_left fun ⟨d, hd, n, hn, hw⟩ =>
      hnot (toReal_mem_newtonPolyhedron_iff.1 (mem_newtonPolyhedron_of_nsmul_sub_sum_mem_monoid
        hd n hn hw))
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image f.coeff.support
    (fun y : monoid (cone s) => (y : Fin r → ℤ) ⬝ᵥ U) ⟨x, hx⟩
  set c := (x₀ : Fin r → ℤ) ⬝ᵥ U with hc
  have hfc : f ∈ weightIdeal A hU c := fun y hy => hmin y hy
  have hcτ : c + 1 ≤ -τ := by linarith [hmin x hx]
  obtain ⟨N, b, hb, heq⟩ := Algebra.exists_eq_zero_of_mem_integralClosurePow hf
  refine pow_not_mem_weightIdeal hfc hx₀ rfl N ?_
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun j hj => ?_)
  have hjN := Finset.mem_range.1 hj
  have h1 := monomialIdeal_pow_le hU a ha (N - j) (by simpa using hb j)
  refine weightIdeal_anti ?_ (mul_mem_weightIdeal h1 (pow_mem_weightIdeal hfc j))
  rw [Nat.cast_sub hjN.le]
  have hj : (j : ℤ) + 1 ≤ N := by exact_mod_cast hjN
  have h3 : ((N : ℤ) - j) * (c + 1) ≤ ((N : ℤ) - j) * -τ :=
    mul_le_mul_of_nonneg_left hcτ (by linarith)
  have e : ((N : ℤ) - j) * -τ + j * c - (N * c + 1) =
      (((N : ℤ) - j) * -τ - ((N : ℤ) - j) * (c + 1)) + ((N : ℤ) - j - 1) := by ring
  linarith

/-- **Proposition 6.4.6(1)**: `Ī = ⊕_{m ∈ P ∩ M} A χ^m`. An element of `A[S_σ]` is integral over the monomial ideal `I` if and only if all its exponents lie in the Newton polyhedron. -/
theorem mem_integralClosure_monomialIdeal_iff [IsDomain A] (a : Fin q → monoid (cone s))
    {f : AddMonoidAlgebra A (monoid (cone s))} :
    f ∈ Algebra.integralClosurePow (monomialIdeal A a) 1 ↔
      ∀ x ∈ f.coeff.support, IsNewtonPoint (cone s) (fun j => (a j : Fin r → ℤ)) x := by
  refine ⟨fun hf x hx => isNewtonPoint_of_mem_integralClosure a hf hx, fun h => ?_⟩
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [show AddMonoidAlgebra.single x (f.coeff x) =
      AddMonoidAlgebra.single 0 (f.coeff x) * AddMonoidAlgebra.single x 1 by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]]
  exact Ideal.mul_mem_left _ _ (single_mem_integralClosure_of_isNewtonPoint a (h x hx))

end MonomialIdeal

end Toric

end Singularity
