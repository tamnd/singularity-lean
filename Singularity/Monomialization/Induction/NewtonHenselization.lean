/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Unramified.Field
import Singularity.Monomialization.Induction.Newton
import Singularity.Monomialization.OneVariable.Measure

/-!
# The Newton zero lies in the henselization

The second half of item (H6) of Proposition 14.1.4 of Volume 10 of the handbook. Let `G = (G_1, …, G_m)` be polynomials over `𝒪 = {|a| ≤ 1}` in the big field `Ω = κ((t^ℝ))`, let `a ∈ Ω^m` with `|a| ≤ 1` and `|G(a)| < |J(a)|^2`, and let `θ` be the common zero of the `G_i` with `|θ - a| < |J(a)|` (`existsUnique_newton`). If the coefficients of the `G_i` and the `a_j` lie in a subfield `l` of `Ω`, then every `θ_j` lies in the henselization `l^h` of `l` in `Ω`.

## Main results

* `derivation_aeval_eq_sum`: the chain rule `D(P(x)) = Σ_j ∂P/∂X_j(x) D x_j` for a derivation `D`.
* `isSeparable_of_det_ne_zero`: a common zero `θ` of `P_1, …, P_m ∈ F[X_1, …, X_m]` with `det(∂P_i/∂X_j(θ)) ≠ 0` has every `θ_j` separable algebraic over `F`.
* `newton_mem_henselizationIn`: Proposition 14.1.4 (H6), `θ_j ∈ l^h`.

## The proof

The proof is the book's. The Newton iterates `a_n` lie in `l^m`, because each step `b ↦ b - J(b)^{-1} adj DG(b) G(b)` only uses field operations and the coefficients of the `G_i`, and they converge to `θ` (`exists_newton_limit`), so `θ_j` is a limit of elements of `l`. Let `L = l(θ_1, …, θ_m)`. The equations `G_i(θ) = 0` give `Σ_j ∂G_i/∂X_j(θ) dθ_j = 0` in the module of differentials `Ω_{L/l}`, and the Jacobian matrix at `θ` is invertible, so every `dθ_j` vanishes. The `dθ_j` span `Ω_{L/l}`, so `Ω_{L/l} = 0`, and a finitely generated field extension with no differentials is separable algebraic (`Algebra.FormallyUnramified.isSeparable`). Then (H1), `mem_henselizationIn_of_forall_absVal_sub_lt`, puts the separable limit `θ_j` in `l^h`.

## Choices

The book phrases the hypothesis on `G` as "the coefficients of the `G_i` lie in `F`"; here `G_i` is a polynomial over `𝒪`, as in `existsUnique_newton`, and the hypothesis says that each of its coefficients lies in `l`. The subfield `F` of the book is an intermediate field `l` of `Ω` over `k`, as in (H1), `mem_henselizationIn_of_forall_absVal_sub_lt`; taking `k` to be the prime field covers every subfield. The separability step is stated for any field extension `E / F` and any square system over `F`, since it is pure algebra.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open NNReal MvPolynomial Matrix

namespace Singularity.Monomialization

section Separable

/-- The chain rule for a derivation `D`: `D(P(x)) = Σ_j ∂P/∂X_j(x) D x_j`. -/
theorem derivation_aeval_eq_sum {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {m : ℕ}
    (D : Derivation R A M) (x : Fin m → A) (P : MvPolynomial (Fin m) R) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) • D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval x (pderiv j (p * X n)) =
        x n * aeval x (pderiv j p) + if j = n then aeval x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add,
        map_mul, map_mul, aeval_X, add_comm]
      by_cases h : n = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, Finset.smul_sum]
    simp only [h1, add_smul, Finset.sum_add_distrib, mul_smul, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]

/-- Cramer's rule for vectors in a module: if `Σ_k A_ik w_k = 0` for all `i`, then `det A • w_j = 0`. -/
theorem det_smul_eq_zero_of_forall_sum_eq_zero {L M : Type*} [CommRing L] [AddCommGroup M]
    [Module L M] {m : ℕ} (A : Matrix (Fin m) (Fin m) L) (w : Fin m → M)
    (h : ∀ i, ∑ k, A i k • w k = 0) (j : Fin m) : A.det • w j = 0 := by
  calc A.det • w j = ∑ k, (A.adjugate * A) j k • w k := by
        rw [Matrix.adjugate_mul]
        simp [Matrix.one_apply, ite_smul]
    _ = ∑ i, A.adjugate j i • ∑ k, A i k • w k := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [h]

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A derivation of `F(θ_1, …, θ_m)` over `F` that kills every `θ_j` is `0`. -/
theorem derivation_eq_zero_of_adjoin {m : ℕ} {θ : Fin m → E} {M : Type*} [AddCommGroup M]
    [Module (IntermediateField.adjoin F (Set.range θ)) M] [Module F M]
    [IsScalarTower F (IntermediateField.adjoin F (Set.range θ)) M]
    (D : Derivation F (IntermediateField.adjoin F (Set.range θ)) M)
    (hD : ∀ j, D ⟨θ j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ = 0)
    (x : IntermediateField.adjoin F (Set.range θ)) : D x = 0 := by
  obtain ⟨x, hx⟩ := x
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hD j
  | algebraMap c => exact D.map_algebraMap c
  | add x y hx hy ihx ihy => exact (D.map_add ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [ihx, ihy, add_zero])
  | inv x hx ih => exact (D.leibniz_inv ⟨x, hx⟩).trans (by rw [ih, smul_zero])
  | mul x y hx hy ihx ihy =>
    exact (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [ihx, ihy, smul_zero, smul_zero, add_zero])

/-- A common zero `θ` of `P_1, …, P_m ∈ F[X_1, …, X_m]` at which the Jacobian determinant `det(∂P_i/∂X_j(θ))` is not `0` has coordinates separable algebraic over `F`: the module of differentials of `F(θ_1, …, θ_m)` over `F` is `0`. -/
theorem isSeparable_of_det_ne_zero {m : ℕ} {θ : Fin m → E}
    {P : Fin m → MvPolynomial (Fin m) F} (hP : ∀ i, aeval θ (P i) = 0)
    (hJ : (Matrix.of fun i j => aeval θ (pderiv j (P i))).det ≠ 0) (j : Fin m) :
    IsSeparable F (θ j) := by
  let L := IntermediateField.adjoin F (Set.range θ)
  let θL : Fin m → L := fun j => ⟨θ j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
  have hval : ∀ Q : MvPolynomial (Fin m) F, algebraMap L E (aeval θL Q) = aeval θ Q :=
    fun Q => (aeval_algebraMap_apply E θL Q).symm
  have hPL : ∀ i, aeval θL (P i) = 0 := fun i => (algebraMap L E).injective (by
    rw [hval, hP, map_zero])
  let A : Matrix (Fin m) (Fin m) L := Matrix.of fun i k => aeval θL (pderiv k (P i))
  have hA : A.det ≠ 0 := by
    intro h0
    apply hJ
    have h1 : (A.map (algebraMap L E)).det = 0 :=
      (RingHom.map_det (algebraMap L E) A).symm.trans (by rw [h0, map_zero])
    have h2 : A.map (algebraMap L E) = Matrix.of fun i j => aeval θ (pderiv j (P i)) :=
      Matrix.ext fun i k => hval (pderiv k (P i))
    rwa [h2] at h1
  have h0 : ∀ i, ∑ k, A i k • KaehlerDifferential.D F L (θL k) = 0 := fun i => by
    have h := derivation_aeval_eq_sum (KaehlerDifferential.D F L) θL (P i)
    rw [hPL, map_zero] at h
    exact h.symm
  have hw : ∀ j, KaehlerDifferential.D F L (θL j) = 0 := fun j =>
    (smul_eq_zero.1 (det_smul_eq_zero_of_forall_sum_eq_zero A _ h0 j)).resolve_left hA
  have htop : (⊤ : Submodule L Ω[L⁄F]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact derivation_eq_zero_of_adjoin (KaehlerDifferential.D F L) hw x
  have : Algebra.FormallyUnramified F L :=
    ⟨subsingleton_of_forall_eq 0 fun ω => (Submodule.eq_bot_iff _).1 htop ω Submodule.mem_top⟩
  have : Algebra.EssFiniteType F L :=
    inferInstanceAs (Algebra.EssFiniteType F (IntermediateField.adjoin F (Set.range θ)))
  have : Algebra.IsSeparable F L := Algebra.FormallyUnramified.isSeparable F L
  have h := Algebra.IsSeparable.isSeparable F (θL j)
  rwa [IsSeparable, IntermediateField.minpoly_eq] at h

end Separable

section Newton

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {m : ℕ}
  {l : IntermediateField k (HahnSeries ℝ κ)}

/-- A polynomial over `𝒪` whose coefficients lie in a subfield `l` of `Ω` comes from a polynomial over `l`. -/
theorem exists_map_eq_of_coeff_mem {P : MvPolynomial (Fin m) (absVal (κ := κ)).integer}
    (hP : ∀ s, (P.coeff s : HahnSeries ℝ κ) ∈ l) :
    ∃ Q : MvPolynomial (Fin m) l,
      map (algebraMap l (HahnSeries ℝ κ)) Q = map (absVal (κ := κ)).integer.subtype P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨s, -, rfl⟩ := mem_coeffs_iff.1 hc
  rw [coeff_map]
  exact ⟨⟨_, hP s⟩, rfl⟩

/-- If `Q` over `l` and `P` over `𝒪` have the same image over `Ω`, then `Q(x) = P(x)` for `x ∈ Ω^m`. -/
theorem aeval_eq_evalInt {P : MvPolynomial (Fin m) (absVal (κ := κ)).integer}
    {Q : MvPolynomial (Fin m) l}
    (hQ : map (algebraMap l (HahnSeries ℝ κ)) Q = map (absVal (κ := κ)).integer.subtype P)
    (x : Fin m → HahnSeries ℝ κ) : aeval x Q = evalInt x P := by
  rw [aeval_def, ← eval_map, hQ, eval_map]
  rfl

variable {G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer}

/-- If the coefficients of the `G_i` lie in `l`, a Newton step maps `l^m` to `l^m`. -/
theorem newtonStep_mem (hGl : ∀ i s, ((G i).coeff s : HahnSeries ℝ κ) ∈ l)
    {x : Fin m → HahnSeries ℝ κ} (hx : ∀ j, x j ∈ l) (j : Fin m) : newtonStep G x j ∈ l := by
  choose Q hQ using fun i => exists_map_eq_of_coeff_mem (hGl i)
  have hQ' : ∀ i k, map (algebraMap l (HahnSeries ℝ κ)) (pderiv k (Q i)) =
      map (absVal (κ := κ)).integer.subtype (pderiv k (G i)) := fun i k => by
    rw [← pderiv_map, hQ, pderiv_map]
  set x' : Fin m → l := fun j => ⟨x j, hx j⟩
  have hmem : ∀ c : l, algebraMap l (HahnSeries ℝ κ) c ∈ l := fun c => c.2
  have hev : ∀ (P : MvPolynomial (Fin m) (absVal (κ := κ)).integer) (Q : MvPolynomial (Fin m) l),
      map (algebraMap l (HahnSeries ℝ κ)) Q = map (absVal (κ := κ)).integer.subtype P →
      evalInt x P = algebraMap l (HahnSeries ℝ κ) (aeval x' Q) := fun P Q h => by
    rw [← aeval_eq_evalInt h, ← aeval_algebraMap_apply]
    rfl
  set A' : Matrix (Fin m) (Fin m) l := Matrix.of fun i k => aeval x' (pderiv k (Q i))
  have hJ : jacAt G x = A'.map (algebraMap l (HahnSeries ℝ κ)) :=
    Matrix.ext fun i k => hev _ _ (hQ' i k)
  have hdet : (jacAt G x).det = algebraMap l (HahnSeries ℝ κ) A'.det := by
    rw [hJ, RingHom.map_det]
    rfl
  have hadj : (jacAt G x).adjugate = A'.adjugate.map (algebraMap l (HahnSeries ℝ κ)) := by
    rw [hJ]
    exact (RingHom.map_adjugate _ _).symm
  rw [newtonStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdet, hadj]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine sub_mem (hx j) (mul_mem (inv_mem (hmem _)) (sum_mem fun k _ => mul_mem (hmem _) ?_))
  rw [evalVec, hev _ _ (hQ k)]
  exact hmem _

/-- **Proposition 14.1.4 (H6)**, the henselization. Let `Ω` be algebraically closed, `|a| ≤ 1` and `|G(a)| < |J(a)|^2`, and let `θ` be the common zero of the `G_i` with `|θ - a| < |J(a)|`. If the coefficients of the `G_i` and the `a_j` lie in a subfield `l` of `Ω`, then every `θ_j` lies in the henselization `l^h` of `l` in `Ω`. -/
theorem newton_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    {a θ : Fin m → HahnSeries ℝ κ} (ha : vecAbs a ≤ 1)
    (hε : vecAbs (evalVec G a) < absVal (jacAt G a).det ^ 2)
    (hGl : ∀ i s, ((G i).coeff s : HahnSeries ℝ κ) ∈ l) (hal : ∀ j, a j ∈ l)
    (hθ : evalVec G θ = 0) (hθa : vecAbs (θ - a) < absVal (jacAt G a).det) (j : Fin m) :
    θ j ∈ henselizationIn l := by
  -- The Newton iterates stay in `l^m` and converge to `θ`.
  have hiter : ∀ n j, (newtonStep G)^[n] a j ∈ l := by
    intro n
    induction n with
    | zero => exact hal
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact newtonStep_mem hGl ih
  obtain ⟨θ₀, hθ₀, hb, hlim⟩ := exists_newton_limit ha hε
  have hθ₀a := lt_of_mul_lt_mul_left (hb.trans_lt (hε.trans_eq (sq _))) zero_le
  obtain rfl := newton_unique ha hθ hθ₀ hθa hθ₀a
  refine mem_henselizationIn_of_forall_absVal_sub_lt ?_ fun ε hε' => ?_
  swap
  · obtain ⟨n, hn⟩ := hlim ε hε'
    exact ⟨_, hiter n j, (absVal_le_vecAbs _ j).trans_lt hn⟩
  -- `θ_j` is separable over `l`, since `J(θ) ≠ 0`.
  choose Q hQ using fun i => exists_map_eq_of_coeff_mem (hGl i)
  have hδ : absVal (jacAt G a).det ≠ 0 := fun h0 => by
    rw [h0] at hε
    simp at hε
  have hδ1 := absVal_det_le_one (absVal_jacAt_le_one (G := G) ha)
  have hJθ : absVal (jacAt G θ).det = absVal (jacAt G a).det := by
    have := absVal_det_jacAt_sub_le (G := G) ha (hθa.le.trans hδ1)
    rw [add_sub_cancel] at this
    exact absVal.map_eq_of_sub_lt (this.trans_lt hθa)
  refine isSeparable_of_det_ne_zero (P := Q) (fun i => ?_) ?_ j
  · rw [aeval_eq_evalInt (hQ i)]
    exact congrFun hθ i
  · have hmat : (Matrix.of fun i k => aeval θ (pderiv k (Q i))) = jacAt G θ :=
      Matrix.ext fun i k => aeval_eq_evalInt (l := l) (P := pderiv k (G i))
        (Q := pderiv k (Q i)) (by rw [← pderiv_map, hQ i, pderiv_map]) θ
    rw [hmat]
    intro h0
    exact hδ (by rw [← hJθ, h0, map_zero])

end Newton

end Singularity.Monomialization
