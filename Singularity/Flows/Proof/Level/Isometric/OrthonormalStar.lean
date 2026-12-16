/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.AutomorphismBase
import Singularity.Flows.Proof.Level.Isometric.OrthonormalConst
import Singularity.Flows.Proof.Level.Isometric.OrthonormalKj
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Isometric.OrthonormalReduce
import Singularity.Flows.Proof.Level.Isometric.RegularKj
import Singularity.Flows.Proof.Level.Isometric.SimpleRoot

/-!
# Orthonormality over the base for bounded series

This file is item F26-7d-5a3 of the plan for Statement F (issue #1434).

## Main results

* `Singularity.Polydisc.unitNorm_le_of_matrix_mul`: if `G = T(A) g` for a matrix `A` over a
  valued field `F` with entries of absolute value at most `1` and determinant of absolute value
  `1`, and a ring map `T` from `F` to power series whose coefficients on `x` are at most `|x|^q`,
  then the sup norms of `g` are at most every common bound of the sup norms of `G`.
* `Singularity.Polydisc.IsContractiveEval.valuation_le_one`: a contractive point has absolute
  value at most `1` on series with integral coefficients.
* `Singularity.Model.LevelTower.surjective_valuation_Kj`: the absolute value of the field `Kj` of a
  level tower takes every value.
* `Singularity.Model.LevelTower.exists_orthonormal_KKj`: finitely many members of `KKj` lie in the
  span over `Kj` of an orthonormal family of members of `KKj` of absolute value `1`.
* `Singularity.Model.LevelTower.TaylorData.orthonormalStar`: the orthonormality of the images of
  the Taylor series over a big extension, for bounded series in the base series
  `(tayj(u_i) - u_i)^(p^a)`, when the quotient coordinates form an Artin-Schreier tower.
* `Singularity.Model.taylorDataOrthonormalPreserved`: the step
  `Singularity.Model.TaylorDataOrthonormalPreserved` of item F26.

## Proof

Write `D = det A` and `B = adj A`. Then `∑_k T(B_(s k)) G_k = T(D) g_s`, so
`g_s = T(D^(-1)) ∑_k T(B_(s k)) G_k`. The entries of `B` and the inverse `D^(-1)` have absolute
value at most `1`, so every coefficient of `g_s` is at most the common bound of the coefficients of
the `G_k`.

For the star step, let `y_b` be orthonormal over `K'^(p^a)` with `|y_b| ≤ 1`, and `g_b` bounded
series. Write `y_b = ∑_i m_(b i) e_i` with `e_i` orthonormal over `Kj` and `|m_(b i)| ≤ 1`. The base
series are `Ω_i = W'_i^(p^a)`, the translates of `W_i^(p^a)` at the generic point, and `W^(p^a)` is
the composite of the Frobenius tower and an Artin-Schreier tower. The regular case over `Kj` bounds
the sup norm of `h_i = ∑_b g_b(Ω) tayKj(m_(b i))` by that of `∑_b g_b(Ω) tayj(y_b)`. Expanding
`m_(b i) = ∑_ρ x_(b i ρ)^(p^a) z_ρ` along the tower monomials, the linear part of the translates
bounds the sup norm of `H_(i ρ) = ∑_b T'(x_(b i ρ)) g_b` by that of `h_i`. Orthonormality of the
`y_b` and the bound `|x_ρ|^(p^a) ≤ |∑_ρ x_ρ^(p^a) z_ρ|` show that the family `x` is isometric up to
the constant `1`, so it has an `r × r` minor of determinant of absolute value `1`, and the matrix
step bounds every `g_s`. The proof follows Section 19.3, subsection "The descent on levels".

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Matrix

variable {F Q σ ι : Type*} [Field F] [Field Q] (vF : Valuation F ℝ≥0) {v : Valuation Q ℝ≥0}
  [Fintype ι] [DecidableEq ι]

/-- **The matrix step.** Let `T` be a ring map from a valued field `F` to power series whose
coefficients on `x` are at most `|x|^q`, and let `A` be a matrix over `F` with entries of absolute
value at most `1` and determinant of absolute value `1`. If `G_k = ∑_b T(A_(k b)) g_b` for bounded
series `g_b`, then every common bound of the sup norms of the `G_k` bounds the sup norm of each
`g_s`. -/
theorem unitNorm_le_of_matrix_mul (q : ℕ) (T : F →+* MvPowerSeries σ Q)
    (hT : ∀ x u, v (coeff u (T x)) ≤ vF x ^ q) (A : Matrix ι ι F) (hA : ∀ k b, vF (A k b) ≤ 1)
    (hdet : vF A.det = 1) {g G : ι → MvPowerSeries σ Q} (hg : ∀ b, IsUnitBounded v (g b))
    (hG : ∀ k, G k = ∑ b, T (A k b) * g b) {M : ℝ} (hM : ∀ k, unitNorm v (G k) ≤ M) (s : ι) :
    unitNorm v (g s) ≤ M := by
  have hT1 : ∀ x, vF x ≤ 1 → ∀ u, v (coeff u (T x)) ≤ 1 := fun x hx u =>
    (hT x u).trans (pow_le_one₀ zero_le hx)
  have hGb : ∀ k, IsUnitBounded v (G k) := fun k => by
    rw [hG k]
    refine isUnitBounded_finsetSum _ fun b => IsUnitBounded.mul ?_ (hg b)
    exact isUnitBounded_of_le (hT1 _ (hA k b))
  have hM0 : 0 ≤ M := (hGb s).unitNorm_nonneg.trans (hM s)
  have hD : A.det ≠ 0 := fun h => by simp [h] at hdet
  have key : T A.det * g s = ∑ k, T (A.adjugate s k) * G k := by
    simp_rw [hG, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite T,
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hgs : g s = T A.det⁻¹ * ∑ k, T (A.adjugate s k) * G k := by
    rw [← key, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD, map_one, one_mul]
  set M' : ℝ≥0 := ⟨M, hM0⟩
  have hGM : ∀ k u, v (coeff u (G k)) ≤ M' := fun k u =>
    NNReal.coe_le_coe.1 (((hGb k).valuation_coeff_le u).trans (hM k))
  have hsum : ∀ u, v (coeff u (∑ k, T (A.adjugate s k) * G k)) ≤ M' :=
    valuation_coeff_sum_le _ fun k _ u => by
      simpa using valuation_coeff_mul_le_mul
        (hT1 _ (valuation_adjugate_le_one vF A hA s k)) (hGM k) u
  have hinv : ∀ u, v (coeff u (T A.det⁻¹)) ≤ 1 :=
    hT1 _ (by rw [map_inv₀, hdet, inv_one])
  refine unitNorm_le_of_forall_le hM0 fun u => ?_
  rw [hgs]
  have := valuation_coeff_mul_le_mul hinv hsum u
  rw [one_mul] at this
  exact_mod_cast this

end Matrix

section Contractive

variable {σ P Q : Type*} [Field P] {w : Valuation P ℝ≥0} [Field Q]
  {v : Valuation Q ℝ≥0}

/-- A contractive point has absolute value at most `1` on a series with integral coefficients.
For the generic point `ξBase` of the base and a monomial of an admissible tower, this is
`|z_ρ| ≤ 1`. -/
theorem IsContractiveEval.valuation_le_one {ψ : unitBoundedSubring σ w →+* Q}
    (hψ : IsContractiveEval v ψ) {f : unitBoundedSubring σ w} (hf : HasIntegralCoeffs w f.1) :
    v (ψ f) ≤ 1 := by
  have h := (hψ.valuation_le f).trans hf.unitNorm_le_one
  exact_mod_cast h

end Contractive

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

namespace LevelTower

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {S : PowerSeriesModel p w η t j} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

/-- The absolute value of the field `Kj` of a level tower over a large valued field takes every
value, already on the image of `P`. -/
theorem surjective_valuation_Kj (hP : IsLargeValuedField k w) :
    Function.Surjective (E.val.comap L.Kj.subtype) := by
  intro r
  obtain ⟨c, rfl⟩ := hP.surjective r
  exact ⟨⟨E.i c, L.K'_le_Kj (L.i_mem_K' c)⟩, E.val_i c⟩

/-- **Orthonormal spans over `Kj`.** Over a large valued field, finitely many elements of `KKj`
lie in the span over `Kj` of a family of `KKj` of absolute value `1`, orthonormal over `Kj`. -/
theorem exists_orthonormal_KKj (hP : IsLargeValuedField k w) {r : ℕ} (y : Fin r → L.KKj) :
    ∃ (t : ℕ) (e : Fin t → L.KKj) (m : Fin r → Fin t → L.Kj), (∀ i, E.val (e i : E.Q) = 1) ∧
      (∀ d : Fin t → L.Kj, E.val (∑ i, (d i : E.Q) * e i) =
        Finset.univ.sup fun i => E.val (d i : E.Q)) ∧
      ∀ b, (y b : E.Q) = ∑ i, (m b i : E.Q) * e i := by
  classical
  obtain ⟨t, e, he, hs⟩ := exists_orthonormal_span (w := E.val.comap L.Kj.subtype)
    (w' := E.val.comap L.KKj.subtype) (Subfield.inclusion L.Kj_le_KKj) (fun _ => rfl)
    L.isSphericallyComplete_Kj (L.surjective_valuation_Kj hP) (Finset.univ.image y)
  choose m hm using fun b => hs (y b) (Finset.mem_image_of_mem y (Finset.mem_univ b))
  have he' : ∀ d : Fin t → L.Kj, E.val (∑ i, (d i : E.Q) * e i) =
      Finset.univ.sup fun i => E.val (d i : E.Q) := fun d => by
    have h := he d
    simp only [Valuation.comap_apply, Subfield.coe_subtype, rowNorm] at h
    push_cast at h
    exact h
  refine ⟨t, e, m, fun i => ?_, he', fun b => ?_⟩
  · have h := he' (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp),
      Pi.single_eq_same, OneMemClass.coe_one, one_mul] at h
    rw [h]
    refine le_antisymm (Finset.sup_le fun l _ => ?_) ?_
    · rcases eq_or_ne l i with rfl | hl
      · simp
      · simp [Pi.single_eq_of_ne hl]
    · exact le_of_eq_of_le (by simp) (Finset.le_sup (f := fun l => E.val
        ((Pi.single i 1 : Fin t → L.Kj) l : E.Q)) (Finset.mem_univ i))
  · rw [hm b]
    push_cast
    rfl

variable {L}

namespace TaylorData

variable (Y : L.TaylorData) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p]

/-- **Orthonormality over the base for bounded series** (item F26-7d-5). For Taylor data of a level
tower over a large valued field whose quotient coordinates form an Artin-Schreier tower, the images
of the Taylor series of members of `KKj` orthonormal over `K'^(p^a)` stay orthonormal over the
bounded series in the base series `(tayj(u_i) - u_i)^(p^a)`. -/
theorem orthonormalStar (hP : IsLargeValuedField k w) {r₀ : ℕ}
    (hWt : IsArtinSchreierTower w p r₀ W) : Y.OrthonormalStar := by
  classical
  intro E' r y hy horth g hg s
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hq0 : p ^ S.a ≠ 0 := pow_ne_zero _ hp0
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have hφ : ∀ x, E'.val (φ x) = E.val x := fun x => E'.val_i x
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p := charP_of_injective_ringHom φ.injective p
  -- the tower `l` with composite `W^(p^a)`
  have hWi : ∀ m, HasIntegralCoeffs w (W m) := hWt.hasIntegralCoeffs hp0
  obtain ⟨l₀, hl₀, -, hl₀W⟩ := hWt.exists_towerSubst hp0
  set l := frobeniusTower P j S.a ++ l₀ with hldef
  have hl : IsAdmissibleTower w l := fun x hx =>
    (List.mem_append.1 hx).elim (isAdmissibleTower_frobeniusTower S.a x) (hl₀ x)
  have hZ : ∀ m, towerSubst p l m = W m ^ p ^ S.a := fun m => by
    rw [towerSubst_frobeniusTower_append S.a hl₀ m, hl₀W]
  set Wb : Fin j → unitBoundedSubring (Fin j) w := fun m => ⟨W m, (hWi m).isUnitBounded⟩
  set Z : Fin j → unitBoundedSubring (Fin j) w := fun m => Wb m ^ p ^ S.a with hZdef
  have hZ' : ∀ m, (Z m).1 = towerSubst p l m := fun m => by
    rw [hZ m]
    rfl
  set β : (Fin (towerDegree l) → Fin p) → unitBoundedSubring (Fin j) w := fun ρ =>
    ⟨towerMonomial p l ρ, (hasIntegralCoeffs_towerMonomial hp0 hl ρ).isUnitBounded⟩ with hβdef
  set ψ := φ.comp L.ξBase with hψdef
  have hψ : IsContractiveEval E'.val ψ := L.isContractiveEval_ξBase.comp_isometry φ hφ
  -- the base series `Ω_i = (W'_i)^(p^a)` over `E'`
  set Ω : Fin j → MvPowerSeries (Fin j) E'.Q := fun i =>
    MvPowerSeries.map φ (L.W'M i) ^ p ^ S.a with hΩdef
  have hΩt : translateFamily ψ Z = Ω := funext fun i => by
    rw [hZdef, translateFamily_pow_char_pow, hψdef, translateFamily_comp,
      ← L.W'M_eq_translateFamily hWi]
  have hΩ : ∀ i, HasIntegralCoeffs E'.val (Ω i) ∧ constantCoeff (Ω i) = 0 := fun i => by
    rw [← hΩt]
    exact ⟨hψ.hasIntegralCoeffs_translateFamily Z (fun m => by
      rw [hZ', hZ]; exact (hWi m).pow _) i, constantCoeff_translateFamily ψ Z i⟩
  have hΩs : HasSubst Ω := hasSubst_of_constantCoeff_zero fun i => (hΩ i).2
  -- (a) an orthonormal family `e` over `Kj` spanning the `y_b`
  obtain ⟨t', e, m, he1, he, hym⟩ := L.exists_orthonormal_KKj hP y
  have hwo : ∀ d : Fin t' → E.Q, (∀ i, d i ∈ L.Kj) → ∀ i,
      E.val (d i) ≤ E.val (∑ l, d l * e l) := fun d hd i => by
    have h := he fun l => ⟨d l, hd l⟩
    simp only at h
    rw [h]
    exact Finset.le_sup (f := fun l => E.val (d l)) (Finset.mem_univ i)
  -- (b) the regular case over `Kj`
  set h : Fin t' → MvPowerSeries (Fin j) E'.Q := fun i =>
    ∑ b, subst Ω (g b) * MvPowerSeries.map φ (L.tayKj (m b i)) with hhdef
  have hhb : ∀ i, IsUnitBounded E'.val (h i) := fun i =>
    isUnitBounded_finsetSum _ fun b => (unitNorm_subst_le hΩ (hg b)).1.mul
      ((isUnitBounded_of_le (L.valuation_coeff_tayKj_le (m b i))).map_of_isometry φ hφ)
  have htarget : ∑ b, subst (fun i => MvPowerSeries.map φ (Y.baseTay i) ^ p ^ S.a) (g b) *
      MvPowerSeries.map φ (Y.tayj (y b)) =
        ∑ i, extendVars hj (h i) * MvPowerSeries.map φ (Y.tayj (e i)) := by
    have hX : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) E'.Q) :=
      hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
    have hev : ∀ f, extendVars hj f = substAlgHom (R := E'.Q) hX f := fun f => by
      rw [substAlgHom_apply]
      rfl
    have hy' : ∀ b, y b = ∑ i, Subfield.inclusion L.Kj_le_KKj (m b i) * e i := fun b =>
      Subtype.ext (by rw [hym b]; push_cast; rfl)
    have hbase : (fun i => MvPowerSeries.map φ (Y.baseTay i) ^ p ^ S.a) =
        fun i => extendVars hj (Ω i) := funext fun i => by
      rw [Y.baseTay_eq_extendVars, map_extendVars, hev, hev, map_pow]
    simp_rw [hbase, ← extendVars_subst hj hΩs, hy', map_sum, map_mul, Y.tayj_inclusion_Kj,
      map_extendVars, hhdef, hev, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have hstep1 : ∀ i, unitNorm E'.val (h i) ≤ unitNorm E'.val (∑ b,
      subst (fun i => MvPowerSeries.map φ (Y.baseTay i) ^ p ^ S.a) (g b) *
        MvPowerSeries.map φ (Y.tayj (y b))) := fun i => by
    rw [htarget]
    exact Y.unitNorm_le_sum_tayj L.relativeCoreSum E' e he1 hwo h hhb i
  -- (c) the expansion of the coefficients along the tower
  have hsc : IsSphericallyComplete w := hP.isSphericallyComplete
  choose x hx using fun b i => L.exists_eq_sum_pow_mul hsc hWi hl hZ (m b i)
  set H : Fin t' → (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) E'.Q := fun i ρ =>
    ∑ b, MvPowerSeries.map φ (L.T' (x b i ρ)) * g b with hHdef
  have hHb : ∀ i ρ, IsUnitBounded E'.val (H i ρ) := fun i ρ =>
    isUnitBounded_finsetSum _ fun b => ((L.isUnitBounded_T' _).map_of_isometry φ hφ).mul (hg b)
  have hstep2 : ∀ i ρ, unitNorm E'.val (H i ρ) ≤ unitNorm E'.val (h i) := fun i ρ => by
    have key := hψ.unitNorm_le_sum_translate_towerMonomial hl Z hZ' β (fun _ => rfl) (hHb i) ρ
    convert key using 2
    have hm : ∀ b, m b i = ∑ ρ, Subfield.inclusion L.K'_le_Kj (x b i ρ) ^ p ^ S.a *
        L.ξBaseKj (β ρ) := fun b => Subtype.ext (by rw [hx b i]; push_cast; rfl)
    have hW's : HasSubst fun i => L.W'M i ^ p ^ S.a := by
      refine hasSubst_of_constantCoeff_zero fun i => ?_
      rw [map_pow, L.W'M_eq_translateFamily hWi, constantCoeff_translateFamily, zero_pow hq0]
    rw [hΩt, hhdef]
    simp_rw [hm, map_sum, map_mul, L.tayKj_pow_eq_subst_T', L.tayKj_ξBaseKj, map_subst hW's,
      map_pow, ← hΩdef, hψdef, translate_comp, hHdef, ← substAlgHom_apply hΩs, map_sum, map_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_comm, mul_assoc]
  -- (d) a minor of the coefficients with determinant of absolute value `1`
  set vF := E.val.comap L.K'.subtype with hvF
  have hmle : ∀ b i, E.val (m b i : E.Q) ≤ 1 := fun b i => by
    have h1 := he (m b)
    rw [← hym b] at h1
    exact (Finset.le_sup (f := fun l => E.val (m b l : E.Q)) (Finset.mem_univ i)).trans
      (h1.symm.le.trans (hy b))
  have hxle : ∀ b i ρ, vF (x b i ρ) ≤ 1 := fun b i ρ => by
    have h1 := L.valuation_pow_le_sum_pow_mul hWi hl hZ (x b i) ρ
    rw [← hx b i] at h1
    exact (pow_le_one_iff_of_nonneg zero_le hq0).1 (h1.trans (hmle b i))
  have hξ : ∀ ρ, E.val (L.ξTower hl ρ) ≤ 1 := fun ρ =>
    L.isContractiveEval_ξBase.valuation_le_one (hasIntegralCoeffs_towerMonomial hp0 hl ρ)
  have hne : Nonempty (Fin t') := by
    by_contra hne
    have : IsEmpty (Fin t') := not_nonempty_iff.1 hne
    have h1 := horth (fun _ => 1) (fun _ => ⟨1, one_mem _, (one_pow _).symm⟩) s
    simp [hym] at h1
  have hρne : Nonempty (Fin (towerDegree l) → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
  have hrow : ∀ c : Fin r → L.K', ∃ I : Fin t' × (Fin (towerDegree l) → Fin p),
      1 * Finset.univ.sup (fun b => vF (c b)) ≤ vF (∑ b, c b * x b I.1 I.2) := by
    intro c
    obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ
      (fun I : Fin t' × (Fin (towerDegree l) → Fin p) => vF (∑ b, c b * x b I.1 I.2))
      Finset.univ_nonempty
    refine ⟨I, ?_⟩
    rw [one_mul]
    refine Finset.sup_le fun s' _ => ?_
    have h1 := horth (fun b => (c b : E.Q) ^ p ^ S.a) (fun b => ⟨c b, (c b).2, rfl⟩) s'
    have hsum : ∑ b, (c b : E.Q) ^ p ^ S.a * (y b : E.Q) =
        ∑ i, (∑ b, (c b : E.Q) ^ p ^ S.a * (m b i : E.Q)) * e i := by
      simp_rw [hym, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hD : ∀ i, E.val (∑ b, (c b : E.Q) ^ p ^ S.a * (m b i : E.Q)) ≤
        vF (∑ b, c b * x b I.1 I.2) ^ p ^ S.a := fun i => by
      have hexp : ∑ b, (c b : E.Q) ^ p ^ S.a * (m b i : E.Q) =
          ∑ ρ, (∑ b, (c b : E.Q) * x b i ρ) ^ p ^ S.a * L.ξTower hl ρ := by
        simp_rw [hx, Finset.mul_sum, sum_pow_char_pow, mul_pow, Finset.sum_mul, ← mul_assoc]
        exact Finset.sum_comm
      rw [hexp]
      refine E.val.map_sum_le fun ρ _ => ?_
      rw [map_mul, map_pow]
      refine (mul_le_of_le_one_right zero_le (hξ ρ)).trans ?_
      refine pow_le_pow_left₀ zero_le ?_ _
      have h2 := hI (i, ρ) (Finset.mem_univ _)
      simpa [hvF] using h2
    have h3 : E.val ((c s' : E.Q) ^ p ^ S.a) ≤ vF (∑ b, c b * x b I.1 I.2) ^ p ^ S.a := by
      refine h1.trans ?_
      rw [hsum]
      have h4 := he fun i => ⟨∑ b, (c b : E.Q) ^ p ^ S.a * (m b i : E.Q),
        sum_mem fun b _ => mul_mem (pow_mem (L.K'_le_Kj (c b).2) _) (m b i).2⟩
      simp only at h4
      rw [h4]
      exact Finset.sup_le fun i _ => hD i
    rw [map_pow] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le hq0).1 h3
  obtain ⟨I, hI⟩ := exists_pow_le_valuation_det vF
    (fun b (I : Fin t' × (Fin (towerDegree l) → Fin p)) => x b I.1 I.2) hrow
  -- (e) the matrix step
  set A : Matrix (Fin r) (Fin r) L.K' := Matrix.of fun k b => x b (I k).1 (I k).2 with hAdef
  have hA : ∀ k b, vF (A k b) ≤ 1 := fun k b => hxle b _ _
  have hdet : vF A.det = 1 :=
    le_antisymm (valuation_det_le_one vF A hA) (by simpa [hAdef] using hI)
  refine unitNorm_le_of_matrix_mul vF (p ^ S.a) ((MvPowerSeries.map φ).comp L.T')
    (fun c u => ?_) A hA hdet hg (G := fun k => H (I k).1 (I k).2) (fun k => rfl)
    (fun k => (hstep2 _ _).trans (hstep1 _)) s
  rw [RingHom.comp_apply, coeff_map, hφ]
  exact L.valuation_coeff_T'_le c u

end TaylorData

end LevelTower

variable (k : Type u) [Field k] (p : ℕ)

/-- **Orthonormality over the base holds** (item F26-7d-5): the step
`Singularity.Model.TaylorDataOrthonormalPreserved`, from
`Singularity.Model.LevelTower.TaylorData.orthonormalStar` and
`Singularity.Model.LevelTower.TaylorData.orthonormalPreserved_of_star`. -/
theorem taylorDataOrthonormalPreserved : TaylorDataOrthonormalPreserved k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hL E _ L Y hs ha hg _
  have hp : p.Prime :=
    (expChar_is_prime_or_one E.Q p).resolve_right fun h => CharP.char_ne_one K p h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := (Algebra.charP_iff k K p).2 inferInstance
  have : CharP P p := (Algebra.charP_iff k P p).1 inferInstance
  have : IsAlgClosed P := hL.isLarge.isAlgClosed
  obtain ⟨r, hWt⟩ := hL.isQuotientCoordinates.exists_isArtinSchreierTower
  exact Y.orthonormalPreserved_of_star hL.isLarge hs ha hg (Y.orthonormalStar hL.isLarge hWt)

end Model

end Singularity
