/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.GaussPoint
import Singularity.Flows.Proof.Large.StabCharpoly
import Singularity.Flows.Proof.Large.StabMulMatrix
import Singularity.Flows.Proof.Large.StabWeightedDegree

/-!
# Residues of weighted roots at a Gauss point

Let `s` be a Gauss point over a subfield `K'` of a valued field `Ω`, inside a henselian `Kc`, and let `t` be a root
of a monic `G` over `K'[X_1, …, X_e]` whose image over `Kc` is irreducible. For `y = ∑_k A_k(s) t ^ k` with `|y| ≤ 1`,
the characteristic polynomial of multiplication by `∑_k A_k X ^ k` modulo `G` vanishes at `y`, and the coefficients of
its coefficients have absolute value at most `1` (`valuation_modMulMatrix_charpoly_le_one`). Taking residues
coefficientwise (`resCoeffs`) gives a monic `g` of degree `n = deg G` over `κ'[X_1, …, X_e]` that vanishes at `ȳ`
after evaluation at `s̄`, with `deg g_i ≤ (n - i) (m + (n - 1) c)` when `deg A_k ≤ m` and `deg G_i ≤ c`
(`res_isRoot_weighted`). This is the hypothesis of the residue degree bound.

Example: for `e = 1`, `G = X ^ 2 - X_1`, `A_0 = 0` and `A_1 = 1`, the point `t = √s` gives `y = t` and
`g = X ^ 2 - X_1`, so `ȳ ^ 2 = s̄`.

## Source

The residues of weighted roots at a Gauss point follow the anonymous Lean proof of resolution of singularities posted
by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField.Stab

variable {Ω : Type*} [Field Ω] {K' Kc : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

section ResCoeffs

variable (v : Valuation Ω ℝ≥0)

/-- The residue of an element of `K'`, in the residues of `K'`; it is `0` above absolute value `1`. -/
noncomputable def resIn (a : K') : resSubfield v K' :=
  if h : v (a : Ω) ≤ 1 then ⟨res v a, a, a.2, h, rfl⟩ else 0

theorem coe_resIn {a : K'} (h : v (a : Ω) ≤ 1) : (resIn v a : ResidueField v) = res v a := by
  simp [resIn, h]

theorem resIn_zero : resIn v (0 : K') = 0 :=
  Subtype.ext ((coe_resIn v (by simp)).trans ((res_eq_zero_iff (by simp)).2 (by simp)))

theorem resIn_one : resIn v (1 : K') = 1 :=
  Subtype.ext ((coe_resIn v (by simp)).trans (by simp))

/-- The coefficientwise residue of a polynomial over `K'`. -/
noncomputable def resCoeffs {σ : Type*} (Q : MvPolynomial σ K') : MvPolynomial σ (resSubfield v K') :=
  ∑ I ∈ Q.support, MvPolynomial.monomial I (resIn v (Q.coeff I))

theorem coeff_resCoeffs {σ : Type*} (Q : MvPolynomial σ K') (I : σ →₀ ℕ) :
    (resCoeffs v Q).coeff I = resIn v (Q.coeff I) := by
  classical
  simp only [resCoeffs, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, resIn_zero]

theorem resCoeffs_zero {σ : Type*} : resCoeffs v (0 : MvPolynomial σ K') = 0 := by
  simp [resCoeffs]

theorem resCoeffs_one {σ : Type*} : resCoeffs v (1 : MvPolynomial σ K') = 1 := by
  classical
  refine MvPolynomial.ext _ _ fun I => ?_
  rw [coeff_resCoeffs, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
  split_ifs
  exacts [resIn_one v, resIn_zero v]

theorem support_resCoeffs_subset {σ : Type*} (Q : MvPolynomial σ K') : (resCoeffs v Q).support ⊆ Q.support :=
  fun _ hI => MvPolynomial.mem_support_iff.2 fun h0 =>
    MvPolynomial.mem_support_iff.1 hI (by rw [coeff_resCoeffs, h0, resIn_zero])

theorem totalDegree_resCoeffs_le {σ : Type*} (Q : MvPolynomial σ K') :
    (resCoeffs v Q).totalDegree ≤ Q.totalDegree :=
  by unfold MvPolynomial.totalDegree; exact Finset.sup_mono (support_resCoeffs_subset v Q)

end ResCoeffs

variable [Valued Ω ℝ≥0] [IsAlgClosed Ω]

/-- **Gauss bound.** For `y = p(t)` of absolute value at most `1`, every coefficient of every coefficient of the
characteristic polynomial of multiplication by `p` modulo `G` has absolute value at most `1`. -/
theorem valuation_modMulMatrix_charpoly_le_one (hKc : K' ≤ Kc) (hsKc : ∀ i, s i ∈ Kc)
    (hH : T3AxSenTate.IsHenselianIn Kc) (H : IsGaussPoint Valued.v K' s) {G p : (MvPolynomial (Fin e) K')[X]}
    (hG : G.Monic) (hirr : Irreducible (G.map (subfieldEvalHom hKc hsKc))) {t : Ω}
    (ht : aeval t (G.map (subfieldEvalHom hKc hsKc)) = 0)
    (hp : Valued.v (aeval t (p.map (subfieldEvalHom hKc hsKc))) ≤ 1) (i : ℕ) (I : Fin e →₀ ℕ) :
    Valued.v ((((modMulMatrix G.natDegree G p).charpoly.coeff i).coeff I : K') : Ω) ≤ 1 := by
  have := Fact.mk hirr
  have hGφ : (G.map (subfieldEvalHom hKc hsKc)).Monic := hG.map _
  have ht' : (G.map (subfieldEvalHom hKc hsKc)).eval₂ (algebraMap Kc Ω) t = 0 := by rwa [aeval_def] at ht
  let _ : Algebra (AdjoinRoot (G.map (subfieldEvalHom hKc hsKc))) Ω :=
    (AdjoinRoot.lift (algebraMap Kc Ω) t ht').toAlgebra
  have : IsScalarTower Kc (AdjoinRoot (G.map (subfieldEvalHom hKc hsKc))) Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (AdjoinRoot.lift_of ht').symm
  have hy : Valued.v (algebraMap _ Ω (AdjoinRoot.mk (G.map (subfieldEvalHom hKc hsKc))
      (p.map (subfieldEvalHom hKc hsKc)))) ≤ 1 := by
    rwa [RingHom.algebraMap_toAlgebra, AdjoinRoot.lift_mk, ← aeval_def]
  have hk : ∀ k, k = G.natDegree → (modMulMatrix k (G.map (subfieldEvalHom hKc hsKc))
      (p.map (subfieldEvalHom hKc hsKc))).charpoly = (modMulMatrix G.natDegree (G.map (subfieldEvalHom hKc hsKc))
      (p.map (subfieldEvalHom hKc hsKc))).charpoly := by
    rintro _ rfl; rfl
  have h5 : (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hGφ).basis (AdjoinRoot.mk _
      (p.map (subfieldEvalHom hKc hsKc)))).charpoly = (modMulMatrix G.natDegree G p).charpoly.map
      (subfieldEvalHom hKc hsKc) := by
    rw [leftMulMatrix_powerBasis'_mk, ← Matrix.charpoly_map, modMulMatrix_map _ hG]
    exact hk _ (hG.natDegree_map _)
  have h4 := valuation_charpoly_coeff_le_one hH (AdjoinRoot.powerBasis' hGφ).basis hy i
  rw [h5, coeff_map, coe_subfieldEvalHom] at h4
  exact (H _ I).trans h4

/-- **Weighted roots of residues.** If `y = ∑_k A_k(s) t ^ k` has `|y| ≤ 1`, then `ȳ` is a root of a monic `g` over
`κ'[X_1, …, X_e]` evaluated at `s̄`, with `deg g = deg G` and `deg g_i ≤ (deg G - i) (m + (deg G - 1) c)`. -/
theorem res_isRoot_weighted (hKc : K' ≤ Kc) (hsKc : ∀ i, s i ∈ Kc) (hH : T3AxSenTate.IsHenselianIn Kc)
    (H : IsGaussPoint Valued.v K' s) (hs : ∀ i, Valued.v (s i) ≤ 1) {G : (MvPolynomial (Fin e) K')[X]}
    (hG : G.Monic) {c : ℕ} (hGc : ∀ i, (G.coeff i).totalDegree ≤ c)
    (hirr : Irreducible (G.map (subfieldEvalHom hKc hsKc))) {t : Ω}
    (ht : aeval t (G.map (subfieldEvalHom hKc hsKc)) = 0) {m : ℕ} (A : Fin G.natDegree → MvPolynomial (Fin e) K')
    (hA : ∀ k, (A k).totalDegree ≤ m) (hy : Valued.v (∑ k, MvPolynomial.aeval s (A k) * t ^ (k : ℕ)) ≤ 1) :
    ∃ g : (MvPolynomial (Fin e) (resSubfield Valued.v K'))[X], g.Monic ∧ g.natDegree = G.natDegree ∧
      (∀ i, (g.coeff i).totalDegree ≤ (G.natDegree - i) * (m + (G.natDegree - 1) * c)) ∧
      aeval (res Valued.v (∑ k, MvPolynomial.aeval s (A k) * t ^ (k : ℕ)))
        (g.map (MvPolynomial.eval₂Hom (resSubfield Valued.v K').subtype fun i => res Valued.v (s i))) = 0 := by
  set y := ∑ k, MvPolynomial.aeval s (A k) * t ^ (k : ℕ) with hydef
  have hn : 0 < G.natDegree := Nat.pos_of_ne_zero fun h0 => by
    rw [(Polynomial.Monic.natDegree_eq_zero hG).1 h0, Polynomial.map_one] at hirr
    exact not_irreducible_one hirr
  let p : (MvPolynomial (Fin e) K')[X] := ∑ k : Fin G.natDegree, C (A k) * X ^ (k : ℕ)
  have hp : p.natDegree < G.natDegree := Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt k.2)) (Nat.sub_one_lt hn.ne')
  have hpm : ∀ j, (p.coeff j).totalDegree ≤ m := fun j => by
    rw [finsetSum_coeff]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    rw [coeff_C_mul_X_pow]
    split_ifs <;> simp [hA]
  let f : MvPolynomial (Fin e) K' →+* Ω := (algebraMap Kc Ω).comp (subfieldEvalHom hKc hsKc)
  have hf : ∀ Q, f Q = MvPolynomial.aeval s Q := coe_subfieldEvalHom hKc hsKc
  have hpy : p.eval₂ f t = y := by
    simp only [p, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, hf, hydef]
  have hpy' : Valued.v (aeval t (p.map (subfieldEvalHom hKc hsKc))) ≤ 1 := by
    rwa [aeval_def, eval₂_map, hpy]
  set χ := (modMulMatrix G.natDegree G p).charpoly with hχdef
  have hχn : χ.natDegree = G.natDegree := by rw [hχdef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hgauss : ∀ i I, Valued.v ((χ.coeff i).coeff I : Ω) ≤ 1 :=
    valuation_modMulMatrix_charpoly_le_one hKc hsKc hH H hG hirr ht hpy'
  let g : (MvPolynomial (Fin e) (resSubfield Valued.v K'))[X] :=
    ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (resCoeffs Valued.v (χ.coeff i))
  have hgc : ∀ i, g.coeff i = resCoeffs Valued.v (χ.coeff i) := fun i => by
    simp only [g, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), resCoeffs_zero]
  have hgle : g.natDegree ≤ G.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [hgc, coeff_eq_zero_of_natDegree_lt (hχn ▸ hj), resCoeffs_zero]
  have hg1 : g.coeff G.natDegree = 1 := by
    rw [hgc, ← hχn, (Matrix.charpoly_monic _).coeff_natDegree, resCoeffs_one]
  refine ⟨g, monic_of_natDegree_le_of_coeff_eq_one G.natDegree hgle hg1,
    natDegree_eq_of_le_of_coeff_ne_zero hgle (by rw [hg1]; exact one_ne_zero), fun i => ?_, ?_⟩
  · rw [hgc]
    exact (totalDegree_resCoeffs_le _ _).trans <| (charpoly_coeff_degree_le _
      (totalDegree_modMulMatrix_le hG hGc hp hpm) i).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hχn.le i))
  -- The residue of `y` is a root, by Cayley–Hamilton.
  have hχv : ∀ i, Valued.v (f (χ.coeff i)) ≤ 1 := fun i => by rw [hf]; exact valuation_aeval_le_one hs (hgauss i)
  have hyi : ∀ i : ℕ, Valued.v (y ^ i) ≤ 1 := fun i => (map_pow _ _ _).trans_le (pow_le_one' hy _)
  have hcoeff : ∀ i, (g.map (MvPolynomial.eval₂Hom (resSubfield Valued.v K').subtype
      fun i => res Valued.v (s i))).coeff i = res Valued.v (f (χ.coeff i)) := fun i => by
    rw [coeff_map, hgc, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', hf,
      res_aeval_eq_sum hs (hgauss i) subset_rfl]
    refine (Finset.sum_subset (support_resCoeffs_subset _ _) fun d _ hd => ?_).trans
      (Finset.sum_congr rfl fun d _ => ?_)
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, zero_mul]
    · rw [coeff_resCoeffs, Subfield.coe_subtype, coe_resIn _ (hgauss i d)]
  have hCH := eval₂_charpoly_modMulMatrix_eq_zero f hG (by rwa [aeval_def, eval₂_map] at ht) p
  rw [hpy, eval₂_eq_sum_range' f (hχn.trans_lt (Nat.lt_succ_self _) : χ.natDegree < G.natDegree + 1)] at hCH
  rw [aeval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_of_le hgle))]
  simp only [hcoeff, smul_eq_mul]
  rw [show (0 : ResidueField Valued.v) = res Valued.v (∑ i ∈ Finset.range (G.natDegree + 1), f (χ.coeff i) * y ^ i) by
    rw [hCH]; exact ((res_eq_zero_iff (by simp)).2 (by simp)).symm,
    res_sum _ fun i _ => (map_mul _ _ _).trans_le (mul_le_one' (hχv i) (hyi i))]
  exact Finset.sum_congr rfl fun i _ => by rw [res_mul (hχv i) (hyi i), res_pow hy]

end Singularity.LargeField.Stab
