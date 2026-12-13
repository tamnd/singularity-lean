/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ColumnRankBound
import Singularity.Charts.Proof.ScaledCoordinate
import Singularity.Charts.Proof.BoundaryCocycle
import Singularity.Monomialization.Chart.Gauss

/-!
# The non-tight block of Lemma AB

Theorem NT of Lemma AB, the non-tight block `II`, in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `z` be the original axes over `E`, `I` the non-tight indices, `z'` the re-centred axes, `C_α` the coefficient field at `α`, `L_k = C_α(z'_j : j ≠ k)^alg`, and `σ` an isometric automorphism fixing `B` and `W(K)`. The re-centred axes lie in `E(z)^alg` and need not lie in `E[z]`. The file uses only the following, all carried as hypotheses.

* (N1) `z'_k = z_k` for every `k ∈ I`.
* (N2) For every `k ∈ I` and every `j`, `z_j ∈ L_k(z_k)`. The letters are polynomial models in the original axes, so `W(α) z_i ∈ C_α[z]`, and the core below needs `W(α) z_i ∈ L_k(z_k)`. Rational re-centring steps give (N2), and so do steps whose centres are algebraic over `E` and the other tight axes only. The inclusion `z'_j ∈ E(z)` alone does not: `z'_j = z_j^2 - z_k` keeps `z_j` of degree `2` over `L_k(z_k)`.
* (N3) For every `k ∈ I` there is a field `G_k` with `L_k ≤ G_k`, `σ(L_k) ≤ G_k` and `z_k ∉ G_k^alg`.

(N1) and (N2) give the hypothesis `hfix` of `Charts.rank_le_of_nonTight`, with `y = z_k` and the element `W(α) z_i`, and (N3) gives `hH2`. No witness, tightness datum or membership in `E[z]` is used.

## Main results

* `Charts.exists_reduced_of_mem_adjoinOne` (NT-0): the reduced form `p(x) / q(x)` of an element of `L(x)`.
* `Charts.map_coeff_eq_of_map_div_eq` (NT-1): an automorphism fixing `x` and `p(x) / q(x)` fixes the coefficients of `p` and `q`.
* `Charts.rank_le_of_nonTight` (NT-2): Theorem NT (a) and (b), the rank bound.
* `Charts.IsCocycle.exists_toBlocks₂₂` (NT-3): a block lower triangular cocycle restricts to its lower right block.
* `Charts.map_div_mem_chartHensel_of_scaled_translation` (NT-4): translation letters `u ↦ u + τ` with `τ ∈ H(C, a)` on a scaled coordinate. The hypothesis `τ ∈ H(C, a)` is the input the assembly must supply.

## The proofs

NT-1: `σ(p(x) / q(x)) = (σp)(x) / (σq)(x)` over `G`, and `x` is transcendental over `G`, so `p σq = σp q` in `G[X]`. Coprimality over `L` persists over `G`, so `q ∣ σq`, and both are monic of the same degree. NT-3: `(M g)⁻¹ = g • M(g⁻¹)` also has a zero upper right block, so the lower right blocks of `M g` and `(M g)⁻¹` are inverse, and the cocycle law holds blockwise.
-/

open Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **NT-0. Reduced form.** If `x ∉ L^alg`, every `f ∈ L(x)` is `p(x) / q(x)` with `p, q` over
`L`, `q` monic, `p` and `q` coprime, and `q(x) ≠ 0`. -/
theorem exists_reduced_of_mem_adjoinOne {L : IntermediateField k (HahnSeries ℝ κ)}
    {x f : HahnSeries ℝ κ} (hx : x ∉ algHull L) (hf : f ∈ adjoinOne L x) :
    ∃ p q : Polynomial L, q.Monic ∧ IsCoprime p q ∧ aeval x q ≠ 0 ∧
      f = aeval x p / aeval x q := by
  classical
  have htr : ∀ P : L[X], P ≠ 0 → aeval x P ≠ 0 := fun P hP h0 =>
    hx (mem_algHull.2 ⟨P, hP, h0⟩)
  obtain ⟨p, q, rfl⟩ := exists_eq_div_of_mem_adjoinOne hf
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, 1, monic_one, isCoprime_one_right, by simp, by simp⟩
  set d := GCDMonoid.gcd p q
  have hd0 : d ≠ 0 := gcd_ne_zero_of_right hq0
  have hp : d * (p / d) = p := EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_left p q)
  have hq : d * (q / d) = q := EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_right p q)
  have hq'0 : q / d ≠ 0 := right_div_gcd_ne_zero hq0
  have hu : IsUnit (C (q / d).leadingCoeff⁻¹) :=
    isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hq'0)).isUnit
  have hmon := monic_mul_leadingCoeff_inv hq'0
  refine ⟨p / d * C (q / d).leadingCoeff⁻¹, q / d * C (q / d).leadingCoeff⁻¹, hmon,
    (isCoprime_mul_unit_right hu _ _).2 (isCoprime_div_gcd_div_gcd hq0),
    htr _ hmon.ne_zero, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_right _ _ (htr _ hu.ne_zero)]
  conv_lhs => rw [← hp, ← hq, map_mul, map_mul]
  exact mul_div_mul_left _ _ (htr d hd0)

/-- **NT-1. The core.** Let `L ≤ G`, `σ` a ring automorphism of `Ω` with `σ(L) ⊆ G`, and
`x ∉ G^alg` fixed by `σ`. If `σ` fixes `p(x) / q(x)` with `q` monic and `p, q` coprime over `L`,
then `σ` fixes every coefficient of `p` and `q`. -/
theorem map_coeff_eq_of_map_div_eq {G L : IntermediateField k (HahnSeries ℝ κ)} (hL : L ≤ G)
    {σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hσL : ∀ c ∈ L, σ c ∈ G) {x : HahnSeries ℝ κ}
    (hx : x ∉ algHull G) (hσx : σ x = x) {p q : Polynomial L} (hq : q.Monic)
    (hpq : IsCoprime p q) (hf : σ (aeval x p / aeval x q) = aeval x p / aeval x q) (j : ℕ) :
    σ (p.coeff j) = p.coeff j ∧ σ (q.coeff j) = q.coeff j := by
  have htr : ∀ P : G[X], P ≠ 0 → aeval x P ≠ 0 := fun P hP h0 =>
    hx (mem_algHull.2 ⟨P, hP, h0⟩)
  let φ : L →+* G :=
    (σ.toRingHom.comp (algebraMap L (HahnSeries ℝ κ))).codRestrict G fun c => hσL c c.2
  let ι : L →+* G := (IntermediateField.inclusion hL).toRingHom
  have hcomp : (algebraMap G (HahnSeries ℝ κ)).comp φ =
      σ.toRingHom.comp (algebraMap L (HahnSeries ℝ κ)) := RingHom.ext fun _ => rfl
  have hσx' : σ.toRingHom x = x := hσx
  have hφ : ∀ P : L[X], σ (aeval x P) = aeval x (P.map φ) := fun P => by
    rw [aeval_def, aeval_def, eval₂_map, hcomp]
    have h := Polynomial.hom_eval₂ P (algebraMap L (HahnSeries ℝ κ)) σ.toRingHom x
    rw [hσx'] at h
    exact h
  have hι : ∀ P : L[X], aeval x (P.map ι) = aeval x P := fun P => by
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  have hQ : (q.map ι).Monic := hq.map ι
  have hQ' : (q.map φ).Monic := hq.map φ
  have heq : aeval x (p.map φ) * aeval x (q.map ι) = aeval x (p.map ι) * aeval x (q.map φ) := by
    rw [map_div₀, hφ, hφ, ← hι p, ← hι q] at hf
    exact (div_eq_div_iff (htr _ hQ'.ne_zero) (htr _ hQ.ne_zero)).1 hf
  have hpoly : p.map φ * q.map ι = p.map ι * q.map φ := by
    by_contra h
    exact htr _ (sub_ne_zero.2 h) (by rw [map_sub, map_mul, map_mul, heq, sub_self])
  have hcop : IsCoprime (p.map ι) (q.map ι) := hpq.map (mapRingHom ι)
  have hdvd : q.map ι ∣ q.map φ :=
    hcop.symm.dvd_of_dvd_mul_left (Dvd.intro (p.map φ) (by linear_combination hpoly))
  have hQQ : q.map φ = q.map ι :=
    eq_of_monic_of_dvd_of_natDegree_le hQ hQ' hdvd (by rw [hq.natDegree_map, hq.natDegree_map])
  have hPP : p.map φ = p.map ι := mul_right_cancel₀ hQ.ne_zero (by rw [hpoly, hQQ])
  constructor
  · have h := congrArg (fun P : G[X] => ((P.coeff j : G) : HahnSeries ℝ κ)) hPP
    simp only [coeff_map] at h
    exact h
  · have h := congrArg (fun P : G[X] => ((P.coeff j : G) : HahnSeries ℝ κ)) hQQ
    simp only [coeff_map] at h
    exact h

/-- **NT-2. Theorem NT (a) and (b).** Let each `s_i` be a coefficient of the reduced form
`p_i(y_i) / q_i(y_i)` over `L_i` of an element fixed, together with `y_i`, by every isometric
automorphism that fixes `B` and `W(K)` (`hfix`, from (N1) and (N2)), and let each such automorphism
map `L_i` into a field `G` with `L_i ≤ G` and `y_i ∉ G^alg` (`hH2`, from (N3)). Then `r ≤ n` when the
residues are independent. -/
theorem rank_le_of_nonTight [IsAlgClosed κ] (hk : IsLarge k κ)
    {B K : IntermediateField k (HahnSeries ℝ κ)} (hB : Algebra.trdeg k B ≤ Cardinal.aleph0)
    {n : ℕ} (x : Fin n → HahnSeries ℝ κ)
    (hK : ∀ f ∈ K, IsAlgebraic (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f)
    (W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hWk : ∀ c : k, W (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c)
    {r : ℕ} (s : Fin r → HahnSeries ℝ κ) (hs1 : ∀ i, absVal (s i) ≤ 1)
    (y : Fin r → HahnSeries ℝ κ) (L : Fin r → IntermediateField k (HahnSeries ℝ κ))
    (p q : ∀ i, Polynomial (L i)) (j : Fin r → ℕ) (hq : ∀ i, (q i).Monic)
    (hpq : ∀ i, IsCoprime (p i) (q i))
    (hs : ∀ i, s i = ((p i).coeff (j i) : HahnSeries ℝ κ) ∨
      s i = ((q i).coeff (j i) : HahnSeries ℝ κ))
    (hfix : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ f ∈ B, σ f = f) →
      (∀ f ∈ K, σ (W f) = W f) → ∀ i, σ (y i) = y i ∧
        σ (aeval (y i) (p i) / aeval (y i) (q i)) = aeval (y i) (p i) / aeval (y i) (q i))
    (hH2 : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ f ∈ B, σ f = f) →
      (∀ f ∈ K, σ (W f) = W f) → ∀ i, ∃ G : IntermediateField k (HahnSeries ℝ κ),
        L i ≤ G ∧ (∀ c ∈ L i, σ c ∈ G) ∧ y i ∉ algHull G)
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ n := by
  refine rank_le_of_orbitInvariant hk hB x hK W hWk s hs1 (fun σ hσ hσB hσK i => ?_) hind
  obtain ⟨hy, hf⟩ := hfix σ hσ hσB hσK i
  obtain ⟨G, hLG, hσL, hyG⟩ := hH2 σ hσ hσB hσK i
  have h := map_coeff_eq_of_map_div_eq hLG hσL hyG hy (hq i) (hpq i) hf (j i)
  rcases hs i with h' | h' <;> rw [h']
  exacts [h.1, h.2]

open BoundaryCocycle in
/-- **NT-3. Block restriction.** A cocycle with values in the units of block matrices over
`T ⊕ Fin e`, whose upper right block (sources in `Fin e`, the non-tight block, into `T`) vanishes
for every `g`, restricts to a cocycle on the lower right block `II`. -/
theorem IsCocycle.exists_toBlocks₂₂ {G : Type*} [Group G] {T S : Type*} [Fintype T]
    [DecidableEq T] [Ring S] [MulSemiringAction G S] {e : ℕ}
    {M : G → (Matrix (T ⊕ Fin e) (T ⊕ Fin e) S)ˣ}
    (hM : letI := matrixMulDistribMulAction (G := G) (T ⊕ Fin e) S; IsCocycle M)
    (h0 : ∀ g, (M g : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₁₂ = 0) :
    letI := matrixMulDistribMulAction (G := G) (Fin e) S
    ∃ N : G → (Matrix (Fin e) (Fin e) S)ˣ,
      (∀ g, (N g : Matrix (Fin e) (Fin e) S) =
        (M g : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂) ∧ IsCocycle N := by
  let _ : MulDistribMulAction G (Matrix (T ⊕ Fin e) (T ⊕ Fin e) S) :=
    matrixMulDistribMulAction (T ⊕ Fin e) S
  let _ : MulDistribMulAction G (Matrix (Fin e) (Fin e) S) := matrixMulDistribMulAction (Fin e) S
  have hM' : IsCocycle M := hM
  have hmul : ∀ X Y : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S, Y.toBlocks₁₂ = 0 →
      (X * Y).toBlocks₂₂ = X.toBlocks₂₂ * Y.toBlocks₂₂ := by
    intro X Y hY
    ext i j
    have h : ∀ t, Y (Sum.inl t) (Sum.inr j) = 0 := fun t =>
      congrArg (fun Z : Matrix T (Fin e) S => Z t j) hY
    simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, h]
  have hsmul : ∀ (g : G) (X : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S), X.toBlocks₁₂ = 0 →
      (g • X).toBlocks₁₂ = 0 := by
    intro g X hX
    ext t j
    have h := congrArg (fun Z : Matrix T (Fin e) S => Z t j) hX
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at h ⊢
    change g • X (Sum.inl t) (Sum.inr j) = 0
    rw [h, smul_zero]
  have hinv : ∀ g, (↑(M g)⁻¹ : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₁₂ = 0 := fun g => by
    have h := congrArg Units.val (hM'.apply_inv g)
    rw [val_act] at h
    have h2 : (↑(M g)⁻¹ : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S) = g • (M g⁻¹ : Matrix _ _ S) := by
      rw [h, smul_inv_smul]
    rw [h2]
    exact hsmul g _ (h0 _)
  have hone : (1 : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂ = 1 := by
    ext i j
    simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  let N : G → (Matrix (Fin e) (Fin e) S)ˣ := fun g =>
    { val := (M g : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂
      inv := (↑(M g)⁻¹ : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂
      val_inv := by rw [← hmul _ _ (hinv g), Units.mul_inv, hone]
      inv_val := by rw [← hmul _ _ (h0 g), Units.inv_mul, hone] }
  refine ⟨N, fun _ => rfl, fun g h => ?_⟩
  change (M (g * h) : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂ =
    (M g : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂ *
      g • (M h : Matrix (T ⊕ Fin e) (T ⊕ Fin e) S).toBlocks₂₂
  rw [hM' g h, hmul _ _ (hsmul g _ (h0 h))]
  rfl

/-- **NT-4. Translation letters on a scaled coordinate.** Let `g` act on the tight axes by
`g(u_i) = u_i + τ_i`, with each `u_i` a unit of `R` and `τ_i ∈ H(C, a)` (the hypothesis `hτ`, which
the assembly must supply). If `g` fixes the coefficients of `c` and the monomial coordinates, every
`D_n(c) / c(u)` lies in `R`, and `c(u) = ω z^m`, then `g(ω) / ω ∈ H(C, a)`. -/
theorem map_div_mem_chartHensel_of_scaled_translation {C : Chart k κ} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {ι : Type*}
    {u τ : ι → HahnSeries ℝ κ} (hu : ∀ i, IsUnitIn C.ring (u i))
    (hτ : ∀ i, τ i ∈ chartHensel C a) (hgu : ∀ i, g (u i) = u i + τ i)
    {c : MvPolynomial ι (HahnSeries ℝ κ)} (hc : ∀ n, g (c.coeff n) = c.coeff n)
    (hD : ∀ n, (expandAt u c).coeff n / MvPolynomial.eval u c ∈ C.ring)
    {ω : HahnSeries ℝ κ} {m : Fin C.r → ℤ} (hω : MvPolynomial.eval u c = ω * zMonomial C m)
    (hz : ∀ j, g (C.z j) = C.z j) (hz0 : ∀ j, C.z j ≠ 0) :
    g ω / ω ∈ chartHensel C a := by
  refine map_div_mem_chartHensel_of_scaled_torus (σ := fun i => τ i / u i) (fun i => ?_)
    (fun i => ?_) hc hD hω hz hz0
  · rw [div_eq_mul_inv]
    exact (chartHenselSubring C a).mul_mem (hτ i)
      (le_hensClosure _ (Subring.subset_closure (Or.inl (hu i).2.2)))
  · rw [hgu, mul_add, mul_one, mul_div_cancel₀ _ (hu i).2.1]

end Singularity.Charts
