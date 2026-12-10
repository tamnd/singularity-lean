/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.JacobianSeveral
import Singularity.Algebra.RegularSmooth

/-!
# A Jacobian minor at a prime of a polynomial ring

Let `k` be a perfect field, let `A = k[X_i : i ∈ σ]` with `σ` finite and let `Q` be a prime of `A`
with residue field `κ = κ(Q)`. This file finds `f_0, ..., f_{r-1} ∈ Q` and `s ∉ Q` with
`s Q ⊆ (f_0, ..., f_{r-1})`, together with derivations `δ_l = ∑_i N_{i l} ∂/∂X_i` of `A` such that
the determinant of the matrix `(δ_l f_j)` is not in `Q`. This is the input of the Jacobian
criterion in the proof that the polynomial rings over a field of characteristic `0` are G-rings
([Mat89, Theorem 32.6]).

The proof uses the Jacobian criterion of Mathlib for the residue field. Write `L = A_Q`, with
maximal ideal `𝔪 = Q L`. As `k` is perfect, `κ` is formally smooth over `k`, so the map
`κ ⊗ 𝔪 → κ ⊗ Ω_{L/k}` is injective. Hence an element `h ∈ Q` whose partial derivatives all lie in
`Q` maps into `𝔪²` (`algebraMap_mem_maximalIdeal_sq_of_pderiv_mem`). Take `f_j ∈ Q` such that the
gradients `(∂f_j/∂X_i mod Q)_i` form a basis of the span of the gradients of the elements of `Q`.
Then each element of `Q` lies in `(f) L + 𝔪²`, so the `f_j` generate `𝔪` by Nakayama's lemma. The
gradients of the `f_j` are linearly independent over `κ`, so the matrix of gradients has a right
inverse over `κ`, and clearing denominators gives the matrix `N`.

## Main results

* `Singularity.Algebra.kaehlerD_eq_sum_pderiv`: `d h = ∑_i ∂h/∂X_i dX_i` in `Ω_{A/k}`.
* `Singularity.Algebra.algebraMap_mem_maximalIdeal_sq_of_pderiv_mem`: over a perfect field, an
  element of `Q` whose partial derivatives lie in `Q` maps into the square of the maximal ideal of
  `A_Q`.
* `Singularity.Algebra.exists_derivationMatrix_det_not_mem`: the elements `f_j`, the element `s`
  and the matrix `N` above exist.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

open IsLocalRing Ideal TensorProduct KaehlerDifferential MvPolynomial

namespace Singularity.Algebra

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

/-- In the module of differentials of a polynomial ring, `d h = ∑_i ∂h/∂X_i dX_i`. -/
theorem kaehlerD_eq_sum_pderiv (h : MvPolynomial σ k) :
    D k (MvPolynomial σ k) h = ∑ i, pderiv i h • D k (MvPolynomial σ k) (X i) := by
  conv_lhs => rw [← (mvPolynomialBasis k σ).sum_repr (D k (MvPolynomial σ k) h)]
  simp only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply]

variable [PerfectField k]

/-- Let `k` be a perfect field and let `Q` be a prime of `A = k[X_i : i ∈ σ]`. If `h ∈ Q` and each
partial derivative of `h` lies in `Q`, then `h` maps into `𝔪²`, where `𝔪` is the maximal ideal
of `A_Q`. The residue field `κ` of `A_Q` is formally smooth over `k`, so the Jacobian criterion
of Mathlib says that `κ ⊗ 𝔪 → κ ⊗ Ω_{A_Q/k}` is injective, and `1 ⊗ h` maps to
`∑_i (∂h/∂X_i mod Q) ⊗ dX_i = 0`. -/
theorem algebraMap_mem_maximalIdeal_sq_of_pderiv_mem (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    {h : MvPolynomial σ k} (hh : h ∈ Q) (hd : ∀ i, pderiv i h ∈ Q) :
    algebraMap (MvPolynomial σ k) (Localization.AtPrime Q) h ∈
      maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  set L := Localization.AtPrime Q
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hκ : Function.Surjective (algebraMap L (ResidueField L)) := IsLocalRing.residue_surjective
  have hker : RingHom.ker (algebraMap L (ResidueField L)) = maximalIdeal L :=
    IsLocalRing.ker_residue
  have hres : ∀ a ∈ Q, algebraMap L (ResidueField L) (algebraMap _ L a) = 0 := fun a ha => by
    rw [← RingHom.mem_ker, hker]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q a).mpr ha
  have : Module.Free L Ω[L⁄k] :=
    Module.Free.of_equiv (tensorKaehlerEquivOfFormallyEtale k (MvPolynomial σ k) L)
  have : Algebra.EssFiniteType k (ResidueField L) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k L (ResidueField L))
      IsLocalRing.residue_surjective
  have hg := (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange
    (R := k) (S := ResidueField L) L (ResidueField L) hκ
    (RingHom.ker (algebraMap L (ResidueField L))).fg_of_isNoetherianRing
    (by rw [IsLocalRing.maximalIdeal_eq_bot]; exact bot_le)).mp inferInstance
  have hz : algebraMap (MvPolynomial σ k) L h ∈ RingHom.ker (algebraMap L (ResidueField L)) :=
    RingHom.mem_ker.mpr (hres h hh)
  let z : RingHom.ker (algebraMap L (ResidueField L)) := ⟨_, hz⟩
  have hD : (1 : ResidueField L) ⊗ₜ[L] D k L (algebraMap (MvPolynomial σ k) L h) = 0 := by
    have e := congrArg (KaehlerDifferential.map k k (MvPolynomial σ k) L) (kaehlerD_eq_sum_pderiv h)
    rw [KaehlerDifferential.map_D, map_sum] at e
    rw [e, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul L, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one, hres _ (hd i), TensorProduct.zero_tmul]
  have h1 : cotangentComplexBaseChange k (ResidueField L) L (ResidueField L)
      ((1 : ResidueField L) ⊗ₜ[L] z) = 0 := by
    rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply]
    exact hD
  have h2 : (1 : ResidueField L) ⊗ₜ[L] z = 0 := hg (by rw [h1, map_zero])
  have h3 := mem_ker_sq_of_one_tmul_eq_zero hκ z h2
  have h4 : (z : L) ∈ maximalIdeal L ^ 2 := by rw [← hker]; exact h3
  exact h4

/-- Let `Q` be a prime of `A` and let `s ∉ Q`. If `Q` maps into the ideal of `A_Q` generated by
the elements `f_j`, then some `s ∉ Q` has `s Q ⊆ (f_0, ..., f_{r-1})`. Each of the finitely many
generators `g` of `Q` has an `s_g ∉ Q` with `s_g g ∈ (f)`, and `s` is the product of the `s_g`. -/
theorem exists_not_mem_mul_mem_span_of_map_le {A : Type*} [CommRing A] [IsNoetherianRing A]
    (Q : Ideal A) [Q.IsPrime] {r : ℕ} (f : Fin r → A)
    (hle : Q.map (algebraMap A (Localization.AtPrime Q)) ≤
      (span (Set.range f)).map (algebraMap A (Localization.AtPrime Q))) :
    ∃ s ∉ Q, ∀ x ∈ Q, s * x ∈ span (Set.range f) := by
  classical
  have hsat : ∀ g ∈ Q, ∃ s ∉ Q, s * g ∈ span (Set.range f) := by
    intro g hg
    obtain ⟨⟨⟨a, ha⟩, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl
      (Localization.AtPrime Q)).mp (hle (mem_map_of_mem _ hg))
    rw [← map_mul] at he
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp he
    refine ⟨c * m, (Q.primeCompl.mul_mem c.2 m.2 : _), ?_⟩
    have : (c : A) * m * g = c * (g * m) := by ring
    rw [this, hc]
    exact Ideal.mul_mem_left _ _ ha
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian Q : Q.FG)
  choose! sg hsg using fun g (hg : g ∈ G) => hsat g (hG ▸ subset_span hg)
  refine ⟨∏ g ∈ G, sg g, (Submonoid.prod_mem Q.primeCompl fun g hg => (hsg g hg).1 : _),
    fun x hx => ?_⟩
  rw [← hG] at hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sg hg
    rw [hc, mul_comm (sg g) c, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hsg g hg).2
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

/-- **A Jacobian minor at a prime of a polynomial ring.** Let `k` be a perfect field and let `Q`
be a prime of `A = k[X_i : i ∈ σ]` with `σ` finite. There are `f_0, ..., f_{r-1} ∈ Q`, an element
`s ∉ Q` with `s Q ⊆ (f_0, ..., f_{r-1})` and a matrix `N` over `A` such that, for the derivations
`δ_l = ∑_i N_{i l} ∂/∂X_i`, the determinant of the matrix `(δ_l f_j)` is not in `Q`. -/
theorem exists_derivationMatrix_det_not_mem (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] :
    ∃ (r : ℕ) (f : Fin r → MvPolynomial σ k) (N : σ → Fin r → MvPolynomial σ k)
      (s : MvPolynomial σ k), (∀ j, f j ∈ Q) ∧ s ∉ Q ∧
      (∀ x ∈ Q, s * x ∈ span (Set.range f)) ∧
      (derivationMatrix (fun l => ∑ i, N i l • pderiv i) f).det ∉ Q := by
  classical
  set L := Localization.AtPrime Q
  set κ := ResidueField L
  let res : MvPolynomial σ k →+* κ := (algebraMap L κ).comp (algebraMap _ L)
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hker : RingHom.ker (algebraMap L κ) = maximalIdeal L := IsLocalRing.ker_residue
  have hres' : ∀ a, res a = algebraMap L κ (algebraMap _ L a) := fun _ => rfl
  have hres : ∀ a, res a = 0 ↔ a ∈ Q := fun a => by
    rw [hres', ← RingHom.mem_ker, hker]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff L Q a
  have hunit : ∀ u : Q.primeCompl, IsUnit (algebraMap (MvPolynomial σ k) L u) :=
    IsLocalization.map_units L
  have hlift : ∀ c : κ, ∃ c' : L, algebraMap L κ c' = c := IsLocalRing.residue_surjective
  -- The gradients modulo `Q`.
  let grad : MvPolynomial σ k → σ → κ := fun g i => res (pderiv i g)
  -- A basis of the span of the gradients of the elements of `Q`.
  obtain ⟨ι, a, -, hspan, hli⟩ := exists_linearIndependent' κ (fun g : Q => grad g)
  have : Finite ι := hli.finite
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : Fin r → MvPolynomial σ k := fun j => a (e.symm j)
  have hf : ∀ j, f j ∈ Q := fun j => (a (e.symm j)).2
  let v : Fin r → σ → κ := fun j => grad (f j)
  have hv : LinearIndependent κ v := hli.comp e.symm e.symm.injective
  have hspan' : ∀ x ∈ Q, grad x ∈ Submodule.span κ (Set.range v) := by
    intro x hx
    have hr : Set.range v = Set.range ((fun g : Q => grad g) ∘ a) :=
      e.symm.surjective.range_comp ((fun g : Q => grad g) ∘ a)
    rw [hr, hspan]
    exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hresf : ∀ j, res (f j) = 0 := fun j => (hres _).mpr (hf j)
  -- Each element of `Q` lies in `(f) A_Q + 𝔪²`.
  have hgen : maximalIdeal L ≤ (span (Set.range f)).map (algebraMap _ L) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian (maximalIdeal L))
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    conv_lhs => rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun κ).mp (hspan' x hx)
    choose c' hc' using fun j => hlift (c j)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ c'
    choose a' ha' using fun j => RingHom.mem_rangeS.mp (hb j (Finset.mem_univ j))
    have hra : ∀ j, res (a' j) = res b * c j := fun j => by
      rw [hres', ha' j, Algebra.smul_def, map_mul, hc']
      rfl
    set y := (b : MvPolynomial σ k) * x - ∑ j, a' j * f j with hy
    have hyQ : y ∈ Q := sub_mem (Ideal.mul_mem_left _ _ hx)
      (sum_mem fun j _ => Ideal.mul_mem_left _ _ (hf j))
    have hdy : ∀ i, pderiv i y ∈ Q := by
      intro i
      rw [← hres]
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, grad] at hci
      simp only [hy, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        (hres x).mpr hx, hresf, hra, mul_zero, zero_mul, add_zero]
      rw [← hci, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hmem := algebraMap_mem_maximalIdeal_sq_of_pderiv_mem Q hyQ hdy
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (hunit b), ← map_mul]
    have : (b : MvPolynomial σ k) * x = y + ∑ j, a' j * f j := by rw [hy]; ring
    rw [this, map_add]
    refine add_mem (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left ?_)
    · rwa [Ideal.smul_eq_mul, ← pow_two]
    · rw [map_sum]
      exact sum_mem fun j _ => by
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ (mem_map_of_mem _ (subset_span ⟨j, rfl⟩))
  obtain ⟨s, hs, hsQ⟩ := exists_not_mem_mul_mem_span_of_map_le Q f
    (by rw [Localization.AtPrime.map_eq_maximalIdeal]; exact hgen)
  -- A right inverse of the matrix of gradients over `κ`.
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  obtain ⟨Ψ, hΨ⟩ := (Fintype.linearCombination κ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let Nb : σ → Fin r → κ := fun i l => Ψ (fun m => if i = m then 1 else 0) l
  have hNb : ∀ j l, ∑ i, v j i * Nb i l = if j = l then 1 else 0 := by
    intro j l
    have h1 : Ψ (v j) = fun m => if j = m then 1 else 0 := by
      have : Fintype.linearCombination κ v (fun m => if j = m then 1 else 0) = v j := by
        simp [Fintype.linearCombination_apply]
      rw [← this, ← LinearMap.comp_apply, hΨ, LinearMap.id_apply]
    have h2 := congrFun (LinearMap.pi_apply_eq_sum_univ Ψ (v j)) l
    rw [h1] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    simpa only [Nb] using h2.symm
  -- Clear the denominators of the right inverse.
  choose Nl hNl using fun p : σ × Fin r => hlift (Nb p.1 p.2)
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ Nl
  choose N hN using fun p => RingHom.mem_rangeS.mp (hu p (Finset.mem_univ p))
  have hrN : ∀ i l, res (N (i, l)) = res u * Nb i l := fun i l => by
    rw [hres', hN (i, l), Algebra.smul_def, map_mul, hNl]
    rfl
  refine ⟨r, f, fun i l => N (i, l), s, hf, hs, hsQ, ?_⟩
  show (derivationMatrix (fun l => ∑ i, N (i, l) • pderiv i) f).det ∉ Q
  rw [← hres, RingHom.map_det]
  have hM : res.mapMatrix (derivationMatrix (fun l => ∑ i, N (i, l) • pderiv i) f) =
      res u • (1 : Matrix (Fin r) (Fin r) κ) := by
    ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, derivationMatrix, Matrix.of_apply,
      derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, map_sum, map_mul, hrN,
      Matrix.smul_apply, Matrix.one_apply]
    rw [← hNb j l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [v, grad]; ring
  rw [hM, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_ne_zero _ fun h0 => (u.2 : _) ((hres u).mp h0)

end Singularity.Algebra
