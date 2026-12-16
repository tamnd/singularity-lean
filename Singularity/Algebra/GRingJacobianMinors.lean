/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Singularity.Algebra.CohenMap
import Singularity.Algebra.CompleteNoetherCohen
import Singularity.Algebra.DerivationSeparable
import Singularity.Algebra.GRingCharZeroJacobian
import Singularity.Algebra.T6DimensionFormula
import Singularity.Control.PowerSeriesAdic

/-!
# Jacobian minors at the primes of a power series ring

Let `R` be an algebra over a ring `k` and let `P` be a prime of `R`. We say that `R` has Jacobian
minors at `P` if there are `f_0, ..., f_{r-1} ∈ P`, an element `s ∉ P` with
`s P ⊆ (f_0, ..., f_{r-1})` and `k`-derivations `δ_0, ..., δ_{r-1}` of `R` such that the
determinant of the matrix `(δ_l f_j)` is not in `P`. This is the input of the Jacobian criterion
by derivations, which the proof that complete local rings containing `ℚ` are G-rings applies to
`K[[X_1, ..., X_n]]` ([Mat89, Theorem 32.4], stage G5 in characteristic `0`).

The general criterion (`hasJacobianMinorsAt_of_height_le`) asks that `R_P` is regular and that the
height of `P` is at most the rank over `κ(P)` of the gradients `(D_i x mod P)_i`, `x ∈ P`, for
finitely many derivations `D_i`. Elements of `P` with independent gradients are then independent
in `𝔪 / 𝔪²`, so a basis of the gradients generates the maximal ideal of `R_P`.

For `R = K[[X_1, ..., X_n]]` over a field `K` of characteristic `0`, the rank bound follows from a
finite injective map `K[[Z_1, ..., Z_d]] → R / P` with `d = dim R / P`, the chain rule for power
series maps (`derivation_mvPowerSeries_apply`) and separability of minimal polynomials in
characteristic `0`.

## Main results

* `Singularity.Algebra.HasJacobianMinorsAt`: the predicate above.
* `Singularity.Algebra.hasJacobianMinorsAt_of_height_le`: Jacobian minors from a height bound.
* `Singularity.Algebra.derivation_mvPowerSeries_apply`: the chain rule
  `D (φ c) = ∑_l φ (∂c/∂Z_l) D (φ (Z_l))` for a map `φ : K[[Z]] → R` into a Noetherian local
  ring with `φ ((Z)^j) ⊆ 𝔪^j`.
* `Singularity.Algebra.hasJacobianMinorsAt_mvPowerSeries`: over a field of characteristic `0`,
  `K[[X_1, ..., X_n]]` has Jacobian minors at every prime.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing Ideal

namespace Singularity.Algebra

section Minors

variable (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- A ring `R` over `k` has Jacobian minors at a prime `P` if there are `f_0, ..., f_{r-1} ∈ P`,
an element `s ∉ P` with `s P ⊆ (f_0, ..., f_{r-1})` and `k`-derivations `δ_0, ..., δ_{r-1}` of
`R` such that the determinant of the matrix `(δ_l f_j)` is not in `P`. -/
def HasJacobianMinorsAt (P : Ideal R) : Prop :=
  ∃ (r : ℕ) (f : Fin r → R) (δ : Fin r → Derivation k R R) (s : R), (∀ j, f j ∈ P) ∧ s ∉ P ∧
    (∀ x ∈ P, s * x ∈ span (Set.range f)) ∧ (derivationMatrix δ f).det ∉ P

variable {k}

/-- Let `D` be a derivation and let `P` be a prime. If `y ∈ P`, `t ∉ P` and `t y ∈ P²`, then
`D y ∈ P`. Indeed `D (t y) = t D y + y D t` lies in `P`. -/
theorem derivation_mem_of_mul_mem_sq (D : Derivation k R R) {P : Ideal R} [P.IsPrime] {t y : R}
    (ht : t ∉ P) (hy : y ∈ P) (hty : t * y ∈ P ^ 2) : D y ∈ P := by
  have h1 : D (t * y) ∈ P := by
    have := Singularity.derivation_mem_pow_of_mem_pow_succ D P 1
      (show t * y ∈ P ^ (1 + 1) from hty)
    rwa [pow_one] at this
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : t * D y ∈ P := by
    have := sub_mem h1 (Ideal.mul_mem_right (D t) P hy)
    rwa [add_sub_cancel_right] at this
  exact (Ideal.IsPrime.mem_or_mem ‹_› h2).resolve_left ht

/-- **Jacobian minors from a height bound.** Let `R` be a Noetherian `k`-algebra with finitely many
derivations `D_i`, and let `P` be a prime of `R` such that `R_P` is regular. Suppose that the height
of `P` is at most the dimension of the span over `κ(P)` of the vectors `(D_i x mod P)_i` for
`x ∈ P`. Then `R` has Jacobian minors at `P`.

Choose `f_j ∈ P` whose gradients form a basis of this span. If `∑ a_j f_j` maps into `𝔪²`, where
`𝔪` is the maximal ideal of `R_P`, then its derivatives lie in `P`, so the `a_j` lie in `P`. Hence
the `f_j` are linearly independent in `𝔪 / 𝔪²`, which has dimension `ht P` as `R_P` is regular.
So they span `𝔪 / 𝔪²` and generate `𝔪` by Nakayama's lemma. The derivations come from a right
inverse of the matrix of gradients, as in `exists_derivationMatrix_det_not_mem`. -/
theorem hasJacobianMinorsAt_of_height_le [IsNoetherianRing R] {σ : Type*} [Fintype σ]
    (D : σ → Derivation k R R) (P : Ideal R) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)]
    (hP : P.height ≤ Module.finrank P.ResidueField (Submodule.span P.ResidueField
      (Set.range fun x : P => fun i => algebraMap R P.ResidueField (D i x)))) :
    HasJacobianMinorsAt k P := by
  classical
  set L := Localization.AtPrime P
  set κ := P.ResidueField
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hres' : ∀ a, algebraMap R κ a = algebraMap L κ (algebraMap R L a) := fun a =>
    IsScalarTower.algebraMap_apply R L κ a
  have hres : ∀ a, algebraMap R κ a = 0 ↔ a ∈ P := fun a => Ideal.algebraMap_residueField_eq_zero
  have hlift : ∀ c : κ, ∃ c' : L, algebraMap L κ c' = c := IsLocalRing.residue_surjective
  let grad : R → σ → κ := fun g i => algebraMap R κ (D i g)
  -- A basis of the span of the gradients of the elements of `P`.
  obtain ⟨ι, a, -, hspan, hli⟩ := exists_linearIndependent' κ (fun g : P => grad g)
  have : Finite ι := hli.finite
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : Fin r → R := fun j => a (e.symm j)
  have hf : ∀ j, f j ∈ P := fun j => (a (e.symm j)).2
  let v : Fin r → σ → κ := fun j => grad (f j)
  have hv : LinearIndependent κ v := hli.comp e.symm e.symm.injective
  have hrange : Set.range v = Set.range ((fun g : P => grad g) ∘ a) :=
    e.symm.surjective.range_comp ((fun g : P => grad g) ∘ a)
  have hresf : ∀ j, algebraMap R κ (f j) = 0 := fun j => (hres _).mpr (hf j)
  have hr : P.height ≤ r := by
    have h1 := finrank_span_eq_card hv
    rw [hrange, hspan, Fintype.card_fin] at h1
    have h2 : P.height ≤
        (Module.finrank κ (Submodule.span κ (Set.range fun g : P => grad g)) : ℕ∞) := hP
    rwa [h1] at h2
  -- The images of the `f_j` in the cotangent space are linearly independent.
  have hmL : ∀ x ∈ P, algebraMap R L x ∈ maximalIdeal L := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mpr hx
  let w : Fin r → CotangentSpace L := fun j =>
    (maximalIdeal L).toCotangent ⟨algebraMap R L (f j), hmL _ (hf j)⟩
  have hw : LinearIndependent κ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    choose c' hc' using fun j => hlift (c j)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples P.primeCompl Finset.univ c'
    choose a' ha' using fun j => RingHom.mem_rangeS.mp (hb j (Finset.mem_univ j))
    have hra : ∀ j, algebraMap R κ (a' j) = algebraMap R κ b * c j := fun j => by
      rw [hres' (a' j), ha' j, Algebra.smul_def, map_mul, hc', ← hres']
    set y := ∑ j, a' j * f j with hy
    have hyP : y ∈ P := sum_mem fun j _ => Ideal.mul_mem_left _ _ (hf j)
    have hy2 : algebraMap R L y ∈ maximalIdeal L ^ 2 := by
      have h0 : (maximalIdeal L).toCotangent ⟨algebraMap R L y, hmL y hyP⟩ = 0 := by
        have e1 : (⟨algebraMap R L y, hmL y hyP⟩ : maximalIdeal L) =
            ∑ j, algebraMap R L (a' j) • (⟨algebraMap R L (f j), hmL _ (hf j)⟩ :
              maximalIdeal L) := by
          ext
          simp [y, map_sum, map_mul, Algebra.smul_def]
        rw [e1, map_sum]
        have e2 : ∀ j, (maximalIdeal L).toCotangent (algebraMap R L (a' j) •
            (⟨algebraMap R L (f j), hmL _ (hf j)⟩ : maximalIdeal L)) =
            algebraMap R L b • (c j • w j) := fun j => by
          rw [map_smul, ha' j, Algebra.smul_def (b : R) (c' j), ← hc' j,
            algebraMap_smul κ (c' j), smul_smul]
        rw [Finset.sum_congr rfl fun j _ => e2 j, ← Finset.smul_sum, hc, smul_zero]
      exact (Ideal.toCotangent_eq_zero _ _).mp h0
    have hmap : maximalIdeal L ^ 2 = (P ^ 2).map (algebraMap R L) := by
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    rw [hmap] at hy2
    obtain ⟨⟨⟨z, hz⟩, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl L).mp hy2
    rw [← map_mul] at he
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).mp he
    have htP : (u : R) * m ∉ P := (P.primeCompl.mul_mem u.2 m.2 : _)
    have hty : (u : R) * m * y ∈ P ^ 2 := by
      have : (u : R) * m * y = u * (y * m) := by ring
      rw [this, hu]
      exact Ideal.mul_mem_left _ _ hz
    have hDy : ∀ i, D i y ∈ P := fun i => derivation_mem_of_mul_mem_sq (D i) htP hyP hty
    have hsum : ∑ j, algebraMap R κ (a' j) • v j = 0 := by
      ext i
      have h1 := (hres _).mpr (hDy i)
      simp only [y, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hresf,
        zero_mul, add_zero] at h1
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, grad]
        using h1
    have h0 := Fintype.linearIndependent_iff.mp hv _ hsum j
    rw [hra, mul_eq_zero] at h0
    exact h0.resolve_left fun h => (b.2 : _) ((hres _).mp h)
  -- The cotangent space has dimension `ht P ≤ r`, so the `f_j` generate the maximal ideal.
  have hfr : Module.finrank κ (CotangentSpace L) ≤ r := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P L] at h1
    have h3 : ((Module.finrank κ (CotangentSpace L) : ℕ∞) : WithBot ℕ∞) ≤
        ((r : ℕ∞) : WithBot ℕ∞) := by
      rw [show ((Module.finrank κ (CotangentSpace L) : ℕ∞) : WithBot ℕ∞) = P.height by
        exact_mod_cast h1]
      exact WithBot.coe_le_coe.mpr hr
    exact_mod_cast WithBot.coe_le_coe.mp h3
  have hwspan : Submodule.span κ (Set.range w) = ⊤ :=
    hw.span_eq_top_of_card_eq_finrank' (le_antisymm (by simpa using hw.fintype_card_le_finrank)
      (by simpa using hfr))
  have hgen : maximalIdeal L ≤ (span (Set.range f)).map (algebraMap R L) := by
    have h1 : Submodule.span L (Set.range fun j =>
        (⟨algebraMap R L (f j), hmL _ (hf j)⟩ : maximalIdeal L)) = ⊤ := by
      rw [← IsLocalRing.CotangentSpace.span_image_eq_top_iff, ← Set.range_comp]
      exact hwspan
    intro x hx
    have hx' : (⟨x, hx⟩ : maximalIdeal L) ∈ Submodule.span L (Set.range fun j =>
        (⟨algebraMap R L (f j), hmL _ (hf j)⟩ : maximalIdeal L)) := h1 ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := (maximalIdeal L).subtype) hx'
    rw [Submodule.map_span, ← Set.range_comp] at this
    rw [Ideal.map_span, ← Set.range_comp]
    exact this
  obtain ⟨s, hs, hsP⟩ := exists_not_mem_mul_mem_span_of_map_le P f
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
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples P.primeCompl Finset.univ Nl
  choose N hN using fun p => RingHom.mem_rangeS.mp (hu p (Finset.mem_univ p))
  have hrN : ∀ i l, algebraMap R κ (N (i, l)) = algebraMap R κ u * Nb i l := fun i l => by
    rw [hres' (N (i, l)), hN (i, l), Algebra.smul_def, map_mul, hNl, ← hres']
  refine ⟨r, f, fun l => ∑ i, N (i, l) • D i, s, hf, hs, hsP, ?_⟩
  rw [← hres, RingHom.map_det]
  have hM : (algebraMap R κ).mapMatrix (derivationMatrix (fun l => ∑ i, N (i, l) • D i) f) =
      algebraMap R κ u • (1 : Matrix (Fin r) (Fin r) κ) := by
    ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, derivationMatrix, Matrix.of_apply,
      derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, map_sum, map_mul, hrN,
      Matrix.smul_apply, Matrix.one_apply]
    rw [← hNb j l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [v, grad]; ring
  rw [hM, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_ne_zero _ fun h0 => (u.2 : _) ((hres u).mp h0)

end Minors

section ChainRule

variable {K : Type*} [Field K]

/-- The residue field of `K[[X_σ]]` is reached by the constants. -/
theorem residue_algebraMap_surjective_mvPowerSeries (σ : Type*) :
    Function.Surjective fun a : K => residue (MvPowerSeries σ K) (algebraMap K _ a) := by
  intro z
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective z
  refine ⟨MvPowerSeries.constantCoeff c, ?_⟩
  dsimp only
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp [MvPowerSeries.algebraMap_apply]

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra K R] {d : ℕ}

/-- **The chain rule for a power series map.** Let `R` be a Noetherian local `K`-algebra and let
`φ : K[[Z_1, ..., Z_d]] → R` be a map of `K`-algebras with `φ ((Z)^j) ⊆ 𝔪^j` for each `j`. Then
each `K`-derivation `D` of `R` satisfies `D (φ c) = ∑_l φ (∂c/∂Z_l) D (φ (Z_l))`.

The difference of the two sides vanishes on polynomials by the Leibniz rule, and sends `(Z)^(N+1)`
into `𝔪^N`. As each power series is a polynomial modulo `(Z)^(N+1)`, the difference lies in every
`𝔪^N`, so it vanishes by the Krull intersection theorem. -/
theorem derivation_mvPowerSeries_apply (D : Derivation K R R)
    (φ : MvPowerSeries (Fin d) K →ₐ[K] R)
    (hφ : ∀ j : ℕ, Ideal.map φ (Ideal.span (Set.range (MvPowerSeries.X (R := K))) ^ j) ≤
      maximalIdeal R ^ j) (c : MvPowerSeries (Fin d) K) :
    D (φ c) = ∑ l, φ (MvPowerSeries.pderiv l c) * D (φ (MvPowerSeries.X l)) := by
  classical
  let E : MvPowerSeries (Fin d) K → R := fun c =>
    D (φ c) - ∑ l, φ (MvPowerSeries.pderiv l c) * D (φ (MvPowerSeries.X l))
  have hEadd : ∀ a b, E (a + b) = E a + E b := fun a b => by
    simp only [E, map_add, add_mul, Finset.sum_add_distrib]
    ring
  have hXsum : ∀ j, ∑ l, φ (MvPowerSeries.pderiv l (MvPowerSeries.X j)) *
      D (φ (MvPowerSeries.X l)) = D (φ (MvPowerSeries.X j)) := fun j => by
    rw [Finset.sum_eq_single j (fun l _ hl => by
        rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm hl), map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), MvPowerSeries.pderiv_X_self, map_one, one_mul]
  have hpoly : ∀ p : MvPolynomial (Fin d) K, E (MvPolynomial.aeval MvPowerSeries.X p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [E, MvPolynomial.aeval_C, AlgHom.commutes, Derivation.map_algebraMap, map_zero,
        zero_mul, Finset.sum_const_zero, sub_zero]
    | add p q hp hq => rw [map_add, hEadd, hp, hq, add_zero]
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      simp only [E] at hp ⊢
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hXsum]
      linear_combination φ (MvPowerSeries.X j) * hp
  have hbound : ∀ (N : ℕ) (c : MvPowerSeries (Fin d) K),
      c ∈ Ideal.span (Set.range (MvPowerSeries.X (R := K))) ^ (N + 1) →
        E c ∈ maximalIdeal R ^ N := by
    intro N c hc
    refine sub_mem (Singularity.derivation_mem_pow_of_mem_pow_succ D _ N
      (hφ (N + 1) (Ideal.mem_map_of_mem _ hc))) (sum_mem fun l _ => Ideal.mul_mem_right _ _
        (hφ N (Ideal.mem_map_of_mem _
          (Singularity.derivation_mem_pow_of_mem_pow_succ _ _ N hc))))
  have hgenS : maximalIdeal (MvPowerSeries (Fin d) K) =
      Ideal.span (Set.range (MvPowerSeries.X (R := K))) :=
    maximalIdeal_mvPowerSeries_eq_span_range_X
  have hE : E c ∈ ⨅ N : ℕ, maximalIdeal R ^ N := by
    refine Submodule.mem_iInf _ |>.mpr fun N => ?_
    obtain ⟨p, -, hp⟩ := Singularity.exists_totalDegree_le_sub_mem_pow_succ
      (A := MvPowerSeries (Fin d) K) (K := K) MvPowerSeries.X hgenS
      (residue_algebraMap_surjective_mvPowerSeries _) c N
    rw [hgenS] at hp
    rw [← sub_add_cancel c (MvPolynomial.aeval MvPowerSeries.X p), hEadd, hpoly, add_zero]
    exact hbound N _ hp
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
    Ideal.mem_bot] at hE
  exact sub_eq_zero.mp hE

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Let `φ : K[[Z_1, ..., Z_d]] → R` and let `D_i` be derivations of `R` that satisfy the chain
rule for `φ`. For a polynomial `q` over `K[[Z]]` and `x ∈ R`, there are `a_l ∈ R`, independent of
`i`, with `D_i (q^φ (x)) = (q')^φ (x) D_i x + ∑_l a_l D_i (φ (Z_l))` for each `i`. -/
theorem exists_derivation_eval₂_eq {ι : Type*} (D : ι → Derivation K R R)
    (φ : MvPowerSeries (Fin d) K →ₐ[K] R)
    (hchain : ∀ i c, D i (φ c) =
      ∑ l, φ (MvPowerSeries.pderiv l c) * D i (φ (MvPowerSeries.X l)))
    (x : R) (q : Polynomial (MvPowerSeries (Fin d) K)) :
    ∃ a : Fin d → R, ∀ i, D i (q.eval₂ (φ : MvPowerSeries (Fin d) K →+* R) x) =
      (Polynomial.derivative q).eval₂ (φ : MvPowerSeries (Fin d) K →+* R) x * D i x +
        ∑ l, a l * D i (φ (MvPowerSeries.X l)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, fun i => ?_⟩
    rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.derivative_add, Polynomial.eval₂_add]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | monomial m c =>
    refine ⟨fun l => x ^ m * φ (MvPowerSeries.pderiv l c), fun i => ?_⟩
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [RingHom.coe_coe, smul_eq_mul, nsmul_eq_mul, map_mul,
      map_natCast, hchain i c, Finset.mul_sum]
    have hs : ∀ l, x ^ m * (φ (MvPowerSeries.pderiv l c) * D i (φ (MvPowerSeries.X l))) =
        x ^ m * φ (MvPowerSeries.pderiv l c) * D i (φ (MvPowerSeries.X l)) := fun l => by ring
    simp only [hs]
    ring

end ChainRule

section PowerSeries

/-- **Jacobian minors for a power series ring.** Let `K` be a field of characteristic `0`. Then
`K[[X_1, ..., X_n]]` has Jacobian minors, for the partial derivatives, at every prime `P`.

Let `B = R / P` with `R = K[[X]]`, and let `d = dim B`. Choose `z_1, ..., z_d ∈ 𝔪` whose images
form a system of parameters of `B`, and let `φ : K[[Z_1, ..., Z_d]] → R` send `Z_l` to `z_l`.
Then `K[[Z]] → B` is finite and injective. For `x ∈ R`, let `p` be the minimal polynomial of the
image of `x` over `K[[Z]]`. As `K[[Z]]` is integrally closed and the characteristic is `0`, the
derivative `p'` does not vanish at `x` modulo `P`. Differentiating `p^φ (x) ∈ P` by the chain rule
shows that the gradient of `x` modulo `P` lies in the span `V` of the gradients of the elements of
`P` plus the span of the gradients of the `z_l`. Taking `x = X_j` gives `n ≤ dim V + d`, while
`ht P + d ≤ n`. So `ht P ≤ dim V` and `hasJacobianMinorsAt_of_height_le` applies. -/
theorem hasJacobianMinorsAt_mvPowerSeries (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : Ideal (MvPowerSeries (Fin n) K)) [P.IsPrime] : HasJacobianMinorsAt K P := by
  classical
  let R := MvPowerSeries (Fin n) K
  have hreg : IsRegularLocalRing R := isRegularLocalRing_mvPowerSeries_of_field K n
  have : IsRegularLocalRing (Localization.AtPrime P) :=
    (isRegularRing_of_isRegularLocalRing hreg).isRegularLocalRing_localization P
  refine hasJacobianMinorsAt_of_height_le (fun i : Fin n => MvPowerSeries.pderiv i) P ?_
  set κ := P.ResidueField
  let g : R → Fin n → κ := fun y i => algebraMap R κ (MvPowerSeries.pderiv i y)
  set V : Submodule κ (Fin n → κ) := Submodule.span κ (Set.range fun x : P => g x) with hV
  change P.height ≤ (Module.finrank κ V : ℕ∞)
  -- The quotient `B = R / P` and a system of parameters of `B`.
  let B := R ⧸ P
  have hPm : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  have : IsLocalHom (Ideal.Quotient.mk P) := isLocalHom_of_le_jacobson_bot P
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hPm)
  have : IsLocalRing B := IsLocalRing.of_surjective' (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_ringKrullDim (R := B)
  set d := s.card
  have hd : ringKrullDim B = d := hcard.symm
  let e : s ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let x : Fin d → B := fun l => (e.symm l : B)
  have hrange : Set.range x = (s : Set B) := by
    ext a
    constructor
    · rintro ⟨l, rfl⟩
      exact (e.symm l).2
    · intro ha
      exact ⟨e ⟨a, ha⟩, by simp [x]⟩
  have hx : (Ideal.span (Set.range x)).radical = maximalIdeal B := by rw [hrange]; exact hs
  have hxm : ∀ l, x l ∈ maximalIdeal B := fun l =>
    hx ▸ Ideal.le_radical (Ideal.subset_span ⟨l, rfl⟩)
  choose z hz using fun l => Ideal.Quotient.mk_surjective (I := P) (x l)
  have hzm : ∀ l, z l ∈ maximalIdeal R := fun l => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h := hxm l
    rw [← hz l, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
    exact h (hu.map _)
  -- The map `φ : K[[Z]] → R` and the finite injective map `K[[Z]] → B`.
  have : IsAdicComplete (maximalIdeal R) R := by
    rw [maximalIdeal_mvPowerSeries_eq_span_range_X]
    exact Singularity.isAdicComplete_varIdeal
  obtain ⟨φ, hφX, hφpow, -⟩ := exists_cohenMap (K := K) z hzm
  let S := MvPowerSeries (Fin d) K
  let ι : S →ₐ[K] B := (Ideal.Quotient.mkₐ K P).comp φ
  have : IsDomain S := NoZeroDivisors.to_isDomain _
  have hι : ∀ l, ι (MvPowerSeries.X l) = x l := fun l => by
    simp [ι, hφX, hz]
  have hresR := residue_algebraMap_surjective_mvPowerSeries (K := K) (Fin n)
  have hresB : Function.Surjective fun a : K => residue B (algebraMap K B a) := by
    intro b
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨a, ha⟩ := hresR (residue R c)
    refine ⟨a, ?_⟩
    dsimp only at ha ⊢
    rw [IsScalarTower.algebraMap_apply K R B, Ideal.Quotient.algebraMap_eq,
      ← IsLocalRing.ResidueField.map_residue, ha, IsLocalRing.ResidueField.map_residue]
  have : IsAdicComplete (maximalIdeal K) K := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    infer_instance
  have hfin : ι.Finite := by
    refine finite_mvPowerSeries_of_le_radical_sup hresB ?_ ι (fun l => by rw [hι]; exact hxm l) ?_
    · rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot]
      exact bot_le
    · simp only [hι]
      exact hx.symm.le.trans (Ideal.radical_mono le_sup_left)
  have hinj : Function.Injective ι := injective_of_finite_of_ringKrullDim_eq hd ι hfin
  let : Algebra S B := ι.toRingHom.toAlgebra
  have : Module.Finite S B := hfin
  have hinj' : Function.Injective (algebraMap S B) := hinj
  have : IsIntegrallyClosed S := Singularity.isIntegrallyClosed_mvPowerSeries K d
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj'
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  -- The chain rule for the partial derivatives of `R`.
  have hchain : ∀ (i : Fin n) (c : S), MvPowerSeries.pderiv i (φ c) =
      ∑ l, φ (MvPowerSeries.pderiv l c) * MvPowerSeries.pderiv i (φ (MvPowerSeries.X l)) :=
    fun i c => derivation_mvPowerSeries_apply _ φ hφpow c
  -- The gradient of each element of `R` lies in `V + W`.
  set W : Submodule κ (Fin n → κ) := Submodule.span κ (Set.range fun l => g (z l)) with hW
  have hmain : ∀ y : R, g y ∈ V ⊔ W := by
    intro y
    set b : B := Ideal.Quotient.mk P y
    have hb : IsIntegral S b := Algebra.IsIntegral.isIntegral b
    have hev : ∀ q : Polynomial S, Ideal.Quotient.mk P (q.eval₂ (φ : S →+* R) y) =
        Polynomial.aeval b q := fun q => by
      rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
      rfl
    have hp' : Polynomial.aeval b (Polynomial.derivative (minpoly S b)) ≠ 0 := by
      intro h
      have hdvd := minpoly.isIntegrallyClosed_dvd hb h
      have hpos := minpoly.natDegree_pos hb
      have hne : Polynomial.derivative (minpoly S b) ≠ 0 :=
        Polynomial.derivative_ne_zero.mpr hpos.ne'
      exact absurd (Polynomial.natDegree_le_of_dvd hdvd hne)
        (not_le.mpr (Polynomial.natDegree_derivative_lt hpos.ne'))
    obtain ⟨a, ha⟩ := exists_derivation_eval₂_eq (fun i : Fin n => MvPowerSeries.pderiv i) φ
      hchain y (minpoly S b)
    set u := (minpoly S b).eval₂ (φ : S →+* R) y
    set u' := (Polynomial.derivative (minpoly S b)).eval₂ (φ : S →+* R) y
    have huP : u ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [hev]; exact minpoly.aeval S b)
    have hu' : algebraMap R κ u' ≠ 0 := by
      rw [Ne, Ideal.algebraMap_residueField_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem, hev]
      exact hp'
    have hgu : g u = algebraMap R κ u' • g y + ∑ l, algebraMap R κ (a l) • g (z l) := by
      ext i
      simp only [g, ha i, map_add, map_mul, map_sum, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, hφX]
    have h1 : algebraMap R κ u' • g y ∈ V ⊔ W := by
      have : algebraMap R κ u' • g y = g u - ∑ l, algebraMap R κ (a l) • g (z l) := by
        rw [hgu]
        abel
      rw [this]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨u, huP⟩, rfl⟩))
        (Submodule.mem_sup_right (sum_mem fun l _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)))
    have := Submodule.smul_mem _ (algebraMap R κ u')⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu', one_smul] at this
  -- Hence `n ≤ dim V + d`.
  have hgX : ∀ j, g (MvPowerSeries.X j) = Pi.single j 1 := fun j => by
    ext i
    by_cases h : i = j
    · subst h
      simp [g, MvPowerSeries.pderiv_X_self]
    · simp [g, MvPowerSeries.pderiv_X_of_ne (Ne.symm h), h]
  have htop : (⊤ : Submodule κ (Fin n → κ)) ≤ V ⊔ W := by
    rw [← (Pi.basisFun κ (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply, ← hgX j]
    exact hmain _
  have h1 : n ≤ Module.finrank κ (V ⊔ W : Submodule κ (Fin n → κ)) := by
    have := Submodule.finrank_mono htop
    rwa [finrank_top, Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_add_le_finrank_add_finrank V W
  have h3 : Module.finrank κ W ≤ d := by
    have h := finrank_range_le_card (R := κ) (fun l => g (z l))
    rw [Fintype.card_fin] at h
    exact h
  -- And `ht P + d ≤ n`.
  have hA : P.height + d ≤ n := by
    have h4 := (height_add_ringKrullDim_quotient_le P).trans
      (ringKrullDim_mvPowerSeries_le (K := K) (σ := Fin n))
    rw [hd, Fintype.card_fin] at h4
    exact_mod_cast h4
  have hfinP : P.height ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (le_trans le_self_add hA)
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hfinP
  rw [← hh] at hA ⊢
  have : h + d ≤ n := by exact_mod_cast hA
  exact_mod_cast (by omega : h ≤ Module.finrank κ V)

end PowerSeries

end Singularity.Algebra
