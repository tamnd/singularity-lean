/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis

/-!
# Virtual coordinates and coordinate changes of the tangent field

This file is part 4 of step F26-2 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.ExistsTaylorData`. The Taylor data of the input
`Singularity.Model.ExistsIsometricLevel` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3) expand the generic embedding `η'` of `K` by the Taylor map
`taylorKK` of the closed field `KK`, and compare `taylorKK` with the Taylor maps of the field `KKj`
of the level and of the field `K'` of the base. Here these pieces are constructed. The approximation
of the variables by combinations of virtual coordinates is not part of this file.

## Main results

* `Singularity.coeff_pow_pow_mul_of_lt`: in characteristic `p`, the coefficient of `f^(p^N) g` at
  a monomial with exponents less than `p^N` is `f(0)^(p^N)` times that of `g`.
* `Singularity.Model.LevelTower.ΦKK`: the expansion `Φ(h)` of `η'(h)` by `taylorKK`, a `k`-algebra
  map with constant terms `η'` and coefficients at most `|η'(h)|`.
* `Singularity.Model.LevelTower.taylorKK_eq_subst_cKK`: `taylorKK` on `KKj` is the Taylor map
  `tayj` of `KKj` followed by the substitution of the series `c_m = taylorKK(εj_m) - εj_m`.
* `Singularity.Model.LevelTower.taylorKK_eq_subst_baseKK`: `taylorKK` on `K'` is the Taylor map
  `tay'` of `K'` followed by the substitution of the base series `taylorKK(u_i) - u_i`.

## Proof

The Taylor map of a subfield is a ring map into power series over a field of characteristic `p`,
so it sends `x^(p^N)` to a series whose coefficients vanish at the monomials with an exponent not
divisible by `p^N`. The elements `i(c)` are `p^N`-th powers for every `N`, since `P` is perfect,
so `taylorKK(i(c)) = i(c)`, and `Φ` is a `k`-algebra map. The comparisons with `tayj` and `tay'`
are the uniqueness of Taylor maps under coordinate changes.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

section Truncation

variable {σ R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]

/-- **Truncation of `p^N`-th powers.** The coefficient of `f^(p^N) g` at a monomial whose exponents
are less than `p^N` is `f(0)^(p^N)` times the coefficient of `g`: the series `f^(p^N)` has no
monomials other than `1` with exponents less than `p^N`. -/
theorem coeff_pow_pow_mul_of_lt (f g : MvPowerSeries σ R) (N : ℕ) {u : σ →₀ ℕ}
    (hu : ∀ i, u i < p ^ N) : coeff u (f ^ p ^ N * g) = constantCoeff f ^ p ^ N * coeff u g := by
  classical
  have hp : p ≠ 0 := expChar_ne_zero R p
  rw [coeff_mul, Finset.sum_eq_single (0, u)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨b, d⟩ hb hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext rfl (by simpa using hb))
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h0
      exact hb0 (Finsupp.ext h0)
    have hbi : b i ≤ u i := by
      have h := congrArg (fun x : σ →₀ ℕ => x i) hb
      simp only [Finsupp.add_apply] at h
      omega
    have hnd : ¬ p ^ N ∣ b i :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) (hbi.trans_lt (hu i))
    rw [← map_iterateFrobenius_expand p hp f N, coeff_map,
      coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp) f hnd, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add u)) h

/-- The coefficients of `f^(p^N)` vanish at the monomials `u ≠ 0` with exponents less than
`p^N`. -/
theorem coeff_pow_pow_of_lt (f : MvPowerSeries σ R) (N : ℕ) {u : σ →₀ ℕ}
    (hu : ∀ i, u i < p ^ N) (hu0 : u ≠ 0) : coeff u (f ^ p ^ N) = 0 := by
  classical
  have h := coeff_pow_pow_mul_of_lt f 1 N hu
  rw [mul_one, coeff_one] at h
  simpa [hu0] using h

end Truncation

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

/-- The field of the base lies in the field of the level. -/
theorem K'_le_KKj : L.K' ≤ L.KKj :=
  (show L.K' ≤ L.Kj from L.Kj_eq ▸ le_sup_left).trans L.Kj_le_KKj

variable [hp : Fact p.Prime]

/-- The base series `taylorKK(u_i) - u_i`. -/
def baseKK (i : Fin j) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  L.taylorKK (Subfield.inclusion L.K'_le (L.u i)) - C (L.u i : E.Q)

/-- The coordinate change `c_m = taylorKK(εj_m) - εj_m` from `tayj` to `taylorKK`. -/
def cKK (m : Fin n) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  L.taylorKK (Subfield.inclusion L.KKj_le_KK (L.εj m)) - C (L.εj m : E.Q)

theorem baseKK_eq (i : Fin j) :
    L.baseKK i = L.taylorKK ⟨L.u i, L.K'_le (L.u i).2⟩ - C (L.u i : E.Q) :=
  rfl

theorem charP_K' : CharP L.K' p :=
  (expChar_prime_iff (R := L.K') hp.out).mp inferInstance

theorem constantCoeff_baseKK (i : Fin j) : constantCoeff (L.baseKK i) = 0 := by
  rw [baseKK, map_sub, constantCoeff_taylorKK, constantCoeff_C]
  exact sub_self _

theorem constantCoeff_cKK (m : Fin n) : constantCoeff (L.cKK m) = 0 := by
  rw [cKK, map_sub, constantCoeff_taylorKK, constantCoeff_C]
  exact sub_self _

/-- The coordinate change `c` is integral. -/
theorem valuation_coeff_cKK_le (m : Fin n) (u : Fin n ⊕ Fin 0 →₀ ℕ) :
    E.val (coeff u (L.cKK m)) ≤ 1 := by
  rw [cKK, map_sub, coeff_C]
  split_ifs with hu
  · rw [hu, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorKK]
    change E.val ((L.εj m : E.Q) - L.εj m) ≤ 1
    rw [sub_self, map_zero]
    exact zero_le
  · rw [sub_zero]
    exact (L.valuation_coeff_taylorKK_le (Subfield.inclusion L.KKj_le_KK (L.εj m)) u).trans
      (le_of_eq (L.isOrthonormalPBasis_εj.2 m))

/-- **The coordinate change from `tayj`.** On `KKj` the Taylor map of `KK` is the Taylor map of
`KKj` followed by the substitution of `c`. -/
theorem taylorKK_eq_subst_cKK (x : L.KKj) (hx : (x : E.Q) ∈ L.KK) :
    L.taylorKK ⟨x, hx⟩ = subst L.cKK (L.tayj x) := by
  have := L.charP_KKj
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  exact (L.isOrthonormalPBasis_εj.1.1.isRingPBasis).eq_subst_taylorMap L.KKj.subtype
    (θ := L.taylorKK.comp (Subfield.inclusion L.KKj_le_KK)) L.constantCoeff_cKK
    (fun g => L.constantCoeff_taylorKK _) (fun i => by
      rw [RingHom.comp_apply, cKK]
      change _ = C ((L.εj i : L.KKj) : E.Q) + _
      ring) x

/-- The Taylor map `K' → E[[X]]` in the `j` base variables, for the orthonormal `p`-basis `u` of
`K'`. -/
def tay' : L.K' →+* MvPowerSeries (Fin j) E.Q :=
  haveI := L.charP_K'
  (L.isOrthonormalPBasis_u.1.1.isRingPBasis).taylorMap L.K'.subtype

theorem constantCoeff_tay' (x : L.K') : constantCoeff (L.tay' x) = x :=
  haveI := L.charP_K'
  (L.isOrthonormalPBasis_u.1.1.isRingPBasis).constantCoeff_taylorMap L.K'.subtype x

theorem tay'_u (i : Fin j) : L.tay' (L.u i) = C (L.u i : E.Q) + X i :=
  haveI := L.charP_K'
  (L.isOrthonormalPBasis_u.1.1.isRingPBasis).taylorMap_coord L.K'.subtype i

theorem valuation_coeff_tay'_le (x : L.K') (u : Fin j →₀ ℕ) :
    E.val (coeff u (L.tay' x)) ≤ E.val x :=
  haveI := L.charP_K'
  (L.isOrthonormalPBasis_u.1.1.isRingPBasis).valuation_coeff_taylorMap_le L.K'.subtype
    L.isOrthonormalPBasis_u x u

/-- **The base series.** On `K'` the Taylor map of `KK` is the Taylor map of `K'` followed by the
substitution of the base series. -/
theorem taylorKK_eq_subst_baseKK (x : L.K') :
    L.taylorKK ⟨x, L.K'_le x.2⟩ = subst L.baseKK (L.tay' x) := by
  have := L.charP_K'
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  exact (L.isOrthonormalPBasis_u.1.1.isRingPBasis).eq_subst_taylorMap L.K'.subtype
    (θ := L.taylorKK.comp (Subfield.inclusion L.K'_le)) L.constantCoeff_baseKK
    (fun g => L.constantCoeff_taylorKK _) (fun i => by
      rw [RingHom.comp_apply, baseKK]
      change _ = C ((L.u i : L.K') : E.Q) + _
      ring) x

variable [CharP P p] [PerfectRing P p]

/-- The Taylor map of `KK` is constant on `i(P)`, whose elements are `p^N`-th powers for all
`N`. -/
theorem taylorKK_i (c : P) : L.taylorKK ⟨E.i c, L.K'_le (L.i_mem_K' c)⟩ = C (E.i c) := by
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorKK]
  · set N := ∑ i, u i
    have hlt : ∀ i, u i < p ^ N := fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
        (Nat.lt_pow_self hp.out.one_lt)
    have hc : (⟨E.i c, L.K'_le (L.i_mem_K' c)⟩ : L.KK) =
        ⟨E.i ((iterateFrobeniusEquiv P p N).symm c), L.K'_le (L.i_mem_K' _)⟩ ^ p ^ N := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, ← map_pow, ← iterateFrobeniusEquiv_def,
        RingEquiv.apply_symm_apply]
    rw [hc, map_pow, coeff_pow_pow_of_lt _ N hlt hu]

/-- **Virtual coordinates of `K` over `η'`.** The expansion of `η'(h)` by the Taylor map of `KK`, in
the `n` variables of `Fin n`. -/
def ΦKK : K →ₐ[k] MvPowerSeries (Fin n) E.Q where
  toRingHom := ((rename ⇑(Equiv.sumEmpty (Fin n) (Fin 0))).toRingHom.comp L.taylorKK).comp
    ((L.η' : K →+* E.Q).codRestrict L.KK L.map_mem_KK)
  commutes' r := by
    show rename _ (L.taylorKK ⟨L.η' (algebraMap k K r), L.map_mem_KK _⟩) = _
    have h : (⟨L.η' (algebraMap k K r), L.map_mem_KK _⟩ : L.KK) =
        ⟨E.i (algebraMap k P r), L.K'_le (L.i_mem_K' _)⟩ :=
      Subtype.ext (show L.η' (algebraMap k K r) = E.i (algebraMap k P r) by
        rw [L.η'.commutes, E.i.commutes])
    rw [h, L.taylorKK_i, rename_C, MvPowerSeries.algebraMap_apply, E.i.commutes]

theorem ΦKK_apply (h : K) :
    L.ΦKK h = rename ⇑(Equiv.sumEmpty (Fin n) (Fin 0)) (L.taylorKK ⟨L.η' h, L.map_mem_KK h⟩) :=
  rfl

/-- The constant term of `Φ(h)` is `η'(h)`. -/
theorem constantCoeff_ΦKK (h : K) : constantCoeff (L.ΦKK h) = L.η' h := by
  rw [ΦKK_apply, constantCoeff_rename, constantCoeff_taylorKK]

/-- The coefficients of `Φ(h)` are at most `|η'(h)|`. -/
theorem valuation_coeff_ΦKK_le (h : K) (u : Fin n →₀ ℕ) :
    E.val (coeff u (L.ΦKK h)) ≤ E.val (L.η' h) := by
  rw [ΦKK_apply, coeff_rename]
  exact E.val.map_sum_le fun d _ => L.valuation_coeff_taylorKK_le _ d

/-- **The Taylor series of `η'(K)`.** On `η'(K)` the Taylor map of `KK` is `Φ`. -/
theorem taylorKK_η' (h : K) :
    L.taylorKK ⟨L.η' h, L.map_mem_KK h⟩ = subst (fun m => X (Sum.inl m)) (L.ΦKK h) := by
  have hX : (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) =
      X ∘ ⇑(Equiv.sumEmpty (Fin n) (Fin 0)).symm :=
    rfl
  rw [hX, ← rename_eq_subst, ΦKK_apply]
  simp

end LevelTower

end Model

end Singularity
