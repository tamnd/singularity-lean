/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassSaturation
import Singularity.Frames.WallDescent

/-!
# The upstairs `p`-basis of the wall descent

This file proves (A'.4a) of the plan for P2 (item PC.5c.2 of issue #1432), the upstairs `p`-basis
for (A') of Statement P. The paper proof is comment 7609242642.

**Adjoining a transcendental** (`isAbsolutePBasis_cons`). Let `φ : K → L` be a map of fields of
exponential characteristic `p` and let `u ∈ L` be transcendental over `K` with `L = K(u)`, both
in the form that `f ↦ f(u)` is injective on `K[X]` and that every element of `L` is a quotient
`f(u) / g(u)`. If `τ` is an absolute `p`-basis of `K`, then `(u, φ τ)` is an absolute `p`-basis of
`L`. Spanning: `f / g = f g^{p - 1} (1 / g)^p`, and `a u^n = (a' u^{⌊n / p⌋})^p · τ^α u^{n mod p}`
when `a = a'^p τ^α`. Independence: clear the denominators of a relation, so that it reads
`∑ h_β(u)^p τ^{β'} u^{β_0} = 0` with polynomials `h_β`. Then `∑_j expand_p(B_j) X^j = 0` in `K[X]`,
the coefficient of `X^{p n + j}` is the `n`-th coefficient of `B_j`, and this is
`∑_{β'} (h_{j, β'})_n^p τ^{β'} = 0`, so all `h_β` vanish.

**The residue field of `D_y`** (`eval₂_residue_injective`, `exists_eval₂_residue`). As in
`Singularity.Frames.WallQuotient`, `D` is a subring of `F[t, t⁻¹]`, `y` is a prime of `D`, and
`B₀ = degZero D y`. Let `υ t^e` be a homogeneous unit of `D_y` with `e ≠ 0` and `H_y ⊆ e ℤ`. Then
`κ(D_y) = κ(B₀)(ū)` with `ū` the residue of `υ t^e`, transcendental over `κ(B₀)`.

* If `D` is graded, every element of `D_y` is `a / s` with `s` homogeneous after dividing by a
  homogeneous component of the denominator outside `y`, and the residue of a homogeneous fraction
  `κ t^d` is `0` or has `d = e j`, so it lies in `κ(B₀)[ū, ū⁻¹]`.
* If `y` is homogeneous, a sum of homogeneous fractions of distinct weights lies in `𝔪_y` only if
  each of them does (`frac_mem_of_sum_mem`). So `∑ β_n ū^n = 0` forces `β_n ∈ 𝔪(B₀)`.

The homogeneity of `y` is needed: for `y = (t - 1)` in `k[t, t⁻¹]` the residue of `t` is `1`.

**The `p`-basis** (`isAbsolutePBasis_residue_cons`). If the residues of `b₀` form an absolute
`p`-basis of `κ(B₀)`, then the residues of `(υ t^e, b₀)` form an absolute `p`-basis of `κ(D_y)`.
This is the hypothesis on `b` of `WallQuotient.HomChart.taylorCoeffIdeal_locMap_eq`, with
`ι' = Fin.succ` and `μ = 0`.

## Main results

* `Singularity.isAbsolutePBasis_cons`: a `p`-basis of `K` and a transcendental `u` give a
  `p`-basis of `K(u)`.
* `Singularity.WallQuotient.frac_mem_of_sum_mem`: homogeneous components of elements of `𝔪_y`.
* `Singularity.WallQuotient.eval₂_residue_injective`: `ū` is transcendental over `κ(B₀)`.
* `Singularity.WallQuotient.exists_eval₂_residue`: `κ(D_y) = κ(B₀)(ū)`.
* `Singularity.WallQuotient.isAbsolutePBasis_residue_cons`: the upstairs `p`-basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity

section PBasis

open Polynomial

variable {K L : Type*} [Field K] [Field L] {p : ℕ} [ExpChar K p] [ExpChar L p]

omit [ExpChar L p] in
/-- The monomial of `(u, v)` with exponent `(j, α)` is `u^j v^α`. -/
theorem prod_cons_pow {s : ℕ} (u : L) (v : Fin s → L) (j : Fin p) (α : Fin s → Fin p) :
    ∏ i, (Fin.cons u v : Fin (s + 1) → L) i ^ ((Fin.cons j α : Fin (s + 1) → Fin p) i : ℕ) =
      u ^ (j : ℕ) * ∏ i, v i ^ (α i : ℕ) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- For `j, j' < q`, the coefficient of `X^{q n + j}` in `expand_q(f) X^{j'}` is `f_n` if `j' = j`
and `0` otherwise. -/
theorem coeff_expand_mul_X_pow {R : Type*} [CommSemiring R] {q : ℕ} (hq : 0 < q) (f : R[X])
    (j j' : Fin q) (n : ℕ) :
    (expand R q f * X ^ (j' : ℕ)).coeff (q * n + j) = if j' = j then f.coeff n else 0 := by
  rw [coeff_mul_X_pow', coeff_expand hq]
  by_cases hj : j' = j
  · subst hj
    simp [Nat.mul_div_cancel_left n hq]
  · simp only [hj, ↓reduceIte]
    refine ite_eq_right_iff.mpr fun h1 => ite_eq_right_iff.mpr fun h2 => absurd ?_ hj
    obtain ⟨k, hk⟩ := h2
    have he : q * n + j = q * k + j' := by omega
    have := congrArg (· % q) he
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at this
    exact Fin.ext this.symm

variable (φ : K →+* L) (u : L)

/-- The value of a polynomial at `u` lies in the span of the monomials of `(u, φ τ)` over `L^p`. -/
theorem eval₂_mem_span {s : ℕ} {τ : Fin s → K} (hτ : IsAbsolutePBasis p τ) (f : K[X]) :
    f.eval₂ φ u ∈ Submodule.span (frobenius L p).fieldRange
      (Set.range fun α : Fin (s + 1) → Fin p =>
        ∏ i, (Fin.cons u (φ ∘ τ) : Fin (s + 1) → L) i ^ (α i : ℕ)) := by
  have hp := expChar_pos K p
  rw [eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun n _ => ?_
  have ha : f.coeff n ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : Fin s → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
    rw [hτ.2]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ha
  rw [← hc, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun α _ => ?_
  obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp (c α).2
  have key : φ (c α • ∏ i, τ i ^ (α i : ℕ)) * u ^ n =
      (⟨_, RingHom.mem_fieldRange.mpr ⟨φ r * u ^ (n / p), rfl⟩⟩ : (frobenius L p).fieldRange) •
        ∏ i, (Fin.cons u (φ ∘ τ) : Fin (s + 1) → L) i ^
          ((Fin.cons (⟨n % p, Nat.mod_lt n hp⟩ : Fin p) α : Fin (s + 1) → Fin p) i : ℕ) := by
    rw [prod_cons_pow]
    show φ ((c α : K) * _) * u ^ n = frobenius L p (φ r * u ^ (n / p)) * _
    rw [← hr, frobenius_def, frobenius_def, map_mul, map_pow, map_prod]
    simp only [map_pow, Function.comp_apply]
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul]
    ring
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [ExpChar L p] in
/-- **Independence.** If `u` is transcendental over `K` and `τ` is a `p`-basis of `K`, then a
relation `∑_β h_β(u)^p (u, φ τ)^β = 0` with polynomials `h_β` has all `h_β = 0`. -/
theorem eq_zero_of_sum_eval₂_pow_mul {s : ℕ} {τ : Fin s → K} (hτ : IsAbsolutePBasis p τ)
    (hinj : Function.Injective (eval₂RingHom φ u)) (h : (Fin (s + 1) → Fin p) → K[X])
    (hs : ∑ β, (h β).eval₂ φ u ^ p *
      ∏ i, (Fin.cons u (φ ∘ τ) : Fin (s + 1) → L) i ^ (β i : ℕ) = 0)
    (β : Fin (s + 1) → Fin p) : h β = 0 := by
  classical
  have hp := expChar_pos K p
  let B : Fin p → K[X] := fun j => ∑ α : Fin s → Fin p,
    (h (Fin.cons j α)).map (frobenius K p) * C (∏ i, τ i ^ (α i : ℕ))
  have hQ : ∑ j : Fin p, expand K p (B j) * X ^ (j : ℕ) = 0 := by
    apply hinj
    rw [map_zero]
    refine Eq.trans ?_ hs
    rw [← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [B, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    change _ = eval₂ φ u (h (Fin.cons j α)) ^ p * ∏ i, (Fin.cons u (φ ∘ τ) : Fin (s + 1) → L) i ^
      ((Fin.cons j α : Fin (s + 1) → Fin p) i : ℕ)
    rw [prod_cons_pow, coe_eval₂RingHom, map_mul (expand K p), expand_C,
      ← map_expand, map_frobenius_expand, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X_pow,
      map_prod]
    simp only [map_pow, Function.comp_apply]
    ring
  have hB : ∀ j, B j = 0 := by
    intro j
    ext n
    have := congrArg (coeff · (p * n + j)) hQ
    simp only [finsetSum_coeff, coeff_expand_mul_X_pow hp, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, coeff_zero] at this
    rw [this, coeff_zero]
  have hcoef : ∀ j α n, (h (Fin.cons j α)).coeff n = 0 := by
    intro j α n
    have h1 := congrArg (coeff · n) (hB j)
    simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at h1
    have h2 := Fintype.linearIndependent_iff.mp hτ.1 (fun α => ⟨_, RingHom.mem_fieldRange.mpr
      ⟨(h (Fin.cons j α)).coeff n, rfl⟩⟩) h1 α
    exact (frobenius K p).injective ((congrArg Subtype.val h2).trans (map_zero _).symm)
  ext n
  have := hcoef (β 0) (Fin.tail β) n
  rw [Fin.cons_self_tail] at this
  rw [this, coeff_zero]

/-- **Adjoining a transcendental.** Let `u ∈ L` be transcendental over `K` (`f ↦ f(u)` is
injective) with `L = K(u)` (every element is `f(u) / g(u)`). If `τ` is an absolute `p`-basis of
`K`, then `(u, φ τ)` is an absolute `p`-basis of `L`. -/
theorem isAbsolutePBasis_cons {s : ℕ} {τ : Fin s → K} (hτ : IsAbsolutePBasis p τ)
    (hinj : Function.Injective (eval₂RingHom φ u))
    (hgen : ∀ x : L, ∃ f g : K[X], g.eval₂ φ u ≠ 0 ∧ x * g.eval₂ φ u = f.eval₂ φ u) :
    IsAbsolutePBasis p (Fin.cons u (φ ∘ τ) : Fin (s + 1) → L) := by
  have hp := expChar_pos K p
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc β
    choose μ hμ using fun β => RingHom.mem_fieldRange.mp (c β).2
    choose F G hG hFG using fun β => hgen (μ β)
    have hP0 : ∏ γ, (G γ).eval₂ φ u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun γ _ => hG γ
    have hH : ∀ β, (F β * ∏ γ ∈ Finset.univ.erase β, G γ).eval₂ φ u =
        μ β * ∏ γ, (G γ).eval₂ φ u := by
      intro β
      rw [eval₂_mul, eval₂_finsetProd, ← hFG, mul_assoc,
        Finset.mul_prod_erase _ (fun γ => (G γ).eval₂ φ u) (Finset.mem_univ β)]
    have hz := eq_zero_of_sum_eval₂_pow_mul φ u hτ hinj
      (fun β => F β * ∏ γ ∈ Finset.univ.erase β, G γ) (by
        simp only [hH]
        calc _ = (∏ γ, (G γ).eval₂ φ u) ^ p * ∑ β, c β •
              ∏ i, (Fin.cons u (φ ∘ τ) : Fin (s + 1) → L) i ^ (β i : ℕ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [Subfield.smul_def, smul_eq_mul, ← hμ, frobenius_def]
              ring
          _ = 0 := by rw [hc, mul_zero])
    have hμ0 : μ β = 0 := by
      have := hH β
      rw [hz β, eval₂_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hP0
    exact Subtype.ext (by rw [← hμ β, hμ0, map_zero]; rfl)
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨f, g, hg, hx⟩ := hgen x
    have hx' : x = (⟨_, RingHom.mem_fieldRange.mpr ⟨(g.eval₂ φ u)⁻¹, rfl⟩⟩ :
        (frobenius L p).fieldRange) • (f * g ^ (p - 1)).eval₂ φ u := by
      show x = frobenius L p (g.eval₂ φ u)⁻¹ * (f * g ^ (p - 1)).eval₂ φ u
      rw [frobenius_def, eval₂_mul, eval₂_pow, ← hx, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hp, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero p hg),
        mul_one]
    rw [hx']
    exact Submodule.smul_mem _ _ (eval₂_mem_span φ u hτ _)

end PBasis

namespace WallQuotient

open LaurentPolynomial

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- A common homogeneous denominator outside `y` for finitely many homogeneous fractions. -/
theorem exists_common_frac_denom {ι : Type*} (κ : ι → F) (d : ι → ℤ) (t : Finset ι)
    (h : ∀ i ∈ t, IsFrac D y (κ i) (d i)) : ∃ s : D, s ∉ y ∧ ∃ c : F, ∃ f : ℤ,
      (s : F[T;T⁻¹]) = C c * T f ∧ ∀ i ∈ t, C (c * κ i) * T (f + d i) ∈ D := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, (Ideal.ne_top_iff_one _).mp ‹y.IsPrime›.ne_top, 1, 0, by simp [T_zero], by simp⟩
  | insert j t _ ih =>
    obtain ⟨s, hs, c, f, hsc, hcd⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨s', hs', c', e', hsc', hn'⟩ := h j (Finset.mem_insert_self j t)
    refine ⟨s * s', fun hm ↦ (‹y.IsPrime›.mem_or_mem hm).elim hs hs', c * c', f + e', ?_,
      fun i hi ↦ ?_⟩
    · show (s : F[T;T⁻¹]) * s' = _
      rw [hsc, hsc', C_mul_T_mul_C_mul_T]
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · have := D.mul_mem (hsc ▸ s.2 : C c * T f ∈ D) hn'
        rwa [C_mul_T_mul_C_mul_T, C_mul_T_congr (show c * (c' * κ i) = c * c' * κ i by ring)
          (show f + (e' + d i) = f + e' + d i by ring)] at this
      · have := D.mul_mem (hcd i hi) (hsc' ▸ s'.2 : C c' * T e' ∈ D)
        rwa [C_mul_T_mul_C_mul_T, C_mul_T_congr (show c * κ i * c' = c * c' * κ i by ring)
          (show f + d i + e' = f + e' + d i by ring)] at this

/-- **Homogeneous components at a homogeneous prime.** If `y` is homogeneous and a sum of
homogeneous fractions of distinct weights lies in `𝔪_y`, then so does each of them. -/
theorem frac_mem_of_sum_mem (hy : IsHomogeneousPrime D y) {ι : Type*} {t : Finset ι} {κ : ι → F}
    {d : ι → ℤ} (hd : Set.InjOn d t) (hκ : ∀ i ∈ t, IsFrac D y (κ i) (d i))
    (hm : ∑ i ∈ t, frac D y (κ i) (d i) ∈ maximalIdeal (Localization.AtPrime y)) {i : ι}
    (hi : i ∈ t) : frac D y (κ i) (d i) ∈ maximalIdeal (Localization.AtPrime y) := by
  classical
  obtain ⟨s, hs, c, f, hsc, hD⟩ := exists_common_frac_denom κ d t hκ
  have hfr : ∀ j (hj : j ∈ t), frac D y (κ j) (d j) =
      IsLocalization.mk' (Localization.AtPrime y) (⟨_, hD j hj⟩ : D) (⟨s, hs⟩ : y.primeCompl) :=
    fun j hj ↦ frac_eq (p := (⟨_, hD j hj⟩, ⟨s, hs⟩)) ⟨c, f, hsc, rfl⟩
  let a : D := ∑ j ∈ t.attach, ⟨_, hD j.1 j.2⟩
  have ha : a ∈ y := by
    have hsum : ∑ j ∈ t, frac D y (κ j) (d j) =
        IsLocalization.mk' (Localization.AtPrime y) a (⟨s, hs⟩ : y.primeCompl) := by
      rw [← Finset.sum_attach, IsLocalization.mk'_eq_mul_mk'_one, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hfr j.1 j.2, IsLocalization.mk'_eq_mul_mk'_one]
    rwa [hsum, IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime y) y] at hm
  have hc : (a : F[T;T⁻¹]).coeff (f + d i) = c * κ i := by
    rw [← coeffHom_apply, AddSubmonoidClass.coe_finsetSum, map_sum,
      Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [coeffHom_apply, coeff_C_mul_T, ↓reduceIte]
    · rintro ⟨j, hj⟩ _ hji
      simp only [coeffHom_apply, coeff_C_mul_T, ite_eq_right_iff]
      intro he
      exact absurd (Subtype.ext (hd hj hi (by omega))) hji
    · exact fun h ↦ absurd (Finset.mem_attach _ _) h
  have hmem : C ((a : F[T;T⁻¹]).coeff (f + d i)) * T (f + d i) ∈ D := by
    rw [hc]
    exact hD i hi
  have he : (⟨_, hD i hi⟩ : D) = ⟨_, hmem⟩ := Subtype.ext (by
    show C (c * κ i) * T (f + d i) = C ((a : F[T;T⁻¹]).coeff (f + d i)) * T (f + d i)
    rw [hc])
  rw [hfr i hi, IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime y) y, he]
  exact hy a ha (f + d i) hmem

variable {υ : F} {e : ℕ}

/-- **`ū` is transcendental over `κ(B₀)`.** If `y` is homogeneous and `υ t^e` is a homogeneous
unit with `e ≠ 0`, then `f ↦ f(ū)` is injective on `κ(B₀)[X]`. -/
theorem eval₂_residue_injective [NeZero e] (hy : IsHomogeneousPrime D y) (hυ : IsFrac D y υ e)
    (hυ' : IsFrac D y υ⁻¹ (-e)) (hυ0 : υ ≠ 0) :
    Function.Injective (Polynomial.eval₂RingHom (ResidueField.map (locMap D y))
      (residue (Localization.AtPrime y) (frac D y υ e))) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Polynomial.ext fun n ↦ ?_
  rw [Polynomial.coeff_zero]
  by_cases hn : n ∈ f.support
  swap
  · exact Polynomial.notMem_support_iff.mp hn
  choose β hβ using fun m ↦ residue_surjective (R := degZero D y) (f.coeff m)
  have hw : IsUnit (frac D y υ e) := by simpa using HomChart.isUnit_frac_zpow hυ hυ' hυ0 1
  have hterm : ∀ m : ℕ, locMap D y (β m) * frac D y υ e ^ m = frac D y (β m * υ ^ m) (m * e) := by
    intro m
    rw [frac_pow hυ, locMap_apply, frac_mul (mem_degZero.mp (β m).2) (hυ.pow m), zero_add]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hf
  have hsum : residue _ (∑ m ∈ f.support, frac D y (β m * υ ^ m) (m * e)) = 0 := by
    rw [map_sum, ← hf]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hterm, map_mul, map_pow, ← hβ, ResidueField.map_residue]
  rw [residue_eq_zero_iff] at hsum
  have hinj : Set.InjOn (fun m : ℕ ↦ (m : ℤ) * e) f.support := fun m _ m' _ h ↦ by
    have := mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne e)) h
    exact_mod_cast this
  have hmem := frac_mem_of_sum_mem hy hinj (fun m _ ↦
    ((mem_degZero.mp (β m).2).mul (hυ.pow m)).of_eq rfl (zero_add _)) hsum hn
  rw [← hterm, Ideal.mul_unit_mem_iff_mem _ (hw.pow n)] at hmem
  rw [← hβ, residue_eq_zero_iff]
  exact mem_maximalIdeal_of_locMap hmem

/-- **`κ(D_y) = κ(B₀)(ū)`.** If `D` is graded, `υ t^e` is a homogeneous unit and `H_y ⊆ e ℤ`,
then every element of `κ(D_y)` is `f(ū) / g(ū)` with `f, g ∈ κ(B₀)[X]`. -/
theorem exists_eval₂_residue (hD : IsGraded D) (hυ : IsFrac D y υ e) (hυ' : IsFrac D y υ⁻¹ (-e))
    (hυ0 : υ ≠ 0) (hH : ∀ d ∈ unitDegrees D y, (e : ℤ) ∣ d)
    (x : ResidueField (Localization.AtPrime y)) :
    ∃ f g : Polynomial (ResidueField (degZero D y)),
      g.eval₂ (ResidueField.map (locMap D y)) (residue _ (frac D y υ e)) ≠ 0 ∧
      x * g.eval₂ (ResidueField.map (locMap D y)) (residue _ (frac D y υ e)) =
        f.eval₂ (ResidueField.map (locMap D y)) (residue _ (frac D y υ e)) := by
  classical
  let R := (Polynomial.eval₂RingHom (ResidueField.map (locMap D y))
    (residue (Localization.AtPrime y) (frac D y υ e))).range
  have huR : residue (Localization.AtPrime y) (frac D y υ e) ∈ R :=
    ⟨Polynomial.X, Polynomial.eval₂_X _ _⟩
  have hφR : ∀ z, ResidueField.map (locMap D y) z ∈ R := fun z ↦
    ⟨Polynomial.C z, Polynomial.eval₂_C _ _⟩
  have hw : IsUnit (frac D y υ e) := by simpa using HomChart.isUnit_frac_zpow hυ hυ' hυ0 1
  have hu0 : residue (Localization.AtPrime y) (frac D y υ e) ≠ 0 :=
    (hw.map (residue _)).ne_zero
  have hadd : ∀ z z' : ResidueField (Localization.AtPrime y),
      (∃ n : ℕ, z * residue _ (frac D y υ e) ^ n ∈ R) →
      (∃ n : ℕ, z' * residue _ (frac D y υ e) ^ n ∈ R) →
      ∃ n : ℕ, (z + z') * residue _ (frac D y υ e) ^ n ∈ R := by
    rintro z z' ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    rw [show (z + z') * residue _ (frac D y υ e) ^ (n + n') =
      z * residue _ (frac D y υ e) ^ n * residue _ (frac D y υ e) ^ n' +
        z' * residue _ (frac D y υ e) ^ n' * residue _ (frac D y υ e) ^ n by ring]
    exact R.add_mem (R.mul_mem hn (R.pow_mem huR _)) (R.mul_mem hn' (R.pow_mem huR _))
  -- The residue of a homogeneous fraction lies in `κ(B₀)[ū, ū⁻¹]`.
  have hfrac : ∀ κ d, IsFrac D y κ d →
      ∃ n : ℕ, residue _ (frac D y κ d) * residue _ (frac D y υ e) ^ n ∈ R := by
    intro κ d h
    by_cases hm : frac D y κ d ∈ maximalIdeal (Localization.AtPrime y)
    · exact ⟨0, by rw [(residue_eq_zero_iff _).mpr hm, zero_mul]; exact R.zero_mem⟩
    obtain ⟨hκ, hκ'⟩ := h.inv_of_notMem hm
    obtain ⟨j, rfl⟩ := hH d (mem_unitDegrees.mpr ⟨κ, hκ, h, hκ'⟩)
    rcases Int.eq_nat_or_neg j with ⟨m, rfl | rfl⟩
    · have h0 : IsFrac D y (κ * υ⁻¹ ^ m) 0 := (h.mul (hυ'.pow m)).of_eq rfl (by ring)
      have hκm : frac D y κ (e * m) = locMap D y ⟨_, h0⟩ * frac D y υ e ^ m := by
        rw [locMap_apply, frac_pow hυ, frac_mul h0 (hυ.pow m), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hυ0, one_pow, mul_one, zero_add, mul_comm]
      refine ⟨0, ?_⟩
      rw [pow_zero, mul_one, hκm, map_mul, map_pow, ← ResidueField.map_residue]
      exact R.mul_mem (hφR _) (R.pow_mem huR _)
    · have h0 : IsFrac D y (κ * υ ^ m) 0 := (h.mul (hυ.pow m)).of_eq rfl (by ring)
      refine ⟨m, ?_⟩
      rw [← map_pow, ← map_mul, frac_pow hυ, frac_mul h (hυ.pow m),
        show (e * -m + m * e : ℤ) = 0 by ring,
        show frac D y (κ * υ ^ m) 0 = locMap D y ⟨_, h0⟩ from rfl, ← ResidueField.map_residue]
      exact hφR _
  obtain ⟨r, rfl⟩ := residue_surjective x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl r
  obtain ⟨k, hk, hks⟩ := exists_component_notMem hD s.2
  let sk : y.primeCompl := ⟨⟨_, hk⟩, hks⟩
  have hck : ((s : D) : F[T;T⁻¹]).coeff k ≠ 0 := fun h0 ↦ hks (by
    rw [show (⟨_, hk⟩ : D) = 0 from Subtype.ext (by simp [h0])]
    exact y.zero_mem)
  -- The residue of `b / s_k` lies in `κ(B₀)[ū, ū⁻¹]`.
  have hhom : ∀ b : D, ∃ n : ℕ, residue _ (IsLocalization.mk' (Localization.AtPrime y) b sk) *
      residue _ (frac D y υ e) ^ n ∈ R := by
    intro b
    have hb : b = ∑ n ∈ (b : F[T;T⁻¹]).coeff.support, (⟨_, hD b b.2 n⟩ : D) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)
    rw [hb, IsLocalization.mk'_eq_mul_mk'_one, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_induction _ (fun z ↦ ∃ n : ℕ, z * residue _ (frac D y υ e) ^ n ∈ R) hadd
      ⟨0, by rw [zero_mul]; exact R.zero_mem⟩ fun n _ ↦ ?_
    rw [← IsLocalization.mk'_eq_mul_mk'_one]
    have heq : C ((b : F[T;T⁻¹]).coeff n) * T n = C (((s : D) : F[T;T⁻¹]).coeff k *
        ((b : F[T;T⁻¹]).coeff n / ((s : D) : F[T;T⁻¹]).coeff k)) * T (k + (n - k)) :=
      C_mul_T_congr (by rw [mul_div_assoc', mul_div_cancel_left₀ _ hck]) (by ring)
    have hf : IsFrac D y ((b : F[T;T⁻¹]).coeff n / ((s : D) : F[T;T⁻¹]).coeff k) (n - k) :=
      ⟨⟨_, hk⟩, hks, _, k, rfl, by rw [← heq]; exact hD b b.2 n⟩
    rw [← frac_eq (p := (⟨_, hD b b.2 n⟩, sk)) ⟨_, k, rfl, heq⟩]
    exact hfrac _ _ hf
  have hsu : IsUnit (IsLocalization.mk' (Localization.AtPrime y) (s : D) sk) :=
    (IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime y) y _ _).mpr s.2
  have hsplit : IsLocalization.mk' (Localization.AtPrime y) a sk =
      IsLocalization.mk' _ a s * IsLocalization.mk' _ (s : D) sk := by
    rw [IsLocalization.mk'_eq_mul_mk'_one a sk, IsLocalization.mk'_eq_mul_mk'_one (s : D) sk,
      ← mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨n₁, f₀, hf₀⟩ := hhom a
  obtain ⟨n₂, g₀, hg₀⟩ := hhom s
  rw [Polynomial.coe_eval₂RingHom] at hf₀ hg₀
  refine ⟨f₀ * Polynomial.X ^ n₂, g₀ * Polynomial.X ^ n₁, ?_, ?_⟩
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hg₀]
    exact mul_ne_zero (mul_ne_zero (hsu.map (residue _)).ne_zero (pow_ne_zero _ hu0))
      (pow_ne_zero _ hu0)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, hf₀, hg₀, hsplit, map_mul]
    ring

/-- **The upstairs `p`-basis.** Let `D` be graded, `y` homogeneous, `υ t^e` a homogeneous unit
with `e ≠ 0` and `H_y ⊆ e ℤ`. If the residues of `b₀` form an absolute `p`-basis of `κ(B₀)`, then
the residues of `(υ t^e, b₀)` form an absolute `p`-basis of `κ(D_y)`. -/
theorem isAbsolutePBasis_residue_cons [NeZero e] {p : ℕ} [ExpChar (ResidueField (degZero D y)) p]
    [ExpChar (ResidueField (Localization.AtPrime y)) p] (hD : IsGraded D)
    (hy : IsHomogeneousPrime D y) (hυ : IsFrac D y υ e) (hυ' : IsFrac D y υ⁻¹ (-e))
    (hυ0 : υ ≠ 0) (hH : ∀ d ∈ unitDegrees D y, (e : ℤ) ∣ d) {s : ℕ}
    {b₀ : Fin s → degZero D y} (hb₀ : IsAbsolutePBasis p fun m ↦ residue _ (b₀ m)) :
    IsAbsolutePBasis p fun m ↦ residue (Localization.AtPrime y)
      ((Fin.cons (frac D y υ e) fun m ↦ locMap D y (b₀ m) : Fin (s + 1) → _) m) := by
  have h := isAbsolutePBasis_cons (ResidueField.map (locMap D y))
    (residue (Localization.AtPrime y) (frac D y υ e)) hb₀ (eval₂_residue_injective hy hυ hυ' hυ0)
    (exists_eval₂_residue hD hυ hυ' hυ0 hH)
  have he : (fun m ↦ residue (Localization.AtPrime y)
      ((Fin.cons (frac D y υ e) fun m ↦ locMap D y (b₀ m) : Fin (s + 1) → _) m)) =
      (Fin.cons (residue (Localization.AtPrime y) (frac D y υ e))
        (ResidueField.map (locMap D y) ∘ fun m ↦ residue _ (b₀ m)) : Fin (s + 1) → _) :=
    funext fun m ↦ by refine Fin.cases ?_ (fun m ↦ ?_) m <;> rfl
  rw [he]
  exact h

end WallQuotient

end Singularity
