/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.IsIntegral
import Singularity.Frames.ClassSaturation

/-!
# Graded integral closure and homogeneous primes

This file proves the ring level graded algebra of (DS.4b1) of the plan for P2 (item PC.5c.2 of
issue #1432, comment 7621351948). As in `Singularity.Frames.WallQuotient`, `D` and `E` are
subrings of `F[t, t⁻¹]`, and `D` is graded (`IsGraded`) when the homogeneous components of its
elements lie in `D`.

**Graded integral closure** (`IsGraded.integralClosure`). Let `b` be integral over a graded `D`.
The map `spread : t^n ↦ t^n X^n` into `F[t, t⁻¹][X, X⁻¹]` sends `D` into `D[X, X⁻¹]`, so
`spread b` is integral over `D[X, X⁻¹]`. After multiplying by `X^M` for `M` large, the root and
the coefficients of a monic equation become polynomials in `X`: `X^M spread b` is the polynomial
`∑ b_n t^n X^(n + M)` (`shiftPoly`), integral over `D[X]`. The coefficients of a polynomial
integral over `D[X]` are integral over `D` (`IsIntegral.coeff`), so every `b_n t^n` is integral
over `D`.

**The homogeneous core** (`homCore`). For an ideal `Q` of a graded `E`, the ideal spanned by the
homogeneous elements of `Q` is homogeneous (`IsGraded.isHomogeneousPrime_homCore`): the component
of weight `n` of `∑ e_k h_k` is `∑ (e_k)_(n - deg h_k) h_k`. If `Q` is prime, so is its core
(`IsGraded.isPrime_homCore`), by the argument on top components.

**Homogeneous primes over homogeneous primes** (`IsGraded.isHomogeneousPrime_of_isIntegral`). Let
`D ⊆ E` be graded with `E` integral over `D`, and let `Q` be a prime of `E` whose contraction `y`
to `D` is homogeneous. Then the core of `Q` lies in `Q` and contains `y`, so both have contraction
`y`, and incomparability gives `Q = homCore Q`.

## Main results

* `Singularity.WallQuotient.IsGraded.integralClosure`: the integral closure of a graded `D` in
  `F[t, t⁻¹]` is graded.
* `Singularity.WallQuotient.homCore`: the ideal spanned by the homogeneous elements of `Q`.
* `Singularity.WallQuotient.IsGraded.isHomogeneousPrime_homCore` and
  `Singularity.WallQuotient.IsGraded.isPrime_homCore`: the core is homogeneous, and prime when `Q`
  is.
* `Singularity.WallQuotient.IsGraded.isHomogeneousPrime_of_isIntegral`: a prime of an integral
  graded extension over a homogeneous prime is homogeneous.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial

namespace Singularity.WallQuotient

variable {F : Type*} [Field F]

section Spread

attribute [local instance] Polynomial.algebra

/-- The unit `t X` of `F[t, t⁻¹][X, X⁻¹]`. -/
noncomputable def unitTX : (LaurentPolynomial F[T;T⁻¹])ˣ where
  val := C (T 1) * T 1
  inv := C (T (-1)) * T (-1)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, ← T_add, ← T_add, add_neg_cancel]
    simp only [T_zero, map_one, one_mul]
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, ← T_add, ← T_add, neg_add_cancel]
    simp only [T_zero, map_one, one_mul]

theorem val_unitTX_zpow (n : ℤ) :
    ((unitTX (F := F)) ^ n).val = C (T n) * T n := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one]
    simp only [T_zero, map_one, one_mul]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change C (T (n : ℤ)) * T (n : ℤ) * (C (T 1) * T 1) = _
    rw [T_add, T_add, map_mul]
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change C (T (-(n : ℤ))) * T (-(n : ℤ)) * (C (T (-1)) * T (-1)) = _
    rw [sub_eq_add_neg, T_add, T_add, map_mul]
    ring

/-- The map `t^n ↦ t^n X^n` from `F[t, t⁻¹]` to `F[t, t⁻¹][X, X⁻¹]`. -/
noncomputable def spread : F[T;T⁻¹] →+* LaurentPolynomial F[T;T⁻¹] :=
  LaurentPolynomial.eval₂ ((C : F[T;T⁻¹] →+* LaurentPolynomial F[T;T⁻¹]).comp C) unitTX

theorem spread_C_mul_T (a : F) (n : ℤ) : spread (C a * T n) = C (C a * T n) * T n := by
  rw [spread, eval₂_C_mul_T, val_unitTX_zpow, RingHom.comp_apply, map_mul, mul_assoc]

theorem spread_eq_sum (f : F[T;T⁻¹]) :
    spread f = ∑ n ∈ f.coeff.support, C (C (f.coeff n) * T n) * T n := by
  conv_lhs => rw [← sum_components f]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => spread_C_mul_T _ _

/-- The polynomial `∑ f_n t^n X^(n + N)` over `F[t, t⁻¹]`; when `n + N ≥ 0` on the support of
`f`, it is `X^N spread f` (`toLaurent_shiftPoly`). -/
noncomputable def shiftPoly (N : ℕ) (f : F[T;T⁻¹]) : Polynomial F[T;T⁻¹] :=
  ∑ n ∈ f.coeff.support, Polynomial.monomial (n + N).toNat (C (f.coeff n) * T n)

theorem toLaurent_shiftPoly {N : ℕ} {f : F[T;T⁻¹]} (hN : ∀ n ∈ f.coeff.support, 0 ≤ n + N) :
    Polynomial.toLaurent (shiftPoly N f) = spread f * T N := by
  rw [shiftPoly, map_sum, spread_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
    Int.toNat_of_nonneg (hN n hn), T_add, mul_assoc]

theorem coeff_shiftPoly {N : ℕ} {f : F[T;T⁻¹]} (hN : ∀ n ∈ f.coeff.support, 0 ≤ n + N)
    (j : ℕ) : (shiftPoly N f).coeff j = C (f.coeff (j - N)) * T (j - N) := by
  rw [shiftPoly, Polynomial.finsetSum_coeff]
  by_cases hj : (j : ℤ) - N ∈ f.coeff.support
  · rw [Finset.sum_eq_single ((j : ℤ) - N)]
    · rw [Polynomial.coeff_monomial, ite_eq_left (by omega)]
    · intro n hn hne
      rw [Polynomial.coeff_monomial, ite_eq_right]
      intro h
      have := hN n hn
      exact hne (by omega)
    · exact fun h => absurd hj h
  · rw [Finsupp.notMem_support_iff.1 hj, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Polynomial.coeff_monomial, ite_eq_right]
    intro h
    have := hN n hn
    exact hj (by convert hn using 1; omega)

/-- A polynomial over `F[t, t⁻¹]` with coefficients in `D` is integral over `D[X]`. -/
theorem isIntegral_of_coeff_mem {D : Subring F[T;T⁻¹]} {p : Polynomial F[T;T⁻¹]}
    (hp : ∀ j, p.coeff j ∈ D) : IsIntegral (Polynomial D) p :=
  Polynomial.isIntegral_iff_isIntegral_coeff.2 fun j =>
    (isIntegral_algebraMap : IsIntegral D (algebraMap D F[T;T⁻¹] ⟨_, hp j⟩))

theorem shiftPoly_coeff_mem {D : Subring F[T;T⁻¹]} (hD : IsGraded D) {N : ℕ} {f : F[T;T⁻¹]}
    (hf : f ∈ D) (hN : ∀ n ∈ f.coeff.support, 0 ≤ n + N) (j : ℕ) :
    (shiftPoly N f).coeff j ∈ D := by
  rw [coeff_shiftPoly hN]
  exact hD f hf _

end Spread

section Closure

attribute [local instance] Polynomial.algebra

/-- **The components of an integral element are integral.** If `b` is integral over a graded `D`,
so is each homogeneous component `b_n t^n`. -/
theorem IsGraded.isIntegral_component {D : Subring F[T;T⁻¹]} (hD : IsGraded D)
    {b : F[T;T⁻¹]} (hb : IsIntegral D b) (n : ℤ) : IsIntegral D (C (b.coeff n) * T n) := by
  classical
  obtain ⟨P, hPm, hPb⟩ := hb
  -- A shift `M` with `m + M ≥ 0` on the supports of `b` and of the coefficients of `P`.
  set Sb := b.coeff.support ∪ P.support.biUnion fun i => ((P.coeff i : D) : F[T;T⁻¹]).coeff.support
  set M : ℕ := Sb.sup fun m => (-m).toNat
  have hM : ∀ m ∈ Sb, 0 ≤ m + M := fun m hm => by
    have : (-m).toNat ≤ M := Finset.le_sup (f := fun m : ℤ => (-m).toNat) hm
    omega
  have hMb : ∀ m ∈ b.coeff.support, 0 ≤ m + M := fun m hm => hM m (Finset.mem_union_left _ hm)
  have hMP : ∀ i, ∀ m ∈ ((P.coeff i : D) : F[T;T⁻¹]).coeff.support, 0 ≤ m + M := by
    intro i m hm
    have hi : i ∈ P.support := by
      rw [Polynomial.mem_support_iff]
      intro h
      rw [h, ZeroMemClass.coe_zero, Finsupp.mem_support_iff] at hm
      exact hm (by rw [← coeffHom_apply, map_zero])
    exact hM m (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, hm⟩))
  by_cases hn : n ∈ b.coeff.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hn, map_zero, zero_mul]
    exact isIntegral_zero
  let _ : Algebra (Polynomial D) (LaurentPolynomial F[T;T⁻¹]) :=
    (Polynomial.toLaurent.comp (algebraMap (Polynomial D) (Polynomial F[T;T⁻¹]))).toAlgebra
  let g : Polynomial F[T;T⁻¹] →ₐ[Polynomial D] LaurentPolynomial F[T;T⁻¹] :=
    { Polynomial.toLaurent with commutes' := fun _ => rfl }
  have hg : ∀ p, g p = Polynomial.toLaurent p := fun _ => rfl
  have hq : IsIntegral (Polynomial D) (shiftPoly M b) := by
    refine (isIntegral_algHom_iff g Polynomial.toLaurent_injective).1 ?_
    rw [hg, toLaurent_shiftPoly hMb, mul_comm]
    set Pm := P.map (spread.comp (algebraMap D F[T;T⁻¹]))
    have hPm' : Pm.Monic := hPm.map _
    have hdeg : Pm.natDegree = P.natDegree := hPm.natDegree_map _
    refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := Pm.scaleRoots (T M))
      ((Polynomial.monic_scaleRoots_iff _).2 hPm') ?_ ?_ ?_
    · rw [Polynomial.natDegree_scaleRoots, hdeg]
      intro h0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hPm h0, Polynomial.eval₂_one] at hPb
      exact one_ne_zero hPb
    · have h0 := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (r := spread b) (s := T M)
        (p := Pm) (by
          rw [← Polynomial.eval, Polynomial.eval_map, ← Polynomial.hom_eval₂, hPb, map_zero])
      rw [Polynomial.eval, RingHom.id_apply] at *
      rw [h0]
      exact isIntegral_zero
    · intro i
      rw [Polynomial.coeff_scaleRoots, hdeg, Polynomial.coeff_map, RingHom.comp_apply]
      rcases lt_trichotomy i P.natDegree with hi | rfl | hi
      · set N : ℕ := (P.natDegree - i) * M
        have hN : ∀ m ∈ ((P.coeff i : D) : F[T;T⁻¹]).coeff.support, 0 ≤ m + (N : ℤ) := by
          intro m hm
          have h1 := hMP i m hm
          have h2 : M ≤ N := Nat.le_mul_of_pos_left M (by omega)
          omega
        have hT : (T M : LaurentPolynomial F[T;T⁻¹]) ^ (P.natDegree - i) = T N := by
          rw [T_pow]
          congr 1
        rw [hT]
        change IsIntegral _ (spread ((P.coeff i : D) : F[T;T⁻¹]) * T N)
        rw [← toLaurent_shiftPoly hN, ← hg]
        exact (isIntegral_of_coeff_mem (shiftPoly_coeff_mem hD (P.coeff i).2 hN)).map g
      · rw [hPm.coeff_natDegree, map_one, map_one, Nat.sub_self, pow_zero, mul_one]
        exact isIntegral_one
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, map_zero, zero_mul]
        exact isIntegral_zero
  have := hq.coeff ((n + M).toNat)
  rwa [coeff_shiftPoly hMb, Int.toNat_of_nonneg (hMb n hn), add_sub_cancel_right] at this

/-- **The integral closure of a graded ring is graded.** If `D ⊆ F[t, t⁻¹]` is graded, so is the
integral closure of `D` in `F[t, t⁻¹]`. -/
theorem IsGraded.integralClosure {D : Subring F[T;T⁻¹]} (hD : IsGraded D) :
    IsGraded (integralClosure D F[T;T⁻¹]).toSubring :=
  fun _ hf n => hD.isIntegral_component hf n

end Closure

section Core

variable {E : Subring F[T;T⁻¹]}

/-- The homogeneous core of an ideal `Q` of `E`: the ideal spanned by the homogeneous elements
`κ t^n` of `Q`. -/
noncomputable def homCore (E : Subring F[T;T⁻¹]) (Q : Ideal E) : Ideal E :=
  Ideal.span {x | x ∈ Q ∧ ∃ κ n, (x : F[T;T⁻¹]) = C κ * T n}

theorem homCore_le (Q : Ideal E) : homCore E Q ≤ Q :=
  Ideal.span_le.2 fun _ hx => hx.1

theorem mem_homCore_of_mem {Q : Ideal E} {x : E} (hx : x ∈ Q) {κ : F} {n : ℤ}
    (h : (x : F[T;T⁻¹]) = C κ * T n) : x ∈ homCore E Q :=
  Ideal.subset_span ⟨hx, κ, n, h⟩

/-- The component of weight `n` of a product: `(a x)_n t^n = ∑_j (a_j t^j) (x_(n - j) t^(n - j))`.
-/
theorem C_coeff_mul_mul_T (a x : F[T;T⁻¹]) (n : ℤ) :
    C ((a * x).coeff n) * T n =
      ∑ j ∈ a.coeff.support, C (a.coeff j) * T j * (C (x.coeff (n - j)) * T (n - j)) := by
  conv_lhs => rw [← sum_components a, Finset.sum_mul, ← coeffHom_apply, map_sum]
  simp_rw [coeffHom_apply, coeff_C_mul_T_mul]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C_mul_T_mul_C_mul_T]
  exact C_mul_T_congr rfl (by ring)

/-- The homogeneous component `x_n t^n` of an element `x` of a graded `E`, as an element of `E`.
-/
noncomputable def IsGraded.component (hE : IsGraded E) (x : E) (n : ℤ) : E :=
  ⟨C ((x : F[T;T⁻¹]).coeff n) * T n, hE x x.2 n⟩

theorem IsGraded.coe_component (hE : IsGraded E) (x : E) (n : ℤ) :
    (hE.component x n : F[T;T⁻¹]) = C ((x : F[T;T⁻¹]).coeff n) * T n :=
  rfl

/-- **The core is homogeneous.** -/
theorem IsGraded.isHomogeneousPrime_homCore (hE : IsGraded E) (Q : Ideal E) :
    IsHomogeneousPrime E (homCore E Q) := by
  suffices h : ∀ x ∈ homCore E Q, ∀ n, hE.component x n ∈ homCore E Q from
    fun x hx n _ => h x hx n
  intro x hx
  rw [homCore] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxQ, κ, m, hxm⟩ := hx
    intro n
    by_cases hmn : m = n
    · have he : hE.component x n = x := Subtype.ext (by
        rw [hE.coe_component, hxm, coeff_C_mul_T, ite_eq_left hmn, hmn])
      rw [he]
      exact mem_homCore_of_mem hxQ hxm
    · have he : hE.component x n = 0 := Subtype.ext (by
        rw [hE.coe_component, hxm, coeff_C_mul_T, ite_eq_right hmn, map_zero, zero_mul]; rfl)
      rw [he]
      exact zero_mem _
  | zero =>
    intro n
    have he : hE.component (0 : E) n = 0 := Subtype.ext (by
      rw [hE.coe_component, ZeroMemClass.coe_zero, ← coeffHom_apply, map_zero, map_zero, zero_mul])
    rw [he]
    exact zero_mem _
  | add x y _ _ hx hy =>
    intro n
    have he : hE.component (x + y) n = hE.component x n + hE.component y n := Subtype.ext (by
      rw [AddMemClass.coe_add, hE.coe_component, hE.coe_component, hE.coe_component,
        AddMemClass.coe_add, ← coeffHom_apply, map_add, map_add, add_mul, coeffHom_apply,
        coeffHom_apply])
    rw [he]
    exact add_mem (hx n) (hy n)
  | smul a x _ hx =>
    intro n
    have he : hE.component (a • x) n =
        ∑ j ∈ (a : F[T;T⁻¹]).coeff.support, hE.component a j * hE.component x (n - j) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, hE.coe_component, smul_eq_mul, MulMemClass.coe_mul]
      exact C_coeff_mul_mul_T (a : F[T;T⁻¹]) x n
    rw [he]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hx (n - j))

theorem card_support_sub_component_lt {f : F[T;T⁻¹]} {m : ℤ} (hm : m ∈ f.coeff.support) :
    (f - C (f.coeff m) * T m).coeff.support.card < f.coeff.support.card := by
  refine lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) (Finset.card_erase_lt_of_mem hm)
  rw [Finsupp.mem_support_iff, ← coeffHom_apply, map_sub, coeffHom_apply, coeffHom_apply,
    coeff_C_mul_T] at hj
  rw [Finset.mem_erase, Finsupp.mem_support_iff]
  by_cases hjm : m = j
  · subst hjm
    rw [ite_eq_left rfl, sub_self] at hj
    exact absurd rfl hj
  · rw [ite_eq_right hjm, sub_zero] at hj
    exact ⟨Ne.symm hjm, hj⟩

/-- An element of `E` with empty support is `0`. -/
theorem eq_zero_of_support_eq_empty {x : E} (h : (x : F[T;T⁻¹]).coeff.support = ∅) : x = 0 :=
  Subtype.ext (by rw [← sum_components (x : F[T;T⁻¹]), h, Finset.sum_empty]; rfl)

/-- **The core of a prime is prime.** -/
theorem IsGraded.isPrime_homCore (hE : IsGraded E) (Q : Ideal E) [hQ : Q.IsPrime] :
    (homCore E Q).IsPrime := by
  have hH := hE.isHomogeneousPrime_homCore Q
  refine ⟨fun h => hQ.ne_top (top_le_iff.1 (h ▸ homCore_le Q)), fun {a b} hab => ?_⟩
  suffices key : ∀ N : ℕ, ∀ a b : E,
      (a : F[T;T⁻¹]).coeff.support.card + (b : F[T;T⁻¹]).coeff.support.card ≤ N →
        a * b ∈ homCore E Q → a ∈ homCore E Q ∨ b ∈ homCore E Q from key _ a b le_rfl hab
  intro N
  induction N with
  | zero =>
    intro a _ h _
    left
    rw [eq_zero_of_support_eq_empty (x := a) (Finset.card_eq_zero.1 (by omega))]
    exact zero_mem _
  | succ N ih =>
    intro a b h hab
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hsa : (a : F[T;T⁻¹]).coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact ha (by rw [eq_zero_of_support_eq_empty h0]; exact zero_mem _)
    have hsb : (b : F[T;T⁻¹]).coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hb (by rw [eq_zero_of_support_eq_empty h0]; exact zero_mem _)
    set m := (a : F[T;T⁻¹]).coeff.support.max' hsa
    set k := (b : F[T;T⁻¹]).coeff.support.max' hsb
    have htop : ((a : F[T;T⁻¹]) * b).coeff (m + k) = (a : F[T;T⁻¹]).coeff m *
        (b : F[T;T⁻¹]).coeff k := by
      refine AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd ?_
      intro x y hx hy hxy
      have h1 : x ≤ m := Finset.le_max' _ x hx
      have h2 : y ≤ k := Finset.le_max' _ y hy
      constructor <;> omega
    have hamk : hE.component a m * hE.component b k ∈ homCore E Q := by
      have he : hE.component a m * hE.component b k = hE.component (a * b) (m + k) :=
        Subtype.ext (by
          rw [MulMemClass.coe_mul, hE.coe_component, hE.coe_component, hE.coe_component,
            MulMemClass.coe_mul, htop, C_mul_T_mul_C_mul_T])
      rw [he]
      exact hH (a * b) hab (m + k) _
    rcases hQ.mem_or_mem (homCore_le Q hamk) with hm | hk
    · have hmI : hE.component a m ∈ homCore E Q := mem_homCore_of_mem hm rfl
      have hcard : ((a : F[T;T⁻¹]) - C ((a : F[T;T⁻¹]).coeff m) * T m).coeff.support.card <
          (a : F[T;T⁻¹]).coeff.support.card := card_support_sub_component_lt (Finset.max'_mem _ hsa)
      have hc : ((a - hE.component a m : E) : F[T;T⁻¹]) =
          (a : F[T;T⁻¹]) - C ((a : F[T;T⁻¹]).coeff m) * T m := rfl
      rcases ih (a - hE.component a m) b (by rw [hc]; omega)
          (by rw [sub_mul]; exact sub_mem hab (Ideal.mul_mem_right _ _ hmI)) with h' | h'
      · exact ha (by simpa using add_mem h' hmI)
      · exact hb h'
    · have hkI : hE.component b k ∈ homCore E Q := mem_homCore_of_mem hk rfl
      have hcard : ((b : F[T;T⁻¹]) - C ((b : F[T;T⁻¹]).coeff k) * T k).coeff.support.card <
          (b : F[T;T⁻¹]).coeff.support.card := card_support_sub_component_lt (Finset.max'_mem _ hsb)
      have hc : ((b - hE.component b k : E) : F[T;T⁻¹]) =
          (b : F[T;T⁻¹]) - C ((b : F[T;T⁻¹]).coeff k) * T k := rfl
      rcases ih a (b - hE.component b k) (by rw [hc]; omega)
          (by rw [mul_sub]; exact sub_mem hab (Ideal.mul_mem_left _ _ hkI)) with h' | h'
      · exact ha h'
      · exact hb (by simpa using add_mem h' hkI)

end Core

section Integral

/-- **Primes over homogeneous primes.** Let `D ⊆ E` be graded subrings of `F[t, t⁻¹]` with `E`
integral over `D`. A prime `Q` of `E` whose contraction to `D` is homogeneous is homogeneous. -/
theorem IsGraded.isHomogeneousPrime_of_isIntegral {D E : Subring F[T;T⁻¹]} (h : D ≤ E)
    (hD : IsGraded D) (hE : IsGraded E) (hint : ∀ x : E, IsIntegral D (x : F[T;T⁻¹]))
    (Q : Ideal E) [Q.IsPrime] (hQ : IsHomogeneousPrime D (Q.comap (Subring.inclusion h))) :
    IsHomogeneousPrime E Q := by
  have := hE.isPrime_homCore Q
  have hle : Q ≤ homCore E Q := by
    intro x hxQ
    by_contra hxI
    obtain ⟨p, hpm, hp⟩ := hint x
    have h0 : p.eval₂ (Subring.inclusion h) x = 0 := by
      have hc : (Subring.subtype E).comp (Subring.inclusion h) = algebraMap D F[T;T⁻¹] :=
        RingHom.ext fun _ => rfl
      apply Subtype.ext
      change E.subtype (p.eval₂ (Subring.inclusion h) x) = 0
      rw [Polynomial.hom_eval₂, hc]
      exact hp
    have hlt := Ideal.comap_lt_comap_of_root_mem_sdiff (f := Subring.inclusion h)
      (homCore_le Q) ⟨hxQ, hxI⟩ (Polynomial.map_monic_ne_zero hpm)
      (by rw [h0]; exact zero_mem _)
    refine hlt.not_ge fun d hd => ?_
    rw [Ideal.mem_comap] at hd ⊢
    have hd' : Subring.inclusion h d =
        ∑ n ∈ (d : F[T;T⁻¹]).coeff.support, Subring.inclusion h ⟨_, hD d d.2 n⟩ :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)
    rw [hd']
    exact Ideal.sum_mem _ fun n _ =>
      mem_homCore_of_mem (Ideal.mem_comap.1 (hQ d hd n (hD d d.2 n))) rfl
  have := hE.isHomogeneousPrime_homCore Q
  rwa [le_antisymm (homCore_le Q) hle] at this

end Integral

end Singularity.WallQuotient
