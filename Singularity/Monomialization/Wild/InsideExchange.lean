/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ExchangePoint
import Singularity.Monomialization.Wild.InsideDescent
import Singularity.Monomialization.Wild.NormalModel

/-!
# The inside descent datum from the exchange point

Item 8b of the Lean plan for the descent datum of the inside case (item W9b of Statement M): the datum `IsInsideDescentDatum` of `Wild/ChartUpDownIn.lean` from the exchange point. Let `S` be a regular local chart of `F` with coordinates `x`, `θ ∈ R_S` a root of `G` with `|G_Y(x, θ)| = 1` such that `R_S` is the local ring of `k[x, θ]`, and `a = P/Q` at `(x, θ)`. Let `(w₀, θ₀)` be the exchange point: the zero of the exchange system `(G, P - T^q Q)` with `x_i` replaced by `w₀` and `θ` by `θ₀`, where `x_i = w₀ + a₁ U'`, and `T^q - a = -a₁^2 U' (1 + U' s₁)`. Then the descent datum holds over the normalization `N` in `F(T)` of `k[T, A_S, g₁, θ, x]`, where `g₁ = (P - T^q Q)/J^2` at `(x, θ)` and `J` is the Jacobian determinant of the system there.

## Main results

* `isInsideDescentDatum_of_exchange`: the statement above.
* `exists_aeval_sub_eq_sum`: the Taylor expansion of first order `f(v) - f(u) = Σ_l c_l (v_l - u_l)` with `c_l ≡ ∂_l f(u)` modulo any ideal-like class that contains the differences `v_l - u_l`.
* `exists_aeval_sub_sub_sum_eq_sq_mul`: the Taylor expansion of second order: if `v - u = d τ`, then `f(v) - f(u) - Σ_l ∂_l f(u) (v_l - u_l) = d^2 ρ`.
* `exists_exchangeJac_sub_eq_mul`: the Jacobian determinant of the exchange system moves by a multiple of `d` when the values of all polynomials move by multiples of `d`.
* `isAffineModelIn_adjoin_union`, `transcendental_of_subset`, `isIntegrallyClosed_localRing`, `mem_of_isIntegral_of_mem_adjoin`: facts on models, transcendence and normality.

## Proof

Write `d = a₁ U'`. The point `(w₀, θ₀)` differs from `(x_i, θ)` by `d (-1, ρ)` with `ρ` in the lifted ring `R₀ = insideLiftRing A'' U' θ`: the first order expansion of `G` and `|G_Y| = 1` give `θ₀ - θ = d ρ`. The second order expansion of the Jacobian determinant gives `J = a₁ ε` with `|ε| = 1`, since the determinant at the exchange point is `-a₁ Q G_Y`, of absolute value `|a₁|`. So `g₁ = U' (1 + U' s₁) Q ε^{-2}` lies in `R₀` and is small. The scaled system of the exchange system over `N` (`Wild/ScaledSystem.lean`) has the root `Y` with `Y = -g - U'^2 ε^{-2} ρ'` for some `ρ'` in `R₀`, by the second order expansion, so `|Y| < 1`, and its Jacobian determinant `D` satisfies `ε D = -Q G_Y` at the exchange point, so `|D| = 1`. The local ring `R'` of `N[Y]` is integrally closed (`exists_monic_root_of_jacobian`), contains `w₀`, `θ₀`, `U' = -ε s₀` and `a₁ = J ε^{-1}`, hence `A''`, so `R₀ = R'`. Every `b ∈ N` is integral over `R_K[1/J]` for the integrally closed local ring `R_K` of `k[T, A_S]`, so `J^n b ∈ R_K` for some `n` (`exists_pow_mul_mem_of_isIntegral_adjoin_insert_inv`), and `J^n = ε^n a₁^n` is a lifted monomial. The assembly `isInsideDescentDatum_of_scaledRoot` then gives the datum.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Taylor

open MvPolynomial

variable {Ω : Type*} [CommRing Ω] [Algebra k Ω] {R : Type*} [CommRing R] [Algebra R Ω]
  {σ : Type*} {B : Subalgebra k Ω}

/-- The value of a polynomial at a point with coordinates in a subalgebra `B`, whose coefficients map into `B`, lies in `B`. -/
theorem aeval_mem_of_forall_mem (hR : ∀ r, algebraMap R Ω r ∈ B) {u : σ → Ω}
    (hu : ∀ l, u l ∈ B) (f : MvPolynomial σ R) : aeval u f ∈ B := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [aeval_C]; exact hR r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hu j)

/-- **The Taylor expansion of first order.** Let `M` be a class of elements of `Ω` containing `0` and closed under addition and under multiplication by elements of `B`. If `u, v` have coordinates in `B` and `v_l - u_l ∈ M` for all `l`, then `f(v) - f(u) = Σ_l c_l (v_l - u_l)` with `c_l ∈ B` and `c_l - ∂_l f(u) ∈ M`. -/
theorem exists_aeval_sub_eq_sum [Fintype σ] (hR : ∀ r, algebraMap R Ω r ∈ B) {M : Ω → Prop}
    (hM0 : M 0) (hMadd : ∀ y z, M y → M z → M (y + z))
    (hMmul : ∀ b ∈ B, ∀ y, M y → M (b * y)) {u v : σ → Ω} (hu : ∀ l, u l ∈ B)
    (hv : ∀ l, v l ∈ B) (huv : ∀ l, M (v l - u l)) (f : MvPolynomial σ R) :
    ∃ c : σ → Ω, (∀ l, c l ∈ B) ∧ aeval v f - aeval u f = ∑ l, c l * (v l - u l) ∧
      ∀ l, M (c l - aeval u (pderiv l f)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, fun _ => zero_mem _, by simp, fun l => ?_⟩
    simpa using hM0
  | add p q hp hq =>
    obtain ⟨c, hc, h1, h2⟩ := hp
    obtain ⟨c', hc', h1', h2'⟩ := hq
    refine ⟨c + c', fun l => add_mem (hc l) (hc' l), ?_, fun l => ?_⟩
    · simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      linear_combination h1 + h1'
    · have key := hMadd _ _ (h2 l) (h2' l)
      rw [map_add, map_add, Pi.add_apply]
      convert key using 1
      ring
  | mul_X p j hp =>
    obtain ⟨c, hc, h1, h2⟩ := hp
    obtain ⟨c', hc'⟩ : ∃ c' : σ → Ω, ∀ l, c' l = c l * v j + if l = j then aeval u p else 0 :=
      ⟨_, fun _ => rfl⟩
    have hpu : ∀ g : MvPolynomial σ R, aeval u g ∈ B := aeval_mem_of_forall_mem hR hu
    refine ⟨c', fun l => ?_, ?_, fun l => ?_⟩
    · rw [hc' l]
      refine add_mem (mul_mem (hc l) (hv j)) ?_
      split_ifs
      · exact hpu p
      · exact zero_mem _
    · have hs : ∑ l, c' l * (v l - u l) =
          v j * ∑ l, c l * (v l - u l) + aeval u p * (v j - u j) := by
        calc ∑ l, c' l * (v l - u l)
            = ∑ l, (v j * (c l * (v l - u l)) +
                if l = j then aeval u p * (v j - u j) else 0) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hc' l]
              split_ifs with h
              · rw [h]; ring
              · ring
          _ = v j * ∑ l, c l * (v l - u l) + aeval u p * (v j - u j) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
                ite_eq_left (Finset.mem_univ _)]
      rw [hs, map_mul, map_mul, aeval_X, aeval_X]
      linear_combination v j * h1
    · have key := hMadd _ _ (hMmul _ (hv j) _ (h2 l)) (hMmul _ (hpu (pderiv l p)) _ (huv j))
      rw [hc' l, pderiv_mul, map_add, map_mul, map_mul]
      by_cases hl : l = j
      · rw [hl, pderiv_X_self, aeval_X, map_one, ite_eq_left rfl]
        rw [hl] at key
        convert key using 1
        ring
      · rw [pderiv_X_of_ne (fun h => hl h.symm), map_zero, mul_zero, add_zero, ite_eq_right hl, aeval_X]
        convert key using 1
        ring

/-- The first order consequence of `exists_aeval_sub_eq_sum`: `f(v) - f(u) ∈ M`. -/
theorem aeval_sub_aeval_mem_of_closed [Fintype σ] (hR : ∀ r, algebraMap R Ω r ∈ B)
    {M : Ω → Prop} (hM0 : M 0) (hMadd : ∀ y z, M y → M z → M (y + z))
    (hMmul : ∀ b ∈ B, ∀ y, M y → M (b * y)) {u v : σ → Ω} (hu : ∀ l, u l ∈ B)
    (hv : ∀ l, v l ∈ B) (huv : ∀ l, M (v l - u l)) (f : MvPolynomial σ R) :
    M (aeval v f - aeval u f) := by
  obtain ⟨c, hc, h1, -⟩ := exists_aeval_sub_eq_sum hR hM0 hMadd hMmul hu hv huv f
  rw [h1]
  exact Finset.sum_induction _ M hMadd hM0 fun l _ => hMmul _ (hc l) _ (huv l)

/-- **The Taylor expansion of second order.** If `u, v` have coordinates in `B` and `v_l - u_l = d τ_l` with `τ_l ∈ B`, then `f(v) - f(u) - Σ_l ∂_l f(u) (v_l - u_l) = d^2 ρ` for some `ρ ∈ B`. -/
theorem exists_aeval_sub_sub_sum_eq_sq_mul [Fintype σ] (hR : ∀ r, algebraMap R Ω r ∈ B)
    {u v : σ → Ω} (hu : ∀ l, u l ∈ B) (hv : ∀ l, v l ∈ B) {d : Ω} {τ : σ → Ω}
    (hτ : ∀ l, τ l ∈ B) (huv : ∀ l, v l - u l = d * τ l) (f : MvPolynomial σ R) :
    ∃ ρ ∈ B, aeval v f - aeval u f - ∑ l, aeval u (pderiv l f) * (v l - u l) = d ^ 2 * ρ := by
  obtain ⟨c, -, h1, h2⟩ := exists_aeval_sub_eq_sum (M := fun y => ∃ r ∈ B, y = d * r) hR
    ⟨0, zero_mem _, (mul_zero d).symm⟩
    (fun y z ⟨r, hr, hy⟩ ⟨s, hs, hz⟩ => ⟨r + s, add_mem hr hs, by rw [hy, hz, mul_add]⟩)
    (fun b hb y ⟨r, hr, hy⟩ => ⟨b * r, mul_mem hb hr, by rw [hy]; ring⟩)
    hu hv (fun l => ⟨τ l, hτ l, huv l⟩) f
  have h2' : ∀ l, ∃ r ∈ B, c l - aeval u (pderiv l f) = d * r := h2
  choose r hr hcr using h2'
  refine ⟨∑ l, r l * τ l, sum_mem fun l _ => mul_mem (hr l) (hτ l), ?_⟩
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sub_mul, hcr l, huv l]
  ring

end Taylor

section ExchangeJac

open MvPolynomial

variable {ι : Type*} {A : Type*} [CommRing A] [Algebra k A]
  {B : Subalgebra k A} {i : ι} {t : A} {G P Q : MvPolynomial (Option ι) k}

/-- The Jacobian determinant of the exchange system at a point lies in every subalgebra that contains `t` and the values of all polynomials at the point. -/
theorem exchangeJac_mem {y : Option ι → A} (hy : ∀ f : MvPolynomial (Option ι) k, aeval y f ∈ B)
    (ht : t ∈ B) : exchangeJac i y t G P Q ∈ B := by
  unfold exchangeJac
  exact sub_mem (mul_mem (hy _) (sub_mem (hy _) (mul_mem ht (hy _))))
    (mul_mem (hy _) (sub_mem (hy _) (mul_mem ht (hy _))))

/-- If the values of all polynomials at `y'` and `y` differ by multiples `d r` with `r ∈ B`, then so do the Jacobian determinants of the exchange system. -/
theorem exists_exchangeJac_sub_eq_mul {y y' : Option ι → A} {d : A}
    (hy : ∀ f : MvPolynomial (Option ι) k, aeval y f ∈ B)
    (hy' : ∀ f : MvPolynomial (Option ι) k, aeval y' f ∈ B) (ht : t ∈ B)
    (hr : ∀ f : MvPolynomial (Option ι) k, ∃ r ∈ B, aeval y' f - aeval y f = d * r) :
    ∃ r ∈ B, exchangeJac i y' t G P Q - exchangeJac i y t G P Q = d * r := by
  choose r hrB hr using hr
  refine ⟨r (pderiv (some i) G) * (aeval y' (pderiv none P) - t * aeval y' (pderiv none Q)) +
      aeval y (pderiv (some i) G) * (r (pderiv none P) - t * r (pderiv none Q)) -
      (r (pderiv none G) * (aeval y' (pderiv (some i) P) - t * aeval y' (pderiv (some i) Q)) +
      aeval y (pderiv none G) * (r (pderiv (some i) P) - t * r (pderiv (some i) Q))), ?_, ?_⟩
  · exact sub_mem (add_mem (mul_mem (hrB _) (sub_mem (hy' _) (mul_mem ht (hy' _))))
      (mul_mem (hy _) (sub_mem (hrB _) (mul_mem ht (hrB _)))))
      (add_mem (mul_mem (hrB _) (sub_mem (hy' _) (mul_mem ht (hy' _))))
      (mul_mem (hy _) (sub_mem (hrB _) (mul_mem ht (hrB _)))))
  · unfold exchangeJac
    linear_combination
      (aeval y' (pderiv none P) - t * aeval y' (pderiv none Q)) * hr (pderiv (some i) G) +
      aeval y (pderiv (some i) G) * hr (pderiv none P) -
      aeval y (pderiv (some i) G) * t * hr (pderiv none Q) -
      (aeval y' (pderiv (some i) P) - t * aeval y' (pderiv (some i) Q)) * hr (pderiv none G) -
      aeval y (pderiv none G) * hr (pderiv (some i) P) +
      aeval y (pderiv none G) * t * hr (pderiv (some i) Q)

end ExchangeJac

/-- The Jacobian matrix at a point of `R`, mapped to an `R`-algebra `S`, is the Jacobian matrix at the image of the point. -/
theorem map_jacobianAt {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    [DecidableEq σ]
    (G : σ → MvPolynomial σ R) (p : σ → R) :
    (algebraMap R S).mapMatrix (jacobianAt G p) = jacobianAt G (algebraMap R S ∘ p) := by
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, jacobianAt_apply, jacobianAt_apply,
    MvPolynomial.aeval_algebraMap_apply]

section Rings

variable {A B R : Subalgebra k (HahnSeries ℝ κ)}

/-- An element transcendental over a subfield is transcendental over every subalgebra of it. -/
theorem transcendental_of_subset {L : IntermediateField k (HahnSeries ℝ κ)}
    (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L) {U : HahnSeries ℝ κ} (hU : Transcendental L U) :
    Transcendental A U := by
  rintro ⟨p, hp0, hpU⟩
  let i : A →+* L :=
    { toFun := fun a => ⟨a, hAL a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : Function.Injective i := fun a b h =>
    Subtype.ext (congrArg (fun z : L => (z : HahnSeries ℝ κ)) h)
  refine hU ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap L (HahnSeries ℝ κ)).comp i = algebraMap A (HahnSeries ℝ κ) from
      RingHom.ext fun _ => rfl, ← Polynomial.aeval_def]
  exact hpU

/-- An element integral over a subalgebra `A` is integral over every subalgebra containing `A`. -/
theorem isIntegral_of_subalgebra_le (h : A ≤ B) {y : HahnSeries ℝ κ} (hy : IsIntegral A y) :
    IsIntegral B y := by
  obtain ⟨p, hpm, hp⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map,
    show (algebraMap B (HahnSeries ℝ κ)).comp (Subalgebra.inclusion h).toRingHom =
      algebraMap A (HahnSeries ℝ κ) from RingHom.ext fun _ => rfl]
  exact hp

/-- The local ring at the centre of an integrally closed subalgebra with `|a| ≤ 1` is integrally closed. -/
theorem isIntegrallyClosed_localRing [IsIntegrallyClosed A] (hA : ∀ a ∈ A, absVal a ≤ 1) :
    IsIntegrallyClosed (localRing A) := by
  have h := isIntegrallyClosed_localRing_adjoin_insert_of_monic hA Polynomial.monic_X
    (fun n => by
      rw [Polynomial.coeff_X]
      split_ifs
      · exact one_mem _
      · exact zero_mem _)
    (θ := 0) (by simp) (by simp)
  rw [Set.insert_eq_of_mem (show (0 : HahnSeries ℝ κ) ∈ (A : Set (HahnSeries ℝ κ)) from
    zero_mem A), Algebra.adjoin_eq] at h
  exact h

/-- An element of the field generated by an integrally closed subalgebra `R` that is integral over `R` lies in `R`. -/
theorem mem_of_isIntegral_of_mem_adjoin [IsIntegrallyClosed R] {y : HahnSeries ℝ κ}
    (hy : y ∈ IntermediateField.adjoin k (R : Set (HahnSeries ℝ κ))) (hyR : IsIntegral R y) :
    y ∈ R := by
  refine mem_of_isIntegral_of_isIntegrallyClosed (IntermediateField.subset_adjoin k _)
    (fun f hf => ?_) hy hyR
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_of_mem_adjoin hf
  rw [Algebra.adjoin_eq] at ha hb
  exact ⟨a, ha, b, hb, hb0, rfl⟩

/-- If every element of `F` is a quotient of elements of `A`, `A ⊆ R` and `T ∈ R`, then `F(T)` lies in the field generated by `R`. -/
theorem adjoinOne_le_adjoin {F : IntermediateField k (HahnSeries ℝ κ)}
    (hA : ∀ f ∈ F, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b) (hAR : A ≤ R) {T : HahnSeries ℝ κ}
    (hT : T ∈ R) : adjoinOne F T ≤ IntermediateField.adjoin k (R : Set (HahnSeries ℝ κ)) := by
  refine adjoinOne_le (fun f hf => ?_) (IntermediateField.subset_adjoin k _ hT)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hA f hf
  exact div_mem (IntermediateField.subset_adjoin k _ (hAR ha))
    (IntermediateField.subset_adjoin k _ (hAR hb))

/-- An affine model of `K` with finitely many elements of `K` of absolute value at most `1` adjoined is an affine model of `K`. -/
theorem isAffineModelIn_adjoin_union {K : IntermediateField k (HahnSeries ℝ κ)}
    (hA : IsAffineModelIn K A) {s : Set (HahnSeries ℝ κ)} (hs : s.Finite) (hsK : s ⊆ K)
    (hs1 : ∀ x ∈ s, absVal x ≤ 1) :
    IsAffineModelIn K (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ s)) := by
  classical
  obtain ⟨t, ht⟩ := hA.1
  refine ⟨⟨t ∪ hs.toFinset, ?_⟩, adjoin_subset_intermediateField (Set.union_subset hA.2.1 hsK),
    fun f hf => ?_, fun x hx => absVal_le_one_of_mem_adjoin
      (fun z hz => hz.elim (hA.2.2.2 z) (hs1 z)) hx⟩
  · rw [Finset.coe_union, Set.Finite.coe_toFinset, Algebra.adjoin_union, Algebra.adjoin_union,
      ht, Algebra.adjoin_eq]
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.2.1 f hf
    exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩

end Rings

/-- A unit of `R₀` times a power of an element of `P` is a lifted monomial. -/
theorem isLiftedMonomial_mul_pow_of_mem [DecidableEq (HahnSeries ℝ κ)]
    {R₀ : Subalgebra k (HahnSeries ℝ κ)} {U' : HahnSeries ℝ κ} {P Q : Finset (HahnSeries ℝ κ)}
    {u p : HahnSeries ℝ κ} (hu : IsUnitIn R₀ u) (hp : p ∈ P) (n : ℕ) :
    IsLiftedMonomial R₀ U' P Q (u * p ^ n) := by
  have h : ∏ x ∈ P, x ^ (if x = p then (n : ℤ) else 0) = p ^ (n : ℤ) :=
    (Finset.prod_eq_single p (fun b _ hb => by rw [ite_eq_right hb, zpow_zero])
      (fun h => absurd hp h)).trans (by rw [ite_eq_left rfl])
  refine ⟨u, 0, fun x => if x = p then (n : ℤ) else 0, 0, hu, ?_⟩
  simp only [h]
  simp

/-- **The inside descent datum from the exchange point** (item W9b of Statement M, item 8b of its Lean plan). Let `S` be a regular local chart of `F`, `T` transcendental over `F` with `|T| ≤ 1`, and `θ ∈ R_S` a root of `G = g(x; Y)` with `g` monic over `k[x]` and `|G_Y(x, θ)| = 1`, such that `R_S` is the local ring of `k[x, θ]` and `a = P/Q` at `(x, θ)`. Let `(w₀, θ₀)` be a zero of `(G, P - T^q Q)` with `x_i` replaced by `w₀` and `θ` by `θ₀`, with `|Q| = 1` there and `|θ₀ - θ| < 1`, and let `x_i = w₀ + a₁ U'` with `|U'| < 1` and `U'` transcendental over `l'`. Let `A₀ = k[T, w₀, θ₀, a₁, x_j : j ≠ i]` be an affine model of `l'`, `A''` its normalization and suppose that `T^q - a = -a₁^2 U' (1 + U' s₁)` as an inside remainder over `R₀ = insideLiftRing A'' U' θ` and that the Jacobian determinant of the system at `(w₀, θ₀)` is `-a₁ Q G_Y`. If `a₁ ∈ P`, `P₀ ⊆ P` generates the centre ideal of `A''` and the fields `P_mem`, `Q_small` and `coord` hold, then `IsInsideDescentDatum F l' S A'' T U' θ P Q B H Z` holds for some `B`, `H` and `Z`. -/
theorem isInsideDescentDatum_of_exchange {F l' : IntermediateField k (HahnSeries ℝ κ)}
    {S : Chart k κ} (hS : IsRegularLocalChart F S) {T : HahnSeries ℝ κ}
    (hTF : Transcendental F T) (hT1 : absVal T ≤ 1) (i : S.Idx) (q : ℕ)
    {θ a : HahnSeries ℝ κ} (hθ : θ ∈ S.ring) {G Pe Qe : MvPolynomial (Option S.Idx) k}
    (hG : MvPolynomial.aeval (etalePoint S θ) G = 0)
    (hGY : absVal (MvPolynomial.aeval (etalePoint S θ) (MvPolynomial.pderiv none G)) = 1)
    (hPQ : MvPolynomial.aeval (etalePoint S θ) Pe = a * MvPolynomial.aeval (etalePoint S θ) Qe)
    (hmem : ∀ f : MvPolynomial (Option S.Idx) k, MvPolynomial.aeval (etalePoint S θ) f ∈ S.ring)
    (hring : S.ring = localRing (Algebra.adjoin k (insert θ (Set.range S.coord))))
    (hg : ∃ g : Polynomial (MvPolynomial S.Idx k), G = polyOption g ∧
      (g.map (MvPolynomial.aeval S.coord).toRingHom).Monic)
    {w₀ θ₀ : HahnSeries ℝ κ}
    (hq0 : MvPolynomial.aeval (exchangePt i (etalePoint S θ) ![w₀, θ₀]) G = 0)
    (hq1 : MvPolynomial.aeval (exchangePt i (etalePoint S θ) ![w₀, θ₀]) Pe =
      T ^ q * MvPolynomial.aeval (exchangePt i (etalePoint S θ) ![w₀, θ₀]) Qe)
    (hQq : absVal (MvPolynomial.aeval (exchangePt i (etalePoint S θ) ![w₀, θ₀]) Qe) = 1)
    (hθθ₀ : absVal (θ₀ - θ) < 1)
    {U' a₁ s s₁ : HahnSeries ℝ κ} (hU' : absVal U' < 1) (hU'l : Transcendental l' U')
    {A0 : Subalgebra k (HahnSeries ℝ κ)}
    (hA0def : A0 = Algebra.adjoin k
      (insert T (insert w₀ (insert θ₀ (insert a₁ (S.coord '' {j | j ≠ i}))))))
    (hA0 : IsAffineModelIn l' A0) (hzi : S.coord i = w₀ + a₁ * U')
    (hrem : IsInsideRemainder l' (insideLiftRing (normalModel l' A0) U' θ) T U' a (-a₁ ^ 2) s s₁
      q)
    (hJq : exchangeJac i (exchangePt i (etalePoint S θ) ![w₀, θ₀]) (T ^ q) G Pe Qe =
      -(a₁ * MvPolynomial.aeval (exchangePt i (etalePoint S θ) ![w₀, θ₀]) Qe *
        MvPolynomial.aeval (exchangePt i (etalePoint S θ) ![w₀, θ₀]) (MvPolynomial.pderiv none G)))
    {P P₀ Q : Finset (HahnSeries ℝ κ)} (ha₁P : a₁ ∈ P) (hP₀P : P₀ ⊆ P)
    (hP₀ : ∀ p ∈ P₀, absVal p < 1)
    (hcentre : ∀ b ∈ normalModel l' A0, absVal b < 1 → ∃ c : HahnSeries ℝ κ → HahnSeries ℝ κ,
      (∀ p ∈ P₀, c p ∈ normalModel l' A0) ∧ b = ∑ p ∈ P₀, c p * p)
    (hP : ∀ p ∈ P, p ∈ l' ∧ p ≠ 0)
    (hQ : ∀ m ∈ Q, absVal m < 1 ∧
      IsLiftedMonomial (insideLiftRing (normalModel l' A0) U' θ) U' P ∅ m)
    (hcoord : ∀ j, IsLiftedMonomial (insideLiftRing (normalModel l' A0) U' θ) U' P Q (S.z j)) :
    ∃ (B : Subalgebra k (HahnSeries ℝ κ)) (H : (HahnSeries ℝ κ)[X]) (Z : HahnSeries ℝ κ),
      IsInsideDescentDatum F l' S (normalModel l' A0) T U' θ P Q B H Z := by
  classical
  -- Names for the points `x = (x, θ)` and `x_q = (x with x_i ↦ w₀, θ ↦ θ₀)`.
  obtain ⟨x, hx⟩ : ∃ y, y = etalePoint S θ := ⟨_, rfl⟩
  rw [← hx] at hG hGY hPQ hmem hq0 hq1 hQq hJq
  obtain ⟨xq, hxq⟩ : ∃ y, y = exchangePt i x ![w₀, θ₀] := ⟨_, rfl⟩
  rw [← hxq] at hq0 hq1 hQq hJq
  have hxs : ∀ j, x (some j) = S.coord j := fun j => by subst hx; rfl
  have hxn : x none = θ := by subst hx; rfl
  have hxsome : x ∘ some = S.coord := funext hxs
  have hxqn : xq none = θ₀ := by subst hxq; rfl
  have hxqi : xq (some i) = w₀ := by subst hxq; simp [exchangePt]
  have hxqj : ∀ j, j ≠ i → xq (some j) = x (some j) := fun j hj => by
    subst hxq; simp [exchangePt, hj]
  -- The generators of `A₀`.
  have hTA0 : T ∈ A0 := by rw [hA0def]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hw₀A0 : w₀ ∈ A0 := by
    rw [hA0def]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hθ₀A0 : θ₀ ∈ A0 := by
    rw [hA0def]
    exact Algebra.subset_adjoin
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have ha₁A0 : a₁ ∈ A0 := by
    rw [hA0def]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hcA0 : ∀ j, j ≠ i → S.coord j ∈ A0 := fun j hj => by
    rw [hA0def]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))))
  -- The normal model `A''` and the lifted ring `R₀`.
  set A'' := normalModel l' A0 with hA''def
  have hA''aff : IsAffineModelIn l' A'' := isAffineModelIn_normalModel hA0
  have hA0A'' : A0 ≤ A'' := le_normalModel hA0.2.1
  have : IsIntegrallyClosed A'' := isIntegrallyClosed_normalModel
  set R₀ := insideLiftRing A'' U' θ with hR₀def
  have hU'R : U' ∈ R₀ :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hθR : θ ∈ R₀ := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hA''R : ∀ y ∈ A'', y ∈ R₀ := fun y hy => mem_localRing_of_mem
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)))
  have hA0R : ∀ y ∈ A0, y ∈ R₀ := fun y hy => hA''R y (hA0A'' hy)
  have hcR : ∀ j, S.coord j ∈ R₀ := fun j => by
    by_cases hj : j = i
    · rw [hj, hzi]; exact add_mem (hA0R _ hw₀A0) (mul_mem (hA0R _ ha₁A0) hU'R)
    · exact hA0R _ (hcA0 j hj)
  have hθ1 : absVal θ ≤ 1 := absVal_le_one_of_mem_localRing hS.model.2.2.2 hθ
  have hB1abs : ∀ y ∈ Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))), absVal y ≤ 1 :=
    fun y hy => absVal_le_one_of_mem_adjoin (fun z hz => by
      rcases hz with hz | hz
      · rw [hz]; exact hU'.le
      · exact hA''aff.2.2.2 z hz) hy
  have hR₀1 : ∀ y ∈ R₀, absVal y ≤ 1 := fun y hy =>
    absVal_le_one_of_mem_localRing (fun z hz => absVal_le_one_of_mem_adjoin (fun w hw => by
      rcases hw with hw | hw
      · rw [hw]; exact hθ1
      · exact hB1abs w (Algebra.subset_adjoin hw)) hz) hy
  have hSR : S.ring ≤ R₀ := by
    rw [hring]
    refine localRing_le_localRing (Algebra.adjoin_le ?_)
    rintro y (hy | ⟨j, rfl⟩)
    · rw [hy]; exact hθR
    · exact hcR j
  have hmodelR : S.model ≤ R₀ := fun y hy => hSR (mem_localRing_of_mem hy)
  have hTR : T ∈ R₀ := hA0R _ hTA0
  have hxR : ∀ f, MvPolynomial.aeval x f ∈ R₀ := fun f => hSR (hmem f)
  have hsmall : ∀ y ∈ R₀, absVal (U' * y) < 1 := fun y hy => by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR₀1 y hy)) hU'
  have hkR : ∀ r : k, algebraMap k (HahnSeries ℝ κ) r ∈ R₀ := fun r => R₀.algebraMap_mem r
  have hxR' : ∀ o, x o ∈ R₀ := by
    rintro (_ | j)
    · rw [hxn]; exact hθR
    · rw [hxs]; exact hcR j
  have hxqR : ∀ o, xq o ∈ R₀ := by
    rintro (_ | j)
    · rw [hxqn]; exact hA0R _ hθ₀A0
    · by_cases hj : j = i
      · rw [hj, hxqi]; exact hA0R _ hw₀A0
      · rw [hxqj j hj, hxs]; exact hcR j
  have hxqf : ∀ f : MvPolynomial (Option S.Idx) k, MvPolynomial.aeval xq f ∈ R₀ :=
    aeval_mem_of_forall_mem hkR hxqR
  -- `R₀` is integrally closed.
  have : IsIntegrallyClosed (Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ)))) :=
    isIntegrallyClosed_adjoin_insert_of_transcendental (transcendental_of_subset hA''aff.2.1 hU'l)
  obtain ⟨g, hGg, hgm⟩ := hg
  obtain ⟨Ga, hGa⟩ : ∃ f : (HahnSeries ℝ κ)[X],
      f = g.map (MvPolynomial.aeval S.coord).toRingHom := ⟨_, rfl⟩
  rw [← hGa] at hgm
  have hcB : ∀ j, S.coord j ∈ Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))) :=
    fun j => by
      by_cases hj : j = i
      · rw [hj, hzi]
        exact add_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hA0A'' hw₀A0)))
          (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hA0A'' ha₁A0)))
            (Algebra.subset_adjoin (Set.mem_insert _ _)))
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hA0A'' (hcA0 j hj)))
  have hGaB : ∀ n, Ga.coeff n ∈ Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))) :=
    fun n => by
      rw [hGa, Polynomial.coeff_map]
      exact aeval_mem_of_forall_mem (fun r => Subalgebra.algebraMap_mem _ r) hcB _
  have hGaθ : Ga.eval θ = 0 := by
    have h := aeval_polyOption x g
    rw [hxsome, hxn, ← hGa, ← hGg, hG] at h
    exact h.symm
  have hGa' : absVal (Ga.derivative.eval θ) = 1 := by
    have h := aeval_polyOption x (Polynomial.derivative g)
    rw [hxsome, hxn, ← Polynomial.derivative_map, ← hGa, ← pderiv_none_polyOption, ← hGg] at h
    rw [← h]; exact hGY
  have hR₀ic : IsIntegrallyClosed R₀ := by
    have h := isIntegrallyClosed_localRing_adjoin_insert_of_monic hB1abs hgm hGaB hGaθ hGa'
    rw [Algebra.adjoin_insert_adjoin] at h
    exact h
  -- Stage 1: the differences `x_q - x` are small, and `θ₀ - θ = a₁ U' ρθ`.
  have hM0 : (0 : HahnSeries ℝ κ) ∈ R₀ ∧ absVal (0 : HahnSeries ℝ κ) < 1 :=
    ⟨zero_mem _, by rw [map_zero]; exact zero_lt_one⟩
  have hMadd : ∀ y z : HahnSeries ℝ κ, y ∈ R₀ ∧ absVal y < 1 → z ∈ R₀ ∧ absVal z < 1 →
      y + z ∈ R₀ ∧ absVal (y + z) < 1 := fun y z hy hz =>
    ⟨add_mem hy.1 hz.1, lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hy.2 hz.2)⟩
  have hMmul : ∀ b ∈ R₀, ∀ y : HahnSeries ℝ κ, y ∈ R₀ ∧ absVal y < 1 →
      b * y ∈ R₀ ∧ absVal (b * y) < 1 := fun b hb y hy =>
    ⟨mul_mem hb hy.1, by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hR₀1 b hb)) hy.2⟩
  have hdi : xq (some i) - x (some i) = a₁ * U' * (-1) := by rw [hxqi, hxs, hzi]; ring
  have ha₁R : a₁ ∈ R₀ := hA0R _ ha₁A0
  have hdR : a₁ * U' ∈ R₀ := mul_mem ha₁R hU'R
  have hd1 : absVal (a₁ * U') < 1 := by rw [mul_comm]; exact hsmall _ ha₁R
  have huv1 : ∀ o, xq o - x o ∈ R₀ ∧ absVal (xq o - x o) < 1 := by
    rintro (_ | j)
    · rw [hxqn, hxn]; exact ⟨sub_mem (hA0R _ hθ₀A0) hθR, hθθ₀⟩
    · by_cases hj : j = i
      · rw [hj, hdi]
        refine ⟨mul_mem hdR (neg_mem (one_mem _)), ?_⟩
        rw [map_mul, Valuation.map_neg, map_one, mul_one]; exact hd1
      · rw [hxqj j hj, sub_self]; exact hM0
  have hsum2 : ∀ c : Option S.Idx → HahnSeries ℝ κ,
      ∑ o, c o * (xq o - x o) = c (some i) * (a₁ * U' * (-1)) + c none * (θ₀ - θ) := fun c => by
    have h0 : ∀ o, o ≠ some i ∧ o ≠ none → c o * (xq o - x o) = 0 := by
      rintro (_ | j) ho
      · exact absurd rfl ho.2
      · rw [hxqj j (fun h => ho.1 (by rw [h])), sub_self, mul_zero]
    rw [Fintype.sum_eq_add (some i) none (Option.some_ne_none i) h0, hdi, hxqn, hxn]
  obtain ⟨cG, hcGR, hcG, hcG2⟩ := exists_aeval_sub_eq_sum
    (M := fun y => y ∈ R₀ ∧ absVal y < 1) hkR hM0 hMadd hMmul hxR' hxqR huv1 G
  rw [hq0, hG, hsum2] at hcG
  have hcn : absVal (cG none) = 1 :=
    (Valuation.map_eq_of_sub_lt absVal (by rw [hGY]; exact (hcG2 none).2)).trans hGY
  have hcn0 : cG none ≠ 0 := fun h => by rw [h, map_zero] at hcn; exact zero_ne_one hcn
  obtain ⟨ρθ, hρθ⟩ : ∃ r, r = cG (some i) * (cG none)⁻¹ := ⟨_, rfl⟩
  have hθ₀θ : θ₀ - θ = a₁ * U' * ρθ := by
    have h := mul_inv_cancel₀ hcn0
    rw [hρθ]
    linear_combination -(cG none)⁻¹ * hcG - (θ₀ - θ) * h
  have hρθR : ρθ ∈ R₀ := by
    rw [hρθ]; exact mul_mem (hcGR (some i)) (inv_mem_localRing (hcGR none) hcn)
  have hGq : absVal (MvPolynomial.aeval xq (MvPolynomial.pderiv none G)) = 1 :=
    (Valuation.map_eq_of_sub_lt absVal (by
      rw [hGY]
      exact (aeval_sub_aeval_mem_of_closed (M := fun y => y ∈ R₀ ∧ absVal y < 1) hkR hM0 hMadd
        hMmul hxR' hxqR huv1 _).2)).trans hGY
  -- Stage 2: the differences are multiples of `a₁ U'`, and `J = a₁ ε` with `|ε| = 1`.
  have huv2 : ∀ o, ∃ r ∈ R₀, xq o - x o = a₁ * U' * r := by
    rintro (_ | j)
    · exact ⟨ρθ, hρθR, by rw [hxqn, hxn, hθ₀θ]⟩
    · by_cases hj : j = i
      · exact ⟨-1, neg_mem (one_mem _), by rw [hj, hdi]⟩
      · exact ⟨0, zero_mem _, by rw [hxqj j hj, sub_self, mul_zero]⟩
  have hr2 : ∀ f : MvPolynomial (Option S.Idx) k, ∃ r ∈ R₀,
      MvPolynomial.aeval xq f - MvPolynomial.aeval x f = a₁ * U' * r := fun f =>
    aeval_sub_aeval_mem_of_closed (M := fun y => ∃ r ∈ R₀, y = a₁ * U' * r) hkR
      ⟨0, zero_mem _, (mul_zero _).symm⟩
      (fun y z ⟨r, hr, hy⟩ ⟨s, hs, hz⟩ => ⟨r + s, add_mem hr hs, by rw [hy, hz, mul_add]⟩)
      (fun b hb y ⟨r, hr, hy⟩ => ⟨b * r, mul_mem hb hr, by rw [hy]; ring⟩) hxR' hxqR huv2 f
  have hTqR : T ^ q ∈ R₀ := pow_mem hTR q
  obtain ⟨rJ, hrJR, hrJ⟩ := exists_exchangeJac_sub_eq_mul (i := i) (G := G) (P := Pe) (Q := Qe)
    (t := T ^ q) hxR hxqf hTqR hr2
  obtain ⟨Jx, hJx⟩ : ∃ J, J = exchangeJac i x (T ^ q) G Pe Qe := ⟨_, rfl⟩
  rw [← hJx, hJq] at hrJ
  obtain ⟨uq, huq⟩ : ∃ u, u = MvPolynomial.aeval xq Qe *
      MvPolynomial.aeval xq (MvPolynomial.pderiv none G) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ e, e = -uq - U' * rJ := ⟨_, rfl⟩
  have hJxε : Jx = a₁ * ε := by rw [hε]; linear_combination -hrJ + a₁ * huq
  have huq1 : absVal uq = 1 := by rw [huq, map_mul, hQq, hGq, one_mul]
  have hε1 : absVal ε = 1 := by
    have h : absVal (ε - -uq) < absVal (-uq) := by
      rw [Valuation.map_neg, huq1, hε, show -uq - U' * rJ - -uq = -(U' * rJ) by ring,
        Valuation.map_neg]
      exact hsmall _ hrJR
    rw [Valuation.map_eq_of_sub_lt absVal h, Valuation.map_neg, huq1]
  have huqR : uq ∈ R₀ := by rw [huq]; exact mul_mem (hxqf _) (hxqf _)
  have hεR : ε ∈ R₀ := by rw [hε]; exact sub_mem (neg_mem huqR) (mul_mem hU'R hrJR)
  have hεinvR : ε⁻¹ ∈ R₀ := inv_mem_localRing hεR hε1
  have hε0 : ε ≠ 0 := fun h => by rw [h, map_zero] at hε1; exact zero_ne_one hε1
  have hεε : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε0
  have ha₁0 : a₁ ≠ 0 := fun h => hrem.μ_ne_zero (by rw [h]; ring)
  have hJx0 : Jx ≠ 0 := by rw [hJxε]; exact mul_ne_zero ha₁0 hε0
  -- The value `g₁ = (P - T^q Q) / J^2` of the system at `x`.
  obtain ⟨g₁, hg₁⟩ : ∃ g', g' = (MvPolynomial.aeval x Pe - T ^ q * MvPolynomial.aeval x Qe) /
      Jx ^ 2 := ⟨_, rfl⟩
  have hg₁' : g₁ = U' * (MvPolynomial.aeval x Qe * (1 + U' * s₁) * ε⁻¹ ^ 2) := by
    rw [hg₁, hPQ, div_eq_iff (pow_ne_zero 2 hJx0), hJxε]
    linear_combination -(MvPolynomial.aeval x Qe) * hrem.pow_sub_eq -
      MvPolynomial.aeval x Qe * a₁ ^ 2 * U' * (1 + U' * s₁) * (ε⁻¹ * ε + 1) * hεε
  have hg₁in : MvPolynomial.aeval x Qe * (1 + U' * s₁) * ε⁻¹ ^ 2 ∈ R₀ :=
    mul_mem (mul_mem (hxR _) (add_mem (one_mem _) (mul_mem hU'R hrem.s₁_mem))) (pow_mem hεinvR 2)
  have hg₁R : g₁ ∈ R₀ := by rw [hg₁']; exact mul_mem hU'R hg₁in
  have hg₁1 : absVal g₁ < 1 := by rw [hg₁']; exact hsmall _ hg₁in
  -- The field `K = F(T)` and its affine models.
  set K := adjoinOne F T with hKdef
  have hKaff : IsAffineModelIn K (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) :=
    isAffineModelIn_adjoin_insert hS.model hT1
  have hFK : F ≤ K := le_adjoinOne F T
  have hTK : T ∈ K := mem_adjoinOne_self
  have hSF : (S.ring : Set (HahnSeries ℝ κ)) ⊆ F := localRing_subset_intermediateField hS.model.2.1
  have hxK : ∀ f, MvPolynomial.aeval x f ∈ K := fun f => hFK (hSF (hmem f))
  have hJxK : Jx ∈ K := by
    rw [hJx]; exact exchangeJac_mem (B := K.toSubalgebra) hxK (pow_mem hTK q)
  have hg₁K : g₁ ∈ K := by
    rw [hg₁]
    exact div_mem (sub_mem (hxK _) (mul_mem (pow_mem hTK q) (hxK _))) (pow_mem hJxK 2)
  have hcring : ∀ j, S.coord j ∈ S.ring := fun j => Monomialization.IsRegularLocalChart.coord_mem hS j
  set A₁ := Algebra.adjoin k ((Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ))) :
    Set (HahnSeries ℝ κ)) ∪ insert g₁ (insert θ (Set.range S.coord))) with hA₁def
  have hA₁aff : IsAffineModelIn K A₁ :=
    isAffineModelIn_adjoin_union hKaff (((Set.finite_range _).insert θ).insert g₁) (by
      rintro y (hy | hy | ⟨j, rfl⟩)
      · rw [hy]; exact hg₁K
      · rw [hy]; exact hFK (hSF hθ)
      · exact hFK (hS.coord_mem j)) (by
      rintro y (hy | hy | ⟨j, rfl⟩)
      · rw [hy]; exact hg₁1.le
      · rw [hy]; exact hθ1
      · exact hS.absVal_coord_le_one j)
  have hKR : Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ))) ≤ R₀ := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · rw [hz]; exact hTR
    · exact hmodelR hz
  have hA₁R : A₁ ≤ R₀ := by
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hKR hy) ?_)
    rintro z (hz | hz | ⟨j, rfl⟩)
    · rw [hz]; exact hg₁R
    · rw [hz]; exact hθR
    · exact hcR j
  -- The normalization `N` of `A₁` in `K`.
  set N := normalModel K A₁ with hNdef
  have hNaff : IsAffineModelIn K N := isAffineModelIn_normalModel hA₁aff
  have : IsIntegrallyClosed N := isIntegrallyClosed_normalModel
  have hA₁N : A₁ ≤ N := le_normalModel hA₁aff.2.1
  have hTN : T ∈ N :=
    hA₁N (Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Set.mem_insert _ _))))
  have hg₁N : g₁ ∈ N := hA₁N (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
  have hθN : θ ∈ N :=
    hA₁N (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hcN : ∀ j, S.coord j ∈ N := fun j => hA₁N (Algebra.subset_adjoin
    (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩))))
  have hNR : ∀ y ∈ N, y ∈ R₀ := fun y hy => mem_of_isIntegral_of_mem_adjoin
    (adjoinOne_le_adjoin hS.model.2.2.1 hmodelR hTR (hNaff.2.1 hy))
    (isIntegral_of_subalgebra_le hA₁R (mem_normalModel.1 hy).1)
  have hxN : ∀ o, x o ∈ N := by
    rintro (_ | j)
    · rw [hxn]; exact hθN
    · rw [hxs]; exact hcN j
  have hxfN : ∀ f : MvPolynomial (Option S.Idx) k, MvPolynomial.aeval x f ∈ N :=
    aeval_mem_of_forall_mem (fun r => N.algebraMap_mem r) hxN
  have hJxN : Jx ∈ N := by rw [hJx]; exact exchangeJac_mem hxfN (pow_mem hTN q)
  -- The exchange system over `N`.
  obtain ⟨cN, hcNdef⟩ : ∃ c : S.Idx → N, ∀ j, algebraMap N (HahnSeries ℝ κ) (c j) = S.coord j :=
    ⟨fun j => ⟨S.coord j, hcN j⟩, fun j => rfl⟩
  obtain ⟨tN, htN⟩ : ∃ t : N, algebraMap N (HahnSeries ℝ κ) t = T ^ q :=
    ⟨⟨T ^ q, pow_mem hTN q⟩, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E', E' = exchangeSystem i (algebraMap k N) cN tN G Pe Qe := ⟨_, rfl⟩
  obtain ⟨pN, hupN⟩ : ∃ p : Fin 2 → N,
      algebraMap N (HahnSeries ℝ κ) ∘ p = ![x (some i), x none] :=
    ⟨![⟨x (some i), hxN _⟩, ⟨x none, hxN _⟩], by funext r; fin_cases r <;> rfl⟩
  have hpl : ∀ l, algebraMap N (HahnSeries ℝ κ) (pN l) = ![x (some i), x none] l :=
    fun l => congrFun hupN l
  obtain ⟨gN, hgNv⟩ : ∃ g' : Fin 2 → N, ∀ r, algebraMap N (HahnSeries ℝ κ) (g' r) = ![0, g₁] r :=
    ⟨![0, ⟨g₁, hg₁N⟩], fun r => by fin_cases r <;> rfl⟩
  have he : ∀ r : k, algebraMap N (HahnSeries ℝ κ) (algebraMap k N r) =
      algebraMap k (HahnSeries ℝ κ) r := fun r =>
    (IsScalarTower.algebraMap_apply k N (HahnSeries ℝ κ) r).symm
  have hc : ∀ j, j ≠ i → algebraMap N (HahnSeries ℝ κ) (cN j) = x (some j) := fun j _ => by
    rw [hxs]; exact hcNdef j
  have hEv0 : ∀ v : Fin 2 → HahnSeries ℝ κ,
      MvPolynomial.aeval v (E 0) = MvPolynomial.aeval (exchangePt i x v) G := fun v => by
    rw [hE]; exact eval₂_exchangeSystem_zero _ he hc v
  have hEv1 : ∀ v : Fin 2 → HahnSeries ℝ κ, MvPolynomial.aeval v (E 1) =
      MvPolynomial.aeval (exchangePt i x v) Pe - T ^ q * MvPolynomial.aeval (exchangePt i x v) Qe :=
    fun v => by rw [hE, ← htN]; exact eval₂_exchangeSystem_one _ he hc v
  have hEpN : ∀ r, MvPolynomial.aeval ![x (some i), x none] (E r) = Jx ^ 2 * ![0, g₁] r := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · show _ = Jx ^ 2 * 0
      rw [hEv0, exchangePt_self, hG, mul_zero]
    · show _ = Jx ^ 2 * g₁
      rw [hEv1, exchangePt_self, hg₁, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 hJx0)]
  have hqE : ∀ r, MvPolynomial.aeval ![w₀, θ₀] (E r) = 0 := by
    rw [Fin.forall_fin_two]
    exact ⟨by rw [hEv0, ← hxq, hq0], by rw [hEv1, ← hxq, hq1, sub_self]⟩
  have hJeq : algebraMap N (HahnSeries ℝ κ) (jacobianAt E pN).det = Jx := by
    rw [RingHom.map_det, map_jacobianAt, hupN]
    have hdet := det_exchangeSystem (t := tN) (G := G) (P := Pe) (Q := Qe)
      (algebraMap N (HahnSeries ℝ κ)) he hc ![x (some i), x none]
    rw [htN, exchangePt_self] at hdet
    rw [hJx, ← hdet, hE]
    rfl
  have hJq' : (jacobianAt E ![w₀, θ₀]).det = exchangeJac i xq (T ^ q) G Pe Qe := by
    have hdet := det_exchangeSystem (t := tN) (G := G) (P := Pe) (Q := Qe)
      (algebraMap N (HahnSeries ℝ κ)) he hc ![w₀, θ₀]
    rw [htN, ← hxq] at hdet
    rw [← hdet, hE]
    rfl
  have hgN : ∀ r, (jacobianAt E pN).det ^ 2 * gN r = MvPolynomial.aeval pN (E r) := fun r => by
    have h : algebraMap N (HahnSeries ℝ κ) ((jacobianAt E pN).det ^ 2 * gN r) =
        algebraMap N (HahnSeries ℝ κ) (MvPolynomial.aeval pN (E r)) := by
      rw [map_mul, map_pow, hJeq, ← MvPolynomial.aeval_algebraMap_apply, hupN, hEpN, hgNv]
    exact Subtype.val_injective h
  -- The root `Y` of the scaled system.
  have hJN : algebraMap N (HahnSeries ℝ κ) (jacobianAt E pN).det ≠ 0 := by rw [hJeq]; exact hJx0
  obtain ⟨Y, hY⟩ : ∃ Y', Y' = scaledRoot E pN ![w₀, θ₀] := ⟨_, rfl⟩
  have hΦY : ∀ r, MvPolynomial.aeval Y (scaledSystem E pN gN r) = 0 := fun r => by
    rw [hY]; exact aeval_scaledSystem_scaledRoot hgN hJN hqE r
  have hDY := det_jacobianAt_scaledSystem_scaledRoot hgN hJN ![w₀, θ₀]
  rw [← hY, hJeq, hJq', hJq] at hDY
  obtain ⟨D, hD⟩ : ∃ D', D' = (jacobianAt (scaledSystem E pN gN) Y).det := ⟨_, rfl⟩
  rw [← hD] at hDY
  have hNR' : ∀ r : N, algebraMap N (HahnSeries ℝ κ) r ∈ R₀ := fun r => hNR _ r.2
  have hu : ∀ l, ![x (some i), x none] l ∈ R₀ := Fin.forall_fin_two.2 ⟨hxR' _, hxR' _⟩
  have hv : ∀ l, ![w₀, θ₀] l ∈ R₀ := Fin.forall_fin_two.2 ⟨hA0R _ hw₀A0, hA0R _ hθ₀A0⟩
  have hτ : ∀ l, ![-1, ρθ] l ∈ R₀ := Fin.forall_fin_two.2 ⟨neg_mem (one_mem _), hρθR⟩
  have huv : ∀ l, ![w₀, θ₀] l - ![x (some i), x none] l = a₁ * U' * ![-1, ρθ] l :=
    Fin.forall_fin_two.2 ⟨show w₀ - x (some i) = a₁ * U' * (-1) by rw [← hxqi]; exact hdi,
      show θ₀ - x none = a₁ * U' * ρθ by rw [hxn]; exact hθ₀θ⟩
  have hJl : ∀ r l, algebraMap N (HahnSeries ℝ κ) (jacobianAt E pN r l) =
      MvPolynomial.aeval ![x (some i), x none] (MvPolynomial.pderiv l (E r)) := fun r l => by
    rw [jacobianAt_apply, ← MvPolynomial.aeval_algebraMap_apply, hupN]
  have hYr : ∀ r, Jx ^ 2 * Y r = ∑ l, MvPolynomial.aeval ![x (some i), x none]
      (MvPolynomial.pderiv l (E r)) * (![w₀, θ₀] l - ![x (some i), x none] l) := fun r => by
    rw [hY]
    simp only [scaledRoot, hJeq, hpl, hJl]
    exact mul_inv_cancel_left₀ (pow_ne_zero 2 hJx0) _
  have hYval : ∀ r, ∃ ρ ∈ R₀, Y r = -(![0, g₁] r) - U' ^ 2 * ε⁻¹ ^ 2 * ρ := fun r => by
    obtain ⟨ρ, hρR, hρ⟩ := exists_aeval_sub_sub_sum_eq_sq_mul hNR' hu hv hτ huv (E r)
    rw [hqE, hEpN, ← hYr] at hρ
    refine ⟨ρ, hρR, mul_left_cancel₀ (pow_ne_zero 2 hJx0) ?_⟩
    linear_combination -hρ + U' ^ 2 * ρ * (Jx * ε⁻¹ + a₁) * ε⁻¹ * hJxε +
      U' ^ 2 * ρ * (Jx * ε⁻¹ + a₁) * a₁ * hεε
  have hYR : ∀ r, Y r ∈ R₀ ∧ absVal (Y r) < 1 := fun r => by
    obtain ⟨ρ, hρR, hYρ⟩ := hYval r
    have hgr : ![0, g₁] r ∈ R₀ ∧ absVal (![0, g₁] r) < 1 := by
      fin_cases r
      · exact hM0
      · exact ⟨hg₁R, hg₁1⟩
    have hm : U' * ε⁻¹ ^ 2 * ρ ∈ R₀ := mul_mem (mul_mem hU'R (pow_mem hεinvR 2)) hρR
    rw [hYρ, show -(![0, g₁] r) - U' ^ 2 * ε⁻¹ ^ 2 * ρ =
      -(![0, g₁] r) + U' * -(U' * ε⁻¹ ^ 2 * ρ) by ring]
    exact ⟨add_mem (neg_mem hgr.1) (mul_mem hU'R (neg_mem hm)),
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (by rw [Valuation.map_neg]; exact hgr.2)
        (hsmall _ (neg_mem hm)))⟩
  have hY1 : ∀ j, absVal (Y j) < 1 := fun j => (hYR j).2
  have hεD : ε * D = -uq := mul_left_cancel₀ ha₁0 (by
    linear_combination hDY - D * hJxε + a₁ * huq)
  have hD1 : absVal D = 1 := by
    have h := congrArg absVal hεD
    rw [map_mul, hε1, one_mul, Valuation.map_neg, huq1] at h
    exact h
  have hD1' : absVal (jacobianAt (scaledSystem E pN gN) Y).det = 1 := by rw [← hD]; exact hD1
  -- The local ring `R'` of `N[Y]` equals `R₀`.
  obtain ⟨f, Z, hfm, hfN, hfZ, hf', -, hZR', hYZ⟩ :=
    exists_monic_root_of_jacobian (N := N) hNaff.2.2.2 hY1 hΦY hD1'
  set R' := localRing (Algebra.adjoin k ((N : Set (HahnSeries ℝ κ)) ∪ Set.range Y)) with hR'def
  have hR'eq : R' = localRing (Algebra.adjoin k (insert Z (N : Set (HahnSeries ℝ κ)))) :=
    le_antisymm
      (localRing_le_localRing (Algebra.adjoin_le (Set.union_subset
        (fun y hy => mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)))
        (by rintro _ ⟨j, rfl⟩; exact hYZ j))))
      (localRing_le_localRing (Algebra.adjoin_le (by
        rintro y (hy | hy)
        · rw [hy]; exact hZR'
        · exact mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl hy)))))
  have : IsIntegrallyClosed R' := by
    rw [hR'eq]
    exact isIntegrallyClosed_localRing_adjoin_insert_of_monic hNaff.2.2.2 hfm hfN hfZ hf'
  have hNR'' : ∀ y ∈ N, y ∈ R' := fun y hy => mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl hy))
  have hYR' : ∀ j, Y j ∈ R' := fun j =>
    mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  have hsp := scaledPoint_scaledRoot hJN ![w₀, θ₀]
  rw [← hY] at hsp
  have hsp' : ∀ r, ∃ s' ∈ R', ![x (some i), x none] r + Jx * s' = ![w₀, θ₀] r := fun r => by
    refine ⟨∑ l, algebraMap N (HahnSeries ℝ κ) ((jacobianAt E pN).adjugate r l) * Y l,
      sum_mem fun l _ => mul_mem (hNR'' _ (Subtype.prop _)) (hYR' l), ?_⟩
    have h := congrFun hsp r
    simp only [scaledPoint, hJeq, hpl] at h
    exact h
  obtain ⟨s0, hs0R, hs0⟩ := hsp' 0
  have hs0' : x (some i) + Jx * s0 = w₀ := hs0
  obtain ⟨s1, hs1R, hs1⟩ := hsp' 1
  have hs1' : x none + Jx * s1 = θ₀ := hs1
  have hw₀R' : w₀ ∈ R' := by
    rw [← hs0']; exact add_mem (hNR'' _ (hxN _)) (mul_mem (hNR'' _ hJxN) hs0R)
  have hθ₀R' : θ₀ ∈ R' := by
    rw [← hs1']; exact add_mem (hNR'' _ (hxN _)) (mul_mem (hNR'' _ hJxN) hs1R)
  have hxqR' : ∀ o, xq o ∈ R' := by
    rintro (_ | j)
    · rw [hxqn]; exact hθ₀R'
    · by_cases hj : j = i
      · rw [hj, hxqi]; exact hw₀R'
      · rw [hxqj j hj]; exact hNR'' _ (hxN _)
  have huqR' : uq ∈ R' := by
    rw [huq]
    exact mul_mem (aeval_mem_of_forall_mem (fun r => R'.algebraMap_mem r) hxqR' _)
      (aeval_mem_of_forall_mem (fun r => R'.algebraMap_mem r) hxqR' _)
  have hDR' : D ∈ R' := by
    have hent : ∀ r s', jacobianAt (scaledSystem E pN gN) Y r s' ∈ R' := fun r s' => by
      rw [jacobianAt_apply]
      exact aeval_mem_of_forall_mem (fun c => hNR'' _ c.2) hYR' _
    rw [hD, Matrix.det_fin_two]
    exact sub_mem (mul_mem (hent _ _) (hent _ _)) (mul_mem (hent _ _) (hent _ _))
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD1; exact zero_ne_one hD1
  have hDD : D⁻¹ * D = 1 := inv_mul_cancel₀ hD0
  have hεR' : ε ∈ R' := by
    rw [show ε = -(uq * D⁻¹) by linear_combination D⁻¹ * hεD - ε * hDD]
    exact neg_mem (mul_mem huqR' (inv_mem_localRing hDR' hD1))
  have hεinvR' : ε⁻¹ ∈ R' := inv_mem_localRing hεR' hε1
  have hU'R' : U' ∈ R' := by
    rw [hxs, hzi, hJxε] at hs0'
    rw [show U' = -(ε * s0) from mul_left_cancel₀ ha₁0 (by linear_combination hs0')]
    exact neg_mem (mul_mem hεR' hs0R)
  have ha₁R' : a₁ ∈ R' := by
    rw [show a₁ = Jx * ε⁻¹ by linear_combination -ε⁻¹ * hJxε - a₁ * hεε]
    exact mul_mem (hNR'' _ hJxN) hεinvR'
  have hA0R' : A0 ≤ R' := by
    rw [hA0def]
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy | hy | hy | ⟨j, -, hj⟩)
    · rw [hy]; exact hNR'' _ hTN
    · rw [hy]; exact hw₀R'
    · rw [hy]; exact hθ₀R'
    · rw [hy]; exact ha₁R'
    · rw [← hj]; exact hNR'' _ (hcN j)
  have hA''R' : A'' ≤ R' := fun y hy => by
    obtain ⟨hyi, hyl⟩ := mem_normalModel.1 hy
    refine mem_of_isIntegral_of_mem_adjoin ?_ (isIntegral_of_subalgebra_le hA0R' hyi)
    obtain ⟨a', ha', b', hb', -, rfl⟩ := hA0.2.2.1 y hyl
    exact div_mem (IntermediateField.subset_adjoin k _ (hA0R' ha'))
      (IntermediateField.subset_adjoin k _ (hA0R' hb'))
  have hR₀eq : R₀ = R' := le_antisymm
    (localRing_le_localRing (Algebra.adjoin_le (by
      rintro y (hy | hy | hy)
      · rw [hy]; exact hNR'' _ hθN
      · rw [hy]; exact hU'R'
      · exact hA''R' hy)))
    (localRing_le_localRing (Algebra.adjoin_le (Set.union_subset (fun y hy => hNR y hy)
      (by rintro _ ⟨j, rfl⟩; exact (hYR j).1))))
  -- Every element of `N` is a quotient `x / m` with `m = J^n` a lifted monomial.
  set RK := localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) with hRKdef
  have hmodelRK : S.model ≤ RK := fun y hy =>
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy))
  have hTRK : T ∈ RK := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hSRK : S.ring ≤ RK := localRing_le_localRing hmodelRK
  have hRKeq : RK = localRing (Algebra.adjoin k (insert T (S.ring : Set (HahnSeries ℝ κ)))) :=
    le_antisymm
      (localRing_le_localRing (Algebra.adjoin_le (by
        rintro y (hy | hy)
        · rw [hy]; exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
        · exact mem_localRing_of_mem
            (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (mem_localRing_of_mem hy))))))
      (localRing_le_localRing (Algebra.adjoin_le (by
        rintro y (hy | hy)
        · rw [hy]; exact hTRK
        · exact hSRK hy)))
  have : IsIntegrallyClosed S.ring := IsRegularLocalChart.isIntegrallyClosed hS
  have : IsIntegrallyClosed (Algebra.adjoin k (insert T (S.ring : Set (HahnSeries ℝ κ)))) :=
    isIntegrallyClosed_adjoin_insert_of_transcendental (transcendental_of_subset hSF hTF)
  have : IsIntegrallyClosed RK := by
    rw [hRKeq]
    refine isIntegrallyClosed_localRing (fun y hy => absVal_le_one_of_mem_adjoin (fun z hz => ?_) hy)
    rcases hz with hz | hz
    · rw [hz]; exact hT1
    · exact absVal_le_one_of_mem_localRing hS.model.2.2.2 hz
  have hRKK : (RK : Set (HahnSeries ℝ κ)) ⊆ K := localRing_subset_intermediateField hKaff.2.1
  have hKRK : ∀ f ∈ K, ∃ a' ∈ RK, ∃ c ∈ RK, c ≠ 0 ∧ f = a' / c := fun f hf => by
    obtain ⟨a', ha', c, hc', hc0, rfl⟩ := hKaff.2.2.1 f hf
    exact ⟨a', mem_localRing_of_mem ha', c, mem_localRing_of_mem hc', hc0, rfl⟩
  have hJxRK : Jx ∈ RK := by
    rw [hJx]; exact exchangeJac_mem (fun f => hSRK (hmem f)) (pow_mem hTRK q)
  have hA₁J : A₁ ≤ Algebra.adjoin k (insert Jx⁻¹ (RK : Set (HahnSeries ℝ κ))) := by
    refine Algebra.adjoin_le (Set.union_subset (fun y hy =>
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (mem_localRing_of_mem hy))) ?_)
    rintro y (hy | hy | ⟨j, rfl⟩)
    · rw [hy, hg₁, div_eq_mul_inv, ← inv_pow]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _
        (sub_mem (hSRK (hmem _)) (mul_mem (pow_mem hTRK q) (hSRK (hmem _))))))
        (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) 2)
    · rw [hy]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hSRK hθ))
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hSRK (hcring j)))
  have hdiv : ∀ b ∈ N, ∃ x' m : HahnSeries ℝ κ, x' ∈ RK ∧ m ∈ RK ∧ m ≠ 0 ∧
      IsLiftedMonomial R₀ U' P Q m ∧ b = x' / m := fun b hb => by
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_isIntegral_adjoin_insert_inv hRKK hKRK hJxRK hJx0
      (hNaff.2.1 hb) (isIntegral_of_subalgebra_le hA₁J (mem_normalModel.1 hb).1)
    refine ⟨Jx ^ n * b, Jx ^ n, hn, pow_mem hJxRK n, pow_ne_zero n hJx0, ?_, ?_⟩
    · rw [hJxε, mul_comm a₁ ε, mul_pow]
      exact isLiftedMonomial_mul_pow_of_mem
        ⟨pow_mem hεR n, pow_ne_zero n hε0, by rw [← inv_pow]; exact pow_mem hεinvR n⟩ ha₁P n
    · rw [mul_div_cancel_left₀ b (pow_ne_zero n hJx0)]
  -- The assembly.
  obtain ⟨H, Z', h⟩ := isInsideDescentDatum_of_scaledRoot hNaff.1 hNaff.2.2.2 hNaff.2.1
    hNaff.2.2.1 hdiv hY1 hΦY hD1' hR₀eq hA''aff hU' hGaB hGaθ hGa' (hA0A'' hθ₀A0)
    (by rwa [Valuation.map_sub_swap]) hP₀P hP₀ hcentre hTR hmodelR hP hQ hcoord
  exact ⟨N, H, Z', h⟩

end Singularity.Monomialization
