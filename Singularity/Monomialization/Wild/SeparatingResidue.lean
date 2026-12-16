/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Singularity.Charts.HahnModel
import Singularity.Monomialization.Induction.Newton
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Separating polynomials: the residue level

A step towards the third claim after Statement 16.6.4 of Volume 10 of the handbook (Section 16.6, the inside case), which uses B. H. Neumann's lemma on coverings of a group by finitely many cosets when `k` is finite. This file proves the facts about polynomials over `k` and points of the residue field `κ` that the finite case needs.

## Main results

* `absVal_aeval_le_one_of_vecAbs`, `absVal_aeval_sub_le` and `residue_aeval_of_vecAbs_le_one`: a polynomial `f ∈ k[Y_1, …, Y_m]` maps the closed unit ball of `Ω^m` into `𝒪`, is `1`-Lipschitz there, and the residue of `f(x)` is `f(x̄)`.
* `exists_separating_of_isAlgebraic`: over a perfect field `k`, if the coordinates of `y ∈ κ^m` and of the points of a finite set `R ⊆ κ^m` not containing `y` are algebraic over `k`, some `G ∈ k[Y]` has `G(z) ≠ G(y)` for every `z ∈ R`.
* `frobIdeal` and `infinite_image_frobIdeal`: the ideal `J = (Y_i^N - Y_i)` of `k[Y]`, and for `N ≥ 2`, `x ≠ y` in `κ^m` and some `x_i` or `y_i` transcendental over `k`, the set of values `D(x) - D(y)` with `D ∈ J` is infinite.

## The proofs

The residue of `f(x)` is computed by induction on `f`, since the residue map is additive and multiplicative on the closed unit ball.

For `exists_separating_of_isAlgebraic`, the kernel `M_z` of evaluation at a point `z` with algebraic coordinates is a maximal ideal, since the image `k[z]` is a field. If `M_z ≠ M_y`, the two ideals are coprime, so some `b_z` has `b_z(z) = 0` and `b_z(y) = 1`. If `M_z = M_y`, the point `z` is a conjugate of `y`. The field `k(y)` has a primitive element `θ = H(y)`, so `y_i = p_i(θ)` for polynomials `p_i`, and then `Y_i - p_i(H)` lies in `M_y = M_z`, so `z_i = p_i(H(z))`. Hence `H(z) = H(y)` forces `z = y`. Adding a constant to `H` makes `H(y) ≠ 0`, and `G = H ∏ b_z` separates.

For `infinite_image_frobIdeal`, let `x_i` be transcendental and put `α = x_i^N - x_i` and `β = y_i^N - y_i`, so `α` is transcendental. If `α = β`, choose `j` with `x_j ≠ y_j`; then `E_i^n Y_j` gives the values `α^n (x_j - y_j)`, where `E_i = Y_i^N - Y_i`. If `α ≠ β` and the values `α^n - β^n` of `E_i^n` are not all different, some `g_0 = T^a - T^b` with `a ≠ b` has `g_0(α) = g_0(β) = γ`, which is transcendental, and `g_0(E_i)^e E_i` gives the values `γ^e (α - β)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

namespace Singularity.Monomialization

open Charts

variable {k : Type*} [Field k] {κ : Type*} [Field κ] [Algebra k κ] {m : ℕ}

section Ball

/-- The map from `k` to the ring `𝒪 = {|a| ≤ 1}` of `Ω`. -/
noncomputable def toInteger : k →+* (absVal (κ := κ)).integer :=
  (algebraMap k (HahnSeries ℝ κ)).codRestrict _ fun a => by
    rw [Valuation.mem_integer_iff, HahnSeries.algebraMap_apply]
    exact absVal_C_le_one _

/-- Evaluating a polynomial over `k` is evaluating its image over `𝒪`. -/
theorem aeval_eq_evalInt_toInteger (x : Fin m → HahnSeries ℝ κ) (f : MvPolynomial (Fin m) k) :
    aeval x f = evalInt x (map (toInteger (κ := κ)) f) := by
  rw [evalInt, coe_eval₂Hom, eval₂_map, aeval_def]
  rfl

/-- A polynomial over `k` takes values of absolute value at most `1` on `|x| ≤ 1`. -/
theorem absVal_aeval_le_one_of_vecAbs {x : Fin m → HahnSeries ℝ κ} (hx : vecAbs x ≤ 1)
    (f : MvPolynomial (Fin m) k) : absVal (aeval x f) ≤ 1 := by
  rw [aeval_eq_evalInt_toInteger]
  exact absVal_evalInt_le_one hx _

/-- A polynomial over `k` is `1`-Lipschitz on `|x| ≤ 1`: `|f(x) - f(y)| ≤ |x - y|`. -/
theorem absVal_aeval_sub_le {x y : Fin m → HahnSeries ℝ κ} (hx : vecAbs x ≤ 1)
    (hy : vecAbs y ≤ 1) (f : MvPolynomial (Fin m) k) :
    absVal (aeval x f - aeval y f) ≤ vecAbs (x - y) := by
  have h := absVal_evalInt_sub_le hy ((vecAbs_sub_le_max x y).trans (max_le hx hy))
    (map (toInteger (κ := κ)) f)
  rwa [add_sub_cancel, ← aeval_eq_evalInt_toInteger, ← aeval_eq_evalInt_toInteger] at h

/-- The residue map is additive on differences. -/
theorem residue_sub (f g : HahnSeries ℝ κ) : residue (f - g) = residue f - residue g :=
  HahnSeries.coeff_sub

/-- The residue of `f(x)` is `f(x̄)` for a polynomial `f` over `k` and `|x| ≤ 1`. -/
theorem residue_aeval_of_vecAbs_le_one {x : Fin m → HahnSeries ℝ κ} (hx : vecAbs x ≤ 1)
    (f : MvPolynomial (Fin m) k) : residue (aeval x f) = aeval (fun i => residue (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, HahnSeries.algebraMap_apply, residue_C]
  | add p q hp hq => rw [map_add, map_add, residue_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, residue_mul_of_absVal_le_one
      (absVal_aeval_le_one_of_vecAbs hx p) ((absVal_le_vecAbs x n).trans hx), hp]

end Ball

section Separating

/-- The subfield generated by algebraic coordinates is the image of evaluation. -/
theorem toSubalgebra_adjoin_range_eq {z : Fin m → κ} (hz : ∀ i, IsAlgebraic k (z i)) :
    (IntermediateField.adjoin k (Set.range z)).toSubalgebra =
      (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ).range := by
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨i, rfl⟩; exact hz i),
    Algebra.adjoin_range_eq_range_aeval]

/-- The kernel of evaluation at a point with algebraic coordinates is a maximal ideal. -/
theorem isMaximal_ker_aeval {z : Fin m → κ} (hz : ∀ i, IsAlgebraic k (z i)) :
    (RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ)).IsMaximal := by
  set K := IntermediateField.adjoin k (Set.range z)
  have hK := toSubalgebra_adjoin_range_eq hz
  have hmem : ∀ f, aeval z f ∈ K := fun f => by
    change (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) f ∈ K.toSubalgebra
    rw [hK]
    exact ⟨f, rfl⟩
  let φ : MvPolynomial (Fin m) k →+* K := (aeval z).toRingHom.codRestrict K hmem
  have hφ : Function.Surjective φ := fun w => by
    have hw : (w : κ) ∈ K.toSubalgebra := w.2
    rw [hK] at hw
    obtain ⟨f, hf⟩ := hw
    exact ⟨f, Subtype.ext hf⟩
  have hker : RingHom.ker φ = RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) := by
    ext f
    simp only [RingHom.mem_ker, φ, ← Subtype.coe_inj, RingHom.codRestrict_apply,
      IntermediateField.coe_zero]
    rfl
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hφ

/-- **Primitive element.** Over a perfect field `k`, if the coordinates of `y ∈ κ^m` are algebraic, there are `H ∈ k[Y]` and polynomials `p_i ∈ k[T]` with `y_i = p_i(H(y))`. -/
theorem exists_aeval_eq_of_isAlgebraic [PerfectField k] {y : Fin m → κ}
    (hy : ∀ i, IsAlgebraic k (y i)) :
    ∃ (H : MvPolynomial (Fin m) k) (p : Fin m → Polynomial k),
      ∀ i, Polynomial.aeval (aeval y H) (p i) = y i := by
  set K := IntermediateField.adjoin k (Set.range y)
  have : FiniteDimensional k K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hy i).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k K
  have hαK : (α : κ) ∈ K.toSubalgebra := α.2
  rw [toSubalgebra_adjoin_range_eq hy] at hαK
  obtain ⟨H, hH⟩ := hαK
  replace hH : aeval y H = (α : κ) := hH
  have hp : ∀ i, ∃ p : Polynomial k, Polynomial.aeval α p = ⟨y i, IntermediateField.subset_adjoin
      k _ ⟨i, rfl⟩⟩ := fun i => by
    have hi : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : K) ∈
        (IntermediateField.adjoin k {α}).toSubalgebra := by
      rw [hα]
      trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at hi
    exact hi
  choose p hp using hp
  refine ⟨H, p, fun i => ?_⟩
  rw [hH]
  change Polynomial.aeval (K.val α) (p i) = y i
  rw [Polynomial.aeval_algHom_apply, hp i]
  rfl

/-- **Separating the residue of the centre.** Over a perfect field `k`, let the coordinates of `y ∈ κ^m` and of the points of a finite set `R ⊆ κ^m` be algebraic over `k`, with `y ∉ R`. Then some `G ∈ k[Y]` has `G(z) ≠ G(y)` for every `z ∈ R`. -/
theorem exists_separating_of_isAlgebraic [PerfectField k] {y : Fin m → κ}
    (hy : ∀ i, IsAlgebraic k (y i)) (R : Finset (Fin m → κ))
    (hR : ∀ z ∈ R, z ≠ y ∧ ∀ i, IsAlgebraic k (z i)) :
    ∃ G : MvPolynomial (Fin m) k, ∀ z ∈ R, aeval z G ≠ aeval y G := by
  classical
  obtain ⟨H, p, hp⟩ := exists_aeval_eq_of_isAlgebraic hy
  -- `H` separates `y` from its conjugates.
  have hconj : ∀ z : Fin m → κ, RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) =
      RingHom.ker (aeval y : MvPolynomial (Fin m) k →ₐ[k] κ) → aeval z H = aeval y H →
        z = y := fun z hzy hH => funext fun i => by
    have hmem : X i - Polynomial.aeval H (p i) ∈
        RingHom.ker (aeval y : MvPolynomial (Fin m) k →ₐ[k] κ) := by
      rw [RingHom.mem_ker, map_sub, aeval_X, ← Polynomial.aeval_algHom_apply, hp i, sub_self]
    rw [← hzy, RingHom.mem_ker, map_sub, aeval_X, ← Polynomial.aeval_algHom_apply, hH, hp i,
      sub_eq_zero] at hmem
    exact hmem
  -- A shift of `H` by a constant does not vanish at `y`.
  obtain ⟨c, hc⟩ : ∃ c : k, aeval y H + algebraMap k κ c ≠ 0 := by
    by_cases h0 : aeval y H = 0
    · exact ⟨1, by rw [h0, map_one, zero_add]; exact one_ne_zero⟩
    · exact ⟨0, by rwa [map_zero, add_zero]⟩
  -- For each point that is not a conjugate, a polynomial vanishing there and equal to `1` at `y`.
  have hb : ∀ z : Fin m → κ, ∃ b : MvPolynomial (Fin m) k, aeval y b = 1 ∧ (z ∈ R →
      RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) ≠
        RingHom.ker (aeval y : MvPolynomial (Fin m) k →ₐ[k] κ) → aeval z b = 0) := fun z => by
    by_cases hz : z ∈ R ∧ RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) ≠
        RingHom.ker (aeval y : MvPolynomial (Fin m) k →ₐ[k] κ)
    · have hcop := (isMaximal_ker_aeval (hR z hz.1).2).coprime_of_ne (isMaximal_ker_aeval hy)
        hz.2
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop
      obtain ⟨a, ha, b, hb, hab⟩ := hcop
      refine ⟨a, ?_, fun _ _ => ha⟩
      rw [RingHom.mem_ker] at hb
      rw [eq_sub_of_add_eq hab, map_sub, map_one, hb, sub_zero]
    · exact ⟨1, map_one _, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
  choose b hb using hb
  set H' := H + C c
  have hH' : ∀ z, aeval z H' = aeval z H + algebraMap k κ c := fun z => by
    rw [map_add, aeval_C]
  have hy1 : aeval y (∏ w ∈ R, b w) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun w _ => (hb w).1
  refine ⟨H' * ∏ w ∈ R, b w, fun z hz => ?_⟩
  rw [map_mul, map_mul, hy1, mul_one, hH' y]
  by_cases hzy : RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) =
      RingHom.ker (aeval y : MvPolynomial (Fin m) k →ₐ[k] κ)
  · have hz1 : aeval z (∏ w ∈ R, b w) = 1 := by
      have hmem : ∏ w ∈ R, b w - 1 ∈ RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] κ) := by
        rw [hzy, RingHom.mem_ker, map_sub, hy1, map_one, sub_self]
      rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
    rw [hz1, mul_one, hH' z]
    exact fun h => (hR z hz).1 (hconj z hzy (add_right_cancel h))
  · rw [map_prod, Finset.prod_eq_zero hz ((hb z).2 hz hzy), mul_zero]
    exact hc.symm

end Separating

section FrobIdeal

/-- The ideal `J = (Y_i^N - Y_i)` of `k[Y_1, …, Y_m]`. Its elements vanish on the points with coordinates in the field of `N` elements. -/
noncomputable def frobIdeal (k : Type*) [Field k] (m N : ℕ) : Ideal (MvPolynomial (Fin m) k) :=
  Ideal.span (Set.range fun i => X i ^ N - X i)

theorem sub_mem_frobIdeal (N : ℕ) (i : Fin m) : (X i ^ N - X i : MvPolynomial (Fin m) k) ∈
    frobIdeal k m N :=
  Ideal.subset_span ⟨i, rfl⟩

/-- An element of `J = (Y_i^N - Y_i)` vanishes at a point `z` with `z_i^N = z_i`. -/
theorem aeval_eq_zero_of_mem_frobIdeal {E : Type*} [CommRing E] [Algebra k E] {N : ℕ}
    {z : Fin m → E} (hz : ∀ i, z i ^ N = z i) {D : MvPolynomial (Fin m) k}
    (hD : D ∈ frobIdeal k m N) : aeval z D = 0 := by
  have hle : frobIdeal k m N ≤ RingHom.ker (aeval z : MvPolynomial (Fin m) k →ₐ[k] E) :=
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun i => by
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, aeval_X, hz, sub_self]
  exact hle hD

/-- If `γ` is transcendental and `c ≠ 0`, the elements `γ^n c` are pairwise different. -/
theorem pow_mul_injective_of_transcendental {E : Type*} [Field E] [Algebra k E] {γ c : E}
    (hγ : Transcendental k γ) (hc : c ≠ 0) : Function.Injective fun n : ℕ => γ ^ n * c := by
  intro a b hab
  have h := mul_right_cancel₀ hc hab
  by_contra hne
  refine hγ ⟨Polynomial.X ^ a - Polynomial.X ^ b, sub_ne_zero.2 fun h' => hne ?_, ?_⟩
  · simpa using congrArg Polynomial.natDegree h'
  · simp [h]

/-- The case of `infinite_image_frobIdeal` with `x_i` transcendental. -/
theorem infinite_image_frobIdeal_aux {N : ℕ} (hN : 2 ≤ N) {x y : Fin m → κ} (hxy : x ≠ y)
    {i : Fin m} (hi : Transcendental k (x i)) :
    ((fun D => aeval x D - aeval y D) '' (frobIdeal k m N : Set (MvPolynomial (Fin m) k))).Infinite
    := by
  set J := frobIdeal k m N
  set E : MvPolynomial (Fin m) k := X i ^ N - X i
  have hE : E ∈ J := sub_mem_frobIdeal N i
  set α := aeval x E
  set β := aeval y E
  have hf : (Polynomial.X ^ N - Polynomial.X : Polynomial k).natDegree = N :=
    FiniteField.X_pow_card_sub_X_natDegree_eq k (by omega)
  have hα : Transcendental k α := by
    have h := hi.aeval (Polynomial.X ^ N - Polynomial.X) (by omega)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.2
        (FiniteField.X_pow_card_sub_X_ne_zero k (by omega))))
    simpa [α, E] using h
  have hval : ∀ D : MvPolynomial (Fin m) k, ∀ g : Polynomial k,
      aeval x (Polynomial.aeval D g) = Polynomial.aeval (aeval x D) g ∧
        aeval y (Polynomial.aeval D g) = Polynomial.aeval (aeval y D) g := fun D g =>
    ⟨(Polynomial.aeval_algHom_apply _ _ _).symm, (Polynomial.aeval_algHom_apply _ _ _).symm⟩
  by_cases hαβ : α = β
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
    have hα0 : α ≠ 0 := fun h => hα (h ▸ isAlgebraic_zero)
    refine Set.infinite_of_injective_forall_mem (pow_mul_injective_of_transcendental hα
      (mul_ne_zero hα0 (sub_ne_zero.2 hj))) fun n =>
        ⟨E ^ n * (E * X j), J.mul_mem_left _ (J.mul_mem_right _ hE), ?_⟩
    simp only [map_mul, map_pow, aeval_X]
    change α ^ n * (α * x j) - β ^ n * (β * y j) = _
    rw [← hαβ]
    ring
  by_cases hinj : Function.Injective fun n : ℕ => α ^ (n + 1) - β ^ (n + 1)
  · exact Set.infinite_of_injective_forall_mem hinj fun n =>
      ⟨E ^ (n + 1), Ideal.pow_mem_of_mem J hE _ n.succ_pos, by simp only [map_pow]; rfl⟩
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hinj
  obtain ⟨a, b, hab, hlt⟩ : ∃ a b : ℕ,
      α ^ (a + 1) - β ^ (a + 1) = α ^ (b + 1) - β ^ (b + 1) ∧ b < a := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨b, a, hab.symm, h⟩
    · exact ⟨a, b, hab, h⟩
  set g : Polynomial k := Polynomial.X ^ (a + 1) - Polynomial.X ^ (b + 1)
  have hg : g.natDegree = a + 1 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hlt]
  have hgα : Polynomial.aeval α g = Polynomial.aeval β g := by
    simp only [g, map_sub, map_pow, Polynomial.aeval_X]
    linear_combination hab
  have hγ : Transcendental k (Polynomial.aeval α g) := hα.aeval g (by omega)
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.2
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))))
  refine Set.infinite_of_injective_forall_mem
    (pow_mul_injective_of_transcendental hγ (sub_ne_zero.2 hαβ)) fun e =>
      ⟨Polynomial.aeval E g ^ e * E, J.mul_mem_left _ hE, ?_⟩
  simp only [map_mul, map_pow, (hval E g).1, (hval E g).2]
  change Polynomial.aeval α g ^ e * α - Polynomial.aeval β g ^ e * β = _
  rw [← hgα]
  ring

/-- **Infinitely many values on the ideal `J`.** Let `N ≥ 2`, `J = (Y_i^N - Y_i)` and `x ≠ y` in `κ^m` with `x_i` or `y_i` transcendental over `k`. Then the values `D(x) - D(y)` with `D ∈ J` form an infinite set. -/
theorem infinite_image_frobIdeal {N : ℕ} (hN : 2 ≤ N) {x y : Fin m → κ} (hxy : x ≠ y)
    {i : Fin m} (hi : Transcendental k (x i) ∨ Transcendental k (y i)) :
    ((fun D => aeval x D - aeval y D) '' (frobIdeal k m N : Set (MvPolynomial (Fin m) k))).Infinite
    := by
  rcases hi with hi | hi
  · exact infinite_image_frobIdeal_aux hN hxy hi
  · have h := (infinite_image_frobIdeal_aux hN hxy.symm hi).image neg_injective.injOn
    rw [Set.image_image] at h
    simpa only [neg_sub] using h

end FrobIdeal

end Singularity.Monomialization
