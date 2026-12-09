/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricAffine
import Singularity.Scheme.AffineDimension
import Singularity.Algebra.Normalization

/-!
# Proposition 6.4.4(3): affine toric varieties are normal of dimension `r`

Proposition 6.4.4(3) of Volume 10 of the handbook. Let `σ` be a cone (`Singularity.Toric.IsToricCone`) and `A` a ring. If `A` is a normal domain, then `A[S_σ]` is a normal domain (`Singularity.Toric.isIntegrallyClosed_monoid`), Noetherian if `A` is (`Singularity.Toric.isNoetherianRing_monoid`). Over a field `k`, `U_σ = Spec k[S_σ]` is a normal affine variety (`Singularity.Toric.isIntegrallyClosed_toricRing`) of dimension `r` (`Singularity.Toric.ringKrullDim_toricRing`).

## The proof

The book writes `S_σ` as the intersection of the half spaces `S_i = {m : m(v_i) ≥ 0}` over the ray generators `v_i`, and uses that `A[S_i] ≅ A[x_1, x_2^{±1}, ..., x_r^{±1}]` is normal. We use the same intersection, but replace the normality of `A[S_i]` inside `A[M]` by a degree argument that needs no basis through `v_i`.

* A weight `w : G → ℤ` on the exponents. Let `x ∈ A[G]` be a root of a monic polynomial whose coefficients only involve exponents of weight `≥ 0`, with `A[G]` a domain. Then every exponent of `x` has weight `≥ 0` (`Singularity.Toric.mem_supported_of_eval_eq_zero`). Otherwise let `d < 0` be the least weight of an exponent of `x`, and `x_0` the part of `x` of weight `d`. In `x^n + c_{n-1}x^{n-1} + ... + c_0`, the part `x_0^n ≠ 0` has weight `nd`, and all the other terms have weight `> nd`. So the sum is not `0`.
* `A[M]` is integrally closed: it is the localization of `A[S_{σ_0}] ≅ A[x_1, ..., x_r]`, `σ_0` the positive orthant, at a character in the interior of `σ_0^∨` (`Singularity.Toric.isLocalization_monoidIncl`, the part 1 step over `A`).
* `A[S_σ]`. An element of the fraction field integral over `A[S_σ]` is integral over its localization `A[M]`, so it lies in `A[M]`. Applying the weight argument to the weights `m ↦ m(v)`, `v` a generator of `σ`, shows that its exponents lie in `S_σ`.

For the dimension, `k[S_σ]`, `k[M]` and `k[S_{σ_0}] ≅ k[x_1, ..., x_r]` have the same transcendence degree, as `k[M]` is a localization of both; a finitely generated domain has dimension equal to its transcendence degree (`Singularity.exists_ringKrullDim_eq_and_trdeg_eq`, [Har, Chapter I, Theorem 1.8A]).
-/

open scoped Matrix NNReal

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

section Weight

variable {A G : Type*} [CommRing A] [AddCommMonoid G]

/-- If `f` is supported on `s`, `g` on `t`, and `s + t ⊆ u`, then `f g` is supported on `u`. -/
theorem mul_mem_supported {s t u : Set G} (h : ∀ a ∈ s, ∀ b ∈ t, a + b ∈ u)
    {f g : AddMonoidAlgebra A G} (hf : f ∈ AddMonoidAlgebra.supported A A s)
    (hg : g ∈ AddMonoidAlgebra.supported A A t) : f * g ∈ AddMonoidAlgebra.supported A A u := by
  classical
  rw [AddMonoidAlgebra.mem_supported] at hf hg ⊢
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hm)
  exact h a (hf ha) b (hg hb)

variable (w : G →+ ℤ)

/-- If every exponent of `f` has weight `≥ c`, every exponent of `f^n` has weight `≥ n c`. -/
theorem pow_mem_supported_le_weight {c : ℤ} {f : AddMonoidAlgebra A G}
    (hf : f ∈ AddMonoidAlgebra.supported A A {g | c ≤ w g}) (n : ℕ) :
    f ^ n ∈ AddMonoidAlgebra.supported A A {g | n * c ≤ w g} := by
  induction n with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.mem_supported]
    intro m hm
    rw [Finset.mem_zero.1 (AddMonoidAlgebra.support_coeff_one_subset hm)]
    simp
  | succ n ih =>
    rw [pow_succ]
    refine mul_mem_supported (fun a ha b hb => ?_) ih hf
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    push_cast
    linarith

/-- If every exponent of `f` has weight `≤ c`, every exponent of `f^n` has weight `≤ n c`. -/
theorem pow_mem_supported_weight_le {c : ℤ} {f : AddMonoidAlgebra A G}
    (hf : f ∈ AddMonoidAlgebra.supported A A {g | w g ≤ c}) (n : ℕ) :
    f ^ n ∈ AddMonoidAlgebra.supported A A {g | w g ≤ n * c} := by
  induction n with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.mem_supported]
    intro m hm
    rw [Finset.mem_zero.1 (AddMonoidAlgebra.support_coeff_one_subset hm)]
    simp
  | succ n ih =>
    rw [pow_succ]
    refine mul_mem_supported (fun a ha b hb => ?_) ih hf
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    push_cast
    linarith

/-- **The weight argument behind Proposition 6.4.4(3).** Let `w` be a weight on `G` with `A[G]` a domain, and let `x ∈ A[G]` be a root of a monic polynomial whose coefficients only have exponents of weight `≥ 0`. Then every exponent of `x` has weight `≥ 0`. Otherwise let `d < 0` be the least weight of an exponent of `x` and `x_0` the part of `x` of weight `d`. Then `x^n = x_0^n + (x - x_0) ∑ x^i x_0^{n-1-i}`, and in `p(x)` the term `x_0^n ≠ 0` has weight `nd`, while the rest has weight `> nd`. -/
theorem mem_supported_of_eval_eq_zero [NoZeroDivisors (AddMonoidAlgebra A G)]
    {p : Polynomial (AddMonoidAlgebra A G)} (hp : p.Monic)
    (hc : ∀ i, p.coeff i ∈ AddMonoidAlgebra.supported A A {g | 0 ≤ w g})
    {x : AddMonoidAlgebra A G} (hx : p.eval x = 0) :
    x ∈ AddMonoidAlgebra.supported A A {g | 0 ≤ w g} := by
  classical
  by_contra hneg
  rw [AddMonoidAlgebra.mem_supported] at hneg
  obtain ⟨g₀, hg₀, hg₀w⟩ := Set.not_subset.1 hneg
  simp only [Set.mem_ofPred_eq, not_le, Finset.mem_coe] at hg₀ hg₀w
  have hne : (x.coeff.support.image w).Nonempty := ⟨_, Finset.mem_image_of_mem w hg₀⟩
  set d := (x.coeff.support.image w).min' hne with hd_def
  have hdle : ∀ g ∈ x.coeff.support, d ≤ w g := fun g hg =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem w hg)
  have hd : d < 0 := lt_of_le_of_lt (hdle g₀ hg₀) hg₀w
  obtain ⟨g₁, hg₁, hg₁w⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  set x₀ : AddMonoidAlgebra A G := AddMonoidAlgebra.ofCoeff (x.coeff.filter fun g => w g = d)
  set x₁ : AddMonoidAlgebra A G := AddMonoidAlgebra.ofCoeff (x.coeff.filter fun g => ¬w g = d)
  have hx01 : x - x₀ = x₁ := by
    rw [sub_eq_iff_eq_add', ← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_add]
    exact (Finsupp.filter_add_filter_not _ _).symm
  have hxs : x ∈ AddMonoidAlgebra.supported A A {g | d ≤ w g} :=
    AddMonoidAlgebra.mem_supported.2 fun g hg => hdle g hg
  have hx₀ : x₀ ∈ AddMonoidAlgebra.supported A A {g | d ≤ w g} := by
    rw [AddMonoidAlgebra.mem_supported]
    intro g hg
    simp only [x₀, Finset.mem_coe, Finsupp.support_filter,
      Finset.mem_filter] at hg
    exact hdle g hg.1
  have hx₀' : x₀ ∈ AddMonoidAlgebra.supported A A {g | w g ≤ d} := by
    rw [AddMonoidAlgebra.mem_supported]
    intro g hg
    simp only [x₀, Finset.mem_coe, Finsupp.support_filter,
      Finset.mem_filter] at hg
    exact hg.2.le
  have hx₁ : x₁ ∈ AddMonoidAlgebra.supported A A {g | d + 1 ≤ w g} := by
    rw [AddMonoidAlgebra.mem_supported]
    intro g hg
    simp only [x₁, Finset.mem_coe, Finsupp.support_filter,
      Finset.mem_filter] at hg
    have := hdle g hg.1
    change d + 1 ≤ w g
    omega
  have hx₀0 : x₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun y : AddMonoidAlgebra A G => y.coeff g₁) h0
    simp only [x₀, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.filter_apply] at h
    exact (Finsupp.mem_support_iff.1 hg₁) (by simpa [show w g₁ = d from hg₁w] using h)
  set n := p.natDegree
  set z : AddMonoidAlgebra A G := (∑ i ∈ Finset.range n, x ^ i * x₀ ^ (n - 1 - i)) * x₁ +
    ∑ i ∈ Finset.range n, p.coeff i * x ^ i with hz
  have heval : p.eval x = x₀ ^ n + z := by
    have h1 := geom_sum₂_mul x x₀ n
    rw [hx01] at h1
    rw [hp.as_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, hz]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h1]
    ring
  have hzmem : z ∈ AddMonoidAlgebra.supported A A {g | n * d + 1 ≤ w g} := by
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i hi => ?_)
    · refine mul_mem_supported (s := {g | n * d - d ≤ w g}) (t := {g | d + 1 ≤ w g})
        (fun a ha b hb => ?_) (Submodule.sum_mem _ fun i hi => ?_) hx₁
      · simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        linarith
      · have hi' := Finset.mem_range.1 hi
        refine mul_mem_supported (fun a ha b hb => ?_) (pow_mem_supported_le_weight w hxs i)
          (pow_mem_supported_le_weight w hx₀ (n - 1 - i))
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        have e : ((n - 1 - i : ℕ) : ℤ) = n - 1 - i := by omega
        rw [e] at hb
        nlinarith
    · have hi' := Finset.mem_range.1 hi
      refine mul_mem_supported (fun a ha b hb => ?_) (hc i) (pow_mem_supported_le_weight w hxs i)
      simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
      have h1 : (1 : ℤ) ≤ n - i := by omega
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℤ) ≤ -1 - d)]
  have hpow := pow_mem_supported_weight_le w hx₀' n
  have hpow0 : (x₀ ^ n).coeff ≠ 0 := by
    rw [Ne, AddMonoidAlgebra.coeff_eq_zero]
    exact pow_ne_zero n hx₀0
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.2 hpow0
  have hgz : z.coeff g = 0 := by
    refine (AddMonoidAlgebra.mem_supported'.1 hzmem) g ?_
    have := hpow hg
    simp only [Set.mem_ofPred_eq] at this ⊢
    omega
  have h := congrArg (fun y : AddMonoidAlgebra A G => y.coeff g) (heval.symm.trans hx)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hgz, add_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  exact Finsupp.mem_support_iff.1 hg h

end Weight

section Normal

variable (A : Type*) [CommRing A]

/-- The inclusion `A[S_σ] → A[M]`. -/
noncomputable abbrev monoidIncl (σ : PointedCone ℝ (Fin r → ℝ)) :
    AddMonoidAlgebra A (monoid σ) →+* AddMonoidAlgebra A (Fin r → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom A (monoid σ).subtype

/-- The image of `A[S_σ] → A[M]` consists of elements with exponents in `S_σ`. -/
theorem monoidIncl_mem_supported (σ : PointedCone ℝ (Fin r → ℝ))
    (f : AddMonoidAlgebra A (monoid σ)) :
    monoidIncl A σ f ∈ AddMonoidAlgebra.supported A A (monoid σ : Set (Fin r → ℤ)) := by
  classical
  intro m hm
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, Finset.mem_coe] at hm
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
  exact a.2

/-- An element of `A[M]` with exponents in `S_σ` comes from `A[S_σ]`. -/
theorem exists_monoidIncl_eq {σ : PointedCone ℝ (Fin r → ℝ)} {y : AddMonoidAlgebra A (Fin r → ℤ)}
    (hy : y ∈ AddMonoidAlgebra.supported A A (monoid σ : Set (Fin r → ℤ))) :
    ∃ f, monoidIncl A σ f = y := by
  have hy' : (y.coeff.support : Set (Fin r → ℤ)) ⊆ Set.range (monoid σ).subtype := by
    rw [AddSubmonoid.coe_subtype, Subtype.range_coe_subtype]
    exact hy
  exact ⟨_, AddMonoidAlgebra.mapDomain_comapDomain hy' Subtype.val_injective⟩

variable {A}

/-- A character `χ^m` is nonzero in `A[S_σ]` for `A` nontrivial. -/
theorem single_ne_zero_monoid [Nontrivial A] {σ : PointedCone ℝ (Fin r → ℝ)} (m : monoid σ) :
    AddMonoidAlgebra.single m (1 : A) ≠ 0 := by
  rw [Ne, AddMonoidAlgebra.single_eq_zero]
  exact one_ne_zero

/-- **Proposition 6.4.4(1)** over a ring `A`: for `m_0` in the interior of `⟨s⟩^∨`, `A[M]` is the localization of `A[S_σ]` at `χ^{m_0}`. -/
theorem isLocalization_monoidIncl {s : Finset (Fin r → ℤ)} {m₀ : Fin r → ℤ}
    (hm₀ : toReal m₀ ∈ interior (dual (cone s) : Set (Fin r → ℝ))) :
    letI := (monoidIncl A (cone s)).toAlgebra
    IsLocalization.Away
      (AddMonoidAlgebra.single (⟨m₀, mem_monoid_of_mem_interior hm₀⟩ : monoid (cone s)) (1 : A))
      (AddMonoidAlgebra A (Fin r → ℤ)) := by
  let := (monoidIncl A (cone s)).toAlgebra
  have halg : ∀ f, algebraMap (AddMonoidAlgebra A (monoid (cone s)))
      (AddMonoidAlgebra A (Fin r → ℤ)) f = monoidIncl A (cone s) f := fun _ => rfl
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-m₀) 1, ?_⟩)
    rw [halg, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
    simp
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨⟨0, 1⟩, by simp⟩
    | add f g hf hg =>
      obtain ⟨⟨a, b⟩, hab⟩ := hf
      obtain ⟨⟨c, d⟩, hcd⟩ := hg
      refine ⟨⟨a * d + c * b, b * d⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_add, map_mul] at hab hcd ⊢
      rw [← hab, ← hcd]
      ring
    | single x c =>
      obtain ⟨N, hN⟩ := exists_nsmul_add_mem_monoid hm₀ x
      refine ⟨⟨AddMonoidAlgebra.single ⟨_, hN⟩ c, ⟨_, N, rfl⟩⟩, ?_⟩
      simp only [halg, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddSubmonoid.coe_subtype]
      congr 1
      simp [add_comm]
  · simp only [OneMemClass.coe_one, one_mul]
    exact AddMonoidAlgebra.mapDomain_injective Subtype.val_injective hxy

/-- `S_σ ⊆ ℤ^r` has unique sums, so `A[S_σ]` is a domain for a domain `A`. -/
theorem uniqueSums_monoid (σ : PointedCone ℝ (Fin r → ℝ)) : UniqueSums (monoid σ) :=
  UniqueSums.of_injective_addHom (monoid σ).subtype.toAddHom (fun _ _ h => Subtype.ext h)
    inferInstance

/-- The positive orthant `σ_0 = ⟨e_1, ..., e_r⟩` is a cone. -/
theorem isToricCone_orthant :
    IsToricCone (cone (Finset.univ.image (basisVec (r := r)))) := by
  refine ⟨⟨_, rfl⟩, fun u hu hnu => funext fun i => ?_⟩
  have h1 := ((mem_cone_basisVec_iff _ u).1 hu i).1
  have h2 := ((mem_cone_basisVec_iff _ (-u)).1 hnu i).1
  simp only [Pi.neg_apply, Left.nonneg_neg_iff] at h2
  exact le_antisymm h2 h1

variable (A)

/-- `A[S_{σ_0}] ≅ A[x_1, ..., x_r]` for the positive orthant `σ_0`. -/
noncomputable def orthantAlgEquiv :
    AddMonoidAlgebra A (monoid (cone (Finset.univ.image (basisVec (r := r))))) ≃ₐ[A]
      MvPolynomial (Fin r) A :=
  AddMonoidAlgebra.domCongr A A
    (((AddEquiv.addSubmonoidCongr ((monoid_cone_basisVec Finset.univ).trans
      (AddSubmonoid.ext fun _ => ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩ :
        coordMonoid Finset.univ = orthantMonoid r))).trans (orthantMonoidEquiv r)).trans
      Finsupp.addEquivFunOnFinite.symm)

/-- `A[M] = A[x_1^{±1}, ..., x_r^{±1}]` is integrally closed for `A` an integrally closed domain: it is a localization of `A[x_1, ..., x_r]`. -/
theorem isIntegrallyClosed_torus [IsDomain A] [IsIntegrallyClosed A] :
    IsIntegrallyClosed (AddMonoidAlgebra A (Fin r → ℤ)) := by
  set s := Finset.univ.image (basisVec (r := r))
  obtain ⟨m₀, hm₀⟩ := exists_mem_interior_dual (isToricCone_orthant (r := r))
  have := uniqueSums_monoid (cone s)
  have : IsIntegrallyClosed (AddMonoidAlgebra A (monoid (cone s))) :=
    have := Singularity.Algebra.isIntegrallyClosed_mvPolynomial A (Fin r)
    IsIntegrallyClosed.of_equiv (orthantAlgEquiv A).symm.toRingEquiv
  let := (monoidIncl A (cone s)).toAlgebra
  have := isLocalization_monoidIncl (A := A) hm₀
  exact isIntegrallyClosed_of_isLocalization (AddMonoidAlgebra A (Fin r → ℤ))
    (Submonoid.powers (AddMonoidAlgebra.single
      (⟨m₀, mem_monoid_of_mem_interior hm₀⟩ : monoid (cone s)) (1 : A)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (single_ne_zero_monoid _))

/-- Integral elements of `A[M]` over `A[S_σ]`, for `σ = ⟨s⟩` and `A` a domain, come from `A[S_σ]`: apply the weight argument to the weights `m ↦ m(v)`, `v ∈ s`. -/
theorem exists_monoidIncl_eq_of_isIntegralElem [IsDomain A] {s : Finset (Fin r → ℤ)}
    {y : AddMonoidAlgebra A (Fin r → ℤ)} (hy : (monoidIncl A (cone s)).IsIntegralElem y) :
    ∃ f, monoidIncl A (cone s) f = y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine exists_monoidIncl_eq A fun m hm => mem_monoid_cone_iff.2 fun v hv => ?_
  let w : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun m => m ⬝ᵥ v
      map_zero' := zero_dotProduct v
      map_add' := fun a b => add_dotProduct a b v }
  have h := mem_supported_of_eval_eq_zero w (hp.map (monoidIncl A (cone s)))
    (fun i => ?_) (x := y) (by rw [Polynomial.eval_map]; exact hpy)
  · exact h hm
  · rw [Polynomial.coeff_map]
    intro m hm
    exact mem_monoid_cone_iff.1 (monoidIncl_mem_supported A _ _ hm) v hv

/-- **Proposition 6.4.4(3)**: for a cone `σ` and an integrally closed domain `A`, the ring `A[S_σ]` is integrally closed. -/
theorem isIntegrallyClosed_monoid [IsDomain A] [IsIntegrallyClosed A]
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) :
    IsIntegrallyClosed (AddMonoidAlgebra A (monoid σ)) := by
  obtain ⟨m₀, hm₀⟩ := exists_mem_interior_dual hσ
  obtain ⟨⟨s, rfl⟩, -⟩ := hσ
  set R := AddMonoidAlgebra A (monoid (cone s))
  set B := AddMonoidAlgebra A (Fin r → ℤ)
  have := uniqueSums_monoid (cone s)
  have := isIntegrallyClosed_torus A (r := r)
  let := (monoidIncl A (cone s)).toAlgebra
  have hloc := isLocalization_monoidIncl (A := A) hm₀
  set M := Submonoid.powers
    (AddMonoidAlgebra.single (⟨m₀, mem_monoid_of_mem_interior hm₀⟩ : monoid (cone s)) (1 : A))
  have hM : M ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (single_ne_zero_monoid _)
  let K := FractionRing R
  let := (IsLocalization.map (M := M) (S := B) K (T := nonZeroDivisors R) (RingHom.id R) hM :
    B →+* K).toAlgebra
  have : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact (IsLocalization.map_eq (T := nonZeroDivisors R) (g := RingHom.id R) hM a).symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M B K
  refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := B))
  have hy : IsIntegral R y :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R B K) (IsFractionRing.injective B K)).1 hx
  obtain ⟨f, rfl⟩ := exists_monoidIncl_eq_of_isIntegralElem A hy
  exact ⟨f, IsScalarTower.algebraMap_apply R B K f⟩

/-- **Proposition 6.4.4(3)**: for `σ` rational polyhedral and `A` Noetherian, `A[S_σ]` is Noetherian, by Gordan's lemma. -/
theorem isNoetherianRing_monoid [IsNoetherianRing A] {σ : PointedCone ℝ (Fin r → ℝ)}
    (hσ : IsRationalPolyhedral σ) : IsNoetherianRing (AddMonoidAlgebra A (monoid σ)) := by
  obtain ⟨s, rfl⟩ := hσ
  have : AddMonoid.FG (monoid (cone s)) := fg_monoid s
  exact Algebra.FiniteType.isNoetherianRing A _

variable (k : Type u) [Field k]

/-- **Proposition 6.4.4(3)** over a field `k`: for a cone `σ`, `k[S_σ]` is integrally closed, so `U_σ` is a normal affine variety. -/
theorem isIntegrallyClosed_toricRing {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) :
    IsIntegrallyClosed (toricRing k σ) :=
  isIntegrallyClosed_monoid k hσ

/-- For `R → B` injective and `B` algebraic over `R`, both domains over `k`, `trdeg_k R = trdeg_k B`. -/
theorem trdeg_eq_of_isLocalization {R B : Type u} [CommRing R] [IsDomain R] [CommRing B]
    [IsDomain B] [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    (M : Submonoid R) (hM : M ≤ nonZeroDivisors R) [IsLocalization M B] :
    Algebra.trdeg k R = Algebra.trdeg k B := by
  have : FaithfulSMul R B :=
    (faithfulSMul_iff_algebraMap_injective R B).mpr (IsLocalization.injective B hM)
  have : Algebra.IsAlgebraic R B := IsLocalization.isAlgebraic B M
  have h := lift_trdeg_add_eq k R B
  rw [trdeg_eq_zero (R := R) (A := B), Cardinal.lift_zero, add_zero,
    Cardinal.lift_inj] at h
  exact h

/-- For a cone `σ = ⟨s⟩`, `k[S_σ]` and `k[M]` have the same transcendence degree over `k`, as `k[M]` is a localization of `k[S_σ]`. -/
theorem trdeg_toricRing_eq {s : Finset (Fin r → ℤ)} (hs : IsToricCone (cone s)) :
    Algebra.trdeg k (toricRing k (cone s)) = Algebra.trdeg k (AddMonoidAlgebra k (Fin r → ℤ)) := by
  obtain ⟨m₀, hm₀⟩ := exists_mem_interior_dual hs
  let := (monoidIncl k (cone s)).toAlgebra
  have : IsScalarTower k (toricRing k (cone s)) (AddMonoidAlgebra k (Fin r → ℤ)) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change AddMonoidAlgebra.single 0 c =
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c)
      rw [AddMonoidAlgebra.mapDomain_single]
      rfl
  have := isLocalization_monoidIncl (A := k) hm₀
  exact trdeg_eq_of_isLocalization k (Submonoid.powers (AddMonoidAlgebra.single
      (⟨m₀, mem_monoid_of_mem_interior hm₀⟩ : monoid (cone s)) (1 : k)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (single_ne_zero_monoid _))

/-- **Proposition 6.4.4(3)** over a field `k`: for a cone `σ`, `U_σ` has dimension `r`. The rings `k[S_σ]` and `k[S_{σ_0}] ≅ k[x_1, ..., x_r]` have the transcendence degree of their common localization `k[M]`, and a finitely generated domain has dimension equal to its transcendence degree. -/
theorem ringKrullDim_toricRing {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) :
    ringKrullDim (toricRing k σ) = r := by
  obtain ⟨⟨s, rfl⟩, hline⟩ := hσ
  set s₀ := Finset.univ.image (basisVec (r := r))
  have : AddMonoid.FG (monoid (cone s)) := fg_monoid s
  have : AddMonoid.FG (monoid (cone s₀)) := fg_monoid s₀
  obtain ⟨n, hn1, hn2⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (toricRing k (cone s))
  obtain ⟨n₀, h01, h02⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (toricRing k (cone s₀))
  have hdim₀ : ringKrullDim (toricRing k (cone s₀)) = r := by
    rw [ringKrullDim_eq_of_ringEquiv (orthantAlgEquiv k).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  have htr := (trdeg_toricRing_eq k ⟨⟨s, rfl⟩, hline⟩).trans
    (trdeg_toricRing_eq k isToricCone_orthant).symm
  rw [hn2, h02, Nat.cast_inj] at htr
  rw [hn1, htr, ← h01, hdim₀]

end Normal

end Toric

end Singularity
