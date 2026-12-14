/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ProjSmooth
import Singularity.Scheme.Projective

/-!
# The projective closure of an affine variety

Let `A` be a domain of finite type over a field `k`. This file embeds `Spec A` as a dense open
subscheme of an integral scheme `X` that is `Proj` over `k` (`Singularity.IsProjOver`), the closure
of `Spec A` in a projective space. The proof of Corollary 25.1.2(a) of Volume 10 of the handbook
takes this closure of an affine model of a function field.

Write `A = k[a_1, ..., a_m]` and send `X_0` to `T` and `X_i` to `a_i T` in `A[T]`. The kernel `I`
of this map `k[X_0, ..., X_m] → A[T]` is a homogeneous prime ideal, and `X = Proj (k[X] ⧸ I)`.

* `I` is homogeneous since a homogeneous polynomial `p` of degree `d` goes to `p(1, a) T^d`
  (`Singularity.homogenizeMap_of_isHomogeneous`), so the components of an element of `I` lie in
  `I` (`Singularity.isHomogeneous_ker_homogenizeMap`).
* `k[X] ⧸ I` is a subring of `A[T]`, a domain. The zero ideal is then a point of `Proj` whose
  closure is everything, so `X` is integral (`Singularity.isIntegral_proj`).
* On the chart `X_0 ≠ 0` the ring is `k[X_1, ..., X_m] ⧸ I'` with `I'` the dehomogenization of
  `I` (`Singularity.projDehomogenizeEquiv`). It is the kernel of `X_i ↦ a_i`, since the
  dehomogenization of `I` lies in it and each `q` with `q(1, a) = 0` is the dehomogenization of
  `∑_d X_0^{N - d} q_d ∈ I`, where `q_d` are the components of `q` and `N` is its degree
  (`Singularity.exists_mem_ker_homogenizeMap`). So the chart is `Spec A`.

## Main results

* `Singularity.isIntegral_proj`: `Proj` of a graded domain with a nonzero element of positive
  degree is integral.
* `Singularity.exists_isProjOver_isOpenImmersion`: the projective closure of `Spec A`.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

section GradedDomain

variable {R B : Type u} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]
  (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜]

/-- The zero ideal of a graded domain with a nonzero element `f` of positive degree, as a point of
`Proj`. -/
def projBotPoint {f : B} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hf0 : f ≠ 0) :
    ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    infer_instance
  not_irrelevant_le h := by
    have : f ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf)
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact hf0 this

/-- `Proj` of a graded domain with a nonzero element of positive degree is irreducible: the
closure of the point `projBotPoint` is everything. -/
theorem irreducibleSpace_proj {f : B} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hf0 : f ≠ 0) :
    IrreducibleSpace (Proj 𝒜) := by
  have h : closure {projBotPoint 𝒜 hf hd hf0} = (Set.univ : Set (ProjectiveSpectrum 𝒜)) :=
    Set.eq_univ_of_forall fun x => (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ x).1
      (show (⊥ : HomogeneousIdeal 𝒜) ≤ x.asHomogeneousIdeal from bot_le)
  have : IrreducibleSpace (ProjectiveSpectrum 𝒜) :=
    (irreducibleSpace_def _).2 (by rw [Set.top_eq_univ, ← h]; exact isIrreducible_singleton.closure)
  exact this

/-- `Proj` of a graded domain is reduced: its stalks embed in localizations of the domain. -/
theorem isReduced_proj : IsReduced (Proj 𝒜) := by
  have (x : Proj 𝒜) : _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) := by
    have _ := ProjectiveSpectrum.isPrime (𝒜 := 𝒜) x
    exact isReduced_of_injective
      ((algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
        (Localization.AtPrime x.asHomogeneousIdeal.toIdeal)).comp
          (Proj.stalkIso' 𝒜 x).toRingHom)
      ((HomogeneousLocalization.val_injective _).comp (Proj.stalkIso' 𝒜 x).injective)
  exact isReduced_of_isReduced_stalk _

/-- **`Proj` of a graded domain is integral** if the domain has a nonzero element of positive
degree. -/
theorem isIntegral_proj {f : B} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hf0 : f ≠ 0) :
    IsIntegral (Proj 𝒜) := by
  have := irreducibleSpace_proj 𝒜 hf hd hf0
  have := isReduced_proj 𝒜
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end GradedDomain

section Closure

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {m : ℕ}

/-- The point `(1, a_1, ..., a_m)`: the value `1` at `none` and `a_i` at `some i`. -/
def homogenizingPoint (a : Fin m → A) : Option (Fin m) → A :=
  fun j => j.elim 1 a

/-- The map `k[X_j : j ∈ Option (Fin m)] → A[T]` sending `X_none` to `T` and `X_(some i)` to
`a_i T`. -/
noncomputable def homogenizeMap (a : Fin m → A) :
    MvPolynomial (Option (Fin m)) k →+* Polynomial A :=
  eval₂Hom (Polynomial.C.comp (algebraMap k A))
    fun j => Polynomial.X * Polynomial.C (homogenizingPoint a j)

/-- A homogeneous polynomial `p` of degree `d` goes to `p(1, a) T^d`. -/
theorem homogenizeMap_of_isHomogeneous (a : Fin m → A) {p : MvPolynomial (Option (Fin m)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) :
    homogenizeMap a p = Polynomial.C (aeval (homogenizingPoint a) p) * Polynomial.X ^ d := by
  rw [homogenizeMap, coe_eval₂Hom, mul_comm]
  refine (eval₂_mul_of_isHomogeneous hp _ (fun j => Polynomial.C (homogenizingPoint a j))
    Polynomial.X).trans ?_
  rw [aeval_def, eval₂_comp_left]
  rfl

/-- At `T = 1` the map is the evaluation at `(1, a)`. -/
theorem eval_one_homogenizeMap (a : Fin m → A) (p : MvPolynomial (Option (Fin m)) k) :
    (homogenizeMap a p).eval 1 = aeval (homogenizingPoint a) p := by
  rw [homogenizeMap, coe_eval₂Hom, ← Polynomial.coe_evalRingHom, eval₂_comp_left, aeval_def]
  congr 1
  · ext r
    simp
  · funext j
    simp

/-- The kernel of `homogenizeMap` is a homogeneous ideal. -/
theorem isHomogeneous_ker_homogenizeMap (a : Fin m → A) :
    (RingHom.ker (homogenizeMap (k := k) a)).IsHomogeneous
      (homogeneousSubmodule (Option (Fin m)) k) := by
  intro d p hp
  change (decomposition.decompose' p d : MvPolynomial (Option (Fin m)) k) ∈ _
  rw [decomposition.decompose'_apply, RingHom.mem_ker,
    homogenizeMap_of_isHomogeneous a (homogeneousComponent_isHomogeneous d p)]
  have h : (homogenizeMap a p).coeff d = 0 := by
    rw [RingHom.mem_ker.1 hp, Polynomial.coeff_zero]
  rw [← sum_homogeneousComponent p, map_sum, Polynomial.finsetSum_coeff] at h
  simp only [homogenizeMap_of_isHomogeneous a (homogeneousComponent_isHomogeneous _ p),
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range] at h
  by_cases hd : d < p.totalDegree + 1
  · simp only [hd, ↓reduceIte] at h
    rw [h, map_zero, zero_mul]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero, map_zero, zero_mul]

/-- **Homogenization.** If `q(1, a) = 0`, then `q` is the dehomogenization at `X_none` of an
element of the kernel of `homogenizeMap`, namely `∑_d X_none^{N - d} q_d` with `q_d` the
components of `q` and `N` its total degree. -/
theorem exists_mem_ker_homogenizeMap (a : Fin m → A) (q : MvPolynomial (Option (Fin m)) k)
    (hq : aeval (homogenizingPoint a) q = 0) :
    ∃ p ∈ RingHom.ker (homogenizeMap a),
      projDehomogenize none p = projDehomogenize (R := k) none q := by
  refine ⟨∑ d ∈ Finset.range (q.totalDegree + 1),
    X none ^ (q.totalDegree - d) * homogeneousComponent d q, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_sum]
    have h (d : ℕ) (hd : d ∈ Finset.range (q.totalDegree + 1)) :
        homogenizeMap a (X none ^ (q.totalDegree - d) * homogeneousComponent d q) =
          Polynomial.C (aeval (homogenizingPoint a) (homogeneousComponent d q)) *
            Polynomial.X ^ q.totalDegree := by
      rw [map_mul, map_pow, homogenizeMap_of_isHomogeneous a
        (homogeneousComponent_isHomogeneous d q)]
      have hX : homogenizeMap (k := k) a (X none) = Polynomial.X := by
        simp [homogenizeMap, homogenizingPoint]
      rw [hX, mul_left_comm, ← pow_add, Nat.sub_add_cancel (by simp at hd; omega)]
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← map_sum, ← map_sum,
      sum_homogeneousComponent, hq, map_zero, zero_mul]
  · rw [map_sum]
    conv_rhs => rw [← sum_homogeneousComponent q, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_pow, projDehomogenize_X_self, one_pow, one_mul]

variable (k)

/-- **The projective closure of an affine variety.** Let `A` be a domain of finite type over `k`.
Then there is an integral scheme `X`, `Proj` over `k`, with an open immersion `Spec A ⟶ X` over
`k` whose range is dense. -/
theorem exists_isProjOver_isOpenImmersion (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (.of k)) (j : Spec (.of A) ⟶ X), IsProjOver g ∧
      IsIntegral X ∧ IsOpenImmersion j ∧ Dense (Set.range j) ∧
        j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  classical
  obtain ⟨m, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹_›
  let a : Fin m → A := fun i => φ (X i)
  let I : HomogeneousIdeal (homogeneousSubmodule (Option (Fin m)) k) :=
    ⟨RingHom.ker (homogenizeMap a), isHomogeneous_ker_homogenizeMap a⟩
  let 𝒜 := quotientGrading (homogeneousSubmodule (Option (Fin m)) k) I
  let _ : GradedAlgebra 𝒜 := quotientGrading.gradedAlgebra _ I
  have : I.toIdeal.IsPrime := RingHom.ker_isPrime _
  have hf : Ideal.Quotient.mk I.toIdeal (X none) ∈ 𝒜 1 :=
    quotientGrading.mk_mem I ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k none))
  have hf0 : Ideal.Quotient.mk I.toIdeal (X none : MvPolynomial (Option (Fin m)) k) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    change homogenizeMap a (X none) ∉ ({0} : Set (Polynomial A))
    simp [homogenizeMap, homogenizingPoint]
  have := isIntegral_proj 𝒜 hf one_pos hf0
  -- The chart `X_none ≠ 0` is `Spec A`.
  let ψ : MvPolynomial {j : Option (Fin m) // j ≠ none} k →ₐ[k] A :=
    aeval fun j => homogenizingPoint a j.1
  have hψ : aeval (homogenizingPoint a) = ψ.comp (projDehomogenize none) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    cases j with
    | none => simp [homogenizingPoint]
    | some i => simp [ψ, projDehomogenize_X (R := k) none (Option.some_ne_none i)]
  have hsurj : Function.Surjective ψ := by
    have hc : ψ.comp (rename fun i => (⟨some i, Option.some_ne_none i⟩ :
        {j : Option (Fin m) // j ≠ none})) = φ :=
      MvPolynomial.algHom_ext fun i => by simp [ψ, homogenizingPoint, a]
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨_, congr($hc x)⟩
  have hdr (g : MvPolynomial {j : Option (Fin m) // j ≠ none} k) :
      projDehomogenize none (rename Subtype.val g) = g := by
    have : (projDehomogenize (σ := Option (Fin m)) (R := k) none).comp (rename Subtype.val) =
        AlgHom.id k _ :=
      MvPolynomial.algHom_ext fun j => by simp [projDehomogenize_X (R := k) none j.2]
    exact congr($this g)
  have hker : I.toIdeal.map (projDehomogenize none) = RingHom.ker ψ := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun p hp => ?_) fun g hg => ?_
    · rw [Ideal.mem_comap, RingHom.mem_ker, ← AlgHom.comp_apply, ← hψ,
        ← eval_one_homogenizeMap, RingHom.mem_ker.1 hp, Polynomial.eval_zero]
    · have hq : aeval (homogenizingPoint a) (rename Subtype.val g) = 0 := by
        rw [hψ, AlgHom.comp_apply, hdr, RingHom.mem_ker.1 hg]
      obtain ⟨p, hp, hpq⟩ := exists_mem_ker_homogenizeMap a _ hq
      rw [← hdr g, ← hpq]
      exact Ideal.mem_map_of_mem _ hp
  let e' := (Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  let e : Away 𝒜 (Ideal.Quotient.mk I.toIdeal (X none)) ≃+* A :=
    (projDehomogenizeEquiv none I).trans e'.toRingEquiv
  have he (r : k) : e (fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) r)) = algebraMap k A r := by
    exact (congrArg e' (projDehomogenizeEquiv_algebraMap none I r)).trans (e'.commutes r)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  let j : Spec (.of A) ⟶ Proj 𝒜 :=
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Proj.awayι 𝒜 _ hf one_pos
  have hjg : j ≫ projToSpec 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [Category.assoc, awayι_projToSpec, ← Spec.map_comp]
    congr 1
    ext r
    exact he r
  refine ⟨Proj 𝒜, projToSpec 𝒜, j, ?_, inferInstance, inferInstance, ?_, hjg⟩
  · refine ⟨_, _, _, 𝒜, inferInstance,
      Finset.univ.image fun i => Ideal.Quotient.mkₐ k I.toIdeal (X i), ?_, ?_, Iso.refl _,
      Category.id_comp _⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨i, rfl⟩
      exact quotientGrading.mk_mem I ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i))
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp', ← AlgHom.map_adjoin,
        adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
      exact Ideal.Quotient.mkₐ_surjective k _
  · have : IsOpenImmersion j := inferInstance
    exact j.isOpenEmbedding.isOpen_range.dense ⟨j (Classical.arbitrary _), Set.mem_range_self _⟩

end Closure

end Singularity
