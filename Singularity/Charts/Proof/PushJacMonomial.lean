/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LogJacMonomial
import Singularity.Charts.Proof.PushDual

/-!
# The log Jacobian of a pushed chart is a monomial

Let `C₁` be a regular local chart of `K`, `u` transcendental over `K` and `Q : K(u) → Ω` a
`k`-algebra map with `Q u = u`. Let `Cu` be the pushed chart, whose coordinates and normalizers are
those of `C₁` moved by `Q`, together with `u`. Let `R₁` be a monomial chart of the image of `Q` such
that `Q` maps the ring of a chart `C₃` above `C₁` into the ring of `R₁` and the monomials of `C₃` to
monomials of `R₁`, `u` is a monomial of `R₁`, and `R₁` has monomial denominators over the image
of `A₁[u]`, with `A₁` the affine model of `C₁`. Then the log Jacobian of `Cu` against `R₁` lies in
the ring of `R₁` and is a monomial of `R₁`.

* `Charts.IsLogJacobianMatrix.det_mem_and_isMonomial_push`: the statement above.

## The proof

This is `Charts.IsLogJacobianMatrix.det_mem_and_isMonomial` for `Cu`, with the dual derivations of
the pushed chart from `Charts.exists_pushDual` and the set `T = Q(k[R ∪ {u}])` that they keep,
where `R` is the ring of `C₁`. Every element of `T` lies in the ring of `R₁`, since `Q` maps `R`
there and `u` lies in the image of `A₁[u]`. So `R₁` has monomial denominators over `T`, with the
same denominators.

A monomial coordinate of `Cu` equals its normalizer, which is `u` or the image of a normalizer of
`C₁`, a monomial of `C₁` in its ring, so it is a monomial of `R₁`. Any other coordinate of `Cu` is
`u` or the image of a coordinate of `C₁`, so it lies in the ring of `R₁`. Neither case needs `Cu`
to keep the kind of each coordinate of `C₁`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The log Jacobian of a pushed chart is a monomial.** Let `C₁` be a regular local chart of `K`,
`u` transcendental over `K` and `Q : K(u) → Ω` a `k`-algebra map with `Q u = u`. Let `R₁` be a
monomial chart of `Q(K(u))` such that `Q` maps the ring of `C₃ ⊇ C₁` into the ring of `R₁` and
monomials of `C₃` to monomials of `R₁`, `u` is a monomial of `R₁`, and `R₁` has monomial
denominators over `Q(A₁[u])`. Then the log Jacobian of the pushed chart `Cu` against `R₁` lies in
the ring of `R₁` and is a monomial of `R₁`. -/
theorem IsLogJacobianMatrix.det_mem_and_isMonomial_push {K : IntermediateField k (HahnSeries ℝ κ)}
    {C₁ C₃ : Chart k κ} {u : HahnSeries ℝ κ} {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ}
    (hC₁ : IsRegularLocalChart K C₁) (hu : Transcendental K u) (hQu : Q (adjoinParam K u) = u)
    (h13 : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (hmono : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f)
    {R₁ : Chart k κ} (hR₁ : IsMonomialChart Q.fieldRange R₁)
    (hQR : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      Q f ∈ R₁.ring ∧ (IsMonomial C₃ f → IsMonomial R₁ (Q f)))
    (huR : IsMonomial R₁ u)
    (hT : HasMonomialDenominators R₁
      (Q '' {f | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}}))
    (Cu : Chart k κ) (eP : Option C₁.Idx ≃ Cu.Idx)
    (hcoord : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.coord l →
      Cu.coord (eP (some l)) = Q f)
    (hnorm : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.normalizer l →
      Cu.normalizer (eP (some l)) = Q f)
    (hcu : Cu.coord (eP none) = u) (hnu : Cu.normalizer (eP none) = u)
    {e : Cu.Idx ≃ R₁.Idx} {M : Matrix Cu.Idx Cu.Idx Q.fieldRange}
    (hM : IsLogJacobianMatrix Q.fieldRange Cu R₁ e M) :
    ((M.det : Q.fieldRange) : HahnSeries ℝ κ) ∈ R₁.ring ∧
      IsMonomial R₁ ((M.det : Q.fieldRange) : HahnSeries ℝ κ) := by
  classical
  obtain ⟨D, hD, hDT⟩ := exists_pushDual hC₁ hu hQu Cu eP hcoord hnorm hcu hnu
  -- `u` lies in the ring of `R₁`, as the image of `u ∈ A₁[u]`
  have huR₁ : u ∈ R₁.ring := hT.1 ⟨adjoinParam K u,
    (le_sup_right : Algebra.adjoin k {u} ≤ C₁.model ⊔ _) (Algebra.subset_adjoin rfl), hQu⟩
  have hfQ : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₁.ring →
      Q f ∈ R₁.ring ∧ (IsMonomial C₁ f → IsMonomial R₁ (Q f)) := fun f hf =>
    ⟨(hQR f (h13 hf)).1, fun hm => (hQR f (h13 hf)).2 (hmono _ hm)⟩
  -- the set `T = Q(k[R ∪ {u}])`, `R` the ring of `C₁`, lies in the ring of `R₁`
  have hTR : Q '' {g : adjoinTuple K ![u] | (g : HahnSeries ℝ κ) ∈
      Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ {u})} ⊆ R₁.ring := by
    rintro _ ⟨g, hg, rfl⟩
    have key : Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ {u}) ≤
        (Subalgebra.comap Q R₁.ring).map (adjoinTuple K ![u]).val := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => ?_) ?_)
      · exact Subalgebra.mem_map.2 ⟨toAdjoinParam K u ⟨x, hC₁.model.localRing_subset hx⟩,
          (Subalgebra.mem_comap _ _ _).2 (hQR _ (h13 hx)).1, rfl⟩
      · intro x hx
        rw [Set.mem_singleton_iff.1 hx]
        refine Subalgebra.mem_map.2 ⟨adjoinParam K u, (Subalgebra.mem_comap _ _ _).2 ?_, rfl⟩
        rw [hQu]
        exact huR₁
    obtain ⟨g', hg', hgg⟩ := Subalgebra.mem_map.1 (key hg)
    rw [← Subtype.ext hgg]
    exact (Subalgebra.mem_comap _ _ _).1 hg'
  have hAB : C₁.model ⊔ Algebra.adjoin k {u} ≤
      Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ {u}) :=
    sup_le (fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, 1, one_mem _, map_one _,
      (div_one x).symm⟩)) (Algebra.adjoin_mono Set.subset_union_right)
  have hB : Q '' {f : adjoinTuple K ![u] | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}} ⊆
      Q '' {g : adjoinTuple K ![u] | (g : HahnSeries ℝ κ) ∈
        Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ {u})} :=
    Set.image_mono fun f hf => hAB hf
  have hT' : HasMonomialDenominators R₁ (Q '' {g : adjoinTuple K ![u] | (g : HahnSeries ℝ κ) ∈
      Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ {u})}) :=
    ⟨hTR, fun f hf => (hT.2 f hf).imp fun _ ⟨hb, hbm, hfb⟩ => ⟨hB hb, hbm, hB hfb⟩⟩
  -- the coordinates and normalizers of `C₁` lie in its ring, and the normalizers are monomials
  have hcR : ∀ l, C₁.coord l ∈ C₁.ring := by
    rintro (i | j | j)
    exacts [hC₁.z_mem i, hC₁.y_mem j, hC₁.w_mem j]
  have hnR : ∀ l, C₁.normalizer l ∈ C₁.ring ∧ IsMonomial C₁ (C₁.normalizer l) := by
    rintro (i | j)
    exacts [⟨hC₁.z_mem i, isMonomial_z i⟩, ⟨one_mem _, isMonomial_one⟩]
  have hCL : ∀ o, Cu.coord (eP o) ∈ Q.fieldRange := by
    rintro (_ | l)
    · rw [hcu]
      exact AlgHom.mem_fieldRange.2 ⟨_, hQu⟩
    · rw [hcoord l (toAdjoinParam K u (coordIn hC₁ l)) rfl]
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hz : ∀ o, IsMonomial R₁ (Cu.normalizer (eP o)) := by
    rintro (_ | l)
    · rw [hnu]
      exact huR
    · rw [hnorm l (toAdjoinParam K u (normalizerIn hC₁ l)) rfl]
      exact (hfQ _ (hnR l).1).2 (hnR l).2
  have hξ : ∀ o, Cu.coord (eP o) ∈ R₁.ring := by
    rintro (_ | l)
    · rw [hcu]
      exact huR₁
    · rw [hcoord l (toAdjoinParam K u (coordIn hC₁ l)) rfl]
      exact (hfQ _ (hcR l)).1
  refine IsLogJacobianMatrix.det_mem_and_isMonomial hR₁ (fun i => ?_) (fun i => ?_) (fun j => ?_) D
    hD hT' hDT hM
  · have := hCL (eP.symm i)
    rwa [eP.apply_symm_apply] at this
  · have := hz (eP.symm (Sum.inl i))
    rwa [eP.apply_symm_apply] at this
  · have := hξ (eP.symm (Sum.inr j))
    rwa [eP.apply_symm_apply] at this

end Singularity.Charts
