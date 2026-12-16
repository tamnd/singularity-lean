/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussFixed

/-!
# The Gauss extension of a point fixed by the torus is fixed by the torus

This file continues item PC.9 of the route change for Statement P (issue #1432). Let `C` be a cube frame of a link frame `A` for a finite set `S` of variables. Its torus is `T × 𝔾_m^S`, and the weight `(ℓ, a)` part of its function field is `K_ℓ t^a`. If a point `w` of the link of `A` is its own Gauss point along the torus `T`, then so is every point `u` of the link of `C` that lies over `w` and is graded in the monomials `t^d`. In particular this holds for the Gauss extension `γ(w, r)`.

## The proof

By `LinkFrame.torusLink_eq_iff` it is enough to show `|F_L|_u ≤ |F|_u` for a section `F` over `U × 𝔸^S` and a weight `L = (ℓ, a)`. The section `F` is a polynomial `∑_m b_m t^m` with `b_m` pulled back from `U` (`LinkFrame.CubeFrame.exists_eq_eval₂`). Splitting each `b_m` into its weight parts `b_(m, ℓ')` writes `F` as a sum of terms `b_(m, ℓ') t^m` of weight `(ℓ', m)`, so `F_L` is the single term `b_(a, ℓ) t^a`, or zero. Then `|b_(a, ℓ) t^a|_u = |b_(a, ℓ)|_w |t^a|_u ≤ |b_a|_w |t^a|_u = |b_a t^a|_u ≤ |F|_u`, by the torus at `w` and since `u` is graded.

## Main results

* `DirectSum.coe_decompose_sum_of_mem`: the component of a sum of homogeneous elements.
* `LinkFrame.CubeFrame.germ_appLE_mul_prod`: the germ of `b t^m` is `b t^m` in the local ring.
* `LinkFrame.CubeFrame.seminorm_le_sum_ulift`: the graded inequality for the exponents of `LinkFrame.CubeFrame.exists_eq_eval₂`.
* `LinkFrame.CubeFrame.torusLink_eq_of_liesOver`: a graded point over a point fixed by the torus is fixed by the torus.
* `LinkFrame.CubeFrame.torusLink_gaussExt`: the Gauss extension of a point fixed by the torus is fixed by the torus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The component of weight `i` of a sum of elements `T_j` of weight `e_j` is the sum of the `T_j` with `e_j = i`. -/
theorem DirectSum.coe_decompose_sum_of_mem {ι M σ κ : Type*} [DecidableEq ι] [AddCommMonoid M]
    [SetLike σ M] [AddSubmonoidClass σ M] (ℳ : ι → σ) [DirectSum.Decomposition ℳ] (s : Finset κ)
    (e : κ → ι) (T : κ → M) (hT : ∀ j ∈ s, T j ∈ ℳ (e j)) (i : ι) :
    (DirectSum.decompose ℳ (∑ j ∈ s, T j) i : M) = ∑ j ∈ s with e j = i, T j := by
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  split_ifs with h
  · exact h ▸ DirectSum.decompose_of_mem_same ℳ (hT j hj)
  · exact DirectSum.decompose_of_mem_ne ℳ (hT j hj) h

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- On the preimage `U × 𝔸^S` of an open set `U`, the germ of a section `b t^m`, with `b` pulled back from `U`, is `b t^m` in the local ring. -/
theorem germ_appLE_mul_prod (C : A.CubeFrame S) {U : A.X.Opens} {V : C.frame.X.Opens}
    (hV : V = C.proj ⁻¹ᵁ U) {z : C.frame.X} (hz : z ∈ V) (hz' : C.proj z ∈ U) (b : Γ(A.X, U))
    (m : ULift.{u} S →₀ ℕ) :
    C.frame.X.presheaf.germ V z hz ((C.proj.appLE U V hV.le).hom b *
      ∏ i, C.frame.X.presheaf.map (homOfLE le_top).op (C.coord i.down) ^ m i) =
      C.proj.stalkMap z (A.X.presheaf.germ U (C.proj z) hz' b) *
        C.germMonomial z (extendExp fun v => m ⟨v⟩) := by
  rw [map_mul, map_prod, germMonomial_extendExp]
  congr 1
  · rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply,
      Scheme.Hom.germ_stalkMap_apply]
  · rw [← (Equiv.ulift (α := S)).symm.prod_comp]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow, TopCat.Presheaf.germ_res_apply]
    rfl

/-- The graded inequality `|b_m t^m|_u ≤ |∑_i b_i t^i|_u` for exponents in `ULift S →₀ ℕ`, the index type of the polynomials of `LinkFrame.CubeFrame.exists_eq_eval₂`. -/
theorem seminorm_le_sum_ulift (C : A.CubeFrame S) {u : C.frame.Link} (hg : C.IsGaussGraded u)
    (s : Finset (ULift.{u} S →₀ ℕ)) (a : (ULift.{u} S →₀ ℕ) → A.X.presheaf.stalk (C.proj u.centre))
    {m : ULift.{u} S →₀ ℕ} (hm : m ∈ s) :
    u.seminorm (C.proj.stalkMap u.centre (a m) *
      C.germMonomial u.centre (extendExp fun v => m ⟨v⟩)) ≤
      u.seminorm (∑ i ∈ s, C.proj.stalkMap u.centre (a i) *
        C.germMonomial u.centre (extendExp fun v => i ⟨v⟩)) := by
  let ε : (ULift.{u} S →₀ ℕ) ≃ (S →₀ ℕ) := (Finsupp.domCongr Equiv.ulift).toEquiv
  have hε : ∀ m, ⇑(ε m) = fun v => m ⟨v⟩ := fun m => funext fun v => rfl
  have key := hg.seminorm_le_sum (s.map ε.toEmbedding) (fun d => ⇑d)
    (fun d _ d' _ h => DFunLike.coe_injective h) (fun d => a (ε.symm d))
    (Finset.mem_map_of_mem ε.toEmbedding hm)
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, hε] at key
  exact key

/-- **A graded point over a point fixed by the torus is fixed by the torus.** If `w` is its own Gauss point along the torus of `A`, then every point `u` of the link of `A_S` that lies over `w` and is graded in the monomials `t^d` is its own Gauss point along the torus `T × 𝔾_m^S`. -/
theorem torusLink_eq_of_liesOver (C : A.CubeFrame S) {w : A.Link} (hw : torusLink w = w)
    {u : C.frame.Link} (hL : u.toBethPoint.LiesOver C.proj w.toBethPoint)
    (hg : C.IsGaussGraded u) : torusLink u = u := by
  classical
  have hw' : ∀ (y : A.X) (hy : w.centre = y) (f : Γ(A.X, A.stableOpen y)) ℓ,
      w.seminorm (A.X.presheaf.germ (A.stableOpen y : A.X.Opens) w.centre
        (hy ▸ A.mem_stableOpen y) (DirectSum.decompose (A.sectionWeight y) f ℓ : Γ(A.X, _))) ≤
        w.seminorm (A.X.presheaf.germ (A.stableOpen y : A.X.Opens) w.centre
          (hy ▸ A.mem_stableOpen y) f) := by
    rintro y rfl f ℓ
    exact torusLink_eq_iff.1 hw f ℓ
  refine torusLink_eq_iff.2 fun F L => ?_
  have hV := C.stableOpen_eq u.centre
  have hz : u.centre ∈ (C.frame.stableOpen u.centre : C.frame.X.Opens) :=
    C.frame.mem_stableOpen u.centre
  have hz' : C.proj u.centre ∈ (A.stableOpen (C.proj u.centre) : A.X.Opens) :=
    A.mem_stableOpen _
  obtain ⟨Q, hQ⟩ := C.exists_eq_eval₂ (A.stableOpen (C.proj u.centre)).2 hV F
  let ρ := (C.proj.appLE _ _ hV.le).hom
  let t : ULift.{u} S → Γ(C.frame.X, (C.frame.stableOpen u.centre : C.frame.X.Opens)) :=
    fun i => C.frame.X.presheaf.map (homOfLE le_top).op (C.coord i.down)
  let 𝒜 := A.sectionWeight (C.proj u.centre)
  let b : (ULift.{u} S →₀ ℕ) → (Fin A.rank → ℤ) → Γ(A.X, A.stableOpen (C.proj u.centre)) :=
    fun m ℓ => DirectSum.decompose 𝒜 (Q.coeff m) ℓ
  let Λ := Q.support.biUnion fun m => (DirectSum.decompose 𝒜 (Q.coeff m)).support
  have hb : ∀ m ∈ Q.support, ∑ ℓ ∈ Λ, b m ℓ = Q.coeff m := fun m hm => by
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hm) fun ℓ _ hℓ => by
      simp only [b, DFinsupp.notMem_support_iff.1 hℓ, ZeroMemClass.coe_zero]]
    exact DirectSum.sum_support_decompose 𝒜 _
  let e : (ULift.{u} S →₀ ℕ) × (Fin A.rank → ℤ) → Fin C.frame.rank → ℤ :=
    fun j => C.weightEquiv.symm (j.2, fun v => (j.1 ⟨v⟩ : ℤ))
  let T : (ULift.{u} S →₀ ℕ) × (Fin A.rank → ℤ) → Γ(C.frame.X, _) :=
    fun j => ρ (b j.1 j.2) * ∏ i, t i ^ j.1 i
  have hgerm : ∀ (c : Γ(A.X, A.stableOpen (C.proj u.centre))) (m : ULift.{u} S →₀ ℕ),
      C.frame.X.presheaf.germ _ u.centre hz (ρ c * ∏ i, t i ^ m i) =
        C.proj.stalkMap u.centre (A.X.presheaf.germ _ _ hz' c) *
          C.germMonomial u.centre (extendExp fun v => m ⟨v⟩) :=
    C.germ_appLE_mul_prod hV hz hz'
  have hFgerm : C.frame.X.presheaf.germ _ u.centre hz F = ∑ m ∈ Q.support,
      C.proj.stalkMap u.centre (A.X.presheaf.germ _ _ hz' (Q.coeff m)) *
        C.germMonomial u.centre (extendExp fun v => m ⟨v⟩) := by
    rw [hQ, MvPolynomial.eval₂_eq', map_sum]
    exact Finset.sum_congr rfl fun m _ => hgerm (Q.coeff m) m
  have hT : ∀ j ∈ Q.support ×ˢ Λ, T j ∈ C.frame.sectionWeight u.centre (e j) := by
    intro j _
    show algebraMap _ _ (C.frame.X.presheaf.germ _ u.centre hz (T j)) ∈
      C.frame.weight (C.weightEquiv.symm (j.2, fun v => (j.1 ⟨v⟩ : ℤ)))
    rw [hgerm, C.mem_weight_iff]
    refine ⟨A.stableSectionsMap _ (b j.1 j.2), (DirectSum.decompose 𝒜 (Q.coeff j.1) j.2).2, ?_⟩
    rw [map_mul, algebraMap_proj_stalkMap, germMonomial_extendExp, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow, algebraMap_germ_coord, zpow_natCast]
    rfl
  have hF : F = ∑ j ∈ Q.support ×ˢ Λ, T j := by
    rw [hQ, MvPolynomial.eval₂_eq', Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [show ∑ ℓ ∈ Λ, T (m, ℓ) = ρ (∑ ℓ ∈ Λ, b m ℓ) * ∏ i, t i ^ m i by
      rw [map_sum, Finset.sum_mul], hb m hm]
  have hdec : (DirectSum.decompose (C.frame.sectionWeight u.centre) F L : Γ(C.frame.X, _)) =
      ∑ j ∈ Q.support ×ˢ Λ with e j = L, T j := by
    rw [hF]
    exact DirectSum.coe_decompose_sum_of_mem _ _ e T hT L
  rw [hdec]
  rcases Finset.eq_empty_or_nonempty ((Q.support ×ˢ Λ).filter fun j => e j = L) with h | ⟨j₀, hj₀⟩
  · rw [h, Finset.sum_empty, map_zero, map_zero]
    exact apply_nonneg _ _
  obtain ⟨hj₀s, hj₀L⟩ := Finset.mem_filter.1 hj₀
  rw [Finset.sum_eq_single_of_mem j₀ hj₀ fun j hj hne => absurd (by
    obtain ⟨-, hjL⟩ := Finset.mem_filter.1 hj
    have h := Prod.ext_iff.1 (C.weightEquiv.symm.injective (hjL.trans hj₀L.symm))
    refine Prod.ext (Finsupp.ext fun i => ?_) h.1
    have h₂ := congrFun h.2 i.down
    simp only [Nat.cast_inj] at h₂
    exact h₂) hne]
  have hm₀ : j₀.1 ∈ Q.support := (Finset.mem_product.1 hj₀s).1
  have hU : w.centre ∈ (A.stableOpen (C.proj u.centre) : A.X.Opens) := by
    rw [← hL.1]
    exact hz'
  calc u.seminorm (C.frame.X.presheaf.germ _ u.centre hz (T j₀))
      = w.seminorm (A.X.presheaf.germ _ w.centre hU (b j₀.1 j₀.2)) *
          u.seminorm (C.germMonomial u.centre (extendExp fun v => j₀.1 ⟨v⟩)) := by
        rw [hgerm, map_mul, hL.seminorm_stalkMap_germ hU]
    _ ≤ w.seminorm (A.X.presheaf.germ _ w.centre hU (Q.coeff j₀.1)) *
          u.seminorm (C.germMonomial u.centre (extendExp fun v => j₀.1 ⟨v⟩)) :=
        mul_le_mul_of_nonneg_right (hw' _ hL.1.symm _ _) (apply_nonneg _ _)
    _ = u.seminorm (C.proj.stalkMap u.centre (A.X.presheaf.germ _ _ hz' (Q.coeff j₀.1)) *
          C.germMonomial u.centre (extendExp fun v => j₀.1 ⟨v⟩)) := by
        rw [map_mul, hL.seminorm_stalkMap_germ hU]
    _ ≤ u.seminorm (∑ m ∈ Q.support, C.proj.stalkMap u.centre
          (A.X.presheaf.germ _ _ hz' (Q.coeff m)) *
            C.germMonomial u.centre (extendExp fun v => m ⟨v⟩)) :=
        C.seminorm_le_sum_ulift hg Q.support (fun m => A.X.presheaf.germ _ _ hz' (Q.coeff m)) hm₀
    _ = u.seminorm (C.frame.X.presheaf.germ _ u.centre hz F) := by rw [hFgerm]

/-- **The Gauss extension of a point fixed by the torus is fixed by the torus.** If `w` is its own Gauss point along the torus `T` of `A`, for example a point that is maximal in its level fibre, then the Gauss extension `γ(w, r)` is its own Gauss point along the torus `T × 𝔾_m^S` of `A_S`. -/
theorem torusLink_gaussExt (C : A.CubeFrame S) {w : A.Link} (hw : torusLink w = w) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) :
    torusLink (C.gaussExt w r hr) = C.gaussExt w r hr :=
  C.torusLink_eq_of_liesOver hw (C.gaussExt_liesOver w r hr) (C.isGaussGraded_gaussExt w r hr)

end CubeFrame

end LinkFrame

end Singularity
