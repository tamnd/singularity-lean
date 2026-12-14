/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussNorm
import Singularity.Frames.CubeRelabel
import Singularity.Frames.GaussExtTorusFixed
import Singularity.Link.BethAnTopology
import Singularity.Link.CentreBijection

/-!
# Restricting a Gauss extension

This file is part of item PC.9 of Statement P on issue #1432 (Theorem 7.12 of Volume 10, the direction data of Step 1 of 14.19). Let `q : X_T ⟶ X_S` be a map of cube frames of `A` with `S ⊆ T`. The restriction along `q` of the Gauss extension `γ(w, ρ')` of a point `w` of the link of `A` is the Gauss extension `γ(w, ρ)`, where `ρ` is `ρ'` on `S`. The Gauss extension of a relabelled cube frame is the Gauss extension of the frame with the radii relabelled.

## The proof

A point of the link of `X_S` over `w` that is graded in the monomials `t^n` is determined by the norms `|t_v|`. On the preimage `U × 𝔸^S` of the torus stable affine open set `U` at the centre of `w`, a section is `∑_d a_d t^d` with `a_d` on `U`. At a graded point `u` its norm is `max_d |a_d|_w ∏_v |t_v|_u^(d_v)`: at most that by the ultrametric inequality, and at least each term by the grading. So two such points agree on the sections over an affine open set containing both centres, and a point of the Beth space of a separated scheme is determined by these values. The restriction of a graded point is graded, and a relabelling permutes the monomials.

## Main results

* `LinkFrame.CubeFrame.eq_of_isGaussGraded`: graded points over `w` with the same `|t_v|` are equal.
* `LinkFrame.CubeFrame.IsGaussGraded.restrict`: the restriction of a graded point is graded.
* `LinkFrame.CubeFrame.Restricts.restrictLink_gaussExtOf`: the restriction of `γ(w, ρ')` is `γ(w, ρ)`.
* `LinkFrame.CubeFrame.relabel_gaussExtOf`: the Gauss extension of a relabelled cube frame.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace AnPoint

/-- The image under a composite is the image of the image. -/
theorem map_comp {X Y Z : Scheme.{u}} (g₁ : Z ⟶ Y) (g₂ : Y ⟶ X) (w : AnPoint Z) :
    map (g₁ ≫ g₂) w = map g₂ (map g₁ w) := by
  change AnPoint.mk _ _ _ = AnPoint.mk _ _ _
  congr 1
  ext a
  exact congrArg w.absValue (congrArg (fun φ => φ.hom a) (Scheme.residueFieldMap_comp g₁ g₂ w.point))

end AnPoint

namespace BethPoint

variable {X : Scheme.{u}}

/-- On a separated scheme, two points of `X^beth` centred in an affine open set `V` are equal if they have the same values on the sections over `V`. -/
theorem eq_of_seminorm_germ_eq [X.IsSeparated] {V : X.Opens} (hV : IsAffineOpen V)
    {w w' : BethPoint X} (hw : w.centre ∈ V) (hw' : w'.centre ∈ V)
    (h : ∀ f : Γ(X, V), w.seminorm (X.presheaf.germ V _ hw f) =
      w'.seminorm (X.presheaf.germ V _ hw' f)) : w = w' := by
  have ha : affinePoint ⟨V, hV⟩ w hw = affinePoint ⟨V, hV⟩ w' hw' :=
    (AnPoint.bijective_toSeminorm _).1 (Subtype.ext (MulRingSeminorm.ext fun f =>
      (toSeminorm_affinePoint ⟨V, hV⟩ w hw f).trans
        ((h f).trans (toSeminorm_affinePoint ⟨V, hV⟩ w' hw' f).symm)))
  refine toAnPoint_injective ?_
  rw [toAnPoint_eq ⟨V, hV⟩ w hw, toAnPoint_eq ⟨V, hV⟩ w' hw', AnPoint.map_comp, AnPoint.map_comp]
  exact congrArg (AnPoint.map _) ha

end BethPoint

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- One inequality of `eq_of_isGaussGraded`: the norm at `u₁` of a section over `U × 𝔸^S` is at most its norm at the graded point `u₂`. -/
private theorem seminorm_germ_le_of_isGaussGraded (C : A.CubeFrame S) {w : A.Link}
    {u₁ u₂ : C.frame.Link} (h₁ : u₁.toBethPoint.LiesOver C.proj w.toBethPoint)
    (h₂ : u₂.toBethPoint.LiesOver C.proj w.toBethPoint) (hg : C.IsGaussGraded u₂)
    (hc : ∀ v, C.coordNorm v u₁ = C.coordNorm v u₂)
    (f : Γ(C.frame.X, C.proj ⁻¹ᵁ (A.stableOpen w.centre : A.X.Opens))) :
    u₁.seminorm (C.frame.X.presheaf.germ _ _ (C.mem_preimage_stableOpen h₁) f) ≤
      u₂.seminorm (C.frame.X.presheaf.germ _ _ (C.mem_preimage_stableOpen h₂) f) := by
  obtain ⟨Q, rfl⟩ := C.exists_eq_eval₂ (A.stableOpen w.centre).2 rfl f
  have hsum (u : C.frame.Link) (hu : u.centre ∈ C.proj ⁻¹ᵁ (A.stableOpen w.centre : A.X.Opens)) :
      C.frame.X.presheaf.germ _ _ hu (MvPolynomial.eval₂ (C.proj.appLE _ _ le_rfl).hom
        (fun i => C.frame.X.presheaf.map (homOfLE le_top).op (C.coord i.down)) Q) =
          ∑ d ∈ Q.support, C.proj.stalkMap u.centre (A.X.presheaf.germ _ _ hu (Q.coeff d)) *
            C.germMonomial u.centre (extendExp fun v => d ⟨v⟩) := by
    rw [MvPolynomial.eval₂_eq', map_sum]
    exact Finset.sum_congr rfl fun d _ => C.germ_appLE_mul_prod rfl hu hu (Q.coeff d) d
  have hw : w.centre ∈ (A.stableOpen w.centre : A.X.Opens) := A.mem_stableOpen w.centre
  rw [hsum u₁ (C.mem_preimage_stableOpen h₁), hsum u₂ (C.mem_preimage_stableOpen h₂)]
  refine seminorm_sum_le u₁.le_one _ _ (apply_nonneg _ _) fun d hd => le_trans (le_of_eq ?_)
    (C.seminorm_le_sum_ulift hg Q.support
      (fun d => A.X.presheaf.germ _ _ (C.mem_preimage_stableOpen h₂) (Q.coeff d)) hd)
  rw [seminorm_germMonomial, seminorm_germMonomial]
  simp only [hc]
  exact congrArg (· * _) ((h₁.seminorm_stalkMap_germ hw _ _).trans (h₂.seminorm_stalkMap_germ hw _ _).symm)

/-- Two points of the link of `X_S` over `w` that are graded in the monomials `t^n` and have the same norms `|t_v|` are equal. -/
theorem eq_of_isGaussGraded (C : A.CubeFrame S) {w : A.Link} {u₁ u₂ : C.frame.Link}
    (h₁ : u₁.toBethPoint.LiesOver C.proj w.toBethPoint)
    (h₂ : u₂.toBethPoint.LiesOver C.proj w.toBethPoint) (hg₁ : C.IsGaussGraded u₁)
    (hg₂ : C.IsGaussGraded u₂) (hc : ∀ v, C.coordNorm v u₁ = C.coordNorm v u₂) : u₁ = u₂ := by
  have := IsVariety.separated (f := C.frame.toBase)
  have : C.frame.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from C.frame.toBase]; infer_instance⟩
  have h := BethPoint.eq_of_seminorm_germ_eq (C.isAffineOpen_preimage_stableOpen h₁)
    (C.mem_preimage_stableOpen h₁) (C.mem_preimage_stableOpen h₂) fun f =>
      le_antisymm (C.seminorm_germ_le_of_isGaussGraded h₁ h₂ hg₂ hc f)
        (C.seminorm_germ_le_of_isGaussGraded h₂ h₁ hg₁ (fun v => (hc v).symm) f)
  obtain ⟨b₁, _⟩ := u₁
  obtain ⟨b₂, _⟩ := u₂
  obtain rfl : b₁ = b₂ := h
  rfl

variable {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- The restriction along `q : X_T ⟶ X_S` of a graded point is graded: `q` pulls back the monomial `t^n` on `S` to the monomial on `T` with the same exponents on `S` and `0` off `S`. -/
theorem IsGaussGraded.restrict (hq : C'.Restricts C q) {u : C'.frame.Link}
    (h : C'.IsGaussGraded u) : C.IsGaussGraded (CubeFrame.restrictLink hq u) := by
  classical
  intro ι s e c hcoef hinj m hm
  obtain ⟨c', rfl⟩ : ∃ c' : ι → C.frame.X.presheaf.stalk (q u.centre), c' = c := ⟨c, rfl⟩
  obtain ⟨hST, hp, -, -⟩ := id hq
  let e' : ι → Patching.Var → ℕ := fun i x => if x ∈ S then e i x else 0
  have key (i : ι) : q.stalkMap u.centre (c' i * C.germMonomial (q u.centre) (e i)) =
      q.stalkMap u.centre (c' i) * C'.germMonomial u.centre (e' i) := by
    have he : C.germMonomial (q u.centre) (e i) = C.germMonomial (q u.centre) (e' i) :=
      Finset.prod_congr rfl fun x hx => by simp [e', hx]
    rw [map_mul, he, hq.stalkMap_germMonomial, germMonomial]
    exact congrArg _ (Finset.prod_subset hST fun x _ hxS => by simp [e', hxS])
  change u.seminorm (q.stalkMap u.centre (c' m * C.germMonomial (q u.centre) (e m))) ≤
    u.seminorm (q.stalkMap u.centre (∑ n ∈ s, c' n * C.germMonomial (q u.centre) (e n)))
  rw [key, map_sum, Finset.sum_congr rfl fun n _ => key n]
  refine h ι s e' (fun n => q.stalkMap u.centre (c' n)) (fun n hn => ?_)
    (fun n hn n' hn' hnn' => hinj n hn n' hn' fun x hx => by
      simpa [e', hx] using hnn' x (hST hx)) m hm
  obtain ⟨a, ha⟩ := hcoef n hn
  obtain ⟨a', ha'⟩ := exists_eq_stalkMap_comp hp u.centre a
  exact ⟨a', by rw [← ha', ← ha]; rfl⟩

/-- **The restriction of a Gauss extension.** For `q : X_T ⟶ X_S` and log radii `ρ'` on `T` that are `ρ` on `S`, the restriction of `γ(w, ρ')` along `q` is `γ(w, ρ)`. -/
theorem Restricts.restrictLink_gaussExtOf (hq : C'.Restricts C q) (w : A.Link)
    {ρ' ρ : Patching.Var → ℝ} (hρ' : ∀ v ∈ T, -v.bound ≤ ρ' v ∧ ρ' v < 0)
    (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) (h : ∀ v ∈ S, ρ' v = ρ v) :
    restrictLink hq (C'.gaussExtOf w ρ' hρ') = C.gaussExtOf w ρ hρ := by
  obtain ⟨hST, hp, -, -⟩ := id hq
  refine C.eq_of_isGaussGraded (w := w) ?_ (C.gaussExt_liesOver w _ _)
    ((C'.isGaussGraded_gaussExt w _ _).restrict hq) (C.isGaussGraded_gaussExt w _ _) fun v => ?_
  · have he := (C'.gaussExt_liesOver w (fun v => ρ' v) fun v => hρ' v v.2).eq_comap
    rw [← hp, BethPoint.comap_comp] at he
    rw [he]
    exact BethPoint.liesOver_comap _ _
  · rw [coordNorm_restrictLink hq _ v (hST v.2)]
    simp only [gaussExtOf, coordNorm_gaussExt, h v v.2]

/-- The monomial `t^n` of `C.relabel e` is the monomial of `C` with the exponents moved along `e`. -/
theorem relabel_germMonomial (e : T ≃ S) (hb : ∀ v, ((e v : S) : Patching.Var).bound =
    (v : Patching.Var).bound) (z : C.frame.X) (n : Patching.Var → ℕ) :
    (C.relabel e hb).germMonomial z n =
      C.germMonomial z fun y => if hy : y ∈ S then n (e.symm ⟨y, hy⟩) else 0 := by
  unfold germMonomial
  rw [← Finset.prod_coe_sort T, ← Finset.prod_coe_sort S, ← e.prod_comp]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h₁ : (C.relabel e hb).coordGerm z x ^ n x = C.coordGerm z (e x) ^ n x :=
    congrArg (· ^ n x)
      (((C.relabel e hb).coordGerm_of_mem z x).trans (C.coordGerm_of_mem z (e x)).symm)
  have h₂ : n x = if hy : ((e x : S) : Patching.Var) ∈ S then n (e.symm ⟨_, hy⟩) else 0 := by
    rw [dite_eq_left (e x).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact h₁.trans (congrArg (C.coordGerm z (e x) ^ ·) h₂)

/-- A point graded for `C` is graded for `C.relabel e`. -/
theorem IsGaussGraded.relabel (e : T ≃ S) (hb : ∀ v, ((e v : S) : Patching.Var).bound =
    (v : Patching.Var).bound) {u : C.frame.Link} (h : C.IsGaussGraded u) :
    (C.relabel e hb).IsGaussGraded u := by
  intro ι s n c hcoef hinj m hm
  have key (i : ι) := congrArg (c i * ·) (relabel_germMonomial (C := C) e hb u.centre (n i))
  have hs := Finset.sum_congr rfl fun i (_ : i ∈ s) => key i
  refine (congrArg u.seminorm (key m)).trans_le
    ((h ι s (fun i y => if hy : y ∈ S then n i (e.symm ⟨y, hy⟩) else 0) c hcoef
      (fun i hi j hj hij => hinj i hi j hj fun x hx => ?_) m hm).trans_eq
        (congrArg u.seminorm hs).symm)
  simpa using hij _ (e ⟨x, hx⟩).2

/-- **The Gauss extension of a relabelled cube frame.** For `e : T ≃ S` and log radii `ρ'` on `T` with `ρ'_x = ρ_{e(x)}`, the Gauss extension `γ(w, ρ')` of `C.relabel e` is the Gauss extension `γ(w, ρ)` of `C`. -/
theorem relabel_gaussExtOf (e : T ≃ S) (hb : ∀ v, ((e v : S) : Patching.Var).bound =
    (v : Patching.Var).bound) (w : A.Link) {ρ' ρ : Patching.Var → ℝ}
    (hρ' : ∀ v ∈ T, -v.bound ≤ ρ' v ∧ ρ' v < 0) (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0)
    (h : ∀ x : T, ρ' x = ρ (e x)) :
    (C.relabel e hb).gaussExtOf w ρ' hρ' = C.gaussExtOf w ρ hρ :=
  (C.relabel e hb).eq_of_isGaussGraded (w := w) ((C.relabel e hb).gaussExt_liesOver w _ _)
    (C.gaussExt_liesOver w _ _) ((C.relabel e hb).isGaussGraded_gaussExt w _ _)
    ((C.isGaussGraded_gaussExt w _ _).relabel e hb) fun x =>
      ((C.relabel e hb).coordNorm_gaussExt w (fun v => ρ' v) (fun v => hρ' v v.2) x).trans
        ((congrArg Real.exp (h x)).trans
          (C.coordNorm_gaussExt w (fun v => ρ v) (fun v => hρ v v.2) (e x)).symm)

end LinkFrame.CubeFrame

end Singularity
