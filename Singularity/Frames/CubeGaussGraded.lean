/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussExtension

/-!
# The Gauss extension is graded in all cube coordinates

Let `A` be a link frame, `C` a cube frame of `A` for a finite set `S` of variables and `γ = γ(w, r)` the Gauss extension of a point `w` of the link of `A` to the link of `C`. This file shows that `γ` is graded in the monomials `t^n = ∏_{x ∈ S} t_x^(n_x)`: for a finite sum `∑_n c_n t^n` with coefficients `c_n` from the local ring of `X` below the centre and distinct exponents on `S`, the norm of each term is at most the norm of the sum. This is the first step towards the value of `γ` on the function field of `C` (Theorem 7.12 of Statement P, item PC.9): it is the maximum of the values of the terms.

## The proof

One variable at a time, along the tower of Gauss points that defines `γ`. For no variables a sum with distinct exponents has at most one term. For a new variable `v`, group the terms by the exponent of `t_v`: the sum is a polynomial in `t_v` whose coefficients are sums over the previous variables, pulled back along `q : X_{v :: l} ⟶ X_l`. The Gauss point over `γ_l` is graded in `t_v` (`IsCoordGraded`), so each grouped term has norm at most the norm of the sum, and the restriction of the Gauss point along `q` is `γ_l`, which is graded in the previous variables by induction. Restricting along `q_{S S}` to `C` keeps the grading, since `q` pulls back the coordinates to the coordinates.

## Main definitions

* `LinkFrame.CubeFrame.coordGerm`: the germ of `t_x` for `x ∈ S`, and `1` for `x ∉ S`.
* `LinkFrame.CubeFrame.germMonomial`: the germ of the monomial `t^n`.
* `LinkFrame.CubeFrame.IsGaussGraded`: the point is graded in the monomials `t^n`.

## Main results

* `LinkFrame.CubeFrame.IsGaussGraded.of_isCoordGraded`: the step of the tower.
* `LinkFrame.isGaussGraded_gaussTower`: each point `γ_l` of the tower is graded.
* `LinkFrame.CubeFrame.isGaussGraded_gaussExt`: the Gauss extension `γ(w, r)` is graded.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- If `q ≫ p = p'`, then the image of a germ under the map of stalks of `p'` is the image of a germ under the maps of stalks of `p` and then `q`. -/
theorem exists_stalkMap_comp_eq {X Y Z : Scheme.{u}} {q : X ⟶ Y} {p : Y ⟶ Z} {p' : X ⟶ Z}
    (h : q ≫ p = p') (x : X) (a : Z.presheaf.stalk (p' x)) :
    ∃ b : Z.presheaf.stalk (p (q x)), p'.stalkMap x a = q.stalkMap x (p.stalkMap (q x) b) := by
  subst h
  exact ⟨a, by rw [Scheme.Hom.stalkMap_comp]; rfl⟩

/-- If `q ≫ p = p'`, then the image of a germ under the maps of stalks of `p` and then `q` is the image of a germ under the map of stalks of `p'`. -/
theorem exists_eq_stalkMap_comp {X Y Z : Scheme.{u}} {q : X ⟶ Y} {p : Y ⟶ Z} {p' : X ⟶ Z}
    (h : q ≫ p = p') (x : X) (b : Z.presheaf.stalk (p (q x))) :
    ∃ a : Z.presheaf.stalk (p' x), q.stalkMap x (p.stalkMap (q x) b) = p'.stalkMap x a := by
  subst h
  exact ⟨b, by rw [Scheme.Hom.stalkMap_comp]; rfl⟩

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- The germ at `z` of the coordinate `t_x` for `x ∈ S`, and `1` for `x ∉ S`. -/
noncomputable def coordGerm (C : A.CubeFrame S) (z : C.frame.X) (x : Patching.Var) :
    C.frame.X.presheaf.stalk z :=
  if hx : x ∈ S then C.frame.X.presheaf.germ ⊤ z trivial (C.coord ⟨x, hx⟩) else 1

theorem coordGerm_of_mem (C : A.CubeFrame S) (z : C.frame.X) (x : S) :
    C.coordGerm z x = C.frame.X.presheaf.germ ⊤ z trivial (C.coord x) :=
  dite_eq_left x.2

/-- The germ at `z` of the monomial `t^n = ∏_{x ∈ S} t_x^(n_x)`. -/
noncomputable def germMonomial (C : A.CubeFrame S) (z : C.frame.X) (n : Patching.Var → ℕ) :
    C.frame.X.presheaf.stalk z :=
  ∏ x ∈ S, C.coordGerm z x ^ n x

/-- The point `u` of the link of `A_S` is graded in the monomials `t^n`: for a finite sum `∑_i c_i t^(e_i)` with coefficients from the local ring of `X` at the image of the centre and with exponents `e_i` that are distinct on `S`, the norm of each term is at most the norm of the sum. -/
def IsGaussGraded (C : A.CubeFrame S) (u : C.frame.Link) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (e : ι → Patching.Var → ℕ) (c : ι → C.frame.X.presheaf.stalk u.centre),
    (∀ i ∈ s, ∃ a, C.proj.stalkMap u.centre a = c i) →
    (∀ i ∈ s, ∀ j ∈ s, (∀ x ∈ S, e i x = e j x) → i = j) →
    ∀ m ∈ s, u.seminorm (c m * C.germMonomial u.centre (e m)) ≤
      u.seminorm (∑ i ∈ s, c i * C.germMonomial u.centre (e i))

/-- With no variables every point is graded: a sum with distinct exponents has at most one term. -/
theorem isGaussGraded_of_eq_empty (C : A.CubeFrame S) (hS : S = ∅) (u : C.frame.Link) :
    C.IsGaussGraded u := by
  intro ι s e c _ hinj m hm
  rw [Finset.sum_eq_single_of_mem m hm fun n hn hnm =>
    absurd (hinj n hn m hm fun x hx => by simp [hS] at hx) hnm]

variable {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- The map `q` pulls back the germ of `t_x` to the germ of `t_x` for `x ∈ S`. -/
theorem Restricts.stalkMap_coordGerm (hq : C'.Restricts C q) (z : C'.frame.X) {x : Patching.Var}
    (hx : x ∈ S) : q.stalkMap z (C.coordGerm (q z) x) = C'.coordGerm z x := by
  obtain ⟨h, -, hc, -⟩ := hq
  rw [coordGerm, coordGerm, dite_eq_left hx, dite_eq_left (h hx), ← hc ⟨x, hx⟩]
  exact Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial _

/-- The map `q` pulls back the germ of `t^n` to the product of the germs of `t_x^(n_x)` for `x ∈ S`. -/
theorem Restricts.stalkMap_germMonomial (hq : C'.Restricts C q) (z : C'.frame.X)
    (n : Patching.Var → ℕ) :
    q.stalkMap z (C.germMonomial (q z) n) = ∏ x ∈ S, C'.coordGerm z x ^ n x := by
  rw [germMonomial, map_prod]
  exact Finset.prod_congr rfl fun x hx => by rw [map_pow, hq.stalkMap_coordGerm z hx]

/-- For `T = S ∪ {v}` with `v ∉ S`, the monomial `t^n` on `T` is `t_v^(n_v)` times the monomial on `S`. -/
theorem germMonomial_eq_mul (C' : A.CubeFrame T) (z : C'.frame.X) (v : T)
    (hS : T.erase (v : Patching.Var) = S) (n : Patching.Var → ℕ) :
    C'.germMonomial z n = C'.coordGerm z v ^ n v * ∏ x ∈ S, C'.coordGerm z x ^ n x := by
  rw [germMonomial, ← Finset.mul_prod_erase T _ v.2, hS]

/-- The step of the tower: if `u` is graded in the new coordinate `t_v` and its restriction along `q : X_T ⟶ X_S` is graded in the monomials on `S`, for `T = S ∪ {v}`, then `u` is graded in the monomials on `T`. Group the terms by the exponent of `t_v`. -/
theorem IsGaussGraded.of_isCoordGraded (hq : C'.Restricts C q) {v : T}
    (hS : T.erase (v : Patching.Var) = S) {u : C'.frame.Link} (hc : C'.IsCoordGraded C q v u)
    (h : C.IsGaussGraded (restrictLink hq u)) : C'.IsGaussGraded u := by
  classical
  intro ι s e c hcoef hinj m hm
  obtain ⟨-, hp, -, -⟩ := id hq
  have hb : ∀ n ∈ s, ∃ b : A.X.presheaf.stalk (C.proj (q u.centre)),
      c n = q.stalkMap u.centre (C.proj.stalkMap (q u.centre) b) := fun n hn => by
    obtain ⟨a, ha⟩ := hcoef n hn
    obtain ⟨b, hb⟩ := exists_stalkMap_comp_eq hp u.centre a
    exact ⟨b, ha ▸ hb⟩
  choose! b hb using hb
  have he : ∀ n ∈ s, c n * C'.germMonomial u.centre (e n) = q.stalkMap u.centre
      (C.proj.stalkMap (q u.centre) (b n) * C.germMonomial (q u.centre) (e n)) *
        C'.frame.X.presheaf.germ ⊤ u.centre trivial (C'.coord v) ^ e n v := fun n hn => by
    rw [germMonomial_eq_mul C' u.centre v hS, hb n hn, map_mul, hq.stalkMap_germMonomial,
      coordGerm_of_mem]
    ring
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ∈ s, e n v < N :=
    ⟨s.sup (fun n => e n v) + 1, fun n hn =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun n => e n v) hn)⟩
  let f : ℕ → C.frame.X.presheaf.stalk (q u.centre) := fun j => ∑ n ∈ s with e n v = j,
    C.proj.stalkMap (q u.centre) (b n) * C.germMonomial (q u.centre) (e n)
  have hsum : ∑ n ∈ s, c n * C'.germMonomial u.centre (e n) = ∑ j ∈ Finset.range N,
      q.stalkMap u.centre (f j) * C'.frame.X.presheaf.germ ⊤ u.centre trivial (C'.coord v) ^ j := by
    rw [Finset.sum_congr rfl he, ← Finset.sum_fiberwise_of_maps_to (g := fun n => e n v)
      (t := Finset.range N) fun n hn => Finset.mem_range.2 (hN n hn)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.1 hn).2]
  have hfib : u.seminorm (q.stalkMap u.centre
      (C.proj.stalkMap (q u.centre) (b m) * C.germMonomial (q u.centre) (e m))) ≤
        u.seminorm (q.stalkMap u.centre (f (e m v))) :=
    h ι (s.filter fun n => e n v = e m v) e (fun n => C.proj.stalkMap (q u.centre) (b n))
      (fun n _ => ⟨b n, rfl⟩) (fun n hn n' hn' hnn' => hinj n (Finset.mem_filter.1 hn).1 n'
        (Finset.mem_filter.1 hn').1 fun x hx => by
          by_cases hxv : x = v
          · rw [hxv, (Finset.mem_filter.1 hn).2, (Finset.mem_filter.1 hn').2]
          · exact hnn' x (hS ▸ Finset.mem_erase.2 ⟨hxv, hx⟩)) m (Finset.mem_filter.2 ⟨hm, rfl⟩)
  rw [he m hm, hsum, map_mul u.seminorm, map_pow u.seminorm]
  refine (mul_le_mul_of_nonneg_right hfib (pow_nonneg (apply_nonneg _ _) _)).trans ?_
  rw [← map_pow u.seminorm, ← map_mul u.seminorm]
  exact hc N f (e m v) (hN m hm)

/-- Restricting along `q : X_T ⟶ X_S` keeps the grading: `q` pulls back the monomial `t^n` on `S` to the monomial on `T` with the same exponents on `S` and `0` off `S`. -/
theorem IsGaussGraded.restrictLink (hq : C'.Restricts C q) {u : C'.frame.Link}
    (h : C'.IsGaussGraded u) : C.IsGaussGraded (restrictLink hq u) := by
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

end LinkFrame.CubeFrame

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  (w : A.Link) (σ : Patching.Var → ℝ) (h₀ : ∀ x, 0 ≤ σ x) (h₁ : ∀ x, σ x ≤ 1)

/-- For a list `l` without repeats, the point `γ_l` of the tower is graded in the monomials on the variables of `l`. -/
theorem isGaussGraded_gaussTower : ∀ l : List Patching.Var, l.Nodup →
    (A.cubeFrame l.toFinset).IsGaussGraded (A.gaussTower w σ h₀ h₁ l)
  | [], _ => CubeFrame.isGaussGraded_of_eq_empty _ List.toFinset_nil _
  | v :: l, hl => by
    obtain ⟨hvl, hl'⟩ := List.nodup_cons.1 hl
    have hq := CubeFrame.restricts_restrictMap (A.cubeFrame (v :: l).toFinset)
      (A.cubeFrame l.toFinset) (toFinset_subset_cons v l)
    have hv : v ∈ (v :: l).toFinset := List.mem_toFinset.2 List.mem_cons_self
    have hvl' : v ∉ l.toFinset := fun h => hvl (List.mem_toFinset.1 h)
    refine CubeFrame.IsGaussGraded.of_isCoordGraded hq (v := ⟨v, hv⟩)
      (show (v :: l).toFinset.erase v = l.toFinset by
        rw [List.toFinset_cons, Finset.erase_insert hvl']) ?_ ?_
    · rw [gaussTower_cons]
      exact hq.isCoordGraded_gaussLink _ hvl' _ _
    · rw [restrictLink_gaussTower_cons]
      exact isGaussGraded_gaussTower l hl'

end LinkFrame

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The Gauss extension `γ(w, r)` is graded in the monomials `t^n` on `S`. -/
theorem isGaussGraded_gaussExt (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) :
    C.IsGaussGraded (C.gaussExt w r hr) :=
  IsGaussGraded.restrictLink _ (isGaussGraded_gaussTower w _ _ _ S.toList (Finset.nodup_toList S))

end LinkFrame.CubeFrame

end Singularity
