/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussValue
import Singularity.Frames.StableMonomial

/-!
# The Gauss formula on the ring of quotients of a point

Let `A` be a link frame, `C` a cube frame of `A` for a finite set `S` of variables and `w` a point of the link of `A`, not necessarily valuative. The rational functions `a / b` with `|b|_w > 0` form the ring `BethPoint.ratSubring w`, on which `|a / b|_w = |a|_w / |b|_w` is a multiplicative seminorm, `BethPoint.ratSeminorm w`. This file proves the formula of `CubeGaussValue` for this seminorm at the Gauss extension `ζ = γ(w, ρ)`, without the hypothesis that `w` is valuative:

`|∑_i ι(g_i) t^(e_i)|_ζ = max_i |g_i|_w e^(e_i · ρ)` for `g_i` in the ring of quotients of `w` and distinct exponents `e_i`.

## The proof

The proof is that of `CubeGaussValue`. Write `g_i = a_i / b_i` with `|b_i|_w > 0`, clear the denominators by `d = ∏_i b_i` and the negative exponents by `t^N`. Then `ι(d) t^N ∑_i ι(g_i) t^(e_i)` is the image of a sum of germs at the centre of `ζ` with coefficients from the local ring of `X` and distinct exponents, and `|ι(d) t^N|_ζ > 0`. The grading of `ζ` (`IsGaussGraded`) bounds each term by the sum, and the seminorm is non-archimedean.

## Main results

* `BethPoint.ratSeminorm_algebraMap`: `|a|_w` on the image of a germ `a` at the centre.
* `BethPoint.ratSeminorm_eq_functionFieldValuation`: at a valuative point the seminorm is the valuation.
* `LinkFrame.CubeFrame.ratSeminorm_monomial`: `|ι(g) t^n|_u = |g|_w ∏_v |t_v|_u^(n_v)` at a point `u` over `w`.
* `LinkFrame.CubeFrame.IsGaussGraded.ratSeminorm_le_sum`: at a graded point each term of a Laurent polynomial with distinct exponents is at most the sum.
* `LinkFrame.CubeFrame.ratSeminorm_gaussExtOf_sum`: the formula above.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace BethPoint

variable {Y : Scheme.{u}} [IsIntegral Y] (w : BethPoint Y)

/-- The image of a germ at the centre lies in the ring of quotients of `w`. -/
theorem algebraMap_mem_ratSubring (a : Y.presheaf.stalk w.centre) :
    algebraMap _ Y.functionField a ∈ w.ratSubring :=
  ⟨a, 1, by simp, by simp⟩

/-- The seminorm of `w` on the image of a germ `a` at the centre is `|a|_w`. -/
theorem ratSeminorm_algebraMap (a : Y.presheaf.stalk w.centre) :
    w.ratSeminorm ⟨_, w.algebraMap_mem_ratSubring a⟩ = w.seminorm a := by
  change w.ratValue _ = _
  rw [w.ratValue_eq (q := ⟨_, w.algebraMap_mem_ratSubring a⟩) (a := a) (b := 1) (by simp) (by simp)]
  simp

/-- The inverse of the image of a germ `b` with `|b|_w > 0` lies in the ring of quotients of `w`. -/
theorem inv_mem_ratSubring {b : Y.presheaf.stalk w.centre} (hb : 0 < w.seminorm b) :
    (algebraMap _ Y.functionField b)⁻¹ ∈ w.ratSubring := by
  have hb0 : b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact lt_irrefl _ hb
  refine ⟨1, b, hb, ?_⟩
  rw [map_one, inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0)]

/-- An element of the ring of quotients of `w` whose inverse lies in it has all its integer powers in it. -/
theorem zpow_mem_ratSubring {x : Y.functionField} (hx : x ∈ w.ratSubring) (hx' : x⁻¹ ∈ w.ratSubring)
    (n : ℤ) : x ^ n ∈ w.ratSubring := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]
    exact pow_mem hx m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem hx' m

/-- A finite sum of elements of seminorm at most `c ≥ 0` has seminorm at most `c`, since the seminorm is non-archimedean. -/
theorem ratSeminorm_sum_le {ι : Type*} (s : Finset ι) (q : ι → w.ratSubring) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, w.ratSeminorm (q i) ≤ c) : w.ratSeminorm (∑ i ∈ s, q i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.ratSeminorm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- At a valuative point the seminorm of `w` on its ring of quotients is the valuation of `w` on the function field. -/
theorem ratSeminorm_eq_functionFieldValuation (hw : w.IsValuative) (q : w.ratSubring) :
    w.ratSeminorm q = (w.functionFieldValuation hw (q : Y.functionField) : ℝ) := by
  obtain ⟨a, b, hb, hq⟩ := (w.mem_ratSubring).1 q.2
  change w.ratValue q = _
  have h := congrArg (fun x => (w.functionFieldValuation hw x : ℝ)) hq
  simp only [map_mul, NNReal.coe_mul, functionFieldValuation_algebraMap] at h
  rw [w.ratValue_eq hb hq, div_eq_iff hb.ne', h]

end BethPoint

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)

/-- If `w₀` is the restriction of a point `u` of the link of `C`, then `ι` maps the ring of quotients of `w₀` into that of `u`. -/
theorem ι_mem_ratSubring (u : C.frame.Link) {w₀ : BethPoint A.X}
    (h : w₀ = u.toBethPoint.comap C.proj) {g : A.X.functionField} (hg : g ∈ w₀.ratSubring) :
    C.ι g ∈ u.toBethPoint.ratSubring := by
  subst h
  obtain ⟨a, b, hb, hq⟩ := (show ∃ a b : A.X.presheaf.stalk (C.proj u.centre),
      0 < u.seminorm (C.proj.stalkMap u.centre b) ∧
        g * algebraMap _ A.X.functionField b = algebraMap _ A.X.functionField a from hg)
  refine ⟨C.proj.stalkMap u.centre a, C.proj.stalkMap u.centre b, hb, ?_⟩
  rw [algebraMap_proj_stalkMap, algebraMap_proj_stalkMap, ← map_mul, hq]

variable {C} in
/-- At a point `u` with `|t_v|_u > 0` for every `v`, the monomial `ι(g) t^n` lies in the ring of quotients of `u` for `g` in that of the restriction `w₀` of `u`. -/
theorem monomial_mem_ratSubring {u : C.frame.Link}
    (hc : ∀ v : S, 0 < u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)))
    {w₀ : BethPoint A.X} (h : w₀ = u.toBethPoint.comap C.proj) {g : A.X.functionField}
    (hg : g ∈ w₀.ratSubring) (n : S → ℤ) :
    C.ι g * ∏ v, C.coordFn v ^ n v ∈ u.toBethPoint.ratSubring := by
  refine mul_mem (C.ι_mem_ratSubring u h hg) (prod_mem fun v _ => ?_)
  rw [← algebraMap_germ_coord C u.centre v]
  exact u.toBethPoint.zpow_mem_ratSubring (u.toBethPoint.algebraMap_mem_ratSubring _)
    (u.toBethPoint.inv_mem_ratSubring (hc v)) _

variable {C} in
/-- The value of a monomial at a point `u` with `|t_v|_u > 0` for every `v`: `|ι(g) t^n|_u = |g|_w₀ ∏_v |t_v|_u^(n_v)`, where `w₀` is the restriction of `u`. -/
theorem ratSeminorm_monomial {u : C.frame.Link}
    (hc : ∀ v : S, 0 < u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)))
    {w₀ : BethPoint A.X} (h : w₀ = u.toBethPoint.comap C.proj) (q : w₀.ratSubring) (n : S → ℤ) :
    u.toBethPoint.ratSeminorm ⟨_, monomial_mem_ratSubring hc h q.2 n⟩ = w₀.ratSeminorm q *
      ∏ v, u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)) ^ n v := by
  subst h
  obtain ⟨a, b, hb, hq⟩ := (show ∃ a b : A.X.presheaf.stalk (C.proj u.centre),
      0 < u.seminorm (C.proj.stalkMap u.centre b) ∧
        (q : A.X.functionField) * algebraMap _ A.X.functionField b =
          algebraMap _ A.X.functionField a from q.2)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v, 0 ≤ n v + N := ⟨∑ v, (n v).natAbs, fun v => by
    have := Finset.single_le_sum (f := fun v => (n v).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
    omega⟩
  obtain ⟨en, hen⟩ : ∃ en : S → ℕ, ∀ v, (en v : ℤ) = n v + N :=
    ⟨fun v => (n v + N).toNat, fun v => Int.toNat_of_nonneg (hN v)⟩
  have hzK : ∀ v, C.coordFn v ^ en v = C.coordFn v ^ n v * C.coordFn v ^ N := fun v => by
    have hv : C.coordFn v ≠ 0 := C.coordGerm_ne_zero v
    rw [← zpow_natCast, ← zpow_natCast (C.coordFn v) N, ← zpow_add₀ hv, hen]
  have hzR : ∀ v, u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)) ^ en v =
      u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)) ^ n v *
        u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)) ^ N := fun v => by
    rw [← zpow_natCast, ← zpow_natCast _ N, ← zpow_add₀ (hc v).ne', hen]
  have hrep : (C.ι q * ∏ v, C.coordFn v ^ n v) * algebraMap _ C.frame.X.functionField
      (C.proj.stalkMap u.centre b * C.germMonomial u.centre (extendExp (S := S) fun _ => N)) =
        algebraMap _ C.frame.X.functionField
          (C.proj.stalkMap u.centre a * C.germMonomial u.centre (extendExp en)) := by
    simp only [map_mul, germMonomial_extendExp, map_prod, map_pow, algebraMap_germ_coord,
      algebraMap_proj_stalkMap, ← hq, hzK, Finset.prod_mul_distrib]
    ring
  have hY : ∏ v, u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)) ^ N ≠ 0 :=
    (Finset.prod_pos fun v _ => pow_pos (hc v) _).ne'
  have hden : 0 < u.seminorm (C.proj.stalkMap u.centre b * C.germMonomial u.centre
      (extendExp (S := S) fun _ => N)) := by
    rw [map_mul, germMonomial_extendExp, map_prod]
    exact mul_pos hb (Finset.prod_pos fun v _ => by rw [map_pow]; exact pow_pos (hc v) _)
  change u.toBethPoint.ratValue _ = (u.toBethPoint.comap C.proj).ratValue q * _
  rw [u.toBethPoint.ratValue_eq (q := ⟨_, monomial_mem_ratSubring hc rfl q.2 n⟩) hden hrep,
    (u.toBethPoint.comap C.proj).ratValue_eq (q := q) (a := a) (b := b) hb hq]
  change _ = u.seminorm (C.proj.stalkMap u.centre a) / u.seminorm (C.proj.stalkMap u.centre b) * _
  rw [map_mul, map_mul, germMonomial_extendExp, germMonomial_extendExp, map_prod, map_prod]
  simp only [map_pow, hzR, Finset.prod_mul_distrib]
  rw [← mul_assoc, mul_div_mul_right _ _ hY, mul_div_right_comm]

variable {C} in
/-- At a graded point `u` with `|t_v|_u > 0` for every `v`, each term of a Laurent polynomial `∑_i ι(g_i) t^(e_i)` with distinct exponents and `g_i` in the ring of quotients of the restriction of `u` has seminorm at most that of the sum. -/
theorem IsGaussGraded.ratSeminorm_le_sum {u : C.frame.Link} (hgr : C.IsGaussGraded u)
    (hc : ∀ v : S, 0 < u.seminorm (C.frame.X.presheaf.germ ⊤ u.centre trivial (C.coord v)))
    {ι : Type} (s : Finset ι) (e : ι → S → ℤ) (he : Set.InjOn e s) (g : ι → A.X.functionField)
    (hg : ∀ i, g i ∈ (u.toBethPoint.comap C.proj).ratSubring) {m : ι} (hm : m ∈ s)
    (hxm : C.ι (g m) * ∏ v, C.coordFn v ^ e m v ∈ u.toBethPoint.ratSubring)
    (hx : ∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ e i v ∈ u.toBethPoint.ratSubring) :
    u.toBethPoint.ratSeminorm ⟨_, hxm⟩ ≤ u.toBethPoint.ratSeminorm ⟨_, hx⟩ := by
  classical
  choose a b hb hq using fun i => (show ∃ a b : A.X.presheaf.stalk (C.proj u.centre),
      0 < u.seminorm (C.proj.stalkMap u.centre b) ∧
        g i * algebraMap _ A.X.functionField b = algebraMap _ A.X.functionField a from hg i)
  obtain ⟨d, hd⟩ : ∃ d, d = ∏ i ∈ s, b i := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ι → A.X.presheaf.stalk (C.proj u.centre),
      ∀ i, a' i = a i * ∏ j ∈ s.erase i, b j := ⟨_, fun _ => rfl⟩
  have hq' : ∀ i ∈ s, g i * algebraMap _ A.X.functionField d = algebraMap _ _ (a' i) :=
    fun i hi => by
      rw [hd, ha' i, ← Finset.mul_prod_erase s b hi, map_mul, map_mul, ← mul_assoc, hq i]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ s, ∀ v, 0 ≤ e i v + N := ⟨s.sup fun i => ∑ v, (e i v).natAbs,
    fun i hi v => by
      have h₁ : (e i v).natAbs ≤ ∑ v, (e i v).natAbs :=
        Finset.single_le_sum (f := fun v => (e i v).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have h₂ := Finset.le_sup (f := fun i => ∑ v, (e i v).natAbs) hi
      omega⟩
  obtain ⟨en, hen⟩ : ∃ en : ι → S → ℕ, ∀ i v, en i v = (e i v + N).toNat := ⟨_, fun _ _ => rfl⟩
  have hinj : Set.InjOn en s := fun i hi j hj hij => he hi hj (funext fun v => by
    have h := congrFun hij v
    have := hN i hi v
    have := hN j hj v
    rw [hen, hen] at h
    omega)
  have hcne : ∀ v, C.coordFn v ≠ 0 := fun v => C.coordGerm_ne_zero v
  have hprod : ∀ i ∈ s, ∏ v, C.coordFn v ^ en i v = (∏ v, C.coordFn v ^ e i v) *
      ∏ v, C.coordFn v ^ N := fun i hi => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_natCast _ N, ← zpow_add₀ (hcne v), hen,
      Int.toNat_of_nonneg (hN i hi v)]
  obtain ⟨D, hD⟩ : ∃ D, D = C.proj.stalkMap u.centre d *
      C.germMonomial u.centre (extendExp (S := S) fun _ => N) := ⟨_, rfl⟩
  have hDpos : 0 < u.seminorm D := by
    rw [hD, map_mul, germMonomial_extendExp, map_prod, hd, map_prod, map_prod]
    exact mul_pos (Finset.prod_pos fun i _ => hb i)
      (Finset.prod_pos fun v _ => by rw [map_pow]; exact pow_pos (hc v) _)
  have hsum : ∀ t ⊆ s, (∑ i ∈ t, C.ι (g i) * ∏ v, C.coordFn v ^ e i v) *
      algebraMap _ C.frame.X.functionField D = algebraMap _ C.frame.X.functionField
        (∑ i ∈ t, C.proj.stalkMap u.centre (a' i) *
          C.germMonomial u.centre (extendExp (en i))) := fun t ht => by
    rw [algebraMap_sum_germMonomial C u.centre t en a', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hprod i (ht hi), ← hq' i (ht hi), hD]
    simp only [map_mul, germMonomial_extendExp, map_prod, map_pow, algebraMap_germ_coord,
      algebraMap_proj_stalkMap]
    ring
  have h₁ := hsum {m} (Finset.singleton_subset_iff.2 hm)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h₁
  change u.toBethPoint.ratValue _ ≤ u.toBethPoint.ratValue _
  rw [u.toBethPoint.ratValue_eq (q := ⟨_, hxm⟩) hDpos h₁,
    u.toBethPoint.ratValue_eq (q := ⟨_, hx⟩) hDpos (hsum s subset_rfl)]
  exact div_le_div_of_nonneg_right (hgr.seminorm_le_sum s en hinj a' hm) hDpos.le

variable {w : A.Link} {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)

/-- `|t_v|_ζ = e^(ρ_v)` at the Gauss extension `ζ = γ(w, ρ)`. -/
theorem seminorm_coord_gaussExtOf (v : S) :
    (C.gaussExtOf w ρ hρ).seminorm (C.frame.X.presheaf.germ ⊤ (C.gaussExtOf w ρ hρ).centre trivial
      (C.coord v)) = Real.exp (ρ v) :=
  C.coordNorm_gaussExt w _ _ v

/-- The monomial `ι(g) t^n` lies in the ring of quotients of `ζ = γ(w, ρ)` for `g` in that of `w`. -/
theorem monomial_mem_ratSubring_gaussExtOf (q : w.toBethPoint.ratSubring) (n : S → ℤ) :
    C.ι q * ∏ v, C.coordFn v ^ n v ∈ (C.gaussExtOf w ρ hρ).toBethPoint.ratSubring :=
  monomial_mem_ratSubring (u := C.gaussExtOf w ρ hρ)
    (fun v => by rw [seminorm_coord_gaussExtOf]; exact Real.exp_pos _)
    (C.gaussExt_liesOver w _ _).eq_comap q.2 n

/-- `|ι(g) t^n|_ζ = |g|_w e^(n · ρ)` at the Gauss extension `ζ = γ(w, ρ)`, for `g` in the ring of quotients of `w`. -/
theorem ratSeminorm_gaussExtOf_monomial (q : w.toBethPoint.ratSubring) (n : S → ℤ) :
    (C.gaussExtOf w ρ hρ).toBethPoint.ratSeminorm ⟨_, C.monomial_mem_ratSubring_gaussExtOf hρ q n⟩ =
      w.toBethPoint.ratSeminorm q * Real.exp (∑ v, (n v : ℝ) * ρ v) := by
  rw [ratSeminorm_monomial (u := C.gaussExtOf w ρ hρ)
    (fun v => by rw [seminorm_coord_gaussExtOf]; exact Real.exp_pos _)
    (C.gaussExt_liesOver w _ _).eq_comap q n, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [C.seminorm_coord_gaussExtOf hρ v, ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]

/-- The sum `∑_i ι(g_i) t^(e_i)` lies in the ring of quotients of `ζ = γ(w, ρ)` for `g_i` in that of `w`. -/
theorem sum_mem_ratSubring_gaussExtOf {ι : Type} (s : Finset ι) (e : ι → S → ℤ)
    (g : ι → w.toBethPoint.ratSubring) :
    ∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ e i v ∈ (C.gaussExtOf w ρ hρ).toBethPoint.ratSubring :=
  sum_mem fun i _ => C.monomial_mem_ratSubring_gaussExtOf hρ (g i) (e i)

/-- The Gauss formula at `ζ = γ(w, ρ)` without a valuative hypothesis: `|∑_i ι(g_i) t^(e_i)|_ζ = max_i |g_i|_w e^(e_i · ρ)` for `g_i` in the ring of quotients of `w` and distinct exponents `e_i`. -/
theorem ratSeminorm_gaussExtOf_sum {ι : Type} (s : Finset ι) (hs : s.Nonempty) (e : ι → S → ℤ)
    (he : Set.InjOn e s) (g : ι → w.toBethPoint.ratSubring) :
    (C.gaussExtOf w ρ hρ).toBethPoint.ratSeminorm ⟨_, C.sum_mem_ratSubring_gaussExtOf hρ s e g⟩ =
      s.sup' hs fun i => w.toBethPoint.ratSeminorm (g i) * Real.exp (∑ v, (e i v : ℝ) * ρ v) := by
  have hcomap : w.toBethPoint = (C.gaussExtOf w ρ hρ).toBethPoint.comap C.proj :=
    (C.gaussExt_liesOver w _ _).eq_comap
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun m hm => ?_)
  · have hx : (⟨_, C.sum_mem_ratSubring_gaussExtOf hρ s e g⟩ :
        (C.gaussExtOf w ρ hρ).toBethPoint.ratSubring) =
          ∑ i ∈ s, ⟨_, C.monomial_mem_ratSubring_gaussExtOf hρ (g i) (e i)⟩ :=
      Subtype.ext (by simp)
    obtain ⟨i₀, hi₀⟩ := id hs
    have hc0 : 0 ≤ s.sup' hs fun i => w.toBethPoint.ratSeminorm (g i) *
        Real.exp (∑ v, (e i v : ℝ) * ρ v) :=
      (mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le).trans (Finset.le_sup' (fun i =>
        w.toBethPoint.ratSeminorm (g i) * Real.exp (∑ v, (e i v : ℝ) * ρ v)) hi₀)
    rw [hx]
    refine BethPoint.ratSeminorm_sum_le _ s _ hc0 fun i hi => ?_
    rw [C.ratSeminorm_gaussExtOf_monomial hρ]
    exact Finset.le_sup' (fun i => w.toBethPoint.ratSeminorm (g i) *
      Real.exp (∑ v, (e i v : ℝ) * ρ v)) hi
  · show w.toBethPoint.ratSeminorm (g m) * Real.exp (∑ v, (e m v : ℝ) * ρ v) ≤ _
    rw [← C.ratSeminorm_gaussExtOf_monomial hρ]
    exact IsGaussGraded.ratSeminorm_le_sum (u := C.gaussExtOf w ρ hρ)
      (C.isGaussGraded_gaussExt w _ _)
      (fun v => by rw [seminorm_coord_gaussExtOf]; exact Real.exp_pos _) s e he
      (fun i => (g i : A.X.functionField)) (fun i => by rw [← hcomap]; exact (g i).2) hm _ _

end LinkFrame.CubeFrame

end Singularity
