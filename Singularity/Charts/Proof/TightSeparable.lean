/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightAssembly

/-!
# Separable re-centring of the tight axes

A refinement of the re-centring of the tight axes in the tight block of Lemma AB, in the proof of
Statement C (Volume 10, Section 21.3, issue #1435). When some axis `z m` is non-tight, every
re-centring point can be taken separable over the field it is algebraic over. Then every
original axis `z i` is separable over `E(z')` for the re-centred axes `z'`, and so over
`L_m(z m)` with `L_m = E(z'_l : l ≠ m)`, since the non-tight axis is not moved.

## Main results

* `Charts.exists_root_absVal_sub_pow_le`: a monic polynomial `g` of degree `d ≥ 1` over `Ω` has
  a root `ρ` with `|a - ρ|^d ≤ |g(a)|`.
* `Charts.exists_isClosest_isSeparable`: if `K` has an element `π` with `0 < |π| < 1`, a closest
  point of `K^alg` to `w ∉ K^alg` can be taken separable over `K`.
* `Charts.not_forall_distance_lt_of_trivial`: no element of `Ω` is non-tight over a trivially
  valued subfield.
* `Charts.exists_absVal_lt_one_of_isNonTightAxis`: with a non-tight axis `z m` and a tight axis
  `z j`, `E(z_l : l ≠ j)` has an element `π` with `0 < |π| < 1`.
* `Charts.isSeparable_of_forall_mem_isSeparable`: separability is transitive along subfields.
* `Charts.exists_recentred_axes_sep`: `Charts.exists_recentred_axes` with separable re-centring
  points, when some axis is non-tight.

## The proofs

Let `b ∈ K^alg` be a closest point to `w`, inseparable over `K`, with minimal polynomial `μ` of
degree `d ≥ 2`. For `c ∈ K` put `q = μ + c X`. A double root `a` of `q` has `μ(a) + c a = 0` and
`μ'(a) + c = 0`, so `a` is a root of `μ - X μ'`, which is not zero since its constant term is
`μ(0) ≠ 0`, and `c = -μ'(a)`. So only finitely many `c` make `q` inseparable. Take `c = π^n`
outside them with `|π|^n |b| < |w - b|^d`. Since `q(b) = c b`, some root `ρ` of `q` has
`|b - ρ|^d ≤ |c| |b| < |w - b|^d`, so `ρ` is as close to `w` as `b`, and `ρ` is separable over
`K` as a root of the separable `q`.

If `K = E(z_l : l ≠ j)` had no such `π`, it would be trivially valued, and so would
`G^alg` for `G = E(z_l : l ≠ m, j)`. The pair lemma R0(a) makes `z m` non-tight over `G^alg`,
but over a trivially valued field two strictly closer points `c₁, c₂` give `|x| = 1` and
`|x - c₁| = 1`, against `|x - c₁| < |x|`.

After a step at `b` separable over `K_j = E(z_l : l ≠ j)`, each `z l` and `z j = (z j - b) + b`
is separable over `E(z')`, so every element separable over `E(z)` is separable over `E(z')`.
-/

open Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- **A close root.** A monic polynomial `g` of degree `d ≥ 1` over `Ω` has a root `ρ` with
`|a - ρ|^d ≤ |g(a)|`: `|g(a)|` is the product of the `|a - ρ|` over the roots of `g`. -/
theorem exists_root_absVal_sub_pow_le [IsAlgClosed κ] {g : (HahnSeries ℝ κ)[X]} (hg : g.Monic)
    (hd : g.natDegree ≠ 0) (a : HahnSeries ℝ κ) :
    ∃ ρ, g.eval ρ = 0 ∧ absVal (a - ρ) ^ g.natDegree ≤ absVal (g.eval a) := by
  classical
  have hs := IsAlgClosed.splits g
  have hr : g.roots ≠ 0 := fun h => hd (by rw [hs.natDegree_eq_card_roots, h, Multiset.card_zero])
  obtain ⟨ρ₀, hρ₀⟩ := Multiset.exists_mem_of_ne_zero hr
  obtain ⟨ρ, hρ, hmin⟩ := Set.exists_min_image (g.roots.toFinset : Set (HahnSeries ℝ κ))
    (fun ρ => absVal (a - ρ)) (Finset.finite_toSet _) ⟨ρ₀, Multiset.mem_toFinset.2 hρ₀⟩
  have hρ' : ρ ∈ g.roots := Multiset.mem_toFinset.1 hρ
  refine ⟨ρ, (mem_roots hg.ne_zero).1 hρ', ?_⟩
  rw [hs.natDegree_eq_card_roots, hs.eval_eq_prod_roots, hg.leadingCoeff, one_mul,
    map_multiset_prod, Multiset.map_map, ← Multiset.card_map (absVal ∘ fun ρ => a - ρ)]
  refine Multiset.pow_card_le_prod fun x hx => ?_
  obtain ⟨ρ', hρ', rfl⟩ := Multiset.mem_map.1 hx
  exact hmin ρ' (Multiset.mem_toFinset.2 hρ')

/-- **Separable closest points.** Let `K` have an element `π` with `0 < |π| < 1`. If `b ∈ K^alg`
is a closest point of `K^alg` to `w ∉ K^alg`, then some closest point `b' ∈ K^alg` is separable
over `K`: a root of `μ + π^n X`, with `μ` the minimal polynomial of `b`, for a suitable `n`. -/
theorem exists_isClosest_isSeparable [IsAlgClosed κ] {K : IntermediateField k (HahnSeries ℝ κ)}
    {π : HahnSeries ℝ κ} (hπK : π ∈ K) (hπ0 : π ≠ 0) (hπ1 : absVal π < 1)
    {w b : HahnSeries ℝ κ} (hb : b ∈ algHull K)
    (hwb : ∀ c ∈ algHull K, absVal (w - b) ≤ absVal (w - c)) (hw : w ∉ algHull K) :
    ∃ b' ∈ algHull K, IsSeparable K b' ∧ ∀ c ∈ algHull K, absVal (w - b') ≤ absVal (w - c) := by
  classical
  by_cases hbs : IsSeparable K b
  · exact ⟨b, hb, hbs, hwb⟩
  have hint : IsIntegral K b := (mem_algHull.1 hb).isIntegral
  set μ := minpoly K b with hμ
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hbs (by simpa using isSeparable_algebraMap (F := K) (K := HahnSeries ℝ κ) 0)
  have hd : 1 < μ.natDegree := by
    refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hbs ?_
    obtain ⟨y, rfl⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
    exact isSeparable_algebraMap y
  -- The bad values of `c`.
  set r : K[X] := μ - X * derivative μ with hr
  have hr0 : r.map (algebraMap K (HahnSeries ℝ κ)) ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (algebraMap K _).injective).2 fun h => ?_
    have h0 := congrArg (coeff · 0) h
    simp only [hr, coeff_sub, coeff_X_mul_zero, sub_zero, coeff_zero] at h0
    exact minpoly.coeff_zero_ne_zero hint hb0 h0
  set S : Finset (HahnSeries ℝ κ) :=
    ((r.map (algebraMap K _)).roots.map fun a => -aeval a (derivative μ)).toFinset with hS
  -- The size of `c`.
  have hD : 0 < absVal (w - b) := pos_iff_ne_zero.2 <|
    (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 fun h => hw (h ▸ hb))
  have hbv : 0 < absVal b := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb0)
  have hπv : 0 < absVal π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hπ0)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos (pow_pos hD μ.natDegree) hbv) hπ1
  have hinj : Function.Injective fun l : ℕ => π ^ (n + l) := fun l l' h => by
    have h' : absVal π ^ (n + l) = absVal π ^ (n + l') := by
      rw [← map_pow, ← map_pow]
      exact congrArg absVal h
    exact Nat.add_left_cancel (pow_right_injective₀ hπv hπ1.ne h')
  obtain ⟨_, ⟨l, rfl⟩, hlS⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset S
  replace hlS : π ^ (n + l) ∉ S := hlS
  set c : K := ⟨π, hπK⟩ ^ (n + l) with hc
  have hcπ : (c : HahnSeries ℝ κ) = π ^ (n + l) := by simp [hc]
  -- The perturbed polynomial `q = μ + c X`.
  set q : K[X] := μ + C c * X with hq
  have hdeg : (C c * X).degree < μ.degree := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint)]
    exact (degree_C_mul_X_le c).trans_lt (by exact_mod_cast hd)
  have hqm : q.Monic := (minpoly.monic hint).add_of_left hdeg
  have hqd : q.natDegree = μ.natDegree := natDegree_add_eq_left_of_degree_lt hdeg
  have hqa : ∀ a : HahnSeries ℝ κ, aeval a q = aeval a μ + c * a := fun a => by simp [hq]
  have hqs : q.Separable := by
    rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (HahnSeries ℝ κ)]
    intro a
    by_contra! h
    have h1 : aeval a μ + c * a = 0 := (hqa a).symm.trans h.1
    have h2 : aeval a (derivative μ) + c = 0 := by
      rw [← h.2, hq, derivative_add, derivative_C_mul_X, map_add, aeval_C]
      rfl
    rw [hS] at hlS
    refine hlS (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨a, (mem_roots hr0).2 ?_, ?_⟩))
    · rw [IsRoot, eval_map_algebraMap, hr, map_sub, map_mul, aeval_X]
      linear_combination h1 - a * h2
    · rw [← hcπ]
      linear_combination -h2
  -- A root of `q` close to `b`.
  obtain ⟨ρ, hρ, hρb⟩ := exists_root_absVal_sub_pow_le (hqm.map (algebraMap K _))
    (by rw [natDegree_map, hqd]; omega) b
  rw [eval_map_algebraMap] at hρ
  rw [natDegree_map, hqd, eval_map_algebraMap, hqa, hμ, minpoly.aeval, zero_add, map_mul,
    hcπ, map_pow] at hρb
  have hρlt : absVal (b - ρ) < absVal (w - b) := by
    refine lt_of_pow_lt_pow_left₀ μ.natDegree zero_le (hρb.trans_lt ?_)
    calc absVal π ^ (n + l) * absVal b ≤ absVal π ^ n * absVal b :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le hπ1.le (by omega)) zero_le
      _ < absVal (w - b) ^ μ.natDegree := (lt_div_iff₀ hbv).1 hn
  refine ⟨ρ, mem_algHull.2 ⟨q, hqm.ne_zero, hρ⟩, hqs.of_dvd (minpoly.dvd K ρ hρ),
    fun c' hc' => le_trans ?_ (hwb c' hc')⟩
  calc absVal (w - ρ) = absVal ((w - b) + (b - ρ)) := by rw [sub_add_sub_cancel]
    _ ≤ max (absVal (w - b)) (absVal (b - ρ)) := Valuation.map_add _ _ _
    _ = absVal (w - b) := max_eq_left hρlt.le

/-- **No element is non-tight over a trivially valued field.** If every nonzero element of `F`
has absolute value `1` and `x` is non-tight over `F`, take `c₁, c₂ ∈ F` with
`|x - c₂| < |x - c₁| < |x|`; then `|x| = |c₁| = 1` and `|x - c₁| = |c₂ - c₁| = 1`. -/
theorem not_forall_distance_lt_of_trivial {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1) (x : HahnSeries ℝ κ) :
    ¬ ∀ c ∈ F, distance F x < absVal (x - c) := by
  intro h
  have hcl : ∀ c ∈ F, ∃ c' ∈ F, absVal (x - c') < absVal (x - c) := fun c hc => by
    by_contra! h'
    exact (h c hc).not_ge (le_distance_iff.2 h')
  obtain ⟨c₁, hc₁, h₁⟩ := hcl 0 (zero_mem F)
  obtain ⟨c₂, hc₂, h₂⟩ := hcl c₁ hc₁
  rw [sub_zero] at h₁
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    rw [sub_zero] at h₁
    exact lt_irrefl _ h₁
  have hc₁₂ : c₁ - c₂ ≠ 0 := fun h0 => by
    rw [← sub_eq_zero.1 h0] at h₂
    exact lt_irrefl _ h₂
  have e₁ := Valuation.map_sub_eq_of_lt_right absVal h₁
  rw [sub_sub_cancel_left, Valuation.map_neg, hF c₁ hc₁ hc₁0] at e₁
  have e₂ := Valuation.map_sub_eq_of_lt_right absVal h₂
  rw [sub_sub_sub_cancel_left, hF _ (sub_mem hc₁ hc₂) hc₁₂] at e₂
  rw [← e₁, ← e₂] at h₁
  exact lt_irrefl _ h₁

private theorem adjoinTuple_ne_and_ne_comm (z : Fin e → HahnSeries ℝ κ) (i j : Fin e) :
    (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l) =
      adjoinTuple E fun l : {l : Fin e // l ≠ j ∧ l ≠ i} => z l := by
  have key : ∀ {p q : Fin e → Prop}, p = q →
      (adjoinTuple E fun l : {l : Fin e // p l} => z l) =
        adjoinTuple E fun l : {l : Fin e // q l} => z l := by
    rintro p q rfl
    rfl
  exact key (funext fun _ => propext and_comm)

/-- **The trivially valued case does not occur.** If the axis `z m` is non-tight and `b` is a
closest point of `F_j` to `z j`, for `m ≠ j`, then `E(z_l : l ≠ j)` has an element `π` with
`0 < |π| < 1`. Otherwise `E(z_l : l ≠ j)` is trivially valued, hence so is `G^alg` with
`G = E(z_l : l ≠ m, j)`, while R0(a) makes `z m` non-tight over `G^alg`. -/
theorem exists_absVal_lt_one_of_isNonTightAxis [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) {m j : Fin e} (hmj : m ≠ j)
    (hm : IsNonTightAxis E z m) {b : HahnSeries ℝ κ} (hb : b ∈ axisHull E z j)
    (hwb : ∀ c ∈ axisHull E z j, absVal (z j - b) ≤ absVal (z j - c)) :
    ∃ π ∈ adjoinTuple E (fun l : {l : Fin e // l ≠ j} => z l), π ≠ 0 ∧ absVal π < 1 := by
  set K := adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l
  set G := adjoinTuple E fun l : {l : Fin e // l ≠ m ∧ l ≠ j} => z l
  have hFm : axisHull E z m = algHull (adjoinOne G (z j)) := by
    have h := axisHull_eq_algHull_adjoinOne (E := E) (z := z) hmj (z j)
    rwa [Function.update_eq_self] at h
  have hFj : algHull K = algHull (adjoinOne G (z m)) := by
    have h := axisHull_eq_algHull_adjoinOne (E := E) (z := z) hmj.symm (z m)
    rw [Function.update_eq_self, adjoinTuple_ne_and_ne_comm z j m] at h
    exact h
  by_contra! hπ
  have hK : ∀ c ∈ K, c ≠ 0 → absVal c = 1 := fun c hc hc0 => by
    have hv : 0 < absVal c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    refine le_antisymm ?_ (hπ c hc hc0)
    have h := hπ c⁻¹ (inv_mem hc) (inv_ne_zero hc0)
    rwa [map_inv₀, one_le_inv₀ hv] at h
  have hG : ∀ c ∈ G, c ≠ 0 → absVal c = 1 := fun c hc hc0 =>
    absVal_eq_one_of_isAlgebraic_of_trivial hK hc0 <| mem_algHull.1 <|
      show c ∈ algHull K from hFj ▸ le_algHull _ (le_adjoinOne G (z m) hc)
  have hGt : Algebra.trdeg k G < ℵ₀ := by
    have h := trdeg_algHull_adjoinTuple_lt_aleph0 hE fun l : {l : Fin e // l ≠ m ∧ l ≠ j} => z l
    rwa [trdeg_eq_of_isAlgebraic (le_algHull _) fun _ hy => mem_algHull.1 hy] at h
  have hx : ∀ c ∈ algHull (adjoinOne G (z j)),
      distance (algHull (adjoinOne G (z j))) (z m) < absVal (z m - c) := by
    rw [← hFm]
    exact hm
  have hb' : b ∈ algHull (adjoinOne G (z m)) := hFj ▸ hb
  have hwb' : ∀ c ∈ algHull (adjoinOne G (z m)), absVal (z j - b) ≤ absVal (z j - c) :=
    hFj ▸ hwb
  have hwx : z j ∉ algHull (adjoinOne G (z m)) := hFj ▸ hz j
  exact not_forall_distance_lt_of_trivial
    (fun c hc hc0 => absVal_eq_one_of_isAlgebraic_of_trivial hG hc0 (mem_algHull.1 hc)) (z m)
    (forall_distance_lt_of_pair hGt hx hb' hwb' hwx)

/-- **Separability is transitive along subfields of `Ω`.** If every element of `F₁` is separable
over `F₂`, then every element separable over `F₁` is separable over `F₂`. -/
theorem isSeparable_of_forall_mem_isSeparable {F₁ F₂ : IntermediateField k (HahnSeries ℝ κ)}
    (h : ∀ y ∈ F₁, IsSeparable F₂ y) {x : HahnSeries ℝ κ} (hx : IsSeparable F₁ x) :
    IsSeparable F₂ x := by
  let A : IntermediateField F₂ (HahnSeries ℝ κ) :=
    IntermediateField.adjoin F₂ (F₁ : Set (HahnSeries ℝ κ))
  have : Algebra.IsSeparable F₂ A := (IntermediateField.isSeparable_adjoin_iff_isSeparable F₂ _).2 h
  set f := (minpoly F₁ x).map (algebraMap F₁ (HahnSeries ℝ κ)) with hf
  have hcf : (f.coeffs : Set (HahnSeries ℝ κ)) ⊆ A.toSubring := fun c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [hf, coeff_map]
    exact IntermediateField.subset_adjoin F₂ _ (Subtype.prop _)
  let g : A[X] := f.toSubring A.toSubring hcf
  have hg : g.map (algebraMap A (HahnSeries ℝ κ)) = f := f.map_toSubring A.toSubring hcf
  have hgs : g.Separable := by
    rw [← separable_map (algebraMap A (HahnSeries ℝ κ)), hg]
    exact Separable.map hx
  have hxg : aeval x g = 0 := by
    rw [← eval_map_algebraMap, hg, hf, eval_map_algebraMap, minpoly.aeval]
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (E := A) F₂
    (hgs.of_dvd (minpoly.dvd A x hxg))

/-- **A separable re-centring step keeps separability.** If `b` is separable over
`E(z_l : l ≠ j)`, then every element separable over `E(z)` is separable over `E(z')`, where `z'`
is `z` with `z j` replaced by `z j - b`. -/
theorem isSeparable_adjoinTuple_update_sub {z : Fin e → HahnSeries ℝ κ} {j : Fin e}
    {b : HahnSeries ℝ κ} (hb : IsSeparable (adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l) b)
    {x : HahnSeries ℝ κ} (hx : IsSeparable (adjoinTuple E z) x) :
    IsSeparable (adjoinTuple E (Function.update z j (z j - b))) x := by
  set K := adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l
  have hne : (fun l : {l : Fin e // l ≠ j} => Function.update z j (z j - b) l) =
      fun l : {l : Fin e // l ≠ j} => z l := funext fun l => Function.update_of_ne l.2 _ _
  rw [adjoinTuple_eq_adjoinOne_ne (Function.update z j (z j - b)) j, hne, Function.update_self]
  rw [adjoinTuple_eq_adjoinOne_ne z j] at hx
  set F := adjoinOne K (z j - b)
  have hself : ∀ y ∈ F, IsSeparable F y := fun y hy => isSeparable_algebraMap (⟨y, hy⟩ : F)
  have hle : adjoinOne K (z j) ≤ (separableClosure F (HahnSeries ℝ κ)).restrictScalars k := by
    have hF : F ≤ (separableClosure F (HahnSeries ℝ κ)).restrictScalars k := fun y hy =>
      mem_separableClosure_iff.2 (hself y hy)
    refine adjoinOne_le ((le_adjoinOne K _).trans hF) ?_
    rw [← sub_add_cancel (z j) b]
    refine add_mem (hF mem_adjoinOne_self) (mem_separableClosure_iff.2 ?_)
    exact isSeparable_of_forall_mem_isSeparable (fun y hy => hself y (le_adjoinOne K _ hy)) hb
  exact isSeparable_of_forall_mem_isSeparable
    (fun y hy => mem_separableClosure_iff.1 (hle hy)) hx

open Classical in
/-- The re-centring with separability: `Charts.exists_recentred_axes`, with every element
separable over `E(z)` separable over `E(z')`, when the axis `z m` is non-tight. -/
private theorem exists_recentred_axes_sep_aux [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) {m : Fin e}
    (hm : IsNonTightAxis E z m) :
    ∃ z' : Fin e → HahnSeries ℝ κ, IsHullIndependent E z' ∧
      algHull (adjoinTuple E z') = algHull (adjoinTuple E z) ∧
      (∀ i, IsNonTightAxis E z i → z' i = z i ∧ IsNonTightAxis E z' i) ∧
      (∀ i, IsNonTightAxis E z' i ∨ IsWitnessZeroAxis E z' i) ∧
      ∀ x : HahnSeries ℝ κ, IsSeparable (adjoinTuple E z) x →
        IsSeparable (adjoinTuple E z') x := by
  obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter fun i =>
      ¬ IsNonTightAxis E z i ∧ ¬ IsWitnessZeroAxis E z i).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases hbad : ∃ j, ¬ IsNonTightAxis E z j ∧ ¬ IsWitnessZeroAxis E z j
  swap
  · push Not at hbad
    exact ⟨z, hz, rfl, fun i hi => ⟨rfl, hi⟩, fun i => or_iff_not_imp_left.2 (hbad i),
      fun _ h => h⟩
  obtain ⟨j, hj1, hj2⟩ := hbad
  have hmj : m ≠ j := fun h => hj1 (h ▸ hm)
  obtain ⟨b₀, hb₀, hwb₀⟩ := exists_isClosest_of_not_forall_distance_lt hj1
  obtain ⟨π, hπ, hπ0, hπ1⟩ := exists_absVal_lt_one_of_isNonTightAxis hE hz hmj hm hb₀ hwb₀
  obtain ⟨b, hb, hbs, hwb⟩ := exists_isClosest_isSeparable
    (K := adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l) hπ hπ0 hπ1 hb₀ hwb₀ (hz j)
  obtain ⟨h1, h2, h3, h4, h5⟩ := recentre_step (j := j) hE hz hb hwb
  have hsub : (Finset.univ.filter fun i =>
        ¬ IsNonTightAxis E (Function.update z j (z j - b)) i ∧
          ¬ IsWitnessZeroAxis E (Function.update z j (z j - b)) i) ⊂
      Finset.univ.filter fun i => ¬ IsNonTightAxis E z i ∧ ¬ IsWitnessZeroAxis E z i := by
    refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨j, by simp [hj1, hj2], by simp [h3]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases eq_or_ne i j with rfl | hij
    · exact absurd h3 hi.2
    exact ⟨fun hn => hi.1 (h4 i hij hn), fun hw => hi.2 (h5 i hij hw)⟩
  obtain ⟨z', hz', hh, hnt, hall, hsep⟩ :=
    ih _ ((Finset.card_lt_card hsub).trans_eq hn) h1 (h4 m hmj hm) rfl
  refine ⟨z', hz', hh.trans h2, fun i hi => ?_, hall,
    fun x hx => hsep x (isSeparable_adjoinTuple_update_sub hbs hx)⟩
  have hij : i ≠ j := fun hij => hj1 (hij ▸ hi)
  obtain ⟨e1, e2⟩ := hnt i (h4 i hij hi)
  exact ⟨e1.trans (Function.update_of_ne hij _ _), e2⟩

/-- **Separable re-centring.** If the independent axes `z` over `E` of finite transcendence degree
have a non-tight axis `z m`, they can be re-centred as in `Charts.exists_recentred_axes` so that
every original axis `z i` is separable over `E(z')`, and so over `L_n(z n)` with
`L_n = E(z'_l : l ≠ n)` for every non-tight axis `z n`. -/
theorem exists_recentred_axes_sep [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) {m : Fin e}
    (hm : IsNonTightAxis E z m) :
    ∃ z' : Fin e → HahnSeries ℝ κ, IsHullIndependent E z' ∧
      algHull (adjoinTuple E z') = algHull (adjoinTuple E z) ∧
      (∀ i, IsNonTightAxis E z i → z' i = z i ∧ IsNonTightAxis E z' i) ∧
      (∀ i, IsNonTightAxis E z' i ∨ IsWitnessZeroAxis E z' i) ∧
      (∀ i, IsSeparable (adjoinTuple E z') (z i)) ∧
      ∀ n, IsNonTightAxis E z n → ∀ i,
        IsSeparable (adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ n} => z' l) (z n)) (z i) := by
  obtain ⟨z', hz', hh, hnt, hall, hsep⟩ := exists_recentred_axes_sep_aux hE hz hm
  have hs : ∀ i, IsSeparable (adjoinTuple E z') (z i) := fun i =>
    hsep _ (isSeparable_algebraMap (⟨z i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ :
      adjoinTuple E z))
  refine ⟨z', hz', hh, hnt, hall, hs, fun n hn i => ?_⟩
  rw [← (hnt n hn).1, ← adjoinTuple_eq_adjoinOne_ne]
  exact hs i

end Singularity.Charts
