/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Valuation.Kaplansky.Taylor

/-!
# Theorem 3 of Kaplansky: the algebraic type

Let `a` be a pseudo Cauchy sequence of algebraic type in a valued field `(K, v)`, with no pseudo limit in `K`. This file proves Theorem 3 of [Kap42]. Let `q` be a monic polynomial of smallest degree such that `v (q (a n))` is not eventually constant (`IsMinimalPoly`). Then `q` is irreducible of degree at least `2`, and the field `K(α) = K[X] / (q)` has a valuation `w` that extends `v`, with the root `α` a pseudo limit of `a`. The extension `(K(α), w)` is immediate and proper. The extension is unique: each root `x` of `q` in an extension `(L, u)` of `(K, v)` that is a pseudo limit of `a` gives a valued embedding of `K(α)` into `L` with `α ↦ x`.

## Main definitions

* `Singularity.Kaplansky.IsMinimalPoly v a q`: `q` is monic, `v (q (a n))` is not eventually constant, and `v (f (a n))` is eventually constant for each `f` of smaller degree.
* `Singularity.Kaplansky.adjoinRootValuation ha hq`: the valuation of `AdjoinRoot q`. The value of the class of `f` with `deg f < deg q` is the eventual value of `v (f (a n))`.
* `Singularity.Kaplansky.IsAlgebraicallyMaximal v`: `(K, v)` has no proper immediate algebraic extension with values in the same group.

## Main results

* `Singularity.Kaplansky.exists_isMinimalPoly`: a sequence of algebraic type has such a `q`.
* `Singularity.Kaplansky.IsMinimalPoly.irreducible`, `IsMinimalPoly.one_lt_natDegree`: `q` is irreducible, and `deg q ≥ 2` if `a` has no pseudo limit in `K`.
* `Singularity.Kaplansky.IsMinimalPoly.exists_strictAnti`: the value `v (q (a n))` is eventually strictly decreasing.
* `Singularity.Kaplansky.extends_adjoinRootValuation`, `Singularity.Kaplansky.isPseudoLimit_root`, `Singularity.Kaplansky.isImmediate_adjoinRootValuation`, `Singularity.Kaplansky.finrank_adjoinRoot`: the valuation extends `v`, the root is a pseudo limit, the extension is immediate, and it has degree `deg q ≥ 2` over `K`.
* `Singularity.Kaplansky.exists_algHom_adjoinRoot`: the uniqueness.
* `Singularity.Kaplansky.exists_root_isPseudoLimit`: in an algebraically closed extension `(L, u)` of `(K, v)`, some root of `q` is a pseudo limit of `a`.
* `Singularity.Kaplansky.exists_immediate_algebraic`: **Theorem 3 of [Kap42]**, and the handbook, Volume 9, Theorem 4.2.6. A pseudo Cauchy sequence of algebraic type without a pseudo limit in `K` gives a proper immediate algebraic extension of `K`.
* `Singularity.Kaplansky.IsAlgebraicallyMaximal.isTranscendentalType`: in an algebraically maximal valued field, each pseudo Cauchy sequence without a pseudo limit is of transcendental type.

## The proof

The polynomials of degree smaller than `deg q` have eventually constant values, and so have the Hasse derivatives of `q` of order `j ≥ 1`. Lemma 8 of [Kap42] then says that `v (q (a n))` is eventually strictly decreasing. A factorization `q = f g` with `0 < deg f, deg g` gives an eventually constant value of `q`, so `q` is irreducible. A monic `q` of degree `1` is `X - y`, and then `y` is a pseudo limit of `a` by Lemma 1.

For `y ∈ K(α)` let `r_y` be the remainder of degree smaller than `deg q`. The value `w y` is the eventual value of `v (r_y (a n))`. For the product, `r_y r_z = q d + r_{yz}` with `deg d < deg q`. The value of `q (a n) d (a n)` is eventually strictly decreasing or `0`, and the absorption lemma `eventually_lt_and_eq` gives `w (y z) = w y * w z`. The immediacy is the approximation `IsPseudoCauchy.eventually_evalVal_sub_lt` of Lemma 8: `w (y - r_y (a n)) < w y` for `n` large.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Theorem 3 and Lemma 9.
* The handbook, Volume 9, Theorem 4.2.6 and fact (K4) of Section 9.23.
-/

open Filter Polynomial

namespace Singularity.Kaplansky

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

omit [SuccOrder ι] [NoMaxOrder ι] in
theorem evalVal_zero : evalVal v a 0 = 0 := by
  simpa using evalVal_C (v := v) (a := a) 0

omit [SuccOrder ι] [NoMaxOrder ι] in
theorem evalVal_one : evalVal v a 1 = 1 := by
  simpa using evalVal_C (v := v) (a := a) 1

variable (v a) in
/-- **The minimal polynomial of a sequence of algebraic type** [Kap42, Section 3]. The polynomial `q` is monic, the value `v (q (a n))` is not eventually constant, and the value `v (f (a n))` is eventually constant for each `f` of smaller degree. -/
structure IsMinimalPoly (q : K[X]) : Prop where
  monic : q.Monic
  not_valEventuallyConst : ¬ ValEventuallyConst v a q
  valEventuallyConst_of_lt : ∀ f : K[X], f.natDegree < q.natDegree → ValEventuallyConst v a f

omit [SuccOrder ι] [NoMaxOrder ι] in
/-- A sequence of algebraic type has a minimal polynomial. -/
theorem exists_isMinimalPoly (h : IsAlgebraicType v a) : ∃ q, IsMinimalPoly v a q := by
  classical
  have hex : ∃ d, ∃ f : K[X], f.natDegree = d ∧ ¬ ValEventuallyConst v a f := by
    unfold IsAlgebraicType IsTranscendentalType at h
    push Not at h
    obtain ⟨f, hf⟩ := h
    exact ⟨_, f, rfl, hf⟩
  obtain ⟨f, hfd, hf⟩ := Nat.find_spec hex
  have hmin : ∀ g : K[X], g.natDegree < f.natDegree → ValEventuallyConst v a g := by
    intro g hg
    by_contra hg'
    exact Nat.find_min hex (hfd ▸ hg) ⟨g, rfl, hg'⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (by simpa using valEventuallyConst_C (v := v) (a := a) 0)
  have hlc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hf0)
  refine ⟨f * C f.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hf0, ?_, ?_⟩
  · intro hq
    apply hf
    have := hq.mul (valEventuallyConst_C f.leadingCoeff)
    rwa [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hf0), C_1, mul_one] at this
  · rw [natDegree_mul_C hlc]
    exact hmin

namespace IsMinimalPoly

variable {q : K[X]} (hq : IsMinimalPoly v a q)
include hq

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem natDegree_pos : 0 < q.natDegree := by
  by_contra h
  push Not at h
  apply hq.not_valEventuallyConst
  rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 h)]
  exact valEventuallyConst_C _

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem ne_one : q ≠ 1 := by
  intro h
  have := hq.natDegree_pos
  rw [h, natDegree_one] at this
  exact lt_irrefl 0 this

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem ne_zero : q ≠ 0 :=
  hq.monic.ne_zero

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem hasseConst : HasseConst v a q :=
  hasseConst_of_lt hq.valEventuallyConst_of_lt

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
/-- The polynomials of degree smaller than `deg q` have eventually constant values, and so have their Hasse derivatives. -/
theorem hasseConst_of_lt {f : K[X]} (hf : f.natDegree < q.natDegree) : HasseConst v a f :=
  Kaplansky.hasseConst_of_lt fun g hg => hq.valEventuallyConst_of_lt g (hg.trans hf)

omit [SuccOrder ι] [NoMaxOrder ι] in
/-- **The minimal polynomial is irreducible.** -/
theorem irreducible : Irreducible q := by
  rw [hq.monic.irreducible_iff_natDegree]
  refine ⟨hq.ne_one, fun f g hf hg hfg => ?_⟩
  by_contra h
  push Not at h
  have hdeg := hf.natDegree_mul hg
  rw [hfg] at hdeg
  have h1 : f.natDegree < q.natDegree := by omega
  have h2 : g.natDegree < q.natDegree := by omega
  apply hq.not_valEventuallyConst
  rw [← hfg]
  exact (hq.valEventuallyConst_of_lt f h1).mul (hq.valEventuallyConst_of_lt g h2)

/-- If `a` has no pseudo limit in `K`, then `deg q ≥ 2`. -/
theorem one_lt_natDegree (ha : IsPseudoCauchy v a) (hnl : ∀ y : K, ¬ IsPseudoLimit v a y) :
    1 < q.natDegree := by
  by_contra h
  have h1 : q.natDegree = 1 := by have := hq.natDegree_pos; omega
  apply hq.not_valEventuallyConst
  rw [hq.monic.eq_X_add_C h1, ← sub_neg_eq_add, ← C_neg]
  exact ha.valEventuallyConst_X_sub_C (hnl _)

/-- **The value of the minimal polynomial decreases strictly.** Eventually `v (q (a n)) = δ n` with `δ` strictly decreasing. -/
theorem exists_strictAnti (ha : IsPseudoCauchy v a) :
    ∃ δ : ι → Γ₀, StrictAnti δ ∧ ∀ᶠ n in atTop, v (q.eval (a n)) = δ n := by
  rcases ha.valEventuallyConst_or_strictAnti hq.hasseConst with h | h
  · exact absurd h hq.not_valEventuallyConst
  · exact h

end IsMinimalPoly

section AdjoinRoot

variable {q : K[X]}

/-- The remainder `r_y` of an element `y` of `K[X] / (q)`: the polynomial of degree smaller than `deg q` with class `y`. -/
noncomputable abbrev rep (hq : IsMinimalPoly v a q) : AdjoinRoot q →ₗ[K] K[X] :=
  AdjoinRoot.modByMonicHom hq.monic

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem rep_mk (hq : IsMinimalPoly v a q) (f : K[X]) : rep hq (AdjoinRoot.mk q f) = f %ₘ q :=
  AdjoinRoot.modByMonicHom_mk hq.monic f

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem mk_rep (hq : IsMinimalPoly v a q) (y : AdjoinRoot q) : AdjoinRoot.mk q (rep hq y) = y :=
  AdjoinRoot.mk_leftInverse hq.monic y

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem natDegree_rep_lt (hq : IsMinimalPoly v a q) (y : AdjoinRoot q) :
    (rep hq y).natDegree < q.natDegree := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [rep_mk]
  exact natDegree_modByMonic_lt f hq.monic hq.ne_one

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem rep_mk_of_lt (hq : IsMinimalPoly v a q) {f : K[X]} (hf : f.natDegree < q.natDegree) :
    rep hq (AdjoinRoot.mk q f) = f := by
  rw [rep_mk, (modByMonic_eq_self_iff hq.monic).2 (degree_lt_degree hf)]

/-- The product rule for the eventual values of the remainders. -/
theorem evalVal_modByMonic_mul (ha : IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) {f g : K[X]}
    (hf : f.natDegree < q.natDegree) (hg : g.natDegree < q.natDegree) :
    evalVal v a ((f * g) %ₘ q) = evalVal v a f * evalVal v a g := by
  have hfc := hq.valEventuallyConst_of_lt f hf
  have hgc := hq.valEventuallyConst_of_lt g hg
  set d := (f * g) /ₘ q with hd
  have hsplit := modByMonic_add_div (f * g) q
  rw [← hd] at hsplit
  have hdeg : d.natDegree < q.natDegree := by
    rw [hd, natDegree_divByMonic _ hq.monic]
    have := natDegree_mul_le (p := f) (q := g)
    omega
  have hdc := hq.valEventuallyConst_of_lt d hdeg
  have hrc := hq.valEventuallyConst_of_lt ((f * g) %ₘ q)
    (natDegree_modByMonic_lt _ hq.monic hq.ne_one)
  by_cases hd0 : evalVal v a d = 0
  · rw [(ha.evalVal_eq_zero_iff hdc).1 hd0, mul_zero, add_zero] at hsplit
    rw [hsplit, evalVal_mul hfc hgc]
  obtain ⟨δ, hδ, hev⟩ := hq.exists_strictAnti ha
  exact (eventually_lt_and_eq v (y := fun n => ((f * g) %ₘ q).eval (a n))
    (w := fun n => (f * g).eval (a n)) (strictAnti_mul_const hδ hd0)
    ((hev.and hdc.eventually_eq).mono fun n hn => by
      have : ((f * g) %ₘ q).eval (a n) - (f * g).eval (a n) = -(q.eval (a n) * d.eval (a n)) := by
        have h' := congrArg (eval (a n)) hsplit
        rw [eval_add, eval_mul] at h'
        rw [← h']
        ring
      rw [this, v.map_neg, map_mul, hn.1, hn.2])
    (hfc.mul hgc).eventually_eq hrc.eventually_eq).1.trans (evalVal_mul hfc hgc)

/-- **The valuation of `K[X] / (q)`** (Theorem 3 of [Kap42]). The value of `y` is the eventual value of `v (r_y (a n))`, for the remainder `r_y` of degree smaller than `deg q`. -/
noncomputable def adjoinRootValuation (ha : IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) :
    Valuation (AdjoinRoot q) Γ₀ where
  toFun y := evalVal v a (rep hq y)
  map_zero' := by rw [map_zero, evalVal_zero]
  map_one' := by
    rw [← map_one (AdjoinRoot.mk q), rep_mk_of_lt hq (by rw [natDegree_one]; exact hq.natDegree_pos),
      evalVal_one]
  map_mul' y z := by
    conv_lhs => rw [← mk_rep hq y, ← mk_rep hq z, ← map_mul, rep_mk]
    exact evalVal_modByMonic_mul ha hq (natDegree_rep_lt hq y) (natDegree_rep_lt hq z)
  map_add_le_max' y z := by
    rw [map_add]
    exact evalVal_add_le (hq.valEventuallyConst_of_lt _ (natDegree_rep_lt hq y))
      (hq.valEventuallyConst_of_lt _ (natDegree_rep_lt hq z))
      (hq.valEventuallyConst_of_lt _ (lt_of_le_of_lt (natDegree_add_le _ _)
        (max_lt (natDegree_rep_lt hq y) (natDegree_rep_lt hq z))))

theorem adjoinRootValuation_apply (ha : IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (y : AdjoinRoot q) : adjoinRootValuation ha hq y = evalVal v a (rep hq y) :=
  rfl

theorem adjoinRootValuation_mk (ha : IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) {f : K[X]}
    (hf : f.natDegree < q.natDegree) :
    adjoinRootValuation ha hq (AdjoinRoot.mk q f) = evalVal v a f := by
  rw [adjoinRootValuation_apply, rep_mk_of_lt hq hf]

/-- The valuation of `K[X] / (q)` extends `v`. -/
theorem extends_adjoinRootValuation [Fact (Irreducible q)] (ha : IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) :
    Extends v (adjoinRootValuation ha hq) := fun c => by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C,
    adjoinRootValuation_mk ha hq (by rw [natDegree_C]; exact hq.natDegree_pos), evalVal_C]

/-- The root `α` of `q` is a pseudo limit of `a`, if `deg q ≥ 2`. -/
theorem isPseudoLimit_root [Fact (Irreducible q)] (ha : IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (h1 : 1 < q.natDegree) :
    IsPseudoLimit (adjoinRootValuation ha hq) (fun n => algebraMap K (AdjoinRoot q) (a n))
      (AdjoinRoot.root q) := by
  rw [ha.isPseudoLimit_map_iff (extends_adjoinRootValuation ha hq)]
  intro n
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_sub,
    adjoinRootValuation_mk ha hq (by rw [natDegree_X_sub_C]; exact h1), ha.evalVal_X_sub_C]

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
/-- The degree of `K[X] / (q)` over `K` is `deg q`. -/
theorem finrank_adjoinRoot (hq : IsMinimalPoly v a q) :
    Module.finrank K (AdjoinRoot q) = q.natDegree := by
  rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem finite_adjoinRoot (hq : IsMinimalPoly v a q) : Module.Finite K (AdjoinRoot q) :=
  (AdjoinRoot.powerBasis hq.ne_zero).finite

/-- **The extension `K[X] / (q)` is immediate** (Theorem 3 of [Kap42]). -/
theorem isImmediate_adjoinRootValuation [Fact (Irreducible q)] (ha : IsPseudoCauchy v a)
    (hq : IsMinimalPoly v a q) : IsImmediate v (adjoinRootValuation ha hq) := by
  refine ⟨extends_adjoinRootValuation ha hq, fun y hy => ?_⟩
  set f := rep hq y with hf
  have hfd := natDegree_rep_lt hq y
  have hfc := hq.valEventuallyConst_of_lt f hfd
  have hf0 : evalVal v a f ≠ 0 := by
    rw [ne_eq, ha.evalVal_eq_zero_iff hfc]
    intro h
    apply hy
    rw [← mk_rep hq y, ← hf, h, map_zero]
  obtain ⟨n, hn⟩ := (ha.eventually_evalVal_sub_lt (hq.hasseConst_of_lt hfd) hfc hf0).exists
  refine ⟨f.eval (a n), ?_⟩
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C]
  conv_lhs => rw [← mk_rep hq y, ← hf, ← map_sub]
  rw [adjoinRootValuation_mk ha hq (by rw [natDegree_sub_C]; exact hfd), adjoinRootValuation_apply,
    ← hf]
  exact hn.2

/-- The image of `K` in `K[X] / (q)` is not all of `K[X] / (q)`, if `deg q ≥ 2`. -/
theorem not_surjective_algebraMap_adjoinRoot (h1 : 1 < q.natDegree) :
    ¬ Function.Surjective (algebraMap K (AdjoinRoot q)) := by
  rintro hs
  obtain ⟨c, hc⟩ := hs (AdjoinRoot.root q)
  have h0 : AdjoinRoot.mk q (X - C c) = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hc, sub_self]
  rw [AdjoinRoot.mk_eq_zero] at h0
  have := natDegree_le_of_dvd h0 (X_sub_C_ne_zero c)
  rw [natDegree_X_sub_C] at this
  omega

section Uniqueness

variable {L : Type*} [Field L] [Algebra K L] {u : Valuation L Γ₀}

/-- **The uniqueness in Theorem 3 of [Kap42].** Let `(L, u)` extend `(K, v)`, and let `x ∈ L` be a root of `q` and a pseudo limit of `a`. Then the `K`-algebra map `K[X] / (q) → L` with `α ↦ x` keeps the values. -/
theorem exists_algHom_adjoinRoot (hu : Extends v u) (ha : IsPseudoCauchy v a)
    (hq : IsMinimalPoly v a q) {x : L} (hxq : aeval x q = 0)
    (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x) :
    ∃ φ : AdjoinRoot q →ₐ[K] L, φ (AdjoinRoot.root q) = x ∧
      ∀ y, u (φ y) = adjoinRootValuation ha hq y := by
  have h : eval₂ (↑(Algebra.ofId K L) : K →+* L) x q = 0 := by simpa [aeval_def] using hxq
  set φ := AdjoinRoot.liftAlgHom q (Algebra.ofId K L) x h
  have hroot : φ (AdjoinRoot.root q) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨φ, hroot, fun y => ?_⟩
  have hfd := natDegree_rep_lt hq y
  conv_lhs => rw [← mk_rep hq y, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, hroot]
  rw [ha.valuation_aeval_eq_evalVal hu hx (hq.hasseConst_of_lt hfd)
    (hq.valEventuallyConst_of_lt _ hfd), adjoinRootValuation_apply]

end Uniqueness

end AdjoinRoot

section Roots

variable {L : Type*} [Field L] [Algebra K L] {u : Valuation L Γ₀}

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
/-- A product of factors `b n - γ` with eventually constant values has an eventually constant value. -/
theorem exists_eventually_eval_prod_eq {b : ι → L} (s : Multiset L)
    (hs : ∀ γ ∈ s, ∃ c, ∀ᶠ n in atTop, u (b n - γ) = c) :
    ∃ c, ∀ᶠ n in atTop, u ((s.map fun γ => X - C γ).prod.eval (b n)) = c := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, Eventually.of_forall fun n => by simp⟩
  | cons γ s ih =>
    obtain ⟨c₁, h₁⟩ := hs γ (Multiset.mem_cons_self γ s)
    obtain ⟨c₂, h₂⟩ := ih fun γ' hγ' => hs γ' (Multiset.mem_cons_of_mem hγ')
    refine ⟨c₁ * c₂, (h₁.and h₂).mono fun n hn => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, eval_sub, eval_X, eval_C, hn.1,
      hn.2]

/-- **A root of `q` that is a pseudo limit.** Let `(L, u)` be an extension of `(K, v)` where `q` splits, for example an algebraically closed one. Then some root of `q` in `L` is a pseudo limit of `a`. -/
theorem exists_root_isPseudoLimit (hu : Extends v u) (ha : IsPseudoCauchy v a) {q : K[X]}
    (hq : IsMinimalPoly v a q) (hs : (q.map (algebraMap K L)).Splits) :
    ∃ x : L, aeval x q = 0 ∧ IsPseudoLimit u (fun n => algebraMap K L (a n)) x := by
  by_contra hcon
  push Not at hcon
  apply hq.not_valEventuallyConst
  set Q := q.map (algebraMap K L) with hQ
  have hQm : Q.Monic := hq.monic.map _
  have hprod := hs.eq_prod_roots_of_monic hQm
  have hfac : ∀ γ ∈ Q.roots, ∃ c, ∀ᶠ n in atTop, u (algebraMap K L (a n) - γ) = c := by
    intro γ hγ
    have hγq : aeval γ q = 0 := by
      rw [aeval_def, ← eval_map, ← hQ]
      exact (mem_roots hQm.ne_zero).1 hγ
    rcases eventually_const_or_forall_eq u (b := fun n => algebraMap K L (a n))
      (fun m n hmn => by rw [← map_sub, hu, ha.valuation_sub_eq_gap hmn])
      ha.gap_strictAnti γ with ⟨M, c, hM⟩ | hlim
    · exact ⟨c, eventually_atTop.2 ⟨M, fun n hn => by rw [u.map_sub_swap]; exact (hM n hn).1⟩⟩
    · exact absurd ((ha.isPseudoLimit_map_iff hu).2 hlim) (hcon γ hγq)
  obtain ⟨c, hc⟩ := exists_eventually_eval_prod_eq Q.roots hfac
  refine ⟨c, hc.mono fun n hn => ?_⟩
  rw [← hu, ← eval₂_at_apply, ← eval_map, ← hQ, ← hn, ← hprod]

end Roots

section Main

universe w

variable {K : Type w} [Field K] {v : Valuation K Γ₀} {a : ι → K}

/-- **Theorem 3 of [Kap42]**, and the handbook, Volume 9, Theorem 4.2.6. Let `a` be a pseudo Cauchy sequence of algebraic type with no pseudo limit in `K`. Then `K` has a proper immediate algebraic extension `(L, w)` in which `a` has a pseudo limit. The extension is `K[X] / (q)` for the minimal polynomial `q` of `a`. -/
theorem exists_immediate_algebraic (ha : IsPseudoCauchy v a) (hal : IsAlgebraicType v a)
    (hnl : ∀ y : K, ¬ IsPseudoLimit v a y) :
    ∃ (L : Type w) (_ : Field L) (_ : Algebra K L) (w : Valuation L Γ₀),
      IsImmediate v w ∧ Algebra.IsAlgebraic K L ∧ Module.Finite K L ∧
        ¬ Function.Surjective (algebraMap K L) ∧
        ∃ x : L, IsPseudoLimit w (fun n => algebraMap K L (a n)) x := by
  obtain ⟨q, hq⟩ := exists_isMinimalPoly hal
  have : Fact (Irreducible q) := ⟨hq.irreducible⟩
  have := finite_adjoinRoot hq
  exact ⟨AdjoinRoot q, inferInstance, inferInstance, adjoinRootValuation ha hq,
    isImmediate_adjoinRootValuation ha hq, Algebra.IsAlgebraic.of_finite K _, inferInstance,
    not_surjective_algebraMap_adjoinRoot (hq.one_lt_natDegree ha hnl),
    AdjoinRoot.root q, isPseudoLimit_root ha hq (hq.one_lt_natDegree ha hnl)⟩

variable (v) in
/-- **An algebraically maximal valued field.** Each immediate algebraic extension `(L, w)` of `(K, v)`, with values in the same group and `L` in the same universe, is `K`: the map `K → L` is onto. -/
def IsAlgebraicallyMaximal : Prop :=
  ∀ (L : Type w) [Field L] [Algebra K L] (w : Valuation L Γ₀), Algebra.IsAlgebraic K L →
    IsImmediate v w → Function.Surjective (algebraMap K L)

/-- **Kaplansky: algebraic maximality and the transcendental type** [Kap42, Theorem 3]. In an algebraically maximal valued field, each pseudo Cauchy sequence without a pseudo limit is of transcendental type. -/
theorem IsAlgebraicallyMaximal.isTranscendentalType (hmax : IsAlgebraicallyMaximal v)
    (ha : IsPseudoCauchy v a) (hnl : ∀ y : K, ¬ IsPseudoLimit v a y) :
    IsTranscendentalType v a := by
  by_contra hal
  obtain ⟨L, _, _, w, hi, halg, _, hns, _⟩ := exists_immediate_algebraic ha hal hnl
  exact hns (hmax L w halg hi)

end Main

end Singularity.Kaplansky
