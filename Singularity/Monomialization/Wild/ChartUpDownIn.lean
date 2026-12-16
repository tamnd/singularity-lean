/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.ResolvingChart
import Singularity.Monomialization.Wild.ChartAscentOut

/-!
# Charts up and down in the inside case

The sixth claim after Statement 16.6.4 of Volume 10 of the handbook, the charts up and down of
the inside wild case (value in the group). The state `(F, T)` has `|T| = 1` (the normalization
of W7), and the exchange of W8 and W9 gives a state `(l', U')` with `|U'| < 1` and an étale
generator `θ` with `F(T)(Z) = l'(U')(θ)` for the root `Z` of a unit Hensel datum `H` over a
finitely generated `B ⊆ F(T)`. A resolving chart `C'` for `(l', U', ψ')` is lifted to
`l'(U')(θ)` along `θ` (Proposition 13.3.4(a)), refined twice (Proposition 13.2.2(b)), and brought
down to `F(T)` along `Z` (Proposition 13.3.4(b)).

The book states the claim for every affine model `A` and every finite `Ψ` with only the
henselization equality and the identities of W10 as input. As stated there it is false: nothing
bounds `|T|`, and a resolving chart over `A[T]` forces `|T| ≤ 1`. Moreover the elements of `F`,
and so the generators of `A`, cannot be made monomials of charts that come from `C'` alone. The
form proved here follows the outside case (`Wild/ChartDescentOut.lean`): the monomial chart `S`
of `F` on which the exchange is built is given, with monomial denominators over `A` and `Ψ`
monomial in it (W12 takes `S` from `HasLM F`), `|T| = 1`, and the two facts that the book uses
without proof are named hypotheses:

* `IsInsideRemainder` (item W10c): the remainder `s` of the truncation and the factor `s₁` of
  `T ^ q - a' = μ U' (1 + U' s₁)` lie in the local ring of `A''[U', θ]`, not only in the
  henselization;
* `IsInsideDescentDatum` (item W9b): the unit Hensel datum of the descent, with the degree
  condition, `T`, the model of `S` and `Z` in the lifted ring, the monomial coordinates of `S`,
  the monomials of `H(0)` and monomial multipliers given by lifted monomials
  (`IsLiftedMonomial`).

## Main results

* `IsLiftedMonomial.isMonomial`: a lifted monomial is a monomial of every chart in whose ring the
  lifted ring lies, in which `U'` and the factors `p ∈ P` are monomials and which contains the
  small elements `m ∈ Q`.
* `exists_resolvingChart_of_exchanged`: a resolving chart for `(l', U', ψ')` over `A''` and
  `{μ} ∪ P` gives a resolving chart for `(F, T, ψ)` over `A` and `Ψ` in which `T ^ q - a'` is a
  monomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The ring of the lifted chart in the inside case: the local ring at the centre of
`A''[U', θ]`, for an affine model `A''` of `l'`, the new variable `U'` and the étale generator
`θ` of the ascent. -/
noncomputable def insideLiftRing (A'' : Subalgebra k (HahnSeries ℝ κ)) (U' θ : HahnSeries ℝ κ) :
    Subalgebra k (HahnSeries ℝ κ) :=
  localRing (Algebra.adjoin k (insert θ (insert U' (A'' : Set (HahnSeries ℝ κ)))))

/-- A lifted monomial: `b = u U'^n ∏_{p ∈ P} p^{e_p} ∏_{m ∈ Q} (1 + m)^{f_m}` with `u` a unit of
`R₀`. In a chart whose ring contains `R₀` and `Q`, in which `U'` and the elements of `P` are
monomials and `|m| < 1` for `m ∈ Q`, every lifted monomial is a monomial
(`IsLiftedMonomial.isMonomial`). -/
def IsLiftedMonomial (R₀ : Subalgebra k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ)
    (P Q : Finset (HahnSeries ℝ κ)) (b : HahnSeries ℝ κ) : Prop :=
  ∃ (u : HahnSeries ℝ κ) (n : ℤ) (e f : HahnSeries ℝ κ → ℤ), IsUnitIn R₀ u ∧
    b = u * U' ^ n * (∏ p ∈ P, p ^ e p) * ∏ m ∈ Q, (1 + m) ^ f m

/-- A lifted monomial is a monomial of a chart `D` whose ring contains `R₀` and the elements of
`Q`, in which `U'` and the elements of `P` are monomials, when `|m| < 1` for `m ∈ Q`: then
`1 + m` is a unit of `R_D`. -/
theorem IsLiftedMonomial.isMonomial {L : IntermediateField k (HahnSeries ℝ κ)} {D : Chart k κ}
    (hD : IsMonomialChart L D) {R₀ : Subalgebra k (HahnSeries ℝ κ)} (hR₀ : R₀ ≤ D.ring)
    {U' : HahnSeries ℝ κ} (hU' : IsMonomial D U') {P Q : Finset (HahnSeries ℝ κ)}
    (hP : ∀ p ∈ P, IsMonomial D p) (hQ : ∀ m ∈ Q, m ∈ D.ring ∧ absVal m < 1)
    {b : HahnSeries ℝ κ} (hb : IsLiftedMonomial R₀ U' P Q b) : IsMonomial D b := by
  obtain ⟨u, n, e, f, hu, rfl⟩ := hb
  have hz := hD.z_ne_zero
  refine isMonomial_mul hz (isMonomial_mul hz (isMonomial_mul hz
    (isMonomial_of_isUnitIn ⟨hR₀ hu.1, hu.2.1, hR₀ hu.2.2⟩) (isMonomial_zpow hz hU' n))
    (isMonomial_prod hz _ fun p hp => isMonomial_zpow hz (hP p hp) _))
    (isMonomial_prod hz _ fun m hm => isMonomial_zpow hz (isMonomial_of_isUnitIn
      ((isUnitIn_localRing_iff hD.model.2.2.2).2
        ⟨add_mem (one_mem _) (hQ m hm).1, Valuation.map_one_add_of_lt _ (hQ m hm).2⟩)) _)

/-- Item W10c of the inside case, the remainder in a chart ring: the remainder `s` of the
truncation `ψ(T) = ψ'(U') + U'^N s` (W10b) and the factor `s₁` of the linear term
`T^q - a' = μ U' (1 + U' s₁)` (W10a) lie in the ring `R₀` of the lifted chart, here the local
ring of `A''[U', θ]`, and not only in the henselization of `l'(U')`; `μ` is a nonzero element
of `l'`. The book uses this without proof. -/
structure IsInsideRemainder (l' : IntermediateField k (HahnSeries ℝ κ))
    (R₀ : Subalgebra k (HahnSeries ℝ κ)) (T U' a' μ s s₁ : HahnSeries ℝ κ) (q : ℕ) : Prop where
  /-- The remainder `s` of the truncation lies in `R₀`. -/
  s_mem : s ∈ R₀
  /-- The factor `s₁` of the linear term lies in `R₀`. -/
  s₁_mem : s₁ ∈ R₀
  /-- The leading coefficient `μ` of the linear term lies in `l'`. -/
  μ_mem : μ ∈ l'
  /-- The leading coefficient `μ` of the linear term is nonzero. -/
  μ_ne_zero : μ ≠ 0
  /-- The factorization of the linear term. -/
  pow_sub_eq : T ^ q - a' = μ * U' * (1 + U' * s₁)

/-- Item W9b of the inside case, the descent datum. Let `S` be the monomial chart of `F` on
which the exchange is built, `A''` an affine model of `l'`, `θ` the étale generator of the
ascent and `R₀ = insideLiftRing A'' U' θ` the ring of the lifted chart. The datum is a unit
Hensel datum `H` with root `Z` over a finitely generated `B ⊆ R₀` whose elements are quotients
`x / m` of elements of the local ring of `k[T, S]` with lifted monomial denominators `m`, such
that:
* `F(T)(Z) = l'(U')(θ)` and `deg H = [F(T)(Z) : F(T)]`;
* `T`, the model of `S` and `Z` lie in `R₀`;
* the elements of `P` are nonzero elements of `l'`, and the elements of `Q` are lifted monomials
  (over `P`) of absolute value less than `1`;
* the monomial coordinates of `S` are lifted monomials;
* `H(0) = ∑ r_t t` with `r_t ∈ R₀` and lifted monomials `t` of absolute value less than `1`;
* every element of `A''[U', θ]` has a lifted monomial multiplier in `k[S, B][T, Z]`.

The book uses this without proof; W8 and W9 give the field `F(T)(c')` only over
`F_i = k(z_j, j ≠ i)(T)`. -/
structure IsInsideDescentDatum (F l' : IntermediateField k (HahnSeries ℝ κ)) (S : Chart k κ)
    (A'' : Subalgebra k (HahnSeries ℝ κ)) (T U' θ : HahnSeries ℝ κ)
    (P Q : Finset (HahnSeries ℝ κ)) (B : Subalgebra k (HahnSeries ℝ κ))
    (H : (HahnSeries ℝ κ)[X]) (Z : HahnSeries ℝ κ) : Prop where
  /-- The coefficient algebra `B` is finitely generated. -/
  fg : B.FG
  /-- The coefficient algebra lies in the lifted ring. -/
  le_insideLiftRing : B ≤ insideLiftRing A'' U' θ
  /-- Every element of `B` is a quotient `x / m` of elements of the local ring of `k[T, S]`,
  where `m` is a nonzero lifted monomial. -/
  eq_div : ∀ b ∈ B, ∃ x m : HahnSeries ℝ κ,
    x ∈ localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) ∧
    m ∈ localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) ∧ m ≠ 0 ∧
    IsLiftedMonomial (insideLiftRing A'' U' θ) U' P Q m ∧ b = x / m
  /-- `H` is a unit Hensel datum over `B` with root `Z`. -/
  isUnitHenselDatumRoot : IsUnitHenselDatumRoot B H Z
  /-- The field of the lifted chart: `F(T)(Z) = l'(U')(θ)`. -/
  adjoinOne_eq : adjoinOne (adjoinOne F T) Z = adjoinOne (adjoinOne l' U') θ
  /-- The degree condition `deg H = [F(T)(Z) : F(T)]`. -/
  natDegree_eq : H.natDegree = (adjoinOne F T).relfinrank (adjoinOne (adjoinOne F T) Z)
  /-- `T` lies in the lifted ring. -/
  T_mem : T ∈ insideLiftRing A'' U' θ
  /-- The model of `S` lies in the lifted ring. -/
  model_le : S.model ≤ insideLiftRing A'' U' θ
  /-- The root `Z` lies in the lifted ring. -/
  Z_mem : Z ∈ insideLiftRing A'' U' θ
  /-- The factors `p ∈ P` are nonzero elements of `l'`. -/
  P_mem : ∀ p ∈ P, p ∈ l' ∧ p ≠ 0
  /-- The small factors `m ∈ Q` are lifted monomials over `P` with `|m| < 1`. -/
  Q_small : ∀ m ∈ Q, absVal m < 1 ∧ IsLiftedMonomial (insideLiftRing A'' U' θ) U' P ∅ m
  /-- The monomial coordinates of `S` are lifted monomials. -/
  coord : ∀ i, IsLiftedMonomial (insideLiftRing A'' U' θ) U' P Q (S.z i)
  /-- `H(0)` is a combination of small lifted monomials with coefficients in the lifted ring. -/
  eval_zero : ∃ (T₀ : Finset (HahnSeries ℝ κ)) (r : HahnSeries ℝ κ → HahnSeries ℝ κ),
    (∀ t ∈ T₀, IsLiftedMonomial (insideLiftRing A'' U' θ) U' P Q t ∧ absVal t < 1 ∧
      r t ∈ insideLiftRing A'' U' θ) ∧ H.eval 0 = ∑ t ∈ T₀, r t * t
  /-- Every element of `A''[U', θ]` has a lifted monomial multiplier in `k[S, B][T, Z]`. -/
  multiple : ∀ d ∈ Algebra.adjoin k (insert θ (insert U' (A'' : Set (HahnSeries ℝ κ)))),
    ∃ b ∈ Algebra.adjoin k (insert Z (insert T
        ((S.model : Set (HahnSeries ℝ κ)) ∪ (B : Set (HahnSeries ℝ κ))))),
      IsLiftedMonomial (insideLiftRing A'' U' θ) U' P Q b ∧
        d * b ∈ Algebra.adjoin k (insert Z (insert T
          ((S.model : Set (HahnSeries ℝ κ)) ∪ (B : Set (HahnSeries ℝ κ)))))

set_option maxHeartbeats 1000000 in
/-- **Charts up and down, value in the group** (item W11, the sixth claim after
Statement 16.6.4 of Volume 10, in the restated form). Let `S` be a monomial chart of `F` with
monomial denominators over `A`, in which every `f ∈ Ψ ⊆ F` is a monomial, let `|T| = 1`, and
let `(l', U')` be the exchanged state with `|U'| < 1`, an affine model `A''` of `l'`, and the
étale generator `θ`, a root of `G` with coefficients in `A''[U']`, `|G'(θ)| = 1` and
`|θ - θ₀| < 1` for some `θ₀ ∈ A''`. Assume the truncation `ψ(T) = ψ'(U') + U'^N s` with
`|U'|^N < |ψ'(U')|`, the remainder datum W10c and the descent datum W9b. Then every resolving
chart for `(l', U', ψ')` over `A''` and `{μ} ∪ P` gives a resolving chart `C` for
`(F, T, ψ)` over `A` and `Ψ` in which `T ^ q - a'` is a monomial.

The smallness of `C` for a polynomial `h` is not part of the claim: it follows from the monomial
`T ^ q - a'` by Lemma 15.5.1 (`resolvingChart_isSmallFor`) in W12. -/
theorem exists_resolvingChart_of_exchanged [DecidableEq (HahnSeries ℝ κ)]
    {F l' : IntermediateField k (HahnSeries ℝ κ)} {S : Chart k κ} (hS : IsMonomialChart F S)
    {A : Subalgebra k (HahnSeries ℝ κ)} (hSA : HasMonomialDenominators S A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ f ∈ Ψ, f ∈ F)
    (hSΨ : ∀ f ∈ Ψ, IsMonomial S f) {T U' θ θ₀ : HahnSeries ℝ κ} (hT : absVal T = 1)
    (hU' : absVal U' < 1) {A'' : Subalgebra k (HahnSeries ℝ κ)} (hA'' : IsAffineModelIn l' A'')
    {G : (HahnSeries ℝ κ)[X]}
    (hG : ∀ n, G.coeff n ∈ Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))))
    (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1) (hθ₀ : θ₀ ∈ A'')
    (hθθ₀ : absVal (θ - θ₀) < 1) {ψ : F[X]} {ψ' : l'[X]} {N : ℕ} {s : HahnSeries ℝ κ}
    (hψ : aeval T ψ = aeval U' ψ' + U' ^ N * s) (hN : absVal U' ^ N < absVal (aeval U' ψ'))
    {a' : F} {q : ℕ} {μ s₁ : HahnSeries ℝ κ}
    (hrem : IsInsideRemainder l' (insideLiftRing A'' U' θ) T U' a' μ s s₁ q)
    {P Q : Finset (HahnSeries ℝ κ)} {B : Subalgebra k (HahnSeries ℝ κ)}
    {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}
    (hdes : IsInsideDescentDatum F l' S A'' T U' θ P Q B H Z)
    {C' : Chart k κ} (hC' : IsResolvingChart l' U' ψ' A'' (insert μ P) C') :
    ∃ C : Chart k κ, IsResolvingChart F T ψ A Ψ C ∧ IsMonomial C (T ^ q - a') := by
  classical
  -- Step 1: the monomials of `C'`.
  have hC'm := hC'.isMonomialChart
  have hz' := hC'm.z_ne_zero
  have hC'1 : ∀ a ∈ C'.ring, absVal a ≤ 1 := fun _ ha =>
    absVal_le_one_of_mem_localRing hC'm.model.2.2.2 ha
  have hA''C' : ∀ x ∈ Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))), x ∈ C'.ring :=
    fun x hx => hC'.hasMonomialDenominators.1 hx
  have hU'C' : U' ∈ C'.ring := hA''C' _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ₀C' : θ₀ ∈ C'.ring := hA''C' _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hθ₀))
  have hμC' : IsMonomial C' μ := (hC'.isAdapted μ (Finset.mem_insert_self _ _)).1
  have hPC' : ∀ p ∈ P, IsMonomial C' p := fun p hp =>
    (hC'.isAdapted p (Finset.mem_insert_of_mem hp)).1
  have hU'mC' : IsMonomial C' U' := by
    obtain ⟨β, hβ, hβU, hUβ⟩ := hC'.exists_monomial hU'
    have hβ0 : β ≠ 0 := by
      obtain ⟨e, he, m, rfl⟩ := hβ
      exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz' i))
    have hu : IsUnitIn C'.ring (U' / β) := (isUnitIn_localRing_iff hC'm.model.2.2.2).2
      ⟨hUβ, by rw [map_div₀, ← hβU, div_self ((Valuation.ne_zero_iff _).2 hβ0)]⟩
    rw [show U' = β * (U' / β) by field_simp]
    exact isMonomial_mul hz' hβ (isMonomial_of_isUnitIn hu)
  -- Step 2: the ascent of `C'` along `θ` to a chart `D₁` of `F(T)(Z) = l'(U')(θ)`.
  have hHa := isUnitHenselDatumRoot_comp_X_add_C hC'1 (fun n => hA''C' _ (hG n)) hGθ hG' hθ₀C'
    hθθ₀
  obtain ⟨hD₁, hD₁ring, -, -, -, -, -, hmd₁⟩ := isMonomialChart_rootChart hC'm hHa
  rw [adjoinOne_sub_eq (le_adjoinOne l' U' (hA''.2.1 hθ₀)), ← hdes.adjoinOne_eq] at hD₁
  have hC'D₁ : C'.ring ≤ (rootChart C' (θ - θ₀)).ring := by
    rw [hD₁ring]
    exact le_localRing_adjoin_insert
  have hθD₁ : θ ∈ (rootChart C' (θ - θ₀)).ring := by
    have hZ : θ - θ₀ ∈ (rootChart C' (θ - θ₀)).ring := by
      rw [hD₁ring]
      exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    have h := add_mem hZ (hC'D₁ hθ₀C')
    rwa [sub_add_cancel] at h
  have hR₀D₁ : insideLiftRing A'' U' θ ≤ (rootChart C' (θ - θ₀)).ring :=
    localRing_le_localRing (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθD₁,
      Set.insert_subset_iff.2 ⟨hC'D₁ hU'C', fun x hx =>
        hC'D₁ (hA''C' _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)))⟩⟩))
  have hmonD₁ : ∀ f, IsMonomial C' f → IsMonomial (rootChart C' (θ - θ₀)) f :=
    fun f ⟨e, he, m, hf⟩ => ⟨e, ⟨hC'D₁ he.1, he.2.1, hC'D₁ he.2.2⟩, m, hf⟩
  -- Step 3: a toric refinement `D₂` of `D₁` in which `U'`, `μ`, `ψ'(U')`, `P` and `Q` are
  -- adapted; then `Q ⊆ R_{D₂}` and every lifted monomial is a monomial of `D₂`.
  obtain ⟨b₁, hD₂, hR₁, -, -, -, hmd₂, had₂, -⟩ := exists_toricRefinement hD₁
    (Q ∪ insert U' (insert μ (insert (aeval U' ψ') P))) fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert] at hf
      rcases hf with hf | hf | hf | hf | hf
      · exact (hdes.Q_small f hf).2.isMonomial hD₁ hR₀D₁ (hmonD₁ _ hU'mC')
          (fun p hp => hmonD₁ _ (hPC' p hp)) (by simp)
      · rw [hf]
        exact hmonD₁ _ hU'mC'
      · rw [hf]
        exact hmonD₁ _ hμC'
      · rw [hf]
        exact hmonD₁ _ hC'.isMonomial_aeval
      · exact hmonD₁ _ (hPC' f hf)
  set D₂ := toricChart (rootChart C' (θ - θ₀)) b₁ with hD₂def
  have hz₂ := hD₂.z_ne_zero
  have hR₀D₂ : insideLiftRing A'' U' θ ≤ D₂.ring := hR₀D₁.trans hR₁
  have hU'₂ : IsMonomial D₂ U' := (had₂ U' (by simp)).1
  have hψ'₂ : IsMonomial D₂ (aeval U' ψ') := (had₂ _ (by simp)).1
  have hP₂ : ∀ p ∈ P, IsMonomial D₂ p := fun p hp => (had₂ p (by simp [hp])).1
  have hQ₂ : ∀ m ∈ Q, m ∈ D₂.ring ∧ absVal m < 1 := fun m hm =>
    ⟨(had₂ m (by simp [hm])).2.1 (hdes.Q_small m hm).1.le, (hdes.Q_small m hm).1⟩
  have hlift₂ : ∀ b, IsLiftedMonomial (insideLiftRing A'' U' θ) U' P Q b → IsMonomial D₂ b :=
    fun b hb => hb.isMonomial hD₂ hR₀D₂ hU'₂ hP₂ hQ₂
  have hSD₂ : S.ring ≤ D₂.ring := localRing_le_localRing fun x hx => hR₀D₂ (hdes.model_le hx)
  have hΨ₂ : ∀ f ∈ Ψ, IsMonomial D₂ f := fun f hf =>
    isMonomial_of_subchart hS.model.2.2.2 hD₂.model.2.2.2 hz₂ hSD₂
      (fun i => hlift₂ _ (hdes.coord i)) (hSΨ f hf)
  -- Step 4: a toric refinement `D₃` of `D₂` in which the monomials of `H(0)`, `Ψ`, the
  -- coordinates of `S`, `U'`, `μ`, `ψ'(U')`, `U'^N / ψ'(U')` and `P` are adapted.
  obtain ⟨T₀, r, hT₀, hH0⟩ := hdes.eval_zero
  obtain ⟨b₂, hD₃, hR₂, -, -, -, hmd₃, had₃, -⟩ := exists_toricRefinement hD₂
    (T₀ ∪ Ψ ∪ Finset.univ.image S.z ∪ insert U' (insert μ (insert (aeval U' ψ')
      (insert (U' ^ N / aeval U' ψ') P)))) fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      rcases hf with ((hf | hf) | ⟨i, rfl⟩) | hf | hf | hf | hf | hf
      · exact hlift₂ _ (hT₀ f hf).1
      · exact hΨ₂ f hf
      · exact hlift₂ _ (hdes.coord i)
      · rw [hf]
        exact hU'₂
      · rw [hf]
        exact (had₂ μ (by simp)).1
      · rw [hf]
        exact hψ'₂
      · rw [hf, div_eq_mul_inv]
        exact isMonomial_mul hz₂ (isMonomial_pow hz₂ hU'₂ N) (isMonomial_inv hψ'₂)
      · exact hP₂ f hf
  set D₃ := toricChart D₂ b₂ with hD₃def
  have hz₃ := hD₃.z_ne_zero
  have hD₃1 : ∀ a ∈ D₃.model, absVal a ≤ 1 := hD₃.model.2.2.2
  have hR₀D₃ : insideLiftRing A'' U' θ ≤ D₃.ring := hR₀D₂.trans hR₂
  have hU'₃ : IsAdapted D₃ U' := had₃ U' (by simp)
  have hlift₃ : ∀ b, IsLiftedMonomial (insideLiftRing A'' U' θ) U' P Q b → IsMonomial D₃ b :=
    fun b hb => hb.isMonomial hD₃ hR₀D₃ hU'₃.1 (fun p hp => (had₃ p (by simp [hp])).1)
      fun m hm => ⟨hR₂ (hQ₂ m hm).1, (hQ₂ m hm).2⟩
  have hU'R₀ : U' ∈ insideLiftRing A'' U' θ :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  -- `ψ(T) = ψ'(U') (1 + (U'^N / ψ'(U')) s)` and `T^q - a' = μ U' (1 + U' s₁)` are monomials
  -- of `D₃`.
  have hψ0 : aeval U' ψ' ≠ 0 := fun h => by
    rw [h, map_zero] at hN
    exact absurd hN (not_lt.2 zero_le)
  have hψ₃ : IsMonomial D₃ (aeval T ψ) := by
    have hw := had₃ (U' ^ N / aeval U' ψ') (by simp)
    have hw1 : absVal (U' ^ N / aeval U' ψ') < 1 := by
      rw [map_div₀, map_pow]
      exact (div_lt_one (zero_le.trans_lt hN)).2 hN
    have hs₃ : s ∈ D₃.ring := hR₀D₃ hrem.s_mem
    have hws : absVal (U' ^ N / aeval U' ψ' * s) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le
        (absVal_le_one_of_mem_localRing hD₃1 hs₃)).trans_lt hw1
    have hu : IsUnitIn D₃.ring (1 + U' ^ N / aeval U' ψ' * s) :=
      (isUnitIn_localRing_iff hD₃1).2 ⟨add_mem (one_mem _) (mul_mem (hw.2.1 hw1.le) hs₃),
        Valuation.map_one_add_of_lt _ hws⟩
    rw [hψ, show aeval U' ψ' + U' ^ N * s = aeval U' ψ' * (1 + U' ^ N / aeval U' ψ' * s) by
      field_simp]
    exact isMonomial_mul hz₃ (had₃ _ (by simp)).1 (isMonomial_of_isUnitIn hu)
  have hq₃ : IsMonomial D₃ (T ^ q - a') := by
    have hs₁ : s₁ ∈ D₃.ring := hR₀D₃ hrem.s₁_mem
    have hws : absVal (U' * s₁) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le
        (absVal_le_one_of_mem_localRing hD₃1 hs₁)).trans_lt hU'
    have hu : IsUnitIn D₃.ring (1 + U' * s₁) :=
      (isUnitIn_localRing_iff hD₃1).2 ⟨add_mem (one_mem _) (mul_mem (hR₀D₃ hU'R₀) hs₁),
        Valuation.map_one_add_of_lt _ hws⟩
    rw [hrem.pow_sub_eq]
    exact isMonomial_mul hz₃ (isMonomial_mul hz₃ (had₃ μ (by simp)).1 hU'₃.1)
      (isMonomial_of_isUnitIn hu)
  -- Step 5: the algebra `E = k[T, S, B]` of the descent, which lies in `F(T)` and in `R₀`.
  have hTm : IsAffineModelIn (adjoinOne F T)
      (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) :=
    isAffineModelIn_adjoin_insert hS.model hT.le
  have hTRT : T ∈ localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hSRT : S.model ≤
      localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) := fun x hx =>
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  have hBK : B ≤ (adjoinOne F T).toSubalgebra := fun b hb => by
    obtain ⟨x, m, hx, hm, -, -, rfl⟩ := hdes.eq_div b hb
    exact (div_mem (hTm.localRing_subset hx) (hTm.localRing_subset hm) : x / m ∈ adjoinOne F T)
  obtain ⟨t, ht⟩ := hS.model.1.sup hdes.fg
  have htSB : ∀ x ∈ (t : Set (HahnSeries ℝ κ)), x ∈ S.model ⊔ B := fun x hx =>
    ht ▸ Algebra.subset_adjoin hx
  have hER₀ : Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) ≤
      insideLiftRing A'' U' θ :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hdes.T_mem, fun x hx =>
      (sup_le hdes.model_le hdes.le_insideLiftRing : S.model ⊔ B ≤ _) (htSB x hx)⟩)
  have hEK : Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) ≤
      (adjoinOne F T).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, fun x hx =>
      (sup_le (fun y hy => hTm.localRing_subset (hSRT hy)) hBK :
        S.model ⊔ B ≤ (adjoinOne F T).toSubalgebra) (htSB x hx)⟩)
  have hTE : T ∈ Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hSBE : S.model ⊔ B ≤ Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) := by
    rw [← ht]
    exact Algebra.adjoin_mono (Set.subset_insert _ _)
  have hBE : B ≤ Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :=
    le_sup_right.trans hSBE
  have hSE : S.model ≤ Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :=
    le_sup_left.trans hSBE
  -- Step 6: monomial denominators of `D₃` over `E[Z]`, through the lifted multipliers.
  have hden : HasMonomialDenominators D₃ (Algebra.adjoin k
      (insert Z (Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :
        Set (HahnSeries ℝ κ)))) := by
    have hW : Algebra.adjoin k (insert Z (insert T
        ((S.model : Set (HahnSeries ℝ κ)) ∪ (B : Set (HahnSeries ℝ κ))))) ≤
        Algebra.adjoin k (insert Z (Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :
          Set (HahnSeries ℝ κ))) := by
      have hEZ : ∀ x ∈ Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))),
          x ∈ Algebra.adjoin k (insert Z (Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :
            Set (HahnSeries ℝ κ))) := fun x hx =>
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
      refine Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨Algebra.subset_adjoin
        (Set.mem_insert _ _), Set.insert_subset_iff.2 ⟨hEZ _ hTE, Set.union_subset
          (fun x hx => hEZ _ (hSE hx)) fun x hx => hEZ _ (hBE hx)⟩⟩)
    have hθA : Algebra.adjoin k (insert (θ - θ₀)
        (Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))) : Set (HahnSeries ℝ κ))) ≤
        Algebra.adjoin k (insert θ (insert U' (A'' : Set (HahnSeries ℝ κ)))) :=
      Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨sub_mem
        (Algebra.subset_adjoin (Set.mem_insert _ _)) (Algebra.subset_adjoin
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hθ₀))),
        Algebra.adjoin_mono (Set.subset_insert _ _)⟩)
    refine hasMonomialDenominators_trans hz₃ (A := (Algebra.adjoin k (insert Z
      (Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))) :
        Set (HahnSeries ℝ κ)))).toSubring) ?_
      (hmd₃ _ (hmd₂ (Algebra.adjoin k (insert (θ - θ₀)
        (Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))) :
          Set (HahnSeries ℝ κ)))).toSubring (hmd₁ _ hC'.hasMonomialDenominators)))
      fun d hd => ?_
    · exact fun x hx => Algebra.adjoin_le (S := D₃.ring) (Set.insert_subset_iff.2
        ⟨hR₀D₃ hdes.Z_mem, fun x hx => hR₀D₃ (hER₀ hx)⟩) hx
    · obtain ⟨b, hb, hbl, hdb⟩ := hdes.multiple d (hθA hd)
      exact ⟨b, hW hb, hlift₃ b hbl, hW hdb⟩
  have hH0' : H.eval 0 / ∏ j, D₃.z j ∈ D₃.ring := by
    rw [hH0, Finset.sum_div]
    refine sum_mem fun t ht => ?_
    rw [mul_div_assoc]
    exact mul_mem (hR₀D₃ (hT₀ t ht).2.2) ((had₃ t (by simp [ht])).2.2 (hT₀ t ht).2.1)
  -- Step 7: the descent to a chart `C` of `F(T)`, by Proposition 13.3.4(b).
  obtain ⟨C, hCm, hCE, -, -, -, htr⟩ := exists_isMonomialChart_descent
    (⟨insert T t, by rw [Finset.coe_insert]⟩ :
      (Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ)))).FG)
    (fun x hx => hEK hx)
    (fun x hx => absVal_le_one_of_mem_localRing hD₃1 (hR₀D₃ (hER₀ hx)))
    (hdes.isUnitHenselDatumRoot.mono hBE) hdes.natDegree_eq hD₃ hden hH0'
  -- Step 8: `C` is a resolving chart for `(F, T, ψ; A, Ψ)`.
  have hFK := le_adjoinOne F T
  have hz := hCm.z_ne_zero
  have hSC : S.ring ≤ C.ring := localRing_le_localRing fun x hx => hCE.1 (hSE hx)
  have hSzC : ∀ i, IsMonomial C (S.z i) := fun i =>
    (htr _ (hFK (hS.model.localRing_subset (hS.z_mem i)))).1.2 (had₃ _ (by simp)).1
  have hRTC : localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))) ≤
      C.ring :=
    localRing_le_localRing (Algebra.adjoin_le (Set.insert_subset_iff.2
      ⟨hCE.1 hTE, fun x hx => hCE.1 (hSE hx)⟩))
  have hgen : ∀ y ∈ Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ))),
      HasMonomialMultiple C (Algebra.adjoin k (insert T (A : Set (HahnSeries ℝ κ)))) y :=
    fun y hy => HasMonomialMultiple.of_mem_adjoin hz (fun g hg => by
      rcases hg with hg | hg
      · rw [hg]
        exact .of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      · obtain ⟨c, hcA, hc, hgc⟩ := hSA.2 g (mem_localRing_of_mem hg)
        exact ⟨c, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hcA),
          isMonomial_of_subchart hS.model.2.2.2 hCm.model.2.2.2 hz hSC hSzC hc,
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ hgc)⟩) hy
  have hRTmult : ∀ x ∈ localRing (Algebra.adjoin k (insert T (S.model : Set (HahnSeries ℝ κ)))),
      HasMonomialMultiple C (Algebra.adjoin k (insert T (A : Set (HahnSeries ℝ κ)))) x := by
    rintro _ ⟨a, ha, c, hc, hc1, rfl⟩
    have hc0 : c ≠ 0 := fun h => by simp [h] at hc1
    have hcm : IsMonomial C c := isMonomial_of_isUnitIn ((isUnitIn_localRing_iff
      hCm.model.2.2.2).2 ⟨hRTC (mem_localRing_of_mem hc), hc1⟩)
    rw [div_eq_mul_inv]
    exact (hgen a ha).mul hz ((hgen c hc).inv hz hcm hc0)
  have hEmult : ∀ d ∈ Algebra.adjoin k (insert T (t : Set (HahnSeries ℝ κ))),
      HasMonomialMultiple C (Algebra.adjoin k (insert T (A : Set (HahnSeries ℝ κ)))) d := by
    have hBmult : ∀ x ∈ B,
        HasMonomialMultiple C (Algebra.adjoin k (insert T (A : Set (HahnSeries ℝ κ)))) x := by
      intro x hx
      obtain ⟨y, m, hy, hm, hm0, hml, rfl⟩ := hdes.eq_div x hx
      rw [div_eq_mul_inv]
      exact (hRTmult y hy).mul hz ((hRTmult m hm).inv hz
        ((htr m (hTm.localRing_subset hm)).1.2 (hlift₃ m hml)) hm0)
    have hSBmult : ∀ x ∈ S.model ⊔ B,
        HasMonomialMultiple C (Algebra.adjoin k (insert T (A : Set (HahnSeries ℝ κ)))) x := by
      intro x hx
      rw [← Algebra.adjoin_eq S.model, ← Algebra.adjoin_eq B, ← Algebra.adjoin_union] at hx
      exact HasMonomialMultiple.of_mem_adjoin hz (fun g hg => by
        rcases hg with hg | hg
        · exact hRTmult g (hSRT hg)
        · exact hBmult g hg) hx
    exact fun d hd => HasMonomialMultiple.of_mem_adjoin hz (fun g hg => by
      rcases hg with hg | hg
      · rw [hg]
        exact hRTmult T hTRT
      · exact hSBmult g (htSB g hg)) hd
  have haevalK : aeval T ψ ∈ adjoinOne F T := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact mul_mem (hFK (ψ.coeff i).2) (pow_mem mem_adjoinOne_self i)
  have hqK : T ^ q - (a' : HahnSeries ℝ κ) ∈ adjoinOne F T :=
    sub_mem (pow_mem mem_adjoinOne_self q) (hFK a'.2)
  refine ⟨C, ⟨hCm, ?_, fun f hf => (htr f (hFK (hΨ f hf))).2.1.2 (had₃ f (by simp [hf])),
    (htr _ haevalK).1.2 hψ₃, fun h => absurd h (by rw [hT]; exact lt_irrefl 1)⟩,
    (htr _ hqK).1.2 hq₃⟩
  exact hasMonomialDenominators_trans hz
    (A := (Algebra.adjoin k (insert T (A : Set (HahnSeries ℝ κ)))).toSubring)
    (fun x hx => Algebra.adjoin_le (S := C.ring) (Set.insert_subset_iff.2
      ⟨hCE.1 hTE, fun x hx => hSC (hSA.1 hx)⟩) hx) hCE hEmult

end Singularity.Monomialization
