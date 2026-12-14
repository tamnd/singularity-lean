/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.LocalUniformization
import Singularity.Monomialization.Abhyankar.Separable
import Singularity.Monomialization.Induction.BigFieldInvariants
import Singularity.Valuation.Abhyankar.ResidueField

/-!
# Abhyankar valuations of rank one have local uniformization

Remark 13.4.6 of Volume 10 of the handbook: over a field `k` of any characteristic, Theorem 13.4.5 recovers the rank one case of the theorem of Knaf and Kuhlmann, Theorem 4.3.3 [KK05, Theorem 1.1]. Let `K/k` be a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`, with residue field separably generated over `k` (automatic over a perfect field). Then `V` has local uniformization, and even local uniformization with monomial data.

## The proof

This is the book's. Let `|·|_V` be a real absolute value with valuation ring `V`. By Proposition 13.1.10(a), here Proposition 14.1.1(b) for Abhyankar valuations (`IsBigFieldConstants.exists_isometric_invariants_of_trdeg_le`), which holds in every characteristic without the theorem of Kaplansky, `(K, |·|_V)` embeds isometrically into the big field `Ω = κ((t^ℝ))` as a function field `σ(K)` with the transcendence degree, the rational rank and the residue transcendence degree of `V`. Since `V` is an Abhyankar valuation, `σ(K)` has corank `0`, and its residue field is that of `V`, so it has LM by Theorem 13.4.5 (`lm_of_corank_eq_zero_of_isSeparablyGenerated`), and Theorem 13.1.11 (`statementM_of_hasLM`) gives a regular local ring at the centre of `V` on an affine model containing a given one, in which the elements of a given finite set are units times monomials.

## Main results

* `nonempty_algEquiv_residueField`: a real absolute value with valuation ring `V` has the residue field of `V`.
* `trdeg_residueField_eq_residueTrdeg`: a real absolute value with valuation ring `V` has the residue transcendence degree of `V`.
* `corank_fieldRange_eq_zero`: the image of an Abhyankar valuation of rank one in `Ω` has corank `0`.
* `exists_isometric_of_isAbhyankarValuation`: the image in `Ω` of an Abhyankar valuation of rank one has corank `0` and the residue field of the valuation.
* `isSeparablyGenerated_of_isAbhyankarValuation`: a function field with an Abhyankar valuation of rank one whose residue field is separably generated over `k` is separably generated over `k`.
* `monomializationRatRank_of_isAbhyankarValuation`: the conclusion of Statement M for an Abhyankar valuation of rank one, with no hypothesis.
* `hasMonomialLocalUniformization_of_isAbhyankarValuation`: local uniformization with monomial data.
* `hasLocalUniformization_of_isAbhyankarValuation`: Remark 13.4.6, the rank one case of Theorem 4.3.3 over a perfect field.
* `hasLocalUniformization_of_isAbhyankarValuation_of_isSeparablyGenerated`: the rank one case of Theorem 4.3.3 over any field, for a residue field separably generated over `k`. The other results above have versions with this suffix too.

## Choices

An Abhyankar valuation is `Singularity.IsAbhyankarValuation` of `Statements/LocalUniformization.lean`, the form used by the statement `localUniformization_abhyankar` of Theorem 4.3.3. The separability of the residue field asked there is `Algebra.IsSeparablyGenerated k (ResidueField V)`: the residue field is finitely generated (`IsAbhyankarValuation.fg_residueField`), so it is separable over `k` exactly when it is separably generated. It holds over a perfect field, so the versions without the suffix `_of_isSeparablyGenerated` assume `k` perfect instead. The isometric embedding into `Ω` uses equality in the inequality of Abhyankar in place of the theorem of Kaplansky, so every characteristic is allowed.

## Higher rank

The case of higher rank is `Singularity.IsAbhyankarValuation.hasLocalUniformization` (`Abhyankar/PerfectUniformization.lean`).
-/

open NNReal IsLocalRing TensorProduct

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

/-- A real absolute value `v` of `K`, trivial on `k`, whose valuation ring is `V` has the residue field of `V`: the residue fields of `V` and of `v` are the same field over `k`. -/
theorem nonempty_algEquiv_residueField {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (v : ValuedField.AbsValue k K) (hV : v.ring = V) :
    Nonempty (ResidueField V ≃ₐ[k] v.ResidueField) := by
  let e : V ≃+* v.ring :=
    { toFun := fun a => ⟨a, by rw [hV]; exact a.2⟩
      invFun := fun b => ⟨b, by rw [← hV]; exact b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f : ResidueField V ≃ₐ[k] v.ResidueField :=
    AlgEquiv.ofRingEquiv (f := ResidueField.mapEquiv e) fun c => by
      change ResidueField.map (e : V →+* v.ring) (residue V (algebraMap k V c)) =
        residue v.ring (v.groundHom c)
      rw [ResidueField.map_residue]
      congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply k V K c).symm
  exact ⟨f⟩

/-- A real absolute value `v` of `K`, trivial on `k`, whose valuation ring is `V` has the residue transcendence degree of `V` (`nonempty_algEquiv_residueField`). -/
theorem trdeg_residueField_eq_residueTrdeg {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (v : ValuedField.AbsValue k K) (hV : v.ring = V) :
    Algebra.trdeg k (ResidueField V) = v.residueTrdeg := by
  obtain ⟨f⟩ := nonempty_algEquiv_residueField v hV
  exact f.trdeg_eq

variable {κ : Type u} [Field κ] [Algebra k κ]

/-- The image of an Abhyankar valuation in `Ω` has corank `0`. Let `V` be a valuation ring of `K` with `rr(V) + s(V) = trdeg_k K`, let `v` be a real absolute value with valuation ring `V`, and let `σ : K → Ω` be an isometric `k`-embedding whose image has the transcendence degree and the residue transcendence degree of `(K, v)`. Then `cork σ(K) = 0`: the rational rank of `σ(K)` is that of `V` (`rank_valueGroup_eq_rank_span`). -/
theorem corank_fieldRange_eq_zero (hK : IsFunctionField k K) {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K] (hA : Singularity.IsAbhyankarValuation k V)
    (v : ValuedField.AbsValue k K) (hvV : ∀ a, v.val a ≤ 1 ↔ a ∈ V)
    (σ : K →ₐ[k] HahnSeries ℝ κ) (hσ : ∀ a, absVal (σ a) = v.val a)
    (htr : Algebra.trdeg k σ.fieldRange = Algebra.trdeg k K)
    (hs : Charts.residueTrdeg σ.fieldRange = v.residueTrdeg) :
    corank σ.fieldRange = 0 := by
  have hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → (σ (x * y)).order = (σ x).order + (σ y).order :=
    fun x y hx hy => by
      rw [map_mul, HahnSeries.order_mul ((map_ne_zero σ).2 hx) ((map_ne_zero σ).2 hy)]
  have heq : ∀ x y : K, x ≠ 0 → y ≠ 0 →
      ((σ x).order = (σ y).order ↔ V.valuation x = V.valuation y) := by
    intro x y hx hy
    rw [valuation_eq_iff_div_le_one V.valuation hx hy, V.valuation_le_one_iff,
      V.valuation_le_one_iff, ← hvV, ← hvV, ← valuation_eq_iff_div_le_one v.val hx hy, ← hσ,
      ← hσ, absVal_of_ne_zero ((map_ne_zero σ).2 hx), absVal_of_ne_zero ((map_ne_zero σ).2 hy),
      Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
      neg_inj]
  have horders : {a : ℝ | ∃ f ∈ σ.fieldRange, f ≠ 0 ∧ f.order = a} =
      {a | ∃ x : K, x ≠ 0 ∧ (σ x).order = a} := by
    ext a
    constructor
    · rintro ⟨f, hf, hf0, rfl⟩
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact ⟨x, fun h => hf0 (by rw [h, map_zero]), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨σ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩, (map_ne_zero σ).2 hx, rfl⟩
  have hrr : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) =
      Cardinal.lift.{u} (Charts.ratRank σ.fieldRange) := by
    rw [rank_valueGroup_eq_rank_span V (fun x => (σ x).order) hmul heq, ← horders]
    rfl
  have hring : v.ring = V := by
    ext a
    exact v.mem_ring.trans (hvV a)
  -- `trdeg_k σ(K) = rr σ(K) + s σ(K)`, all finite.
  have hsum : Algebra.trdeg k σ.fieldRange =
      Cardinal.lift.{u} (Charts.ratRank σ.fieldRange) + Charts.residueTrdeg σ.fieldRange := by
    rw [htr, ← hA, hrr, hs, trdeg_residueField_eq_residueTrdeg v hring]
  have hfin : Algebra.trdeg k σ.fieldRange < Cardinal.aleph0 :=
    htr ▸ trdeg_lt_aleph0_of_isFunctionField hK
  rw [hsum] at hfin
  obtain ⟨hr, hs'⟩ := Cardinal.add_lt_aleph0_iff.1 hfin
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hr
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hs'
  have hn' : Charts.ratRank σ.fieldRange = n := Cardinal.lift_eq_nat_iff.1 hn
  unfold corank
  rw [hsum, hn, hm, hn', ← Nat.cast_add, Cardinal.toNat_natCast, Cardinal.toNat_natCast,
    Cardinal.toNat_natCast]
  omega

/-- **The image in `Ω` of an Abhyankar valuation of rank one.** Let `K/k` be a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`, with residue field separably generated over `k`. Then there are a big field `Ω = κ((t^ℝ))`, algebraically closed, a real absolute value `v` of `K` with valuation ring `V` and an isometric embedding `σ` of `(K, v)` into `Ω` over `k` whose image is a function field in `Ω` of corank `0` (`corank_fieldRange_eq_zero`) with residue field separably generated over `k` (`nonempty_algEquiv_residueField_fieldRange`). -/
theorem exists_isometric_of_isAbhyankarValuation
    (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    [Algebra.IsSeparablyGenerated k (ResidueField V)] (hV : Nonempty V.valuation.RankOne)
    (hA : Singularity.IsAbhyankarValuation k V) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (_ : IsAlgClosed (HahnSeries ℝ κ))
      (v : Valuation K ℝ≥0) (_ : ∀ a, v a ≤ 1 ↔ a ∈ V) (σ : K →ₐ[k] HahnSeries ℝ κ)
      (_ : ∀ a, absVal (σ a) = v a), IsFunctionFieldIn σ.fieldRange ∧
        corank σ.fieldRange = 0 ∧ Algebra.IsSeparablyGenerated k (residueField σ.fieldRange) := by
  obtain ⟨hR⟩ := hV
  have hkV : ∀ c : k, algebraMap k K c ∈ V := fun c =>
    IsScalarTower.algebraMap_apply k V K c ▸ (algebraMap k V c).2
  -- The absolute value: the rank one valuation of `V` read in `ℝ≥0`.
  let v : Valuation K ℝ≥0 :=
    V.valuation.restrict.map
      { Valuation.RankOne.hom V.valuation with
        monotone' := (Valuation.RankOne.strictMono V.valuation).monotone }
  have hle : ∀ a b, v a ≤ v b ↔ V.valuation a ≤ V.valuation b := fun a b =>
    (Valuation.RankOne.strictMono V.valuation).le_iff_le.trans (Valuation.restrict_le_iff _)
  have hvV : ∀ a, v a ≤ 1 ↔ a ∈ V := fun a => by
    have h1 := hle a 1
    rwa [map_one, map_one, V.valuation_le_one_iff] at h1
  have hv1 : ∀ x : K, x ≠ 0 → x ∈ V → x⁻¹ ∈ V → v x = 1 := fun x hx h h' => by
    have h'' := (hvV _).2 h'
    rw [map_inv₀] at h''
    exact le_antisymm ((hvV x).2 h) ((inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hx))).1 h'')
  have hvk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1 := fun c hc =>
    hv1 _ ((map_ne_zero _).2 hc) (hkV c) (by rw [← map_inv₀]; exact hkV _)
  -- The absolute value is nontrivial.
  obtain ⟨r, hr0, hr1⟩ := Valuation.RankOne.nontrivial V.valuation
  have hr : r ≠ 0 := by simpa using hr0
  have hvr : v r ≠ 1 := fun hvr => hr1 <| le_antisymm
    (by simpa using (hle r 1).1 (by rw [hvr, map_one]))
    (by simpa using (hle 1 r).1 (by rw [hvr, map_one]))
  have hring : (⟨v, hvk⟩ : ValuedField.AbsValue k K).ring = V := by
    ext a
    exact (ValuedField.AbsValue.mem_ring _).trans (hvV a)
  -- Equality in the inequality of Abhyankar, read for `v`.
  have hpos : ∀ x : K, x ≠ 0 → (0 : ℝ) < v x := fun x hx =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero v).2 hx))
  have hrr : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) =
      Cardinal.lift.{u} (⟨v, hvk⟩ : ValuedField.AbsValue k K).ratRank := by
    rw [rank_valueGroup_eq_rank_span V (fun x => Real.log (v x : ℝ))
      (fun x y hx hy => by
        rw [map_mul, NNReal.coe_mul, Real.log_mul (hpos x hx).ne' (hpos y hy).ne'])
      (fun x y hx hy => by
        rw [Real.log_injOn_pos.eq_iff (hpos x hx) (hpos y hy), NNReal.coe_inj]
        exact ⟨fun h => le_antisymm ((hle x y).1 h.le) ((hle y x).1 h.ge),
          fun h => le_antisymm ((hle x y).2 h.le) ((hle y x).2 h.ge)⟩)]
    rfl
  have hA' : Algebra.trdeg k K ≤ Cardinal.lift.{u} (⟨v, hvk⟩ : ValuedField.AbsValue k K).ratRank +
      (⟨v, hvk⟩ : ValuedField.AbsValue k K).residueTrdeg := by
    refine le_of_eq ?_
    rw [← hrr, ← trdeg_residueField_eq_residueTrdeg _ hring]
    exact hA.symm
  -- The isometric embedding into the big field and the invariants of its image.
  obtain ⟨κ, _, _, hκ⟩ := exists_isBigFieldConstants k
  have hΩ := hκ.isAlgClosed
  obtain ⟨σ, hσ, hinv⟩ := hκ.exists_isometric_invariants_of_trdeg_le hK ⟨v, hvk⟩ hA'
  obtain ⟨hfun, htr, -, hs⟩ := hinv ⟨r, hr, hvr⟩
  have h0 := corank_fieldRange_eq_zero hK hA ⟨v, hvk⟩ hvV σ hσ htr hs
  -- The residue field of `σ(K)` is that of `V`.
  obtain ⟨e₁⟩ := nonempty_algEquiv_residueField ⟨v, hvk⟩ hring
  obtain ⟨e₂⟩ := nonempty_algEquiv_residueField_fieldRange ⟨v, hvk⟩ σ hσ
  exact ⟨κ, _, _, hΩ, v, hvV, σ, hσ, hfun, h0, (e₁.trans e₂).isSeparablyGenerated⟩

/-- **Remark 13.4.6, with monomial data in the form of Statement M**, over any field `k`. Let `K/k` be a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`, with residue field separably generated over `k`. For every affine model `A ⊆ V` of `K/k` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` whose local ring `R` at the centre of `V` is regular, with a regular system of parameters `s` and a subset `t` of `s` with `rr(V)` members, such that every `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial in the members of `t`.

The image of `(K, |·|_V)` in the big field `Ω` of Proposition 14.1.1 has corank `0`, and its residue field is that of `V` (`exists_isometric_of_isAbhyankarValuation`), so it has LM by Theorem 13.4.5 (`lm_of_corank_eq_zero_of_isSeparablyGenerated`), and Theorem 13.1.11 (`statementM_of_hasLM`) gives the conclusion. -/
theorem monomializationRatRank_of_isAbhyankarValuation_of_isSeparablyGenerated
    (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] [Algebra.IsSeparablyGenerated k (ResidueField V)]
    (hV : Nonempty V.valuation.RankOne)
    (hA : Singularity.IsAbhyankarValuation k V) (A : Subalgebra k K) (hAm : IsAffineModel A)
    (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧
      (∀ b ∈ B, b ∈ V) ∧ (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s t : Finset R), IsRegularSystemOfParameters s ∧
        t ⊆ s ∧ (t.card : Cardinal) = Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ t, (x : K) ^ e x := by
  obtain ⟨κ, _, _, _, v, hvV, σ, hσ, hfun, h0, _⟩ :=
    exists_isometric_of_isAbhyankarValuation hK V hV hA
  exact statementM_of_hasLM V v hvV σ hσ (lm_of_corank_eq_zero_of_isSeparablyGenerated hfun h0) A
    hAm hAV Ψ hΨ

/-- **The function field of an Abhyankar valuation of rank one is separable.** Let `K/k` be a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`, with residue field separably generated over `k`. Then `K` is separably generated over `k`. The image of `K` in `Ω` has corank `0` and residue field separably generated over `k` (`exists_isometric_of_isAbhyankarValuation`), so it is separably generated by `isSeparablyGenerated_of_corank_eq_zero`. -/
theorem isSeparablyGenerated_of_isAbhyankarValuation
    (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    [Algebra.IsSeparablyGenerated k (ResidueField V)] (hV : Nonempty V.valuation.RankOne)
    (hA : Singularity.IsAbhyankarValuation k V) : Algebra.IsSeparablyGenerated k K := by
  obtain ⟨κ, _, _, _, v, -, σ, -, hfun, h0, _⟩ :=
    exists_isometric_of_isAbhyankarValuation hK V hV hA
  have := isSeparablyGenerated_of_corank_eq_zero hfun.1 h0
  exact σ.equivFieldRange.symm.isSeparablyGenerated

/-- **Remark 13.4.6, with monomial data in the form of Statement M.** Let `k` be a perfect field, `K/k` a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`. For every affine model `A ⊆ V` of `K/k` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` whose local ring `R` at the centre of `V` is regular, with a regular system of parameters `s` and a subset `t` of `s` with `rr(V)` members, such that every `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial in the members of `t`. The residue field of `V` is finitely generated over `k` (`IsAbhyankarValuation.fg_residueField`), so it is separably generated over the perfect field `k`. -/
theorem monomializationRatRank_of_isAbhyankarValuation [PerfectField k]
    (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (hV : Nonempty V.valuation.RankOne)
    (hA : Singularity.IsAbhyankarValuation k V) (A : Subalgebra k K) (hAm : IsAffineModel A)
    (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧
      (∀ b ∈ B, b ∈ V) ∧ (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s t : Finset R), IsRegularSystemOfParameters s ∧
        t ⊆ s ∧ (t.card : Cardinal) = Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ t, (x : K) ^ e x := by
  have : Algebra.EssFiniteType k (ResidueField V) :=
    IntermediateField.fg_top_iff.mp (hA.fg_residueField hK)
  exact monomializationRatRank_of_isAbhyankarValuation_of_isSeparablyGenerated hK V hV hA A hAm
    hAV Ψ hΨ

/-- **Remark 13.4.6, with monomial data**, over any field `k`: an Abhyankar valuation ring `V` of rank one of a function field `K/k` that contains `k`, with residue field separably generated over `k`, has local uniformization with monomial data. The monomials of `monomializationRatRank_of_isAbhyankarValuation_of_isSeparablyGenerated` have exponents `≥ 0`, because the elements of `Ψ` lie in `R` (Lemma 13.1.8(e), `exists_eq_unit_mul_prod_pow_of_eq_mul_prod_zpow`). -/
theorem hasMonomialLocalUniformization_of_isAbhyankarValuation_of_isSeparablyGenerated
    (hK : IsFunctionField k K) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] [Algebra.IsSeparablyGenerated k (ResidueField V)]
    (hV : Nonempty V.valuation.RankOne) (hA : Singularity.IsAbhyankarValuation k V) :
    HasMonomialLocalUniformization k V := by
  classical
  intro A hAm hAV Ψ hΨ
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, s, t, hs, hts, -, hΨs⟩ :=
    monomializationRatRank_of_isAbhyankarValuation_of_isSeparablyGenerated hK V hV hA A hAm hAV Ψ
      fun ψ h => (hΨ ψ h).2
  refine ⟨B, R, hAB, hB, hBV, hR, hreg, s, hs, fun ψ h => ?_⟩
  obtain ⟨w, e, he⟩ := hΨs ψ h
  have he' : ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ (fun x => if x ∈ t then e x else 0) x := by
    rw [he]
    refine congrArg _ ((Finset.prod_congr rfl fun x hx => ?_).trans
      (Finset.prod_subset hts fun x _ hx => ?_))
    · simp [hx]
    · simp [hx]
  have hψR : ψ ∈ R := by
    rw [← SetLike.mem_coe, hR]
    exact ⟨ψ, hAB (hΨ ψ h).1, 1, one_mem B, one_ne_zero, by rw [inv_one]; exact V.one_mem,
      (div_one ψ).symm⟩
  exact exists_eq_unit_mul_prod_pow_of_eq_mul_prod_zpow hs hψR (hΨ ψ h).2 he'

/-- **Remark 13.4.6, with monomial data.** Over a perfect field `k`, an Abhyankar valuation ring `V` of rank one of a function field `K/k` that contains `k` has local uniformization with monomial data. -/
theorem hasMonomialLocalUniformization_of_isAbhyankarValuation [PerfectField k]
    (hK : IsFunctionField k K) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] (hV : Nonempty V.valuation.RankOne)
    (hA : Singularity.IsAbhyankarValuation k V) : HasMonomialLocalUniformization k V := by
  have : Algebra.EssFiniteType k (ResidueField V) :=
    IntermediateField.fg_top_iff.mp (hA.fg_residueField hK)
  exact hasMonomialLocalUniformization_of_isAbhyankarValuation_of_isSeparablyGenerated hK V hV hA

/-- **Theorem 4.3.3 in rank one** (Knaf and Kuhlmann), over any field `k`, by Remark 13.4.6. Let `K/k` be a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`, with residue field separably generated over `k`. Then `V` has local uniformization. -/
theorem hasLocalUniformization_of_isAbhyankarValuation_of_isSeparablyGenerated
    (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] [Algebra.IsSeparablyGenerated k (ResidueField V)]
    (hV : Nonempty V.valuation.RankOne) (hA : Singularity.IsAbhyankarValuation k V) :
    HasLocalUniformization k V :=
  (hasMonomialLocalUniformization_of_isAbhyankarValuation_of_isSeparablyGenerated hK V hV
    hA).hasLocalUniformization hK fun c =>
      IsScalarTower.algebraMap_apply k V K c ▸ (algebraMap k V c).2

/-- **Remark 13.4.6**, the rank one case of the theorem of Knaf and Kuhlmann, Theorem 4.3.3, over a perfect field. Let `k` be a perfect field, `K/k` a function field and `V` an Abhyankar valuation ring of `K` of rank one that contains `k`. Then `V` has local uniformization. -/
theorem hasLocalUniformization_of_isAbhyankarValuation [PerfectField k]
    (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (hV : Nonempty V.valuation.RankOne)
    (hA : Singularity.IsAbhyankarValuation k V) : HasLocalUniformization k V :=
  (hasMonomialLocalUniformization_of_isAbhyankarValuation hK V hV hA).hasLocalUniformization hK
    fun c => IsScalarTower.algebraMap_apply k V K c ▸ (algebraMap k V c).2

end Singularity.Monomialization
