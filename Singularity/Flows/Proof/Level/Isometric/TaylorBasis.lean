/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# The orthonormal `p`-basis of the tangent field

This file is part 3 of step F26-2 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.ExistsTaylorData`. The Taylor data of the input
`Singularity.Model.ExistsIsometricLevel` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3) start with an orthonormal `p`-basis `ε` of the closed field
`KK = KKj ⊔ η'(K)` of a level tower with `n` members, and the Taylor map of `KK` for `ε`. Here both
are constructed.

## Main results

* `Singularity.pDegree_eq_of_comp_eq_iterateFrobenius`: if `f : A → B` and `g : B → A` compose to
  `x ↦ x^(p^a)` on an F-finite field `A`, then `pdeg B = pdeg A`.
* `Singularity.pDegree_residueField_eq`: the same for the residue fields, when `f` keeps absolute
  values and `g` raises them to the power `p^a`.
* `Singularity.IsOrthonormalPBasis.isAbsolutePBasis_residue`: the residues of an orthonormal
  `p`-basis form a `p`-basis of the residue field.
* `Singularity.isOrthonormalPBasis_of_finrank_eq`: lifts of `p`-independent residues `T` form an
  orthonormal `p`-basis as soon as `[K : K^p] = p^|T|`.
* `Singularity.Model.LevelTower.pow_mem_KKj`: `KK^(p^a) ⊆ KKj`.
* `Singularity.Model.LevelTower.isOrthonormalPBasis_εKK`: the orthonormal `p`-basis `εKK` of `KK`
  with `n` members.
* `Singularity.Model.LevelTower.taylorKK`: the Taylor map of `KK` for `εKK`, with constant terms
  the identity, `taylorKK(εKK_m) = εKK_m + X_m` and coefficients bounded by the absolute value.

## Proof

The model contains the `p^a`-th powers, and `η'(h) = ξ(Φ(h)) ∈ KKj` for `h` in the model, so the
field of the `x` with `x^(p^a) ∈ KKj` contains `KKj` and `η'(K)`, hence `KK`. The inclusion
`KKj → KK` and the map `x ↦ x^(p^a)` from `KK` to `KKj` compose to the `a`-th iterate of the
Frobenius of `KKj`, which is finite. So `KKj` is finite over `KK` through `x ↦ x^(p^a)`, and
`pdeg KK = pdeg KKj = n` by the invariance of the `p`-degree under finite extensions. The same
argument on the residue fields, where the residues of `εj` form a `p`-basis, gives
`pdeg κ(KK) = n`. Lifts `ℓ(y)` of a `p`-basis `T` of `κ(KK)` are orthonormal by the initial form
argument (Proposition 19.3.2(b)), so their `p^n` monomials are linearly independent over `KK^p`,
and they span `KK` over `KK^p` since `[KK : KK^p] = p^n`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IsLocalRing Module Singularity.Algebra

noncomputable section

universe u

namespace Singularity

section Frobenius

variable {p : ℕ}

/-- The iterated Frobenius of an F-finite field is finite. -/
theorem IsFFiniteField.finite_iterateFrobenius {A : Type*} [Field A] [ExpChar A p]
    (hA : IsFFiniteField A p) (a : ℕ) : (iterateFrobenius A p a).Finite := by
  induction a with
  | zero =>
    rw [iterateFrobenius_zero]
    exact RingHom.Finite.id A
  | succ a ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact ih.comp hA

variable [Fact p.Prime]

/-- **Invariance of the `p`-degree.** Let `A` be F-finite, and let `f : A → B` and `g : B → A`
compose to `x ↦ x^(p^a)`. Then `A` is finite over `B` through `g`, and `pdeg B = pdeg A`. -/
theorem pDegree_eq_of_comp_eq_iterateFrobenius {A B : Type u} [Field A] [Field B] [CharP A p]
    [CharP B p] (hA : IsFFiniteField A p) (f : A →+* B) (g : B →+* A) {a : ℕ}
    (h : ∀ x, g (f x) = x ^ p ^ a) : pDegree B p = pDegree A p := by
  have hgf : g.comp f = iterateFrobenius A p a := RingHom.ext h
  have hg : g.Finite := RingHom.Finite.of_comp_finite (f := f)
    (by rw [hgf]; exact hA.finite_iterateFrobenius a)
  let _ : Algebra B A := g.toAlgebra
  have : Module.Finite B A := hg
  exact (pDegree_eq_of_finite (M := B) (L := A)).symm

end Frobenius

section Residue

variable {K K' : Type*} [Field K] [Field K'] {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}

/-- A ring map `φ` with `|φ(x)| = |x|^N` maps the valuation ring into the valuation ring. -/
def valuationSubringMap (φ : K →+* K') {N : ℕ} (hφ : ∀ x, v' (φ x) = v x ^ N) :
    v.valuationSubring →+* v'.valuationSubring :=
  φ.restrict _ _ fun x hx => by
    change v' (φ x) ≤ 1
    rw [hφ]
    exact pow_le_one₀ zero_le hx

/-- The map of valuation rings of a ring map `φ` with `|φ(x)| = |x|^N`, `N > 0`, is local. -/
theorem isLocalHom_valuationSubringMap (φ : K →+* K') {N : ℕ} (hN : N ≠ 0)
    (hφ : ∀ x, v' (φ x) = v x ^ N) : IsLocalHom (valuationSubringMap φ hφ) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hxu
  have hm : v x < 1 := (Valuation.mem_maximalIdeal_iff (v := v)).1 ((mem_maximalIdeal _).2 hxu)
  have hm' : valuationSubringMap φ hφ x ∈ maximalIdeal v'.valuationSubring := by
    refine (Valuation.mem_maximalIdeal_iff (v := v')).2 ?_
    change v' (φ x) < 1
    rw [hφ]
    exact pow_lt_one₀ zero_le hm hN
  exact (mem_maximalIdeal _).1 hm' hx

variable {p : ℕ} [hp : Fact p.Prime]

/-- The residue field of a valuation of a field of characteristic `p` has characteristic `p`. -/
theorem charP_residueField_valuationSubring [CharP K p] (v : Valuation K ℝ≥0) :
    CharP (ResidueField v.valuationSubring) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue v.valuationSubring),
      show (p : v.valuationSubring) = 0 from Subtype.ext (by simp), map_zero])

/-- **Invariance of the residue `p`-degree.** Let `f : K' → K` keep absolute values and let
`g : K → K'` raise them to the power `p^a`, with `g(f(x)) = x^(p^a)`. If the residue field of
`K'` is F-finite, then the residue fields of `K` and `K'` have the same `p`-degree. -/
theorem pDegree_residueField_eq {K K' : Type u} [Field K] [Field K'] {v : Valuation K ℝ≥0}
    {v' : Valuation K' ℝ≥0} [CharP (ResidueField v.valuationSubring) p]
    [CharP (ResidueField v'.valuationSubring) p]
    (hK' : IsFFiniteField (ResidueField v'.valuationSubring) p) (f : K' →+* K)
    (hf : ∀ x, v (f x) = v' x) (g : K →+* K') {a : ℕ} (hg : ∀ x, v' (g x) = v x ^ p ^ a)
    (hgf : ∀ x, g (f x) = x ^ p ^ a) :
    pDegree (ResidueField v.valuationSubring) p = pDegree (ResidueField v'.valuationSubring) p := by
  have hf' : ∀ x, v (f x) = v' x ^ 1 := fun x => by rw [hf, pow_one]
  have := isLocalHom_valuationSubringMap f one_ne_zero hf'
  have := isLocalHom_valuationSubringMap g (pow_ne_zero a hp.out.ne_zero) hg
  refine pDegree_eq_of_comp_eq_iterateFrobenius hK' (ResidueField.map (valuationSubringMap f hf'))
    (ResidueField.map (valuationSubringMap g hg)) (a := a) fun y => ?_
  obtain ⟨x, rfl⟩ := residue_surjective y
  rw [ResidueField.map_residue, ResidueField.map_residue, ← map_pow]
  congr 1
  exact Subtype.ext (show g (f x) = ((x ^ p ^ a : v'.valuationSubring) : K') by
    rw [SubmonoidClass.coe_pow]
    exact hgf x)

end Residue

section Orthonormal

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {p : ℕ} [hp : Fact p.Prime]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Residues of an orthonormal `p`-basis.** The residues of the members of an orthonormal
`p`-basis `τ` form a `p`-basis of the residue field: a combination `∑_I a_I^p τ^I` with
`|a_I| ≤ 1` has value less than `1` only if all `|a_I| < 1`, and every element of value at most
`1` is such a combination. -/
theorem IsOrthonormalPBasis.isAbsolutePBasis_residue [CharP K p]
    [CharP (ResidueField v.valuationSubring) p] {τ : σ → K} (h : IsOrthonormalPBasis p v τ) :
    IsAbsolutePBasis p fun i => residue v.valuationSubring ⟨τ i, (h.2 i).le⟩ := by
  set O := v.valuationSubring
  set ρ : σ → O := fun i => ⟨τ i, (h.2 i).le⟩ with hρ
  have hcoe : ∀ c : (σ → Fin p) → O,
      ((∑ α, c α ^ p * ∏ i, ρ i ^ (α i : ℕ) : O) : K) = ∑ α, (c α : K) ^ p * ∏ i, τ i ^ (α i : ℕ) :=
    fun c => by push_cast; rfl
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg α => ?_, eq_top_iff.2 fun y _ => ?_⟩
  · choose b hb using fun β => RingHom.mem_fieldRange.1 (g β).2
    choose c hc using fun β => residue_surjective (b β)
    have hres : residue O (∑ β, c β ^ p * ∏ i, ρ i ^ (β i : ℕ)) = 0 := by
      rw [← hg, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, ← hb β, ← hc β, frobenius_def, map_mul, map_pow,
        map_prod]
      simp only [map_pow]
      rfl
    have hlt := (Valuation.mem_maximalIdeal_iff (v := v)).1 ((residue_eq_zero_iff _).1 hres)
    rw [hcoe, h.valuation_sum] at hlt
    have hα : v (c α) < 1 := (pow_lt_one_iff_of_nonneg zero_le hp.out.ne_zero).1
      ((Finset.le_sup (f := fun β => v (c β : K) ^ p) (Finset.mem_univ α)).trans_lt hlt)
    have h0 : residue O (c α) = 0 :=
      (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hα)
    refine Subtype.ext ?_
    rw [← hb α, ← hc α, h0, map_zero]
    rfl
  · obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (by rw [h.1.1.2]; exact Submodule.mem_top : (x : K) ∈ Submodule.span _ _)
    choose a ha using fun β => RingHom.mem_fieldRange.1 (c β).2
    have hx : (x : K) = ∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ) := by
      rw [← hc]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, ← ha β, frobenius_def]
    have hle : ∀ β, v (a β) ≤ 1 := fun β => by
      have h1 : v (a β) ^ p ≤ v x := by
        rw [hx, h.valuation_sum]
        exact Finset.le_sup (f := fun β => v (a β) ^ p) (Finset.mem_univ β)
      exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 (h1.trans x.2)
    have hx' : x = ∑ β, (⟨a β, hle β⟩ : O) ^ p * ∏ i, ρ i ^ (β i : ℕ) :=
      Subtype.ext (by rw [hcoe]; exact hx)
    rw [hx', map_sum]
    refine Submodule.sum_mem _ fun β _ => ?_
    have hmem : residue O ⟨a β, hle β⟩ ^ p ∈ (frobenius (ResidueField O) p).fieldRange :=
      ⟨_, frobenius_def _ _⟩
    have hs := Submodule.smul_mem (Submodule.span (frobenius (ResidueField O) p).fieldRange
      (Set.range fun α : σ → Fin p => ∏ i, residue O (ρ i) ^ (α i : ℕ))) (⟨_, hmem⟩ :
        (frobenius (ResidueField O) p).fieldRange) (Submodule.subset_span ⟨β, rfl⟩)
    rw [Subfield.smul_def, smul_eq_mul] at hs
    rw [map_mul, map_pow, map_prod]
    simpa only [map_pow] using hs

open scoped Classical in
/-- **Orthonormal `p`-bases by counting.** Let `T` be `p`-independent in the residue field and
let `ℓ` lift the residues. If `[K : K^p] = p^|T|`, then the lifts `ℓ(y)`, `y ∈ T`, form an
orthonormal `p`-basis of `K`: their monomials are orthogonal by Proposition 19.3.2(b), hence
linearly independent over `K^p`, and there are `[K : K^p]` of them. -/
theorem isOrthonormalPBasis_of_finrank_eq [CharP K p] {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y)
    (hfin : finrank (frobenius K p).fieldRange K = p ^ T.card) :
    IsOrthonormalPBasis p v fun y : T => (ℓ y : K) := by
  set τ : Empty → K := fun i => i.elim
  have hτ0 : ∀ i, τ i ≠ 0 := fun i => i.elim
  have hτ : LinearIndependent (ZMod p) fun i => valueClass v.valuationSubring p (τ i) :=
    linearIndependent_empty_type
  have hli := linearIndependent_prod_sumElim hτ0 hτ hT hℓ
  have hsum := valuation_sum_initialMonomial hτ0 hτ hT hℓ
  have : FiniteDimensional (frobenius K p).fieldRange K :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos hp.out.pos _)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by
    simp only [hfin, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_empty, zero_add])
  let e := Equiv.sumArrowEquivProdArrow Empty T (Fin p)
  have ho : IsOrthogonalPBasis p v (Sum.elim τ fun y : T => (ℓ y : K)) := by
    refine ⟨⟨hli, hspan⟩, fun a => ?_⟩
    have hterm : ∀ α : Empty ⊕ T → Fin p,
        a α ^ p * ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ) =
          (a ∘ e.symm) (e α) ^ p * initialMonomial τ ℓ (e α) := fun α => by
      rw [prod_sumElim_pow, Function.comp_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_equiv e (fun α => a α ^ p *
        ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ))
      (fun j => (a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) hterm]
    have hb : v (∑ j, (a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) =
        Finset.univ.sup fun j => v ((a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) := by
      convert hsum (a ∘ e.symm)
    rw [hb]
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun α _ => ?_)
    · rw [← e.apply_symm_apply j, ← hterm]
      exact Finset.le_sup (f := fun α => v (a α ^ p *
        ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ))) (Finset.mem_univ _)
    · rw [hterm]
      exact Finset.le_sup (f := fun j => v ((a ∘ e.symm) j ^ p * initialMonomial τ ℓ j))
        (Finset.mem_univ _)
  refine ⟨?_, fun y => ?_⟩
  · convert ho.comp_equiv (Equiv.emptySum Empty T).symm using 1
    funext y
    rfl
  · -- The lifts are units, since `0 ∉ T`.
    have hy : residue v.valuationSubring (ℓ y) ≠ 0 := by
      rw [hℓ]
      exact fun h0 => zero_notMem_of_isPIndependent hT (h0 ▸ y.2)
    have hle : v (ℓ y : K) ≤ 1 := (v.mem_valuationSubring_iff _).1 (ℓ y).2
    refine le_antisymm hle (not_lt.1 fun hlt => hy ?_)
    exact (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hlt)

omit [Fact p.Prime] in
/-- An orthonormal `p`-basis stays orthonormal after reindexing. -/
theorem IsOrthonormalPBasis.comp_equiv [ExpChar K p] {σ' : Type*} [Fintype σ'] [DecidableEq σ']
    {τ : σ → K} (h : IsOrthonormalPBasis p v τ) (e : σ' ≃ σ) :
    IsOrthonormalPBasis p v (τ ∘ e) :=
  ⟨h.1.comp_equiv e, fun i => h.2 (e i)⟩

end Orthonormal

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

theorem KKj_le_KK : L.KKj ≤ L.KK :=
  L.KK_eq ▸ le_sup_left

/-- The generic embedding maps the subfield of the model into `KKj`, since `η'(h) = ξ(Φ(h))`. -/
theorem η'_mem_KKj (h : S.M) : L.η' h ∈ L.KKj := by
  rw [← L.ξ_Φ h ⟨S.Φ h, S.isVirtualCoordinates.isGaussBounded h⟩ rfl]
  exact L.ξ_mem_KKj _

/-- **The `p^a`-th powers of `KK` lie in `KKj`**, for the exponent `a` of the model. -/
theorem pow_mem_KKj {x : E.Q} (hx : x ∈ L.KK) : x ^ p ^ S.a ∈ L.KKj := by
  have hle : L.KK ≤ L.KKj.comap (iterateFrobenius E.Q p S.a) := by
    rw [L.KK_eq]
    refine sup_le (fun y hy => L.KKj.pow_mem hy _) fun y hy => ?_
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    change L.η' g ^ p ^ S.a ∈ L.KKj
    rw [← map_pow]
    exact L.η'_mem_KKj ⟨g ^ p ^ S.a, S.pow_mem g⟩
  exact hle hx

/-- The map `x ↦ x^(p^a)` from `KK` to `KKj`. -/
def powKK : L.KK →+* L.KKj :=
  ((iterateFrobenius E.Q p S.a).comp L.KK.subtype).codRestrict L.KKj fun x => L.pow_mem_KKj x.2

theorem coe_powKK (x : L.KK) : (L.powKK x : E.Q) = (x : E.Q) ^ p ^ S.a :=
  rfl

theorem powKK_inclusion (x : L.KKj) : L.powKK (Subfield.inclusion L.KKj_le_KK x) = x ^ p ^ S.a :=
  Subtype.ext (SubmonoidClass.coe_pow x _).symm

variable [hp : Fact p.Prime]

theorem charP_KK : CharP L.KK p :=
  (expChar_prime_iff (R := L.KK) hp.out).mp inferInstance

/-- The field `KKj` has `p`-degree `n`, by its orthonormal `p`-basis `εj`. -/
theorem pDegree_KKj : pDegree L.KKj p = n := by
  have := L.charP_KKj
  rw [pDegree_eq_of_isAbsolutePBasis L.isOrthonormalPBasis_εj.1.1, Fintype.card_fin]

/-- The field `KK` has `p`-degree `n`. -/
theorem pDegree_KK : pDegree L.KK p = n := by
  have := L.charP_KK
  have := L.charP_KKj
  rw [← L.pDegree_KKj]
  exact pDegree_eq_of_comp_eq_iterateFrobenius
    (pDegree_lt_top_iff.1 (by rw [L.pDegree_KKj]; exact ENat.natCast_lt_top n))
    (Subfield.inclusion L.KKj_le_KK) L.powKK L.powKK_inclusion

/-- The residue field of `KKj` has `p`-degree `n`, by the residues of `εj`. -/
theorem pDegree_residueField_KKj :
    pDegree (ResidueField (E.val.comap L.KKj.subtype).valuationSubring) p = n := by
  have := L.charP_KKj
  have := charP_residueField_valuationSubring (p := p) (E.val.comap L.KKj.subtype)
  rw [pDegree_eq_of_isAbsolutePBasis L.isOrthonormalPBasis_εj.isAbsolutePBasis_residue,
    Fintype.card_fin]

/-- The residue field of `KK` has `p`-degree `n`. -/
theorem pDegree_residueField_KK :
    pDegree (ResidueField (E.val.comap L.KK.subtype).valuationSubring) p = n := by
  have := L.charP_KK
  have := L.charP_KKj
  have := charP_residueField_valuationSubring (p := p) (E.val.comap L.KK.subtype)
  have := charP_residueField_valuationSubring (p := p) (E.val.comap L.KKj.subtype)
  rw [← L.pDegree_residueField_KKj]
  exact pDegree_residueField_eq
    (pDegree_lt_top_iff.1 (by rw [L.pDegree_residueField_KKj]; exact ENat.natCast_lt_top n))
    (Subfield.inclusion L.KKj_le_KK) (fun _ => rfl) L.powKK (fun x => map_pow E.val (x : E.Q) _)
    L.powKK_inclusion

/-- **The orthonormal `p`-basis of `KK`.** The closed field `KK` has an orthonormal `p`-basis with
`n` members. -/
theorem exists_isOrthonormalPBasis_KK :
    ∃ ε : Fin n ⊕ Fin 0 → L.KK, IsOrthonormalPBasis p (E.val.comap L.KK.subtype) ε := by
  classical
  have := L.charP_KK
  set v := E.val.comap L.KK.subtype
  have := charP_residueField_valuationSubring (p := p) v
  obtain ⟨T, hT⟩ := isFFiniteField_iff_hasPBasis.1 (pDegree_lt_top_iff.1
    (by rw [L.pDegree_residueField_KK]; exact ENat.natCast_lt_top n))
  have hTn : T.card = n := by
    exact_mod_cast (IsPBasis.pDegree_eq hT).symm.trans L.pDegree_residueField_KK
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ResidueField v.valuationSubring → v.valuationSubring,
      ∀ y, residue v.valuationSubring (ℓ y) = y :=
    ⟨fun y => (residue_surjective y).choose, fun y => (residue_surjective y).choose_spec⟩
  have hKK : IsFFiniteField L.KK p :=
    pDegree_lt_top_iff.1 (by rw [L.pDegree_KK]; exact ENat.natCast_lt_top n)
  have hfin : finrank (frobenius L.KK p).fieldRange L.KK = p ^ T.card := by
    rw [finrank_frobenius_fieldRange_eq_pow hKK, L.pDegree_KK, ENat.toNat_natCast, hTn]
  have ho := isOrthonormalPBasis_of_finrank_eq hT.1 hℓ hfin
  have e : Fin n ⊕ Fin 0 ≃ T :=
    (Equiv.sumEmpty (Fin n) (Fin 0)).trans (Fintype.equivFinOfCardEq (by simp [hTn])).symm
  exact ⟨_, ho.comp_equiv e⟩

/-- The orthonormal `p`-basis of `KK`. -/
def εKK : Fin n ⊕ Fin 0 → L.KK :=
  L.exists_isOrthonormalPBasis_KK.choose

theorem isOrthonormalPBasis_εKK : IsOrthonormalPBasis p (E.val.comap L.KK.subtype) L.εKK :=
  L.exists_isOrthonormalPBasis_KK.choose_spec

/-- The Taylor map `KK → E[[X]]` of the orthonormal `p`-basis `εKK` of `KK`, with values in power
series over `E`. -/
def taylorKK : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  haveI := L.charP_KK
  (L.isOrthonormalPBasis_εKK.1.1.isRingPBasis).taylorMap L.KK.subtype

/-- The Taylor map of `KK` has constant terms the identity. -/
theorem constantCoeff_taylorKK (x : L.KK) : constantCoeff (L.taylorKK x) = x :=
  haveI := L.charP_KK
  (L.isOrthonormalPBasis_εKK.1.1.isRingPBasis).constantCoeff_taylorMap L.KK.subtype x

/-- The Taylor map of `KK` sends `εKK_m` to `εKK_m + X_m`. -/
theorem taylorKK_εKK (m : Fin n ⊕ Fin 0) : L.taylorKK (L.εKK m) = C (L.εKK m : E.Q) + X m :=
  haveI := L.charP_KK
  (L.isOrthonormalPBasis_εKK.1.1.isRingPBasis).taylorMap_coord L.KK.subtype m

/-- The coefficients of the Taylor map of `KK` are at most the absolute value. -/
theorem valuation_coeff_taylorKK_le (x : L.KK) (u : Fin n ⊕ Fin 0 →₀ ℕ) :
    E.val (coeff u (L.taylorKK x)) ≤ E.val x :=
  haveI := L.charP_KK
  (L.isOrthonormalPBasis_εKK.1.1.isRingPBasis).valuation_coeff_taylorMap_le L.KK.subtype
    L.isOrthonormalPBasis_εKK x u

end LevelTower

end Model

end Singularity
