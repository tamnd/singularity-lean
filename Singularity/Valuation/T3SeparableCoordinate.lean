/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SeparableBase
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# A separable coordinate in a field of finite level

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K1 of the proof tree. Box K1 derives the field form `TemkinSplitDiscOver` of Proposition 7.4.15 of Volume 9 of the handbook from the field form `TemkinTypeFourSplit` of [Tem13, Theorem 3.2.3]. The handbook gives this reduction in Theorem 7.4.47, part 2, and Remark 7.4.49. This file proves the algebra of Step B in the form of Remark 7.4.49, change 3. It has no valuation.

Let `Ω` be a field of characteristic `p`, and let `K' ≤ L` be subfields of `Ω`. Let `t ∈ L` be transcendental over `K'`, and let each element of `L` be separable over `K'(t)`. Let `N' = L^p K'` be the field that `L^p` and `K'` generate (`Singularity.T3SeparableCoordinate.powClosure`).

## Main results

* `Singularity.T3SeparableCoordinate.not_mem_powClosure`: Remark 7.4.49, change 3, (a), first claim. We have `t ∉ N'`.
* `Singularity.T3SeparableCoordinate.closure_insert_eq`: Remark 7.4.49, change 3, (a), second claim. We have `L = N'(t)`.
* `Singularity.T3SeparableCoordinate.relfinrank_powClosure`: Remark 7.4.49, change 3, (a), third claim. We have `[L : N'] = p`.
* `Singularity.T3SeparableCoordinate.closure_insert_eq_of_not_mem`: if `Y ∈ L` and `Y ∉ N'`, then `L = N'(Y)`.
* `Singularity.T3SeparableCoordinate.add_mul_not_mem`: the change of Step B. If `Y₁ ∈ N'` and `b ∈ N'` is not zero, then `Y₁ + b t ∉ N'`.
* `Singularity.T3SeparableCoordinate.isSeparable_of_not_mem`: Remark 7.4.49, change 3, (c). Let `L` be finitely generated over `K'`, and let `Y ∈ L` with `Y ∉ N'` be transcendental over `K'`. Then each element of `L` is separable over `K'(Y)`.
* `Singularity.T3SeparableCoordinate.isSeparable_of_forall_exists`: separability over a subfield gives separability over each field that contains it.

## The proofs

(a), first claim. The handbook builds a derivation `D` of `L` over `K'` with `D(t) = 1`. Here the proof uses separability in place of the derivation. Put `A = K'(t^p)`. Each `c ∈ L` is separable over `K'(t)`, so `c^p` is separable over `K'(t)^p ⊆ A`. The elements of `K'` are in `A`. So each element of `N'` is separable over `A`. If `t ∈ N'`, then `t` is separable over `A` and `t^p ∈ A`, so `t ∈ A(t) = A(t^p) = A`. Then `t = r(t^p) / s(t^p)` for polynomials `r` and `s` over `K'`. The polynomial `X s(X^p) - r(X^p)` is not zero, because the coefficient of `X^{p d + 1}` is the leading coefficient of `s`, where `d` is the degree of `s`. It has the root `t`. This is false, because `t` is transcendental over `K'`.

(a), second claim. Each `c ∈ L` is separable over `K'(t)`, so `K'(t)(c) = K'(t)(c^p) ⊆ N'(t)`. Since `t ^ p ∈ N'` and `t ∉ N'`, the degree `[N'(t) : N']` is `p` (`Singularity.T3SeparableBase.relfinrank_closure_insert_eq`). If `Y ∈ L` and `Y ∉ N'`, then also `[N'(Y) : N'] = p`, so `N'(Y) = L`.

(c). The element `Y` is algebraic over `K'(t)`, and it is transcendental over `K'`. By the exchange property of algebraic independence, `t` is algebraic over `K'(Y)`, and so each element of `L` is algebraic over `K'(Y)`. Since `L` is finitely generated over `K'`, it is finite over `K'(Y)`. The handbook shows `L = L_s` for the separable closure `L_s` of `K'(Y)` in `L`. Here the proof uses derivations, as in `Singularity.T3SeparableBase.isSeparable_of_le_closure`: since `L = N'(Y) = L^p K'(Y)`, each derivation of `L` over `K'(Y)` is zero, and a finite extension with no derivations is separable.

## The scope

* Remark 7.4.49, change 3, (b), says that an element `Y ∉ N'` is transcendental over `K'`. It is not proved here. In the proof of Theorem 7.4.47, part 2, Lemma 7.4.16 (`Singularity.T3MoveCoordinate.closure_adjoin_eq`) gives the transcendence of `Y`, so (c) has it as a hypothesis.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.47, part 2, Step B, and Remark 7.4.49, change 3.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), Theorem 3.2.3.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T3SeparableCoordinate

variable {Ω : Type*} [Field Ω]

/-! ### Transfer of separability -/

section Transfer

/-- **Separability along a homomorphism.** Let `φ : A → B` and `σ : Ω → Ω` be compatible with the maps of `A` and `B` to `Ω`. If `x` is separable over `A`, then `σ x` is separable over `B`. -/
theorem isSeparable_of_ringHom {A B : Type*} [Field A] [Field B] [Algebra A Ω] [Algebra B Ω]
    (φ : A →+* B) (σ : Ω →+* Ω) (hφ : ∀ a, algebraMap B Ω (φ a) = σ (algebraMap A Ω a))
    {x : Ω} (hx : IsSeparable A x) : IsSeparable B (σ x) := by
  have hcomp : (algebraMap B Ω).comp φ = σ.comp (algebraMap A Ω) := RingHom.ext hφ
  have hq : aeval (σ x) ((minpoly A x).map φ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hf : (minpoly A x).Separable := hx
  exact (hf.map (f := φ)).of_dvd (minpoly.dvd _ _ hq)

/-- **Separability over a larger field.** Let each element of `A` have the same image in `Ω` as an element of `B`. If `x` is separable over `A`, then `x` is separable over `B`. -/
theorem isSeparable_of_forall_exists {A B : Type*} [Field A] [Field B] [Algebra A Ω]
    [Algebra B Ω] (h : ∀ a : A, ∃ b : B, algebraMap B Ω b = algebraMap A Ω a) {x : Ω}
    (hx : IsSeparable A x) : IsSeparable B x := by
  choose f hf using h
  let φ : A →+* B :=
    { toFun := f
      map_one' := (algebraMap B Ω).injective (by rw [hf, map_one, map_one])
      map_mul' := fun a b => (algebraMap B Ω).injective (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := (algebraMap B Ω).injective (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => (algebraMap B Ω).injective (by rw [hf, map_add, map_add, hf, hf]) }
  exact isSeparable_of_ringHom φ (RingHom.id Ω) hf hx

end Transfer

/-! ### The exchange property -/

section Exchange

/-- **The exchange property.** Let `Y` be transcendental over `R` and algebraic over `R(t)`. Then each element that is algebraic over `R(t)` is algebraic over `R(Y)`. -/
theorem isAlgebraic_adjoin_of_exchange {R : Type*} [Field R] [Algebra R Ω] {t Y a : Ω}
    (hY : Transcendental R Y) (hYt : IsAlgebraic (adjoin R {t}) Y)
    (ha : IsAlgebraic (adjoin R {t}) a) : IsAlgebraic (adjoin R {Y}) a := by
  have key : ∀ (s : Set Ω) (b : Ω),
      b ∈ (AlgebraicIndependent.matroid R Ω).closure s ↔ IsAlgebraic (Algebra.adjoin R s) b := by
    intro s b
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
  have hY0 : Y ∉ (AlgebraicIndependent.matroid R Ω).closure ∅ := by
    rw [key, Algebra.adjoin_empty, Subalgebra.isAlgebraic_bot_iff (algebraMap R Ω).injective]
    exact hY
  have hins : ∀ b : Ω, insert b (∅ : Set Ω) = {b} := fun b => by simp
  have h1 : Y ∈ (AlgebraicIndependent.matroid R Ω).closure (insert t ∅) := by
    rw [key, hins, ← isAlgebraic_adjoin_iff]
    exact hYt
  have h2 := Matroid.mem_closure_insert hY0 h1
  rw [hins] at h2
  have h3 : a ∈ (AlgebraicIndependent.matroid R Ω).closure {Y} := by
    refine Matroid.closure_subset_closure_of_subset_closure
      (Set.singleton_subset_iff.2 h2) ((key _ _).2 ?_)
    exact isAlgebraic_adjoin_iff.1 ha
  exact isAlgebraic_adjoin_iff.2 ((key _ _).1 h3)

end Exchange

/-! ### The field `L^p K'` -/

section PowClosure

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

variable (p) in
/-- The field `L^p K'` that the `p`-th powers of the elements of `L` and the elements of `K'` generate. In Remark 7.4.49, change 3, of the handbook it is the field `N'`. -/
def powClosure (K' L : Subfield Ω) : Subfield Ω :=
  Subfield.closure ((L.map (frobenius Ω p) : Set Ω) ∪ (K' : Set Ω))

theorem pow_mem_powClosure {K' L : Subfield Ω} {c : Ω} (hc : c ∈ L) :
    c ^ p ∈ powClosure p K' L :=
  Subfield.subset_closure (Or.inl (Subfield.mem_map.2 ⟨c, hc, frobenius_def p c⟩))

theorem le_powClosure {K' L : Subfield Ω} : K' ≤ powClosure p K' L :=
  fun _ hc => Subfield.subset_closure (Or.inr hc)

theorem powClosure_le {K' L : Subfield Ω} (hKL : K' ≤ L) : powClosure p K' L ≤ L := by
  refine Subfield.closure_le.2 (Set.union_subset ?_ fun c hc => hKL hc)
  rintro _ ⟨c, hc, rfl⟩
  rw [frobenius_def]
  exact pow_mem hc p

omit [Fact p.Prime] [CharP Ω p] in
/-- A subfield that contains `R` and `t` contains `R(t)`. -/
theorem mem_of_mem_adjoin {R S : Subfield Ω} (hRS : R ≤ S) {t : Ω} (ht : t ∈ S) {a : Ω}
    (ha : a ∈ adjoin R {t}) : a ∈ S := by
  have h : adjoin R {t} ≤ S.toIntermediateField (fun r => hRS r.2) := adjoin_simple_le_iff.2 ht
  exact h ha

/-- If `a ∈ R(t)`, then `a ^ p ∈ R(t ^ p)`. -/
theorem pow_mem_adjoin_pow {R : Type*} [Field R] [Algebra R Ω] {t a : Ω}
    (ha : a ∈ adjoin R {t}) : a ^ p ∈ adjoin R {t ^ p} := by
  have hle : (adjoin R {t}).toSubfield ≤ (adjoin R {t ^ p}).toSubfield.comap (frobenius Ω p) := by
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨r, rfl⟩ | hx)
    · simp only [SetLike.mem_coe, Subfield.mem_comap]
      rw [frobenius_def, ← map_pow]
      exact IntermediateField.algebraMap_mem (adjoin R {t ^ p}) (r ^ p)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [SetLike.mem_coe, Subfield.mem_comap]
      exact mem_adjoin_simple_self R _
  have h := Subfield.mem_comap.1 (hle ha)
  rw [frobenius_def] at h
  exact h

/-- If `c` is separable over `R(t)`, then `c ^ p` is separable over `R(t ^ p)`. -/
theorem isSeparable_pow {R : Type*} [Field R] [Algebra R Ω] {t c : Ω}
    (hc : IsSeparable (adjoin R {t}) c) : IsSeparable (adjoin R {t ^ p}) (c ^ p) := by
  let φ : adjoin R {t} →+* adjoin R {t ^ p} :=
    { toFun := fun a => ⟨a.1 ^ p, pow_mem_adjoin_pow a.2⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b => Subtype.ext (mul_pow a.1 b.1 p)
      map_zero' := Subtype.ext (zero_pow hp.out.ne_zero)
      map_add' := fun a b => Subtype.ext (add_pow_char ..) }
  have h := isSeparable_of_ringHom φ (frobenius Ω p) (fun _ => rfl) hc
  rw [frobenius_def] at h
  exact h

omit [CharP Ω p] in
/-- An element `t` that is transcendental over `R` is not in `R(t ^ p)`. -/
theorem not_mem_adjoin_pow {R : Type*} [Field R] [Algebra R Ω] {t : Ω} (ht : Transcendental R t) :
    t ∉ adjoin R {t ^ p} := by
  intro hmem
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff R _).1 hmem
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hs : aeval (t ^ p) s ≠ 0 := by
    intro h
    rw [h, div_zero] at hrs
    exact ht0 hrs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  apply ht
  refine ⟨X * expand R p s - expand R p r, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun f => coeff f (s.natDegree * p + 1)) h0
    simp only [coeff_sub, coeff_X_mul, coeff_expand_mul hp.out.pos, coeff_zero] at hc
    have hnd : ¬ p ∣ s.natDegree * p + 1 := fun hd =>
      hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left p _)).1 hd)
    rw [coeff_expand hp.out.pos, ite_eq_right_iff.2 fun h => absurd h hnd, sub_zero] at hc
    exact hs0 (leadingCoeff_eq_zero.1 hc)
  · rw [map_sub, map_mul, aeval_X, expand_aeval, expand_aeval]
    exact sub_eq_zero.2 ((eq_div_iff hs).1 hrs)

omit [Fact p.Prime] [CharP Ω p] in
/-- Let `x` be separable over `A`, and let `x ^ p` be in the image of `A`. Then `x` is in the image of `A`. -/
theorem mem_range_of_isSeparable {A : Type*} [Field A] [Algebra A Ω] [ExpChar A p] {x : Ω}
    (hx : IsSeparable A x) (hxp : x ^ p ∈ Set.range (algebraMap A Ω)) :
    x ∈ Set.range (algebraMap A Ω) := by
  have h1 := adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable A Ω hx p
  obtain ⟨b, hb⟩ := hxp
  have h2 : A⟮x ^ p⟯ = ⊥ := by
    rw [adjoin_simple_eq_bot_iff, ← hb]
    exact IntermediateField.algebraMap_mem _ b
  have h3 : x ∈ A⟮x⟯ := mem_adjoin_simple_self A x
  rw [h1, h2] at h3
  exact mem_bot.1 h3

/-- **The element `t` is not in `N'`.** Volume 9, Remark 7.4.49, change 3, (a), of the handbook, first claim. Let `t` be transcendental over `K'`, and let each element of `L` be separable over `K'(t)`. Then `t ∉ L^p K'`. -/
theorem not_mem_powClosure {K' L : Subfield Ω} {t : Ω} (ht : Transcendental K' t)
    (hsep : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c) : t ∉ powClosure p K' L := by
  intro htN
  set A := adjoin K' {t ^ p}
  have hle : powClosure p K' L ≤ (separableClosure A Ω).toSubfield := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      change _ ∈ separableClosure A Ω
      rw [mem_separableClosure_iff, frobenius_def]
      exact isSeparable_pow (hsep c hc)
    · intro r hr
      change r ∈ separableClosure A Ω
      rw [mem_separableClosure_iff]
      exact isSeparable_algebraMap (F := A) (algebraMap K' A ⟨r, hr⟩)
  have hts : IsSeparable A t := mem_separableClosure_iff.1 (hle htN)
  obtain ⟨b, hb⟩ := mem_range_of_isSeparable hts ⟨⟨t ^ p, mem_adjoin_simple_self _ _⟩, rfl⟩
  have hbt : (b : Ω) ∈ A := b.2
  have hb' : (b : Ω) = t := hb
  rw [hb'] at hbt
  exact not_mem_adjoin_pow ht hbt

/-- `L ⊆ N'(t)`, the main step of Remark 7.4.49, change 3, (a), second claim. Each `c ∈ L` is separable over `K'(t)`, so `c ∈ K'(t)(c) = K'(t)(c ^ p) ⊆ N'(t)`. -/
theorem le_closure_insert {K' L : Subfield Ω} {t : Ω}
    (hsep : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c) :
    L ≤ Subfield.closure (insert t (powClosure p K' L : Set Ω)) := by
  set S := Subfield.closure (insert t (powClosure p K' L : Set Ω))
  have hKS : K' ≤ S := fun r hr =>
    Subfield.subset_closure (Set.mem_insert_of_mem _ (le_powClosure hr))
  have htS : t ∈ S := Subfield.subset_closure (Set.mem_insert _ _)
  intro c hc
  have h1 := adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable (adjoin K' {t}) Ω (hsep c hc) p
  have h2 : adjoin (adjoin K' {t}) {c ^ p} ≤
      S.toIntermediateField (fun e => mem_of_mem_adjoin hKS htS e.2) := by
    rw [adjoin_simple_le_iff]
    exact Subfield.subset_closure (Set.mem_insert_of_mem _ (pow_mem_powClosure hc))
  have h3 := mem_adjoin_simple_self (adjoin K' {t}) c
  rw [h1] at h3
  exact h2 h3

/-- **`L = N'(t)`.** Volume 9, Remark 7.4.49, change 3, (a), of the handbook, second claim. -/
theorem closure_insert_eq {K' L : Subfield Ω} {t : Ω} (hKL : K' ≤ L) (htL : t ∈ L)
    (hsep : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c) :
    Subfield.closure (insert t (powClosure p K' L : Set Ω)) = L :=
  le_antisymm (Subfield.closure_le.2 (Set.insert_subset htL (powClosure_le hKL)))
    (le_closure_insert hsep)

/-- **`[L : N'] = p`.** Volume 9, Remark 7.4.49, change 3, (a), of the handbook, third claim. -/
theorem relfinrank_powClosure {K' L : Subfield Ω} {t : Ω} (ht : Transcendental K' t)
    (hKL : K' ≤ L) (htL : t ∈ L) (hsep : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c) :
    (powClosure p K' L).relfinrank L = p := by
  have h := T3SeparableBase.relfinrank_closure_insert_eq (pow_mem_powClosure htL)
    (not_mem_powClosure ht hsep)
  rwa [closure_insert_eq hKL htL hsep] at h

/-- **`L = N'(Y)`.** Volume 9, Remark 7.4.49, change 3, (c), of the handbook. Let `Y ∈ L` with `Y ∉ N'`. Then `[N'(Y) : N'] = p = [L : N']`, so `N'(Y) = L`. -/
theorem closure_insert_eq_of_not_mem {K' L : Subfield Ω} {t : Ω} (ht : Transcendental K' t)
    (hKL : K' ≤ L) (htL : t ∈ L) (hsep : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c) {Y : Ω}
    (hYL : Y ∈ L) (hYN : Y ∉ powClosure p K' L) :
    Subfield.closure (insert Y (powClosure p K' L : Set Ω)) = L := by
  set N := powClosure p K' L
  set A' := Subfield.closure (insert Y (N : Set Ω))
  have h1 : N.relfinrank A' = p :=
    T3SeparableBase.relfinrank_closure_insert_eq (pow_mem_powClosure hYL) hYN
  have hle : N ≤ A' := fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  have hA'L : A' ≤ L := Subfield.closure_le.2 (Set.insert_subset hYL (powClosure_le hKL))
  have h2 := Subfield.relfinrank_mul_relfinrank hle hA'L
  rw [h1, relfinrank_powClosure ht hKL htL hsep] at h2
  have h3 : A'.relfinrank L = 1 := by
    have : p * A'.relfinrank L = p * 1 := by rw [h2, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  exact le_antisymm hA'L (Subfield.relfinrank_eq_one_iff.1 h3)

omit [Fact p.Prime] [CharP Ω p] in
/-- **The change of Step B.** Volume 9, Theorem 7.4.47, part 2, Step B, of the handbook. Let `t ∉ N`, let `Y₁ ∈ N`, and let `b ∈ N` be not zero. Then `Y₁ + b t ∉ N`. -/
theorem add_mul_not_mem {N : Subfield Ω} {t Y₁ b : Ω} (ht : t ∉ N) (hY₁ : Y₁ ∈ N) (hb : b ∈ N)
    (hb0 : b ≠ 0) : Y₁ + b * t ∉ N := by
  intro h
  apply ht
  have e : t = b⁻¹ * (Y₁ + b * t - Y₁) := by
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rw [e]
  exact mul_mem (inv_mem hb) (sub_mem h hY₁)

end PowClosure

/-! ### Separability over the new coordinate -/

section Separable

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **Separability from `p`-th powers.** Volume 9, Lemma 3.55.5, part 2, of the handbook, in a relative form. Let `E` be a field over which `Ω` is an algebra, and let `L` be a subfield of `Ω` that contains the image of `E`, lies in a finite extension `M` of `E`, and lies in the field that `L^p` and `E` generate. Then each element of `L` is separable over `E`. This is `Singularity.T3SeparableBase.isSeparable_of_le_closure`, with `M` in place of the finite field `K`. -/
theorem isSeparable_of_le_closure {E : Type*} [Field E] [Algebra E Ω] (M : IntermediateField E Ω)
    [FiniteDimensional E M] {L : Subfield Ω} (hEL : ∀ e : E, algebraMap E Ω e ∈ L)
    (hLM : ∀ x ∈ L, x ∈ M)
    (hL : L ≤ Subfield.closure ((L.map (frobenius Ω p) : Set Ω) ∪ Set.range (algebraMap E Ω))) :
    ∀ a ∈ L, IsSeparable E a := by
  obtain ⟨L', hL'⟩ : ∃ L' : IntermediateField E Ω, ∀ x, x ∈ L' ↔ x ∈ L :=
    ⟨L.toIntermediateField hEL, fun _ => Iff.rfl⟩
  have hL'M : L' ≤ M := fun x hx => hLM x ((hL' x).1 hx)
  have : FiniteDimensional E L' :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hL'M).toLinearMap
      (IntermediateField.inclusion_injective hL'M)
  have hp0 : (p : L') = 0 := by
    apply (algebraMap L' Ω).injective
    rw [map_natCast, map_zero, CharP.cast_eq_zero]
  have hcl : Subfield.closure ((L.map (frobenius Ω p) : Set Ω) ∪ Set.range (algebraMap E Ω)) ≤
      L := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨b, hb, rfl⟩
      rw [frobenius_def]
      exact pow_mem hb p
    · rintro _ ⟨e, rfl⟩
      exact hEL e
  have mem : ∀ {a : Ω}, a ∈ L → a ∈ L' := fun h => (hL' _).2 h
  have hD : ∀ (a : Ω),
      a ∈ Subfield.closure ((L.map (frobenius Ω p) : Set Ω) ∪ Set.range (algebraMap E Ω)) →
      ∀ h : a ∈ L', KaehlerDifferential.D E L' ⟨a, h⟩ = 0 := by
    intro a ha
    induction ha using Subfield.closure_induction with
    | mem x hx =>
      intro h
      rcases hx with ⟨b, hb, rfl⟩ | ⟨e, rfl⟩
      · have e1 : (⟨frobenius Ω p b, h⟩ : L') = (⟨b, mem hb⟩ : L') ^ p :=
          Subtype.ext (frobenius_def _ _)
        rw [e1, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L', hp0, zero_smul]
      · have e1 : (⟨algebraMap E Ω e, h⟩ : L') = algebraMap E L' e := Subtype.ext rfl
        rw [e1, Derivation.map_algebraMap]
    | one =>
      intro h
      exact (KaehlerDifferential.D E L').map_one_eq_zero
    | add x y hx hy ihx ihy =>
      intro h
      have e1 : (⟨x + y, h⟩ : L') = ⟨x, mem (hcl hx)⟩ + ⟨y, mem (hcl hy)⟩ := Subtype.ext rfl
      rw [e1, map_add, ihx, ihy, add_zero]
    | neg x hx ih =>
      intro h
      have e1 : (⟨-x, h⟩ : L') = -⟨x, mem (hcl hx)⟩ := Subtype.ext rfl
      rw [e1, map_neg, ih, neg_zero]
    | inv x hx ih =>
      intro h
      have e1 : (⟨x⁻¹, h⟩ : L') = (⟨x, mem (hcl hx)⟩ : L')⁻¹ := Subtype.ext rfl
      rw [e1, Derivation.leibniz_inv, ih, smul_zero]
    | mul x y hx hy ihx ihy =>
      intro h
      have e1 : (⟨x * y, h⟩ : L') = ⟨x, mem (hcl hx)⟩ * ⟨y, mem (hcl hy)⟩ := Subtype.ext rfl
      rw [e1, Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  have hD' : ∀ g : L', KaehlerDifferential.D E L' g = 0 :=
    fun g => hD g.1 (hL ((hL' _).1 g.2)) g.2
  have : Algebra.IsSeparable E L' :=
    T3SeparableBase.isSeparable_of_forall_kaehlerD_eq_zero E L' hD'
  intro a ha
  have h1 : IsSeparable E (⟨a, mem ha⟩ : L') := Algebra.IsSeparable.isSeparable E _
  have h2 := h1.map L'.val Subtype.val_injective
  simpa using h2

/-- **Separability over the new coordinate.** Volume 9, Remark 7.4.49, change 3, (c), of the handbook. Let `K' ≤ L`, let `t ∈ L` be transcendental over `K'`, let each element of `L` be separable over `K'(t)`, and let `L` lie in the field that `K'` and a finite set `G ⊆ L` generate. Let `Y ∈ L` with `Y ∉ N' = L^p K'` be transcendental over `K'`. Then each element of `L` is separable over `K'(Y)`. -/
theorem isSeparable_of_not_mem {K' L : Subfield Ω} {t Y : Ω} (ht : Transcendental K' t)
    (hKL : K' ≤ L) (htL : t ∈ L) (hsep : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c)
    (G : Finset Ω) (hGL : ∀ g ∈ G, g ∈ L) (hLG : L ≤ Subfield.closure ((K' : Set Ω) ∪ G))
    (hYL : Y ∈ L) (hYN : Y ∉ powClosure p K' L) (hY : Transcendental K' Y) :
    ∀ c ∈ L, IsSeparable (adjoin K' {Y}) c := by
  set E := adjoin K' {Y}
  have hYt : IsAlgebraic (adjoin K' {t}) Y := (hsep Y hYL).isIntegral.isAlgebraic
  have hG : ∀ g ∈ (G : Set Ω), IsIntegral E g := fun g hg =>
    (isAlgebraic_adjoin_of_exchange hY hYt (hsep g (hGL g hg)).isIntegral.isAlgebraic).isIntegral
  set M : IntermediateField E Ω := adjoin E (G : Set Ω)
  have : FiniteDimensional E M := finiteDimensional_adjoin hG
  have hEL : ∀ e : E, algebraMap E Ω e ∈ L := fun e => mem_of_mem_adjoin hKL hYL e.2
  have hKE : (K' : Set Ω) ⊆ Set.range (algebraMap E Ω) :=
    fun r hr => ⟨algebraMap K' E ⟨r, hr⟩, rfl⟩
  refine isSeparable_of_le_closure M hEL (fun x hx => ?_) ?_
  · refine (Subfield.closure_le.2 ?_ : Subfield.closure ((K' : Set Ω) ∪ G) ≤ M.toSubfield) (hLG hx)
    rintro y (hy | hy)
    · obtain ⟨e, rfl⟩ := hKE hy
      exact IntermediateField.algebraMap_mem M e
    · exact subset_adjoin E (G : Set Ω) hy
  · refine (closure_insert_eq_of_not_mem ht hKL htL hsep hYL hYN).symm.le.trans
      (Subfield.closure_le.2 (Set.insert_subset ?_ ?_))
    · exact Subfield.subset_closure (Or.inr ⟨⟨Y, mem_adjoin_simple_self _ _⟩, rfl⟩)
    · exact Subfield.closure_mono (Set.union_subset_union_right _ hKE)

end Separable

end T3SeparableCoordinate

end Singularity
