/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.AdjoinRootRegular
import Singularity.Algebra.Hypersurface
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Nakayama

/-!
# The exceptional primes and the `p`-th root test

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the commutative algebra of some results of Volume 9, Sections 14.19 and 14.20 of the handbook.

## Main results

* Lemma 14.20.12, part 2 (the `p`-th root test). Let `R` be a regular local ring of characteristic `p`, let `b, c ∈ R` with `b̄ = c̄^p` in the residue field, and put `S = R[T]/(T^p - b)`.
  * `isLocalRing_adjoinRoot_of_residue_eq_pow` and `maximalIdeal_adjoinRoot_of_residue_eq_pow`: `S` is a local ring with the maximal ideal `(𝔪, T - c)S`.
  * `isRegularLocalRing_adjoinRoot_iff`: `S` is regular if and only if `b - c^p ∉ 𝔪²`.
  * `sub_pow_mem_sq_iff`: the condition does not depend on the choice of `c`.

  Part 1 is `Singularity.Algebra.isRegularLocalRing_adjoinRoot_X_pow_sub_C_of_forall_pow_ne` and `Singularity.Algebra.maximalIdeal_adjoinRoot_X_pow_sub_C_of_forall_pow_ne`.
* `isRegularLocalRing_adjoinRoot_X_pow_sub_C_iff`: for `x ∈ 𝔪` and `m ≥ 2`, `R[T]/(T^m - x)` is regular if and only if `x ∉ 𝔪²`. The direction "if" is `Singularity.Algebra.isRegularLocalRing_adjoinRoot_X_pow_sub_C`.
* Definition 14.19.1, part 1, in the form `IsExceptional`, for subrings `T ≤ T₁` of a field `K`. The localization of a subring `A` of `K` at a prime is the subring `locAt A 𝔭` of `K`.
* Lemma 14.19.2.
  * Part 2: `locAt_eq_of_notMem` and `mem_of_isExceptional`.
  * Part 3: `isExceptional_of_isExceptional` and `isExceptional_comap_of_not_isExceptional`.
  * Part 4: `exists_pos_mem_of_monomial_mem` and `eq_span_of_monomial_mem`.
* Theorem 14.19.3, part 2, the direction "only if", in an abstract form: `eq_span_of_isExceptional`. A monomial in `z` that lies in each exceptional prime makes `Exc(T₁/T)` coordinate for `z`.

## Differences from the handbook

* Lemma 14.20.12. The handbook assumes `dim R = e` and says that `S` has dimension `e`. This is `Singularity.Algebra.ringKrullDim_adjoinRoot_X_pow_sub_C`, and the statements here do not name `e`.
* Lemma 14.19.2. The handbook takes regular local rings `T ⊆ T₁` with fraction field `K`. Parts 2 and 3 hold for all subrings of `K`, and the statements here do not ask for more. In part 2 the condition `R ⊆ T_g` is `∀ r ∈ R, ∃ n, g^n r ∈ T`. In part 4 the monomial `u z^α` with `α ∈ ℤⁿ` is an element `a` of a domain `A` whose image in a field `K` is `u ∏ zᵢ^{αᵢ}`, and the first claim needs only `zᵢ ≠ 0`. For the second claim, `A` is a regular local ring and each `zᵢ` lies in `𝔪 \ 𝔪²`. This holds for each element of a regular system of parameters.
* Part 1 of Lemma 14.19.2, part 1 of Theorem 14.19.3 and the direction "if" of part 2 need the affine models and the denominator ideal of Lemma 14.18.10, and part 1 also needs that a noetherian normal domain is the intersection of its localizations at the primes of height one [Mat, Theorem 11.5]. They are not in Lean. In `eq_span_of_isExceptional` the conclusion of Lemma 14.19.2, part 1, is a hypothesis.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989, Section 9 and Theorem 20.3.
* Volume 9, Sections 14.19 and 14.20 of the handbook.
-/

open IsLocalRing Ideal Polynomial

universe u

namespace Singularity.T0ExceptionalPrimes

/-! ### Lemma 14.20.12: the `p`-th root test -/

section RootTest

variable {R : Type u} [CommRing R]

/-- The change of variables `T = T' + c`: in characteristic `p`, `(T' + c)^p - b = T'^p - (b - c^p)`. -/
theorem comp_X_add_C {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    (X ^ p - C b : R[X]).comp (X + C c) = X ^ p - C (b - c ^ p) := by
  simp only [sub_comp, pow_comp, X_comp, C_comp, add_pow_char, ← C_pow, C_sub]
  ring

/-- The inverse change of variables `T' = T - c`. -/
theorem comp_X_sub_C {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    (X ^ p - C (b - c ^ p) : R[X]).comp (X - C c) = X ^ p - C b := by
  simp only [sub_comp, pow_comp, X_comp, C_comp, sub_pow_char, ← C_pow, C_sub]
  ring

/-- The `R`-algebra map `R[T]/(T^p - b) → R[T']/(T'^p - (b - c^p))` with `T ↦ T' + c`. -/
noncomputable def shiftHom {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    AdjoinRoot (X ^ p - C b : R[X]) →ₐ[R] AdjoinRoot (X ^ p - C (b - c ^ p) : R[X]) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
    (AdjoinRoot.root _ + algebraMap R _ c) (by
      change eval₂ (algebraMap R _) _ _ = 0
      have hx : AdjoinRoot.root (X ^ p - C (b - c ^ p) : R[X]) + algebraMap R _ c =
          aeval (AdjoinRoot.root (X ^ p - C (b - c ^ p) : R[X])) (X + C c) := by simp
      rw [← Polynomial.aeval_def, hx, ← Polynomial.aeval_comp, comp_X_add_C, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_self])

/-- The `R`-algebra map `R[T']/(T'^p - (b - c^p)) → R[T]/(T^p - b)` with `T' ↦ T - c`. -/
noncomputable def unshiftHom {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    AdjoinRoot (X ^ p - C (b - c ^ p) : R[X]) →ₐ[R] AdjoinRoot (X ^ p - C b : R[X]) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
    (AdjoinRoot.root _ - algebraMap R _ c) (by
      change eval₂ (algebraMap R _) _ _ = 0
      have hx : AdjoinRoot.root (X ^ p - C b : R[X]) - algebraMap R _ c =
          aeval (AdjoinRoot.root (X ^ p - C b : R[X])) (X - C c) := by simp
      rw [← Polynomial.aeval_def, hx, ← Polynomial.aeval_comp, comp_X_sub_C, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_self])

theorem shiftHom_root {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    shiftHom (p := p) b c (AdjoinRoot.root _) = AdjoinRoot.root _ + algebraMap R _ c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem unshiftHom_root {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    unshiftHom (p := p) b c (AdjoinRoot.root _) = AdjoinRoot.root _ - algebraMap R _ c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The change of variables `T = T' + c` as an isomorphism of `R`-algebras
`R[T]/(T^p - b) ≅ R[T']/(T'^p - (b - c^p))`. -/
noncomputable def shiftEquiv {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    AdjoinRoot (X ^ p - C b : R[X]) ≃ₐ[R] AdjoinRoot (X ^ p - C (b - c ^ p) : R[X]) :=
  AlgEquiv.ofAlgHom (shiftHom b c) (unshiftHom b c)
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, unshiftHom_root, map_sub, shiftHom_root, AlgHom.commutes,
        AlgHom.id_apply, add_sub_cancel_right]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, shiftHom_root, map_add, unshiftHom_root, AlgHom.commutes,
        AlgHom.id_apply, sub_add_cancel]))

theorem shiftEquiv_symm_root {p : ℕ} [Fact p.Prime] [CharP R p] (b c : R) :
    (shiftEquiv (p := p) b c).symm (AdjoinRoot.root _) = AdjoinRoot.root _ - algebraMap R _ c :=
  unshiftHom_root b c

/-- If `b̄ = c̄^p`, then `b - c^p ∈ 𝔪`. -/
theorem sub_pow_mem_maximalIdeal [IsLocalRing R] {p : ℕ} {b c : R}
    (hbc : residue R b = residue R c ^ p) : b - c ^ p ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, map_pow, hbc, sub_self]

/-- **Lemma 14.20.12, part 2, the condition does not depend on `c`.** If `c̄^p = c̄₁^p` in the residue field, then `b - c^p ∈ 𝔪²` if and only if `b - c₁^p ∈ 𝔪²`. -/
theorem sub_pow_mem_sq_iff [IsLocalRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p] {b c c₁ : R}
    (hc : residue R c ^ p = residue R c₁ ^ p) :
    b - c ^ p ∈ maximalIdeal R ^ 2 ↔ b - c₁ ^ p ∈ maximalIdeal R ^ 2 := by
  have hd : (c - c₁) ^ p = c ^ p - c₁ ^ p := sub_pow_char c c₁
  have hm : c - c₁ ∈ maximalIdeal R := by
    refine (maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem p ?_
    rw [hd, ← residue_eq_zero_iff, map_sub, map_pow, map_pow, hc, sub_self]
  have h2 : (c - c₁) ^ p ∈ maximalIdeal R ^ 2 :=
    Ideal.pow_le_pow_right hp.out.two_le (Ideal.pow_mem_pow hm p)
  rw [hd] at h2
  constructor
  · intro h
    have := Ideal.add_mem _ h h2
    rwa [sub_add_sub_cancel] at this
  · intro h
    have := Ideal.sub_mem _ h h2
    rwa [sub_sub_sub_cancel_right] at this

/-- **Lemma 14.20.12, part 2, the ring is local.** Let `R` be a local ring of characteristic `p` and let `b̄ = c̄^p`. Then `R[T]/(T^p - b)` is a local ring. -/
theorem isLocalRing_adjoinRoot_of_residue_eq_pow [IsLocalRing R] {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] {b c : R} (hbc : residue R b = residue R c ^ p) :
    IsLocalRing (AdjoinRoot (X ^ p - C b : R[X])) := by
  have := Singularity.Algebra.isLocalRing_adjoinRoot_X_pow_sub_C (sub_pow_mem_maximalIdeal hbc)
    hp.out.ne_zero
  exact (shiftEquiv (p := p) b c).symm.toRingEquiv.isLocalRing

/-- **Lemma 14.20.12, part 2, the maximal ideal.** Let `R` be a local ring of characteristic `p` and let `b̄ = c̄^p`. Then the maximal ideal of `R[T]/(T^p - b)` is `(𝔪, T - c)`. -/
theorem maximalIdeal_adjoinRoot_of_residue_eq_pow [IsLocalRing R] {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] {b c : R} (hbc : residue R b = residue R c ^ p)
    [IsLocalRing (AdjoinRoot (X ^ p - C b : R[X]))] :
    maximalIdeal (AdjoinRoot (X ^ p - C b : R[X])) =
      (maximalIdeal R).map (algebraMap R _) ⊔
        Ideal.span {AdjoinRoot.root (X ^ p - C b : R[X]) - algebraMap R _ c} := by
  have hx := sub_pow_mem_maximalIdeal hbc
  have := Singularity.Algebra.isLocalRing_adjoinRoot_X_pow_sub_C hx hp.out.ne_zero
  set e := (shiftEquiv (p := p) b c).symm
  have hc : ∀ I : Ideal (AdjoinRoot (X ^ p - C (b - c ^ p) : R[X])),
      I.map e.toRingEquiv = I.map e.toRingEquiv.toRingHom := fun _ => rfl
  rw [← map_ringEquiv_maximalIdeal e.toRingEquiv,
    Singularity.Algebra.maximalIdeal_adjoinRoot_X_pow_sub_C hx hp.out.ne_zero, Ideal.map_sup,
    Ideal.map_span, Set.image_singleton, hc, Ideal.map_map]
  congr 2
  · ext r
    exact e.commutes r
  · exact congrArg (fun y => ({y} : Set _)) (shiftEquiv_symm_root (p := p) b c)

/-! #### The converse of Theorem B -/

/-- The ring map `R[T]/(T^m - x) → κ[ε]` with `T ↦ ε`, for `x ∈ 𝔪` and `m ≥ 2`. -/
noncomputable def toDualNumber [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R) {m : ℕ}
    (hm : 2 ≤ m) : AdjoinRoot (X ^ m - C x : R[X]) →+* DualNumber (ResidueField R) :=
  AdjoinRoot.lift ((algebraMap (ResidueField R) (DualNumber (ResidueField R))).comp (residue R))
    DualNumber.eps (by
      have he : (DualNumber.eps : DualNumber (ResidueField R)) ^ m = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [pow_add, sq, DualNumber.eps_mul_eps, zero_mul]
      simp [he, (residue_eq_zero_iff x).mpr hx])

/-- In `R[T]/(T^m - x)` with `x ∈ 𝔪` and `m ≥ 2`, the class `z` of `T` is not in `𝔪 R[T]/(T^m - x)`. -/
theorem root_notMem_map_maximalIdeal [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R) {m : ℕ}
    (hm : 2 ≤ m) :
    AdjoinRoot.root (X ^ m - C x : R[X]) ∉ (maximalIdeal R).map (algebraMap R _) := by
  intro h
  have hle : (maximalIdeal R).map (algebraMap R (AdjoinRoot (X ^ m - C x : R[X]))) ≤
      RingHom.ker (toDualNumber hx hm) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp [toDualNumber, RingHom.mem_ker, AdjoinRoot.algebraMap_eq, (residue_eq_zero_iff r).mpr hr]
  have h0 := hle h
  rw [RingHom.mem_ker, toDualNumber, AdjoinRoot.lift_root] at h0
  have := congrArg TrivSqZeroExt.snd h0
  simp at this

/-- The ring isomorphism `R[T]/(T^m - x) ⧸ (z) ≅ R ⧸ (x)` for `m ≠ 0`. -/
noncomputable def quotientRootEquiv (x : R) {m : ℕ} (hm : m ≠ 0) :
    AdjoinRoot (X ^ m - C x : R[X]) ⧸ Ideal.span {AdjoinRoot.root (X ^ m - C x : R[X])} ≃+*
      R ⧸ Ideal.span {x} := by
  set z := AdjoinRoot.root (X ^ m - C x : R[X])
  let g0 : AdjoinRoot (X ^ m - C x : R[X]) →+* R ⧸ Ideal.span {x} :=
    AdjoinRoot.lift (Ideal.Quotient.mk _) 0 (by
      simp [zero_pow hm])
  have hg0 : g0 z = 0 := AdjoinRoot.lift_root _
  let g : AdjoinRoot (X ^ m - C x : R[X]) ⧸ Ideal.span {z} →+* R ⧸ Ideal.span {x} :=
    Ideal.Quotient.lift _ g0 (fun a ha => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hg0, mul_zero])
  let f : R ⧸ Ideal.span {x} →+* AdjoinRoot (X ^ m - C x : R[X]) ⧸ Ideal.span {z} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap R _)) (fun a ha => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, map_mul, ← Singularity.Algebra.root_pow_eq_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self z) m
        (Nat.pos_of_ne_zero hm)))
  refine RingEquiv.ofRingHom g f ?_ ?_
  · refine Ideal.Quotient.ringHom_ext (RingHom.ext fun r => ?_)
    simp [f, g, g0, AdjoinRoot.algebraMap_eq]
  · refine Ideal.Quotient.ringHom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
    · ext r
      simp [f, g, g0, AdjoinRoot.algebraMap_eq]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [Ideal.Quotient.lift_mk, hg0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self z

/-- **The converse of Theorem B.** Let `R` be a regular local ring, let `x ∈ 𝔪` and let `m ≥ 2`. If `R[T]/(T^m - x)` is a regular local ring, then `x ∉ 𝔪²`. -/
theorem notMem_sq_of_isRegularLocalRing_adjoinRoot [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) {m : ℕ} (hm : 2 ≤ m)
    [IsRegularLocalRing (AdjoinRoot (X ^ m - C x : R[X]))] : x ∉ maximalIdeal R ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  set S := AdjoinRoot (X ^ m - C x : R[X])
  set z := AdjoinRoot.root (X ^ m - C x : R[X])
  have hz0 := root_notMem_map_maximalIdeal hx hm
  have hmax := Singularity.Algebra.maximalIdeal_adjoinRoot_X_pow_sub_C hx hm0 (R := R)
  have hzm : z ∈ maximalIdeal S := by
    rw [hmax]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)
  -- `z ∉ 𝔫²`, by Nakayama's lemma.
  have hz2 : z ∉ maximalIdeal S ^ 2 := by
    intro hz2
    have hle : maximalIdeal S ≤ (maximalIdeal R).map (algebraMap R S) := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal S).fg_of_isNoetherianRing
        (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
      have hzsq : z ∈ maximalIdeal S • maximalIdeal S := by
        rw [smul_eq_mul, ← sq]; exact hz2
      conv_lhs => rw [hmax]
      exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hzsq) _
    exact hz0 (hle hzm)
  have hQ := (Singularity.Algebra.quotient_span_singleton hzm hz2).1
  -- `x ≠ 0`: else `z^m = 0` with `z ≠ 0` in a domain.
  have hx0 : x ≠ 0 := by
    intro hx0
    subst hx0
    have : IsDomain S := Singularity.Algebra.isDomain_of_isRegularLocalRing S
    have hzm' : AdjoinRoot.root (X ^ m - C 0 : R[X]) ^ m = 0 := by
      rw [Singularity.Algebra.root_pow_eq_algebraMap]
      exact map_zero _
    rw [pow_eq_zero_iff hm0] at hzm'
    rw [hzm'] at hz0
    exact hz0 (Ideal.zero_mem _)
  have := IsRegularLocalRing.of_ringEquiv (quotientRootEquiv x hm0)
  exact (Singularity.Algebra.isRegularLocalRing_quotient_iff R hx hx0).2.1 this

/-- **Theorem B and its converse.** Let `R` be a regular local ring, let `x ∈ 𝔪` and let `m ≥ 2`. Then `R[T]/(T^m - x)` is a regular local ring if and only if `x ∉ 𝔪²`. -/
theorem isRegularLocalRing_adjoinRoot_X_pow_sub_C_iff [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) {m : ℕ} (hm : 2 ≤ m) :
    IsRegularLocalRing (AdjoinRoot (X ^ m - C x : R[X])) ↔ x ∉ maximalIdeal R ^ 2 :=
  ⟨fun _ => notMem_sq_of_isRegularLocalRing_adjoinRoot hx hm,
    fun h => Singularity.Algebra.isRegularLocalRing_adjoinRoot_X_pow_sub_C hx h (by omega)⟩

/-- **Lemma 14.20.12, part 2 (the `p`-th root test).** Let `R` be a regular local ring of characteristic `p`, and let `b, c ∈ R` with `b̄ = c̄^p` in the residue field. Then `R[T]/(T^p - b)` is a regular local ring if and only if `b - c^p ∉ 𝔪²`. -/
theorem isRegularLocalRing_adjoinRoot_iff [IsRegularLocalRing R] {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] {b c : R} (hbc : residue R b = residue R c ^ p) :
    IsRegularLocalRing (AdjoinRoot (X ^ p - C b : R[X])) ↔ b - c ^ p ∉ maximalIdeal R ^ 2 := by
  rw [← isRegularLocalRing_adjoinRoot_X_pow_sub_C_iff (sub_pow_mem_maximalIdeal hbc)
    hp.out.two_le]
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv (shiftEquiv (p := p) b c).toRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv (shiftEquiv (p := p) b c).symm.toRingEquiv⟩

end RootTest

/-! ### Definition 14.19.1 and Lemma 14.19.2: exceptional primes -/

section Exceptional

variable {K : Type*} [Field K]

/-- The localization `A_𝔭` of a subring `A` of a field `K` at a prime `𝔭` of `A`, as a subring of `K`: the set of `x ∈ K` with `x s ∈ A` for some `s ∈ A \ 𝔭`. -/
def locAt (A : Subring K) (P : Ideal A) [hP : P.IsPrime] : Subring K where
  carrier := {x | ∃ a s : A, s ∉ P ∧ x * s = a}
  mul_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨b, t, ht, hy⟩
    refine ⟨a * b, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  one_mem' := ⟨1, 1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨b, t, ht, hy⟩
    refine ⟨a * t + b * s, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  zero_mem' := ⟨0, 1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩
  neg_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    refine ⟨-a, s, hs, ?_⟩
    push_cast
    rw [← hx]
    ring

theorem mem_locAt {A : Subring K} {P : Ideal A} [P.IsPrime] {x : K} :
    x ∈ locAt A P ↔ ∃ a s : A, s ∉ P ∧ x * s = a :=
  Iff.rfl

theorem le_locAt (A : Subring K) (P : Ideal A) [hP : P.IsPrime] : A ≤ locAt A P :=
  fun x hx => ⟨⟨x, hx⟩, 1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩

/-- If `A ⊆ B` and each element of `A \ 𝔭` lies outside `𝔮`, then `A_𝔭 ⊆ B_𝔮`. -/
theorem locAt_le_locAt {A B : Subring K} (h : A ≤ B) (P : Ideal A) [P.IsPrime] (Q : Ideal B)
    [Q.IsPrime] (hPQ : ∀ s : A, s ∉ P → Subring.inclusion h s ∉ Q) : locAt A P ≤ locAt B Q := by
  rintro x ⟨a, s, hs, hx⟩
  exact ⟨Subring.inclusion h a, Subring.inclusion h s, hPQ s hs, hx⟩

/-- `T_{𝔓 ∩ T} ⊆ (T₁)_𝔓` for `T ⊆ T₁` and a prime `𝔓` of `T₁`. -/
theorem locAt_comap_le {T T₁ : Subring K} (h : T ≤ T₁) (P : Ideal T₁) [P.IsPrime] :
    locAt T (P.comap (Subring.inclusion h)) ≤ locAt T₁ P :=
  locAt_le_locAt h _ P fun _ hs => hs

/-- The ring `A_𝔭` of `locAt` is an `A`-algebra. -/
instance (A : Subring K) (P : Ideal A) [P.IsPrime] : Algebra A (locAt A P) :=
  (Subring.inclusion (le_locAt A P)).toAlgebra

/-- The ring `A_𝔭` of `locAt` is a localization of `A` at `𝔭`. -/
instance isLocalization_locAt (A : Subring K) (P : Ideal A) [hP : P.IsPrime] :
    IsLocalization.AtPrime (locAt A P) P where
  map_units y := by
    have hy0 : (y : K) ≠ 0 := fun h0 => y.2 (by
      have : ((y : A)) = 0 := Subtype.ext h0
      rw [this]; exact P.zero_mem)
    refine IsUnit.of_mul_eq_one ⟨(y : K)⁻¹, 1, y, y.2, inv_mul_cancel₀ hy0⟩ ?_
    exact Subtype.ext (mul_inv_cancel₀ hy0)
  surj z := by
    obtain ⟨a, s, hs, hx⟩ := z.2
    exact ⟨(a, ⟨s, hs⟩), Subtype.ext hx⟩
  exists_of_eq {x y} h := ⟨1, by
    have h' := congrArg Subtype.val h
    have : x = y := Subtype.ext h'
    rw [this]⟩

/-- The height of `𝔭` is the dimension of `A_𝔭`. -/
theorem ringKrullDim_locAt (A : Subring K) (P : Ideal A) [P.IsPrime] :
    ringKrullDim (locAt A P) = P.height :=
  IsLocalization.AtPrime.ringKrullDim_eq_height P (locAt A P)

/-- **Definition 14.19.1, part 1 (exceptional prime divisors).** Let `T ⊆ T₁` be subrings of a field `K`. A prime `𝔓` of height one of `T₁` is exceptional over `T` if `(T₁)_𝔓 ≠ T_{𝔓 ∩ T}`. The handbook takes regular local rings with fraction field `K`, and the definition makes sense for all subrings. -/
def IsExceptional {T T₁ : Subring K} (h : T ≤ T₁) (P : Ideal T₁) : Prop :=
  ∃ _ : P.IsPrime, P.height = 1 ∧ locAt T₁ P ≠ locAt T (P.comap (Subring.inclusion h))

/-- **Lemma 14.19.2, part 2, the general form.** Let `T, R ⊆ T₁` be subrings of a field `K`, let `g ∈ T` with `R ⊆ T_g`, and assume that each element of `T₁` is `a / s` with `a, s ∈ R` and `s` a unit of `T₁`. Then `(T₁)_𝔓 = T_{𝔓 ∩ T}` for each prime `𝔓` of `T₁` with `g ∉ 𝔓`. -/
theorem locAt_eq_of_notMem {T R T₁ : Subring K} (hRT₁ : R ≤ T₁) (h : T ≤ T₁)
    {g : K} (hgT : g ∈ T) (hR : ∀ r ∈ R, ∃ n : ℕ, g ^ n * r ∈ T)
    (hT₁ : ∀ x ∈ T₁, ∃ a ∈ R, ∃ s ∈ R, s ≠ 0 ∧ s⁻¹ ∈ T₁ ∧ x * s = a)
    (P : Ideal T₁) [hP : P.IsPrime] (hg : (⟨g, h hgT⟩ : T₁) ∉ P) :
    locAt T₁ P = locAt T (P.comap (Subring.inclusion h)) := by
  refine le_antisymm ?_ (locAt_comap_le h P)
  rintro x ⟨a, s, hs, hx⟩
  obtain ⟨a₁, ha₁, s₁, hs₁, hs₁0, hs₁i, ha⟩ := hT₁ a a.2
  obtain ⟨r₂, hr₂, s₂, hs₂, hs₂0, hs₂i, hs'⟩ := hT₁ s s.2
  have key : x * (r₂ * s₁) = a₁ * s₂ := by
    rw [← ha, ← hs', ← hx]
    ring
  -- the denominator `r₂ s₁` lies outside `𝔓`
  have hden : (⟨r₂ * s₁, hRT₁ (mul_mem hr₂ hs₁)⟩ : T₁) ∉ P := by
    intro hmem
    apply hs
    have : s = (⟨r₂ * s₁, hRT₁ (mul_mem hr₂ hs₁)⟩ : T₁) * ⟨s₁⁻¹, hs₁i⟩ * ⟨s₂⁻¹, hs₂i⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul]
      rw [← hs']
      field_simp
    rw [this]
    exact P.mul_mem_right _ (P.mul_mem_right _ hmem)
  obtain ⟨n₁, hn₁⟩ := hR _ (mul_mem ha₁ hs₂)
  obtain ⟨n₂, hn₂⟩ := hR _ (mul_mem hr₂ hs₁)
  have hnum : g ^ (n₁ + n₂) * (a₁ * s₂) ∈ T := by
    rw [pow_add, mul_comm (g ^ n₁), mul_assoc]
    exact mul_mem (pow_mem hgT _) hn₁
  have hden' : g ^ (n₁ + n₂) * (r₂ * s₁) ∈ T := by
    rw [pow_add, mul_assoc]
    exact mul_mem (pow_mem hgT _) hn₂
  refine ⟨⟨_, hnum⟩, ⟨_, hden'⟩, ?_, ?_⟩
  · intro hmem
    have he : Subring.inclusion h ⟨_, hden'⟩ =
        (⟨g, h hgT⟩ : T₁) ^ (n₁ + n₂) * ⟨r₂ * s₁, hRT₁ (mul_mem hr₂ hs₁)⟩ :=
      Subtype.ext (by simp)
    rw [Ideal.mem_comap, he] at hmem
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hg (hP.mem_of_pow_mem _ h1)
    · exact hden h1
  · change x * (g ^ (n₁ + n₂) * (r₂ * s₁)) = g ^ (n₁ + n₂) * (a₁ * s₂)
    rw [← key]
    ring

/-- The ring `R_𝔔` is a localization of `R` in the sense of `locAt_eq_of_notMem`. -/
theorem exists_eq_div_of_mem_locAt {R : Subring K} (Q : Ideal R) [hQ : Q.IsPrime] :
    ∀ x ∈ locAt R Q, ∃ a ∈ R, ∃ s ∈ R, s ≠ 0 ∧ s⁻¹ ∈ locAt R Q ∧ x * s = a := by
  rintro x ⟨a, s, hs, hx⟩
  have hs0 : (s : K) ≠ 0 := fun h0 => hs (by
    have : s = 0 := Subtype.ext h0
    rw [this]; exact Q.zero_mem)
  exact ⟨a, a.2, s, s.2, hs0, ⟨1, s, hs, by simp [inv_mul_cancel₀ hs0]⟩, hx⟩

/-- **Lemma 14.19.2, part 2.** Let `T` and `R` be subrings of a field `K`, let `g ∈ T` with `R ⊆ T_g`, let `𝔔` be a prime of `R`, let `T₁ = R_𝔔`, and let `T ⊆ T₁`. Then each prime of `T₁` that is exceptional over `T` contains `g`. The handbook also assumes `T ⊆ R`; the proof does not use it. -/
theorem mem_of_isExceptional {T R : Subring K} {g : K} (hgT : g ∈ T)
    (hR : ∀ r ∈ R, ∃ n : ℕ, g ^ n * r ∈ T) (Q : Ideal R) [Q.IsPrime] (h : T ≤ locAt R Q)
    {P : Ideal (locAt R Q)} (hP : IsExceptional h P) : (⟨g, h hgT⟩ : locAt R Q) ∈ P := by
  obtain ⟨_, -, hne⟩ := hP
  by_contra hg
  exact hne (locAt_eq_of_notMem (le_locAt R Q) h hgT hR (exists_eq_div_of_mem_locAt Q) P hg)

/-- **Lemma 14.19.2, part 3, the first claim.** Let `T ⊆ T₁ ⊆ T₂` be subrings of a field `K`. Then each prime of `T₂` that is exceptional over `T₁` is exceptional over `T`. -/
theorem isExceptional_of_isExceptional {T T₁ T₂ : Subring K} (h₁ : T ≤ T₁) (h₂ : T₁ ≤ T₂)
    (h : T ≤ T₂) {P : Ideal T₂} (hP : IsExceptional h₂ P) : IsExceptional h P := by
  obtain ⟨_, hht, hne⟩ := hP
  refine ⟨‹_›, hht, fun heq => hne (le_antisymm ?_ (locAt_comap_le h₂ P))⟩
  rw [heq]
  exact locAt_le_locAt h₁ _ _ fun _ hs => hs

/-- **Lemma 14.19.2, part 3, the second claim.** Let `T ⊆ T₁ ⊆ T₂` be subrings of a field `K`, and let `𝔓` be a prime of `T₂` that is exceptional over `T` and not over `T₁`. Then `𝔓 ∩ T₁` has height one, and it is exceptional over `T`. -/
theorem isExceptional_comap_of_not_isExceptional {T T₁ T₂ : Subring K} (h₁ : T ≤ T₁)
    (h₂ : T₁ ≤ T₂) (h : T ≤ T₂) {P : Ideal T₂} (hP : IsExceptional h P)
    (hP₁ : ¬ IsExceptional h₂ P) : IsExceptional h₁ (P.comap (Subring.inclusion h₂)) := by
  obtain ⟨_, hht, hne⟩ := hP
  have heq : locAt T₂ P = locAt T₁ (P.comap (Subring.inclusion h₂)) := by
    by_contra hne'
    exact hP₁ ⟨‹_›, hht, hne'⟩
  refine ⟨inferInstance, ?_, ?_⟩
  · have h1 := ringKrullDim_locAt T₁ (P.comap (Subring.inclusion h₂))
    rw [← heq, ringKrullDim_locAt T₂ P, hht] at h1
    exact_mod_cast h1.symm
  · intro heq'
    apply hne
    rw [heq, heq']
    exact le_antisymm (locAt_le_locAt le_rfl _ _ fun _ hs => hs)
      (locAt_le_locAt le_rfl _ _ fun _ hs => hs)

/-- **Lemma 14.19.2, part 4, the first claim.** Let `A` be a domain inside a field `K`, let `z₁, …, zₙ ∈ A` be nonzero, let `u` be a unit of `A` and let `α ∈ ℤⁿ`. Let `a ∈ A` be the element `u z^α` of `K`. If `a` lies in a prime `𝔓` of `A`, then `zᵢ ∈ 𝔓` for some `i` with `αᵢ > 0`. -/
theorem exists_pos_mem_of_monomial_mem {A : Type*} [CommRing A] (ι : A →+* K)
    (hι : Function.Injective ι) {n : ℕ} (z : Fin n → A) (hz : ∀ i, z i ≠ 0) (u : Aˣ)
    (α : Fin n → ℤ) {a : A} (ha : ι a = ι u * ∏ i, ι (z i) ^ α i) (P : Ideal A) [hP : P.IsPrime]
    (haP : a ∈ P) : ∃ i, 0 < α i ∧ z i ∈ P := by
  have hz' : ∀ i, ι (z i) ≠ 0 := fun i => (map_ne_zero_iff ι hι).mpr (hz i)
  have hpow : ∀ i, ι (z i) ^ α i * ι (z i) ^ (-α i).toNat = ι (z i) ^ (α i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hz' i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (α i)
    omega
  have key : a * ∏ i, z i ^ (-α i).toNat = u * ∏ i, z i ^ (α i).toNat := by
    apply hι
    simp only [map_mul, map_prod, map_pow, ha]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [hpow]
  have hmem : (u : A) * ∏ i, z i ^ (α i).toNat ∈ P := key ▸ P.mul_mem_right _ haP
  have hprod : ∏ i, z i ^ (α i).toNat ∈ P := by
    have := P.mul_mem_left (↑u⁻¹) hmem
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  have hpos : (α i).toNat ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hi
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr hi)
  exact ⟨i, lt_of_not_ge fun hle => hpos (Int.toNat_eq_zero.mpr hle), hP.mem_of_pow_mem _ hi⟩

/-- An element `x ∈ 𝔪 \ 𝔪²` of a regular local ring generates a prime ideal. -/
theorem isPrime_span_singleton {A : Type*} [CommRing A] [IsRegularLocalRing A] {x : A}
    (hm : x ∈ maximalIdeal A) (h2 : x ∉ maximalIdeal A ^ 2) : (Ideal.span {x}).IsPrime := by
  have := (Singularity.Algebra.quotient_span_singleton hm h2).1
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing (A ⧸ Ideal.span {x})
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

/-- **Lemma 14.19.2, part 4.** Let `A` be a regular local ring inside a field `K`, let `z₁, …, zₙ ∈ 𝔪 \ 𝔪²` (for example a regular system of parameters), let `u` be a unit of `A`, let `α ∈ ℤⁿ`, and let `a ∈ A` be the element `u z^α` of `K`. If `a` lies in a prime `𝔓` of height one of `A`, then `𝔓 = zᵢ A` for some `i` with `αᵢ > 0`. -/
theorem eq_span_of_monomial_mem {A : Type*} [CommRing A] [IsRegularLocalRing A] (ι : A →+* K)
    (hι : Function.Injective ι) {n : ℕ} (z : Fin n → A) (hzm : ∀ i, z i ∈ maximalIdeal A)
    (hz2 : ∀ i, z i ∉ maximalIdeal A ^ 2) (u : Aˣ) (α : Fin n → ℤ) {a : A}
    (ha : ι a = ι u * ∏ i, ι (z i) ^ α i) (P : Ideal A) [hP : P.IsPrime] (hht : P.height = 1)
    (haP : a ∈ P) : ∃ i, 0 < α i ∧ P = Ideal.span {z i} := by
  have : IsDomain A := Singularity.Algebra.isDomain_of_isRegularLocalRing A
  have hz : ∀ i, z i ≠ 0 := fun i h0 => hz2 i (h0 ▸ Ideal.zero_mem _)
  obtain ⟨i, hi, hiP⟩ := exists_pos_mem_of_monomial_mem ι hι z hz u α ha P haP
  refine ⟨i, hi, ?_⟩
  have hQ := isPrime_span_singleton (hzm i) (hz2 i)
  have hle : Ideal.span {z i} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hiP
  refine (eq_of_le_of_not_lt hle fun hlt => ?_).symm
  have hbot : (⊥ : Ideal A) < Ideal.span {z i} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hz i
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hht] at h2
  have h3 : (1 : ℕ∞) + 1 ≤ 1 :=
    calc (1 : ℕ∞) + 1 ≤ (⊥ : Ideal A).height + 1 + 1 := by
          gcongr; exact le_add_self
      _ ≤ (Ideal.span {z i}).height + 1 := by gcongr
      _ ≤ 1 := h2
  norm_num at h3

/-- **Theorem 14.19.3, part 2, the direction "only if", in an abstract form.** Let `T ⊆ T₁` be subrings of a field `K` with `T₁` a regular local ring, let `z₁, …, zₙ ∈ 𝔪 \ 𝔪²`, and let `d ∈ T₁` be a monomial `u z^α` with `u` a unit of `T₁` and `α ∈ ℤⁿ`. If `d` lies in each prime of `T₁` that is exceptional over `T`, then each such prime is `zᵢ T₁` for some `i`: the set `Exc(T₁/T)` is coordinate for `z`. In the handbook, `d` is a nonzero element of the denominator ideal `𝔡(C₁/C)`, and Lemma 14.19.2, part 1, gives the hypothesis on `d`. The denominator ideal is not in Lean. -/
theorem eq_span_of_isExceptional {T T₁ : Subring K} (h : T ≤ T₁) [IsRegularLocalRing T₁]
    {n : ℕ} (z : Fin n → T₁) (hzm : ∀ i, z i ∈ maximalIdeal T₁)
    (hz2 : ∀ i, z i ∉ maximalIdeal T₁ ^ 2) (u : T₁ˣ) (α : Fin n → ℤ) {d : T₁}
    (hd : (d : K) = (u : T₁) * ∏ i, (z i : K) ^ α i) (hdP : ∀ P, IsExceptional h P → d ∈ P)
    {P : Ideal T₁} (hP : IsExceptional h P) : ∃ i, P = Ideal.span {z i} := by
  have hdmem := hdP P hP
  obtain ⟨_, hht, -⟩ := hP
  obtain ⟨i, -, hi⟩ := eq_span_of_monomial_mem T₁.subtype Subtype.val_injective z hzm hz2 u α
    hd P hht hdmem
  exact ⟨i, hi⟩

end Exceptional

end Singularity.T0ExceptionalPrimes
