/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.RingHom.Finite
import Singularity.Algebra.GRingPermanence
import Singularity.AllFields.SeparablyPlaced

/-!
# Regular maps from F-finite rings

Proposition 23.2.10 of Volume 10 of the handbook: a regular map `φ : A → K` from an F-finite ring to a field factors through the F-finite field `κ(q)`, `q = ker φ`, and `K` is separable over the image of `κ(q)`.

## Main definitions

* `FrobeniusTwist k p`: the field `k` as an algebra over itself through the Frobenius `x ↦ x ^ p`, a copy of the extension `k^{1/p}` of `k`.

## Main results

* `IsFFinite.localization`: a localization of an F-finite ring is F-finite (Proposition 3.4.2(b)).
* `preservesPIndep_of_isGeometricallyRegular`: a field extension `K` of an F-finite field `k` that is geometrically regular over `k` is separable over `k`.
* `IsRegularAlgebra.isGeometricallyRegular_residueField`: for a regular `A`-algebra `K` and a prime `q` of `A` with `K` an algebra over `κ(q)`, `K` is geometrically regular over `κ(q)`, since the fibre `κ(q) ⊗_A K` is `K`.
* `regularMap_factors_fFinite`: Proposition 23.2.10, first assertion.
* `isPullback_baseChange_of_comp_eq`: for ring maps `A → κ → K`, the base change `X ×_A K` of a scheme `X` over `A` is the base change of `X ×_A κ` along `κ → K`.
* `regularMap_baseChange`: Proposition 23.2.10, with its last assertion. Every scheme `X ×_A K` is the base change of `X ×_A κ(q)` along `κ(q) → K`, whose image is F-finite and separably placed in `K`.

## The proofs

The book cites [Stacks, Tag 07EQ] for the separability of a geometrically regular field extension. The proof here uses that `k` is F-finite. Then `k' = k^{1/p}` is a finite extension of `k`, so `K ⊗_k k'` is regular, hence reduced. Let `B ⊆ k` be linearly independent over `k^p` and `∑ y_b^p b = 0` with `y_b ∈ K`. The element `z = ∑ y_b ⊗ b^{1/p}` has `z^p = (∑ y_b^p b) ⊗ 1 = 0`, so `z = 0`. The elements `b^{1/p}` are linearly independent over `k`, and they stay so over `K` in `K ⊗_k k'`. So every `y_b` is `0`.

The fibre `κ(q) ⊗_A K` is `K` because `x ⊗ 1 = 1 ⊗ x` in it for each `x ∈ κ(q)`: the two maps `κ(q) → κ(q) ⊗_A K` agree on `A`, so they agree (`Ideal.ResidueField.ringHom_ext`).

## The choices

The book assumes that `A` is Noetherian. The proof does not use it, so the statement here does not assume it. The book says that `φ` factors through the F-finite field `κ(q)`, and that `K` is separable over its image `k₀`. The statement here gives the factorization `ψ : κ(q) → K`, and says that `k₀ = ψ(κ(q))` is F-finite and separably placed in `K`. The last assertion of the book, about the schemes `X_A ×_A K`, is the associativity of base change. It is stated as a pullback square: the map `X ×_A K → X ×_A κ(q)` and the projections to `Spec K` and `Spec κ(q)` form a pullback square over `Spec ψ`. The book does not ask that `X_A` be of finite type over `A` for this, and neither does the statement here.
-/

open Singularity.Algebra Singularity.Algebra.MacLaneCriterion TensorProduct
open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

variable {p : ℕ} [hp : Fact p.Prime]

/-- A localization of an F-finite ring is F-finite (Proposition 3.4.2(b)). -/
theorem IsFFinite.localization {A : Type u} [CommRing A] [ExpChar A p] (h : IsFFinite A p)
    (M : Submonoid A) (S : Type u) [CommRing S] [Algebra A S] [IsLocalization M S]
    [ExpChar S p] : IsFFinite S p := by
  let S' := Localization (M.map (frobenius A p))
  have : IsLocalization M S' :=
    IsLocalization.of_le_of_exists_dvd (M := M.map (frobenius A p)) M
      (fun _ ⟨m, hm, e⟩ => by rw [← e, frobenius_def]; exact pow_mem hm p)
      fun m hm => ⟨frobenius A p m, ⟨m, hm, rfl⟩, by
        rw [frobenius_def]; exact dvd_pow_self m hp.out.ne_zero⟩
  let e := IsLocalization.algEquiv M S S'
  have hfrob : frobenius S p = (e.symm : S' →+* S).comp
      (IsLocalization.map S' (frobenius A p) (Submonoid.le_comap_map M)) :=
    IsLocalization.ringHom_ext M
      (RingHom.ext fun a => by simp [IsLocalization.map_eq, RingHom.map_frobenius])
  rw [IsFFinite, hfrob]
  exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp
    (RingHom.finite_localizationPreserves (frobenius A p) M S S' h)

/-- The field `k` as an algebra over itself through the Frobenius `x ↦ x ^ p`. It is a copy of the extension `k^{1/p}` of `k`. -/
def FrobeniusTwist (k : Type u) (_p : ℕ) : Type u := k

namespace FrobeniusTwist

variable (k : Type u) [Field k] (p : ℕ) [ExpChar k p]

instance : Field (FrobeniusTwist k p) := inferInstanceAs (Field k)

instance : Algebra k (FrobeniusTwist k p) := (frobenius k p).toAlgebra

/-- The identity map `k → FrobeniusTwist k p`. -/
def of : k ≃+* FrobeniusTwist k p := RingEquiv.refl k

theorem algebraMap_apply (x : k) : algebraMap k (FrobeniusTwist k p) x = of k p x ^ p := rfl

end FrobeniusTwist

/-- **Geometrically regular field extensions are separable**, over an F-finite field. Let `k` be an F-finite field of characteristic `p` and `K` a field extension of `k` that is geometrically regular over `k`. Then `K` is separable over `k`: every finite subset of `k` that is linearly independent over `k^p` stays linearly independent over `K^p`. -/
theorem preservesPIndep_of_isGeometricallyRegular {k K : Type u} [Field k] [CharP k p] [Field K]
    [Algebra k K] (hk : IsFFiniteField k p) (h : IsGeometricallyRegular k K) :
    PreservesPIndep p k K := by
  intro B hB y hy
  let k' := FrobeniusTwist k p
  have : Module.Finite k k' := hk
  have := h k'
  have := isReduced_of_isRegularRing (K ⊗[k] k')
  have : Nontrivial (K ⊗[k] k') := TensorProduct.nontrivial_of_linearMap_injective_of_flat_left
    k K k' (Algebra.linearMap k k') (algebraMap k k').injective
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (K ⊗[k] k') p :=
    charP_of_injective_algebraMap (algebraMap K (K ⊗[k] k')).injective p
  have hB' : LinearIndepOn k (FrobeniusTwist.of k p) (B : Set k) :=
    linearIndepOn_finset_iff.2 fun a ha => hB a ((FrobeniusTwist.of k p).injective (by
      rw [map_sum, map_zero]
      exact ha))
  have hK : LinearIndepOn K (fun b : k => (1 : K) ⊗ₜ[k] FrobeniusTwist.of k p b) (B : Set k) :=
    Module.Flat.linearIndependent_one_tmul hB'
  refine linearIndepOn_finset_iff.1 hK y (IsReduced.eq_zero _ ⟨p, ?_⟩)
  have hterm (b : k) : (y b • ((1 : K) ⊗ₜ[k] FrobeniusTwist.of k p b)) ^ p =
      (y b ^ p * algebraMap k K b) ⊗ₜ 1 := by
    rw [smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      ← FrobeniusTwist.algebraMap_apply, Algebra.algebraMap_eq_smul_one, ← smul_tmul,
      Algebra.smul_def, mul_comm]
  simp_rw [sum_pow_char, hterm, ← sum_tmul, hy, zero_tmul]

/-- Let `K` be a regular `A`-algebra and `q` a prime of `A`, and let `K` be an algebra over `κ(q)` compatibly with `A`. Then `K` is geometrically regular over `κ(q)`: the fibre `κ(q) ⊗_A K` is `K`. -/
theorem IsRegularAlgebra.isGeometricallyRegular_residueField {A K : Type*} [CommRing A]
    [CommRing K] [Algebra A K] (h : IsRegularAlgebra A K) (q : Ideal A) [q.IsPrime]
    [Algebra q.ResidueField K] [IsScalarTower A q.ResidueField K] :
    IsGeometricallyRegular q.ResidueField K := by
  let f : q.ResidueField ⊗[A] K →ₐ[q.ResidueField] K :=
    Algebra.TensorProduct.lift (Algebra.ofId _ K) (AlgHom.id A K) fun _ _ => .all _ _
  have hext : (Algebra.TensorProduct.includeLeftRingHom : q.ResidueField →+* _ ⊗[A] K) =
      (Algebra.TensorProduct.includeRight : K →ₐ[A] q.ResidueField ⊗[A] K).toRingHom.comp
        (algebraMap q.ResidueField K) :=
    Ideal.ResidueField.ringHom_ext (RingHom.ext fun a => by
      simp [Algebra.algebraMap_eq_smul_one, smul_tmul])
  have hone (t : q.ResidueField ⊗[A] K) : t = 1 ⊗ₜ f t := by
    induction t with
    | add s t hs ht => rw [map_add, tmul_add, ← hs, ← ht]
    | tmul x y =>
      calc x ⊗ₜ[A] y = (x ⊗ₜ[A] (1 : K)) * (1 ⊗ₜ y) := by simp
        _ = (1 ⊗ₜ algebraMap _ K x) * (1 ⊗ₜ y) := by
          rw [← Algebra.TensorProduct.includeLeftRingHom_apply, hext]
          rfl
        _ = 1 ⊗ₜ f (x ⊗ₜ y) := by simp [f]
  refine (h.2 q).of_algEquiv
    (AlgEquiv.ofBijective f ⟨fun s t hst => ?_, fun y => ⟨1 ⊗ₜ y, ?_⟩⟩)
  · rw [hone s, hone t, hst]
  · simp [f]

omit hp in
/-- Let `e : k ≃ E` be an isomorphism onto a subfield `E` of `K` that agrees with `k → K`. If `K` is separable over `k`, then `E` is separably placed in `K`. -/
theorem PreservesPIndep.isSeparablyPlaced {k K : Type*} [Field k] [Field K] [Algebra k K]
    {E : Subfield K} (e : k ≃+* E) (he : ∀ x, (e x : K) = algebraMap k K x)
    (h : PreservesPIndep p k K) : IsSeparablyPlaced p E := by
  intro B hB y hy b hb
  have := h (B.map e.symm.toEquiv.toEmbedding) (fun a ha c hc => ?_) (fun c => y (e c)) ?_
    (e.symm b) (Finset.mem_map_of_mem _ hb)
  · simpa using this
  · obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hc
    have := hB (fun b => e (a (e.symm b))) (e.symm.injective ?_) b' hb'
    · simpa using this
    · rw [Finset.sum_map] at ha
      simpa using ha
  · rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans hy
    rw [Equiv.toEmbedding_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ← he,
      RingEquiv.apply_symm_apply]
    rfl

attribute [local instance] RingHom.ker_isPrime in
/-- **Regular maps from F-finite rings give nothing new** (Proposition 23.2.10). Let `A` be an F-finite ring of characteristic `p`, `K` a field and `φ : A → K` a regular ring map. Then `q = ker φ` is a minimal prime of `A`, `φ` factors through a map `ψ : κ(q) → K`, and the image `k₀` of `ψ` is F-finite and separably placed in `K`. -/
theorem regularMap_factors_fFinite {A : Type u} [CommRing A] [CharP A p] (hA : IsFFinite A p)
    {K : Type u} [Field K] [CharP K p] [Algebra A K] (hreg : IsRegularAlgebra A K) :
    RingHom.ker (algebraMap A K) ∈ minimalPrimes A ∧
      ∃ ψ : (RingHom.ker (algebraMap A K)).ResidueField →+* K,
        ψ.comp (algebraMap A _) = algebraMap A K ∧ IsFFiniteField ψ.fieldRange p ∧
          IsSeparablyPlaced p ψ.fieldRange := by
  set q := RingHom.ker (algebraMap A K)
  have := hreg.1
  refine ⟨⟨⟨inferInstance, bot_le⟩, fun q' ⟨_, _⟩ hle => ?_⟩, ?_⟩
  · -- Going down: a prime `q' ⊆ q` lies under a prime of `K`, which is `0`.
    have : (⊥ : Ideal K).LiesOver q := ⟨rfl⟩
    obtain ⟨P, hP, _, hPq'⟩ := Ideal.exists_ideal_le_liesOver_of_le (⊥ : Ideal K) hle
    rw [hPq'.over, le_bot_iff.1 hP]
    exact le_rfl
  have hunit : q.primeCompl ≤ (IsUnit.submonoid K).comap (algebraMap A K) :=
    fun _ hx => Ne.isUnit fun h0 => hx (RingHom.mem_ker.2 h0)
  let ψ : q.ResidueField →+* K := Ideal.ResidueField.lift q (algebraMap A K) le_rfl hunit
  have hψ : ψ.comp (algebraMap A _) = algebraMap A K :=
    RingHom.ext (Ideal.ResidueField.lift_algebraMap q _ le_rfl hunit)
  have : CharP q.ResidueField p := ψ.charP ψ.injective p
  have : CharP (A ⧸ q) p :=
    (algebraMap (A ⧸ q) q.ResidueField).charP (IsFractionRing.injective _ _) p
  have hκ : IsFFinite q.ResidueField p :=
    (hA.quotient q).localization (nonZeroDivisors (A ⧸ q)) _
  let e : q.ResidueField ≃+* ψ.fieldRange :=
    .ofBijective ψ.rangeRestrictField ⟨fun x y hxy => ψ.injective (congrArg Subtype.val hxy),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let _ : Algebra q.ResidueField K := ψ.toAlgebra
  have : IsScalarTower A q.ResidueField K := .of_algebraMap_eq' hψ.symm
  have hfrob : frobenius ψ.fieldRange p =
      (e : q.ResidueField →+* _).comp ((frobenius _ p).comp (e.symm : _ →+* q.ResidueField)) :=
    RingHom.ext fun x => by simp [frobenius_def]
  refine ⟨ψ, hψ, ?_, PreservesPIndep.isSeparablyPlaced e (fun _ => rfl)
    (preservesPIndep_of_isGeometricallyRegular hκ
      (IsRegularAlgebra.isGeometricallyRegular_residueField hreg q))⟩
  rw [IsFFiniteField, hfrob]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp
    (hκ.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

/-- **Base change in two steps.** Let `A → κ → K` be ring maps and `X` a scheme over `A`. Then `X ×_A K` is the base change of `X ×_A κ` along `κ → K`: the map `X ×_A K → X ×_A κ` and the projections to `Spec K` and `Spec κ` form a pullback square. -/
theorem isPullback_baseChange_of_comp_eq {A κ K : Type u} [CommRing A] [CommRing κ] [CommRing K]
    [Algebra A κ] [Algebra A K] (ψ : κ →+* K) (hψ : ψ.comp (algebraMap A κ) = algebraMap A K)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    letI g := Spec.map (CommRingCat.ofHom (algebraMap A κ))
    letI h := Spec.map (CommRingCat.ofHom ψ)
    letI φ := Spec.map (CommRingCat.ofHom (algebraMap A K))
    ∃ hc : pullback.fst f φ ≫ f = (pullback.snd f φ ≫ h) ≫ g,
      IsPullback (pullback.lift (pullback.fst f φ) (pullback.snd f φ ≫ h) hc) (pullback.snd f φ)
        (pullback.snd f g) h := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap A κ))
  set h := Spec.map (CommRingCat.ofHom ψ)
  set φ := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hφ : h ≫ g = φ := by
    show Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap A κ)) =
      Spec.map (CommRingCat.ofHom (algebraMap A K))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  have hc : pullback.fst f φ ≫ f = (pullback.snd f φ ≫ h) ≫ g := by
    rw [Category.assoc, hφ]
    exact pullback.condition
  refine ⟨hc, IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)⟩
  rw [pullback.lift_fst, hφ]
  exact IsPullback.of_hasPullback _ _

attribute [local instance] RingHom.ker_isPrime in
/-- **Regular maps from F-finite rings give nothing new** (Proposition 23.2.10, with its last assertion). Let `A` be an F-finite ring of characteristic `p`, `K` a field and `φ : A → K` a regular ring map, and let `q = ker φ`. Then `q` is a minimal prime of `A`, and `φ` factors through a map `ψ : κ(q) → K` whose image `k₀` is F-finite and separably placed in `K`. Every scheme `X ×_A K`, with `X` a scheme over `A`, is the base change of the scheme `X ×_A κ(q)` along `ψ`. -/
theorem regularMap_baseChange {A : Type u} [CommRing A] [CharP A p] (hA : IsFFinite A p)
    {K : Type u} [Field K] [CharP K p] [Algebra A K] (hreg : IsRegularAlgebra A K) :
    RingHom.ker (algebraMap A K) ∈ minimalPrimes A ∧
      ∃ ψ : (RingHom.ker (algebraMap A K)).ResidueField →+* K,
        ψ.comp (algebraMap A _) = algebraMap A K ∧ IsFFiniteField ψ.fieldRange p ∧
          IsSeparablyPlaced p ψ.fieldRange ∧
          ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
            letI g := Spec.map (CommRingCat.ofHom
              (algebraMap A (RingHom.ker (algebraMap A K)).ResidueField))
            letI h := Spec.map (CommRingCat.ofHom ψ)
            letI φ := Spec.map (CommRingCat.ofHom (algebraMap A K))
            ∃ hc : pullback.fst f φ ≫ f = (pullback.snd f φ ≫ h) ≫ g,
              IsPullback (pullback.lift (pullback.fst f φ) (pullback.snd f φ ≫ h) hc)
                (pullback.snd f φ) (pullback.snd f g) h := by
  obtain ⟨hq, ψ, hψ, hF, hsep⟩ := regularMap_factors_fFinite hA hreg
  exact ⟨hq, ψ, hψ, hF, hsep, fun X f => isPullback_baseChange_of_comp_eq ψ hψ f⟩

end Singularity
