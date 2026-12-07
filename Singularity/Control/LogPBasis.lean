/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Lifting
import Singularity.Algebra.RelativeFrobenius

/-!
# Log p-bases and the lifting property

Let `R` be a local ring of characteristic `p` with a log chart `C` (monoid `Q`, monomials `e^a`, parameters `y_1, …, y_c`) and elements `b_1, …, b_s`. Before Theorem 9.1.4 of Volume 10 of the handbook the book sets `A = 𝔽_p[Q][Y_1, …, Y_c, B_1, …, B_s]` with the map `A → R` sending `e^a`, `Y_l`, `B_m` to `e^a`, `y_l`, `b_m`, and says that the `e^a`, `y_l`, `b_m` form a log `p`-basis of `R` if the relative Frobenius `F_*A ⊗_A R → R`, `a ⊗ g ↦ a g^p`, is bijective. Step 2 of the proof of Theorem 9.1.4 shows that this holds for a log regular local ring of a normal scheme of finite type over an F-finite field when the `b_m` lift an absolute `p`-basis of the residue field of the stratum.

This file proves Step 3 of that proof: if the `e^a`, `y_l`, `b_m` form a log `p`-basis of `R`, then `R` has the lifting property `LogChart.HasLogLifting`. Step 2 is not proved here. It is the named hypothesis `LogPBasisAt p`, and with it the lifting property holds at the log regular local rings of a normal scheme of finite type over an F-finite field.

## Main definitions

* `LogChart.CoordRing p C s`: the ring `A = 𝔽_p[Q][Y_1, …, Y_c, B_1, …, B_s]`.
* `LogChart.coordLift`: the ring map `A → T` with `e^a ↦ e(a)`, `Y_l ↦ y_l` and `B_m ↦ z_m`.
* `LogChart.coordMap p C b`: the ring map `A → R` with `e^a ↦ e^a`, `Y_l ↦ y_l` and `B_m ↦ b_m`.
* `LogChart.IsLogPBasis p C b`: the `e^a`, `y_l` and `b_m` form a log `p`-basis of `R`.
* `LogPBasisAt p`: Theorem 9.1.4, Step 2, as a named hypothesis: at the log regular local rings of a normal scheme of finite type over an F-finite field, the chart, the parameters and lifts of an absolute `p`-basis of the residue field form a log `p`-basis.

## Main results

* `LogChart.ringHom_ext_coordRing`: a ring map out of `A` is determined by its values on the `e^a`, the `Y_l` and the `B_m`.
* `LogChart.hasLogLifting_of_isLogPBasis`: Theorem 9.1.4, Step 3, the lifting property of `R` from a log `p`-basis.
* `hasLogLifting_of_logPBasisAt`, `existsUnique_isLogTaylorMap_of_logPBasisAt`: the lifting property and Theorem 9.1.4, the existence and uniqueness of log Taylor maps, at the local rings of a normal scheme of finite type over an F-finite field, given Step 2 as the named hypothesis `LogPBasisAt p`.
-/

open MvPolynomial

universe u

namespace Singularity

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R}

namespace LogChart

variable (p : ℕ) (C : LogChart R P) (s : ℕ)

/-- The ring `A = 𝔽_p[Q][Y_1, …, Y_c, B_1, …, B_s]`, with the `Y_l` and the `B_m` indexed by `Fin c ⊕ Fin s`. -/
abbrev CoordRing : Type :=
  MvPolynomial (Fin C.dim ⊕ Fin s) (AddMonoidAlgebra (ZMod p) C.monoid)

instance [Fact p.Prime] : CharP (AddMonoidAlgebra (ZMod p) C.monoid) p :=
  Algebra.charP_of_algebra (A := ZMod p) _

/-- The monomials `e^a` as a multiplicative map from `Q`. -/
def monoHom : Multiplicative C.monoid →* R where
  toFun a := C.mono a.toAdd
  map_one' := C.mono_zero
  map_mul' _ _ := C.mono_add _ _

variable {p C s}

/-- The ring map `A → T` with `e^a ↦ e(a)`, `Y_l ↦ y_l` and `B_m ↦ z_m`, for a ring `T` with `p = 0`. -/
noncomputable def coordLift {T : Type*} [CommRing T] (hp : (p : T) = 0)
    (e : Multiplicative C.monoid →* T) (y : Fin C.dim → T) (z : Fin s → T) :
    C.CoordRing p s →+* T :=
  eval₂Hom (AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (ringChar.dvd hp) T) e
    fun _ _ => Commute.all _ _) (Sum.elim y z)

section coordLift

variable {T : Type*} [CommRing T] (hp : (p : T) = 0) (e : Multiplicative C.monoid →* T)
  (y : Fin C.dim → T) (z : Fin s → T)

@[simp]
theorem coordLift_mono (a : C.monoid) :
    coordLift hp e y z (MvPolynomial.C (AddMonoidAlgebra.single a 1)) =
      e (Multiplicative.ofAdd a) := by
  simp [coordLift, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single,
    ZMod.cast_one (ringChar.dvd hp)]

@[simp]
theorem coordLift_param (l : Fin C.dim) : coordLift hp e y z (X (Sum.inl l)) = y l := by
  simp [coordLift]

@[simp]
theorem coordLift_pBasis (m : Fin s) : coordLift hp e y z (X (Sum.inr m)) = z m := by
  simp [coordLift]

end coordLift

/-- A ring map out of `A = 𝔽_p[Q][Y, B]` is determined by its values on the `e^a`, the `Y_l` and the `B_m`. -/
theorem ringHom_ext_coordRing {T : Type*} [CommRing T] {f g : C.CoordRing p s →+* T}
    (hmono : ∀ a, f (MvPolynomial.C (AddMonoidAlgebra.single a 1)) =
      g (MvPolynomial.C (AddMonoidAlgebra.single a 1)))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  have hC : f.comp MvPolynomial.C = g.comp MvPolynomial.C :=
    AddMonoidAlgebra.ringHom_ext' (RingHom.ext_zmod _ _) (MonoidHom.ext fun a => by
      simpa [AddMonoidAlgebra.of_apply] using hmono a.toAdd)
  exact MvPolynomial.ringHom_ext (fun r => congr($hC r)) hX

variable (p C) in
/-- The ring map `A → R` with `e^a ↦ e^a`, `Y_l ↦ y_l` and `B_m ↦ b_m`. -/
noncomputable def coordMap [CharP R p] (b : Fin s → R) : C.CoordRing p s →+* R :=
  coordLift (CharP.cast_eq_zero R p) C.monoHom C.param b

variable (p C) in
/-- The `e^a`, the `y_l` and the `b_m` form a log `p`-basis of `R` (Volume 10, Section 9.1, before Theorem 9.1.4): the relative Frobenius `F_*A ⊗_A R → R`, `a ⊗ g ↦ a g^p`, is bijective, where `A = 𝔽_p[Q][Y, B]` maps to `R` by `coordMap`. -/
def IsLogPBasis [Fact p.Prime] [CharP R p] (b : Fin s → R) : Prop :=
  letI := (C.coordMap p b).toAlgebra
  Function.Bijective (Algebra.relativeFrobenius p (C.CoordRing p s) R)

/-- **Theorem 9.1.4, Step 3.** If the `e^a`, the `y_l` and the `b_m` form a log `p`-basis of `R`, then `R` has the lifting property: a ring map from `R` to a complete separated `𝔽_p`-algebra `S` is determined by its reduction modulo the ideal of definition and its values on the `e^a`, `y_l` and `b_m`, and any compatible choice of these is realized. -/
theorem hasLogLifting_of_isLogPBasis [Fact p.Prime] [CharP R p] {b : Fin s → R}
    (h : C.IsLogPBasis p b) : C.HasLogLifting p b := by
  intro S _ 𝔫 h𝔫 hpS u e y z he0 he hue huy huz
  let _ : Algebra (C.CoordRing p s) R := (C.coordMap p b).toAlgebra
  let eS : Multiplicative C.monoid →* S :=
    { toFun := fun a => e a.toAdd, map_one' := he0, map_mul' := fun _ _ => he _ _ }
  let ψ := coordLift hpS eS y z
  let _ : Algebra (C.CoordRing p s) S := ψ.toAlgebra
  have hmap : ∀ x, algebraMap (C.CoordRing p s) R x = C.coordMap p b x := fun _ => rfl
  have hψ : ∀ x, algebraMap (C.CoordRing p s) S x = ψ x := fun _ => rfl
  -- a ring map `R → S` is an `A`-algebra map exactly when it has the prescribed values
  have hA : ∀ v : R →+* S, (∀ a, v (C.mono a) = e a) → (∀ l, v (C.param l) = y l) →
      (∀ m, v (b m) = z m) → v.comp (C.coordMap p b) = ψ := fun v h1 h2 h3 =>
    ringHom_ext_coordRing (fun a => by simp [coordMap, ψ, monoHom, eS, h1])
      fun i => by rcases i with l | m <;> simp [coordMap, ψ, h2, h3]
  have hu : (u.comp (C.coordMap p b)) = (Ideal.Quotient.mk 𝔫).comp ψ :=
    ringHom_ext_coordRing (fun a => by simp [coordMap, ψ, monoHom, eS, hue])
      fun i => by rcases i with l | m <;> simp [coordMap, ψ, huy, huz]
  let u' : R →ₐ[C.CoordRing p s] S ⧸ 𝔫 :=
    { u with
      commutes' := fun x => by
        rw [← Ideal.Quotient.mk_algebraMap, hmap, hψ]
        exact congr($hu x) }
  obtain ⟨v, hv, hvu⟩ := Algebra.existsUnique_lift_of_bijective_relativeFrobenius h 𝔫 u'
  refine ⟨v.toRingHom, ⟨RingHom.ext fun x => congr($hv x), fun a => ?_, fun l => ?_, fun m => ?_⟩,
    ?_⟩
  · have : C.mono a = algebraMap (C.CoordRing p s) R
        (MvPolynomial.C (AddMonoidAlgebra.single a 1)) := by
      simp [hmap, coordMap, monoHom]
    simp [this, hψ, ψ, eS]
  · have : C.param l = algebraMap (C.CoordRing p s) R (X (Sum.inl l)) := by
      simp [hmap, coordMap]
    simp [this, hψ, ψ]
  · have : b m = algebraMap (C.CoordRing p s) R (X (Sum.inr m)) := by
      simp [hmap, coordMap]
    simp [this, hψ, ψ]
  · rintro w ⟨hw, h1, h2, h3⟩
    have hwA := hA w h1 h2 h3
    let w' : R →ₐ[C.CoordRing p s] S :=
      { w with
        commutes' := fun x => by
          rw [hmap, hψ]
          exact congr($hwA x) }
    exact congr(AlgHom.toRingHom $(hvu w' (AlgHom.ext fun x => congr($hw x))))

end LogChart

open AlgebraicGeometry IsLocalRing in
/-- Theorem 9.1.4, Step 2, of Volume 10 of the handbook, as a named hypothesis. Let `W` be a normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π` a nonzero ideal sheaf on `W`, and `R` the local ring of `W` at a point `x`. For every log chart `C` of `R` for `π R` and every family `b` of elements of `R` that lift an absolute `p`-basis of the residue field, the `e^a`, the `y_l` and the `b_m` form a log `p`-basis of `R`: the relative Frobenius `F_*A ⊗_A R → R` is bijective. The book proves it from the structure of the completion of `R` and from Kunz's formula. It is not proved here. -/
def LogPBasisAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
  ∀ (W : Scheme.{u}) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : W, IsDomain (W.presheaf.stalk x)) → (∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) →
    ∀ π : W.IdealSheafData, π ≠ ⊥ →
    ∀ (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) (s : ℕ)
      (b : Fin s → W.presheaf.stalk x),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ _ : CharP (W.presheaf.stalk x) p, C.IsLogPBasis p b

open AlgebraicGeometry IsLocalRing in
/-- Theorem 9.1.4, Step 3, at the local rings of a scheme, given Step 2: the local ring `R` of a normal scheme of finite type over an F-finite field, with a log chart `C` for `π R` and lifts `b` of an absolute `p`-basis of the residue field, has the lifting property for `C` and `b`. -/
theorem hasLogLifting_of_logPBasisAt {p : ℕ} [Fact p.Prime] (hP : LogPBasisAt.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (W : Scheme.{u})
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (π : W.IdealSheafData) (hπ : π ≠ ⊥)
    (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) (s : ℕ)
    (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m))) : C.HasLogLifting p b := by
  have : CharP (W.presheaf.stalk x) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f x)
  exact LogChart.hasLogLifting_of_isLogPBasis (hP k hk W f hd hn π hπ x C s b hb this)

open AlgebraicGeometry IsLocalRing in
/-- Theorem 9.1.4, given its Step 2: the local ring `R` of a normal scheme of finite type over an F-finite field, with a log chart `C` for `π R` and lifts `b` of an absolute `p`-basis of the residue field, has exactly one log Taylor map for `C` and `b`. -/
theorem existsUnique_isLogTaylorMap_of_logPBasisAt {p : ℕ} [Fact p.Prime]
    (hP : LogPBasisAt.{u} p) (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData} (hπ : π ≠ ⊥)
    (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) {s : ℕ}
    (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m))) :
    ∃! τ : W.presheaf.stalk x →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) _,
      IsLogTaylorMap C b τ :=
  C.existsUnique_isLogTaylorMap (hasLogLifting_of_logPBasisAt hP k hk W f hd hn π hπ x C s b hb)
    (natCast_eq_zero_stalk k f x)

end Singularity
