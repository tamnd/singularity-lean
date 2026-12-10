/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.LogConeComplex

/-!
# The canonical maps between the monoids of log charts

Handbook: Volume 10, Theorem 12.1.3 (the toric step, item A.3.4 of Appendix A), the face maps of the cone complex of a log regular local ring containing a field.

Let `R` be a Noetherian local ring containing a field, so an algebra over its prime field `𝕜`, with a log chart `a ↦ e^a` from `Q'` for the ideal `P`, and let `a ↦ g^a` be a map from a toric monoid `Q` to `R` with `g^0 = 1` and `g^(a + b) = g^a g^b`. If every `g^a` is a unit times a monomial `e^b`, then `b` is unique by Lemma 9.1.8, and `a ↦ b` is a monoid map `Q → Q'`. This holds as soon as `P ⊆ √(g^{a₀})` for an interior element `a₀` of `Q`: then `g^{a₀}` is a unit times a monomial (Lemma 9.1.8), `g^a` divides a power of `g^{a₀}`, and a divisor of a monomial is a unit times a monomial. These maps are the face maps of the cone complex of a log regular scheme: for a specialization `s ⤳ t` the monomials of a chart at `t` have germs at `s` of this kind.

The face maps of a cone complex are linear maps of the ambient lattices. A monoid map from `Q ⊆ ℤ^r` with `Q - Q = ℤ^r` extends uniquely to a linear map on `ℤ^r`, `linearExtend`. Two monoids with isomorphic monoid structures and full lattices then have the same rank, and a log chart composed with an isomorphism `M ≅ Q'` of monoids is a face chart along the trivial face of `M`.

## Main definitions

* `Singularity.linearExtend hQ f`: the linear map `ℤ^r → A` extending a monoid map `f : Q → A`, for `Q ⊆ ℤ^r` with `Q - Q = ℤ^r`.
* `Singularity.LogChart.expHom C 𝕜 he0 hadd he`: the monoid map `Q → Q'` with `g^a = u e^{φ(a)}` for a unit `u`.

## Main results

* `Singularity.linearExtend_apply`, `Singularity.linearExtend_unique`: the extension agrees with `f` on `Q` and is the only linear map that does.
* `Singularity.rank_eq_of_addEquiv`: isomorphic monoids with full lattices in `ℤ^m` and `ℤ^r` have `m = r`.
* `Singularity.mem_lattice_of_map_eq_zero`: a surjective linear map `ℤ^r → ℤ^m` vanishing on a face `F` with `m + rank (F - F) = r` has kernel `F - F`.
* `Singularity.LogChart.forall_exists_unit_mul_of_le_radical`: if `P ⊆ √(g^{a₀})` for an interior `a₀`, every `g^a` is a unit times a monomial.
* `Singularity.LogChart.exists_unit_mul_expHom`, `Singularity.LogChart.expHom_eq_of`, `Singularity.LogChart.expHom_eq_zero_iff`: `g^a = u e^{φ(a)}`, `φ(a)` is the only such exponent, and `φ(a) = 0` exactly when `g^a` is a unit.
* `Singularity.LogChart.isFaceChart_bot_of_addEquiv`: a log chart composed with an isomorphism `ψ : M ≅ Q'` from a toric monoid is a face chart of `R` for `P` along the trivial face of `M`.
-/

open IsLocalRing

universe u

namespace Singularity

section Extend

variable {r m : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {A : Type*} [AddCommGroup A]

/-- A monoid map takes equal differences to equal differences. -/
theorem map_sub_map_eq (f : Q →+ A) {a b a' b' : Q}
    (h : (a : Fin r → ℤ) - b = a' - b') : f a - f b = f a' - f b' := by
  have hab : a + b' = a' + b := Subtype.ext (by
    push_cast
    exact sub_eq_sub_iff_add_eq_add.1 h)
  rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, hab]

/-- The additive map `ℤ^r → A` extending a monoid map `f : Q → A`, for `Q - Q = ℤ^r`. -/
noncomputable def extendHom (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (f : Q →+ A) :
    (Fin r → ℤ) →+ A where
  toFun v := f (exists_sub_eq_of_closure_eq_top hQ v).choose -
    f (exists_sub_eq_of_closure_eq_top hQ v).choose_spec.choose
  map_zero' := by
    have h := (exists_sub_eq_of_closure_eq_top hQ 0).choose_spec.choose_spec
    rw [map_sub_map_eq f (a' := 0) (b' := 0) (by rw [← h]; simp), sub_self]
  map_add' v w := by
    have hv := (exists_sub_eq_of_closure_eq_top hQ v).choose_spec.choose_spec
    have hw := (exists_sub_eq_of_closure_eq_top hQ w).choose_spec.choose_spec
    have hvw := (exists_sub_eq_of_closure_eq_top hQ (v + w)).choose_spec.choose_spec
    rw [map_sub_map_eq f (a' := (exists_sub_eq_of_closure_eq_top hQ v).choose +
      (exists_sub_eq_of_closure_eq_top hQ w).choose)
      (b' := (exists_sub_eq_of_closure_eq_top hQ v).choose_spec.choose +
        (exists_sub_eq_of_closure_eq_top hQ w).choose_spec.choose)
      (by rw [← hvw]; push_cast; exact (congrArg₂ (· + ·) hv hw).trans (by abel)), map_add,
      map_add]
    abel

/-- The linear map `ℤ^r → A` extending a monoid map `f : Q → A`, for `Q - Q = ℤ^r`. -/
noncomputable def linearExtend (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (f : Q →+ A) : (Fin r → ℤ) →ₗ[ℤ] A :=
  (extendHom hQ f).toIntLinearMap

variable (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)

/-- The extension agrees with `f` on `Q`. -/
@[simp]
theorem linearExtend_apply (f : Q →+ A) (a : Q) : linearExtend hQ f a = f a := by
  change f (exists_sub_eq_of_closure_eq_top hQ a).choose -
    f (exists_sub_eq_of_closure_eq_top hQ a).choose_spec.choose = f a
  rw [map_sub_map_eq f (a' := a) (b' := 0)
    (by rw [← (exists_sub_eq_of_closure_eq_top hQ a).choose_spec.choose_spec]; simp), map_zero,
    sub_zero]

include hQ in
/-- Two additive maps on `ℤ^r` that agree on `Q` are equal, when `Q - Q = ℤ^r`. -/
theorem addMonoidHom_ext_of_closure_eq_top {g g' : (Fin r → ℤ) →+ A}
    (h : ∀ a ∈ Q, g a = g' a) : g = g' := by
  refine AddMonoidHom.ext fun v => ?_
  obtain ⟨a, b, rfl⟩ := exists_sub_eq_of_closure_eq_top hQ v
  rw [map_sub, map_sub, h a a.2, h b b.2]

/-- The extension is the only linear map that agrees with `f` on `Q`. -/
theorem linearExtend_unique (f : Q →+ A) {g : (Fin r → ℤ) →ₗ[ℤ] A} (h : ∀ a : Q, g a = f a) :
    g = linearExtend hQ f := by
  refine LinearMap.toAddMonoidHom_injective
    (addMonoidHom_ext_of_closure_eq_top hQ fun a ha => ?_)
  change g a = linearExtend hQ f a
  rw [linearExtend_apply hQ f ⟨a, ha⟩]
  exact h ⟨a, ha⟩

include hQ in
/-- **The rank of a monoid.** If `M ⊆ ℤ^m` and `Q ⊆ ℤ^r` generate their lattices and are isomorphic as monoids, then `m = r`: the isomorphism and its inverse extend to inverse linear maps `ℤ^m ≅ ℤ^r`. -/
theorem rank_eq_of_addEquiv {M : AddSubmonoid (Fin m → ℤ)}
    (hM : AddSubgroup.closure (M : Set (Fin m → ℤ)) = ⊤) (ψ : M ≃+ Q) : m = r := by
  let f := linearExtend hM ((Q.subtype).comp ψ.toAddMonoidHom)
  let g := linearExtend hQ ((M.subtype).comp ψ.symm.toAddMonoidHom)
  have hgf : g.comp f = LinearMap.id := by
    refine (linearExtend_unique hM ((M.subtype).comp (AddMonoidHom.id M)) fun a => ?_).trans
      (linearExtend_unique hM _ fun a => rfl).symm
    simp [f, g, linearExtend_apply hQ _ (ψ a)]
  have hfg : f.comp g = LinearMap.id := by
    refine (linearExtend_unique hQ ((Q.subtype).comp (AddMonoidHom.id Q)) fun a => ?_).trans
      (linearExtend_unique hQ _ fun a => rfl).symm
    simp [f, g, linearExtend_apply hM _ (ψ.symm a)]
  have h := (LinearEquiv.ofLinearMap f g hfg hgf).finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h

end Extend

section Kernel

variable {r m : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)}

/-- A surjective linear map `ℤ^n → ℤ^m` with `n = m` is injective. -/
theorem injective_of_surjective_of_eq {n : ℕ} (hnm : n = m)
    {f : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)} (hf : Function.Surjective f) : Function.Injective f := by
  subst hnm
  exact OrzechProperty.injective_of_surjective_endomorphism f hf

/-- **The kernel of a face map.** Let `F` be a face of a toric monoid `Q ⊆ ℤ^r`, and `f : ℤ^r → ℤ^m` a surjective linear map vanishing on `F`, with `m + rank (F - F) = r`. Then the kernel of `f` is `F - F`: `f` factors through the projection `ℤ^r → ℤ^d` with kernel `F - F`, and `d = m`, so the induced surjection `ℤ^d → ℤ^m` is injective. -/
theorem mem_lattice_of_map_eq_zero (hQ : IsToricMonoid Q) (hF : IsFaceOf F Q)
    {f : (Fin r → ℤ) →ₗ[ℤ] (Fin m → ℤ)} (hf : Function.Surjective f) (hfF : ∀ c ∈ F, f c = 0)
    (hm : m + Face.rank F = r) {v : Fin r → ℤ} (hv : f v = 0) : v ∈ Face.lattice F := by
  have hlat : ∀ c ∈ Face.lattice F, f c = 0 := fun c hc => by
    obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := Face.mem_lattice.1 hc
    rw [map_sub, hfF f₁ h₁, hfF f₂ h₂, sub_zero]
  have hfac : ∀ w, f w = f (Face.quotSect F (Face.quotProj F w)) := fun w => by
    have h := hlat _ (Face.sect_proj_sub_mem hQ hF w)
    rwa [map_sub, sub_eq_zero, eq_comm] at h
  have hψ : Function.Surjective (f ∘ₗ Face.quotSect F) := fun w => by
    obtain ⟨u, rfl⟩ := hf w
    exact ⟨Face.quotProj F u, (hfac u).symm⟩
  have hd : Face.quotRank F = m := by
    have h := Face.quotRank_add_rank hQ hF
    omega
  have h0 : Face.quotProj F v = 0 := injective_of_surjective_of_eq hd hψ (by
    rw [LinearMap.comp_apply, ← hfac, hv, map_zero])
  exact (Face.quotProj_eq_zero_iff hQ hF v).1 h0

end Kernel

/-- An element whose image under a monoid isomorphism is interior is interior. -/
theorem isInteriorElement_of_addEquiv {r m : ℕ} {M : AddSubmonoid (Fin m → ℤ)}
    {Q : AddSubmonoid (Fin r → ℤ)} (ψ : M ≃+ Q) {a : M} (ha : IsInteriorElement Q (ψ a)) :
    IsInteriorElement M a := by
  refine ⟨a.2, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := ha.2 _ (ψ ⟨b, hb⟩).2
  have hc : ψ.symm ⟨_, hn⟩ + ⟨b, hb⟩ = n • a := ψ.injective (by
    rw [map_add, ψ.apply_symm_apply, map_nsmul]
    exact Subtype.ext (by simp))
  refine ⟨n, ?_⟩
  have hc' : n • (a : Fin m → ℤ) - b = (ψ.symm ⟨_, hn⟩ : Fin m → ℤ) := by
    have h := congrArg Subtype.val hc
    push_cast at h
    rw [← h, add_sub_cancel_right]
  rw [hc']
  exact (ψ.symm ⟨_, hn⟩).2

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}
  (C : LogChart R P) (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

include 𝕜

/-- **The germs of a chart at a generization are boundary sections**, for `R` with a base field `𝕜`. Let `a ↦ g^a` be a map from `Q` to `R` with `g^0 = 1` and `g^(a + b) = g^a g^b`, and `a₀` an interior element of `Q` with `P ⊆ √(g^{a₀})`. Then every `g^a` is a unit times a monomial `e^b` of the chart. By Lemma 9.1.8, `g^{a₀}` is a unit times a monomial; `g^a` divides `g^{n a₀}` for some `n`, and a divisor of a monomial is a unit times a monomial. -/
theorem forall_exists_unit_mul_of_le_radical {e : Q → R} (he0 : e 0 = 1)
    (hadd : ∀ a b, e (a + b) = e a * e b) {a₀ : Fin r → ℤ} (h₀ : IsInteriorElement Q a₀)
    (hP : P ≤ (Ideal.span {e ⟨a₀, h₀.1⟩}).radical) (a : Q) :
    ∃ (u : Rˣ) (b : C.monoid), e a = u * C.mono b := by
  have hpow : ∀ (n : ℕ) (x : Q), e (n • x) = e x ^ n := fun n x => by
    induction n with
    | zero => rw [zero_smul, pow_zero, he0]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  obtain ⟨u₀, b₀, h⟩ := C.exists_eq_unit_mul_mono_of_field 𝕜 hP
  obtain ⟨n, hn⟩ := h₀.2 a a.2
  have hsum : n • (⟨a₀, h₀.1⟩ : Q) = a + ⟨_, hn⟩ := Subtype.ext (by simp)
  have hmul : e a * (↑(u₀ ^ n)⁻¹ * e ⟨_, hn⟩) = C.mono (n • b₀) := by
    have h1 : e a * e ⟨_, hn⟩ = ↑(u₀ ^ n) * C.mono (n • b₀) := by
      rw [← hadd, ← hsum, hpow, h, C.mono_nsmul, Units.val_pow_eq_pow_val, mul_pow]
    rw [mul_left_comm, h1, ← mul_assoc, Units.inv_mul, one_mul]
  exact C.exists_eq_unit_mul_mono_of_mul_eq 𝕜 hmul

variable {e : Q → R} (he0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
  (he : ∀ a, ∃ (u : Rˣ) (b : C.monoid), e a = u * C.mono b)

include he0 hadd he

/-- **The canonical monoid map** `φ : Q → Q'` of a map `a ↦ g^a` whose values are units times monomials of the chart, for `R` with a base field `𝕜`: `g^a = u e^{φ(a)}` for a unit `u`. The exponent `φ(a)` is unique by Lemma 9.1.8, so `φ` is additive. -/
noncomputable def expHom : Q →+ C.monoid where
  toFun a := (he a).choose_spec.choose
  map_zero' := by
    show (he 0).choose_spec.choose = 0
    exact C.eq_of_unit_mul_mono_eq_of_field 𝕜 (u := (he 0).choose) (u' := 1)
      (by rw [← (he 0).choose_spec.choose_spec, he0, Units.val_one, C.mono_zero, one_mul])
  map_add' a b := by
    show (he (a + b)).choose_spec.choose = (he a).choose_spec.choose + (he b).choose_spec.choose
    exact C.eq_of_unit_mul_mono_eq_of_field 𝕜 (u := (he (a + b)).choose)
      (u' := (he a).choose * (he b).choose) <|
      (he (a + b)).choose_spec.choose_spec.symm.trans <| (hadd a b).trans <|
        (congrArg₂ (· * ·) (he a).choose_spec.choose_spec (he b).choose_spec.choose_spec).trans
          (by rw [C.mono_add, Units.val_mul]; ring)

/-- `g^a = u e^{φ(a)}` for a unit `u`. -/
theorem exists_unit_mul_expHom (a : Q) :
    ∃ u : Rˣ, e a = u * C.mono (C.expHom 𝕜 he0 hadd he a) :=
  ⟨(he a).choose, (he a).choose_spec.choose_spec⟩

/-- `φ(a)` is the only exponent `b` with `g^a = u e^b` for a unit `u`. -/
theorem expHom_eq_of {a : Q} {u : Rˣ} {b : C.monoid} (h : e a = u * C.mono b) :
    C.expHom 𝕜 he0 hadd he a = b := by
  obtain ⟨u', hu'⟩ := C.exists_unit_mul_expHom 𝕜 he0 hadd he a
  exact C.eq_of_unit_mul_mono_eq_of_field 𝕜 (hu'.symm.trans h)

/-- `φ(a) = 0` exactly when `g^a` is a unit. -/
theorem expHom_eq_zero_iff (a : Q) : C.expHom 𝕜 he0 hadd he a = 0 ↔ IsUnit (e a) := by
  obtain ⟨u, hu⟩ := C.exists_unit_mul_expHom 𝕜 he0 hadd he a
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hu, h, C.mono_zero, mul_one]
    exact u.isUnit
  · by_contra h0
    refine C.not_isUnit _ h0 ?_
    have h' : IsUnit (↑u⁻¹ * e a) := u⁻¹.isUnit.mul h
    rwa [hu, ← mul_assoc, Units.inv_mul, one_mul] at h'

end LogChart

namespace LogChart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)
  {m : ℕ} {M : AddSubmonoid (Fin m → ℤ)}

/-- Along an isomorphism `ψ : M ≅ Q'`, the trivial face of `M` is a face. -/
theorem isFaceOf_bot_of_addEquiv (ψ : M ≃+ C.monoid) : IsFaceOf ⊥ M where
  le := bot_le
  mem_of_add_mem a ha b hb hab := by
    have hab0 : (⟨a, ha⟩ : M) + ⟨b, hb⟩ = 0 := Subtype.ext (AddSubmonoid.mem_bot.1 hab)
    have hu : IsUnit (C.mono (ψ ⟨a, ha⟩)) := IsUnit.of_mul_eq_one (C.mono (ψ ⟨b, hb⟩))
      (by rw [← C.mono_add, ← map_add, hab0, map_zero, C.mono_zero])
    by_contra h
    exact C.not_isUnit _ (fun h0 => h (by
      rw [AddSubmonoid.mem_bot]
      exact congrArg Subtype.val (ψ.injective (h0.trans (map_zero ψ).symm)))) hu

/-- Along an isomorphism `ψ : M ≅ Q'`, the ideal `I_M` generated by the `e^{ψ(a)}`, `a ≠ 0`, is the ideal `I_{Q'}` of the chart. -/
theorem chartIdeal_bot_addEquiv (ψ : M ≃+ C.monoid) :
    Face.chartIdeal (fun a : M => C.mono (ψ a)) ⊥ =
      Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) := by
  rw [Face.chartIdeal_bot]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨⟨ψ a, fun h => ha (ψ.injective (h.trans (map_zero ψ).symm))⟩, rfl⟩
  · rintro ⟨⟨b, hb⟩, rfl⟩
    refine ⟨⟨ψ.symm b, fun h => hb ?_⟩, by simp⟩
    rw [← ψ.apply_symm_apply b, h, map_zero]

/-- **A log chart composed with a monoid isomorphism is a face chart along the trivial face.** Let `C` be a log chart of the Noetherian local ring `R` for `P` with monoid `Q'`, and `ψ : M ≅ Q'` an isomorphism from a toric monoid `M ⊆ ℤ^m`. Then `a ↦ e^{ψ(a)}` is a face chart of `R` for `P` along the trivial face of `M`. The rank `m` equals the rank of `Q'` (`rank_eq_of_addEquiv`), the ideal `I_M` is `I_{Q'}`, so `R / I_M` is regular of dimension `c`, and interior elements correspond under `ψ`. -/
theorem isFaceChart_bot_of_addEquiv [IsNoetherianRing R] (hM : IsToricMonoid M)
    (ψ : M ≃+ C.monoid) : IsFaceChart (fun a : M => C.mono (ψ a)) ⊥ P where
  isFaceOf := C.isFaceOf_bot_of_addEquiv ψ
  map_zero := by
    rw [map_zero, C.mono_zero]
  map_add a b := by
    rw [map_add, C.mono_add]
  isUnit_iff a := by
    rw [AddSubmonoid.mem_bot]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      exact C.not_isUnit _ (fun h' => h0 (congrArg Subtype.val
        (ψ.injective (h'.trans (map_zero ψ).symm)))) h
    · have ha : a = 0 := Subtype.ext h
      change IsUnit (C.mono (ψ a))
      rw [ha, map_zero, C.mono_zero]
      exact isUnit_one
  mem_nonZeroDivisors a := C.mono_mem _
  isRegular := by
    rw [C.chartIdeal_bot_addEquiv ψ]
    exact C.isRegularLocalRing_quotient_boundaryIdeal
  dim_eq := by
    refine ⟨C.dim, by rw [C.chartIdeal_bot_addEquiv ψ]; exact C.ringKrullDim_quotient, ?_⟩
    rw [Face.quotRank_bot hM (C.isFaceOf_bot_of_addEquiv ψ),
      rank_eq_of_addEquiv C.isToric.closure_eq_top hM.closure_eq_top ψ]
    exact C.ringKrullDim_eq
  radical_eq := by
    obtain ⟨b₀, h₀, hP⟩ := C.radical_eq
    have hψ : ψ (ψ.symm ⟨b₀, h₀.1⟩) = ⟨b₀, h₀.1⟩ := ψ.apply_symm_apply _
    refine ⟨ψ.symm ⟨b₀, h₀.1⟩, ?_, ?_⟩
    · have hint : IsInteriorElement M (ψ.symm ⟨b₀, h₀.1⟩) :=
        isInteriorElement_of_addEquiv ψ (by rw [hψ]; exact h₀)
      refine ⟨Face.proj_mem_quotMonoid (ψ.symm ⟨b₀, h₀.1⟩).2, fun c hc => ?_⟩
      obtain ⟨c', hc', rfl⟩ := AddSubmonoid.mem_map.1 hc
      obtain ⟨n, hn⟩ := hint.2 c' hc'
      have hmem := Face.proj_mem_quotMonoid (F := (⊥ : AddSubmonoid (Fin m → ℤ))) hn
      rw [map_sub, map_nsmul] at hmem
      exact ⟨n, hmem⟩
    · rw [hψ, hP]

end LogChart

end Singularity
