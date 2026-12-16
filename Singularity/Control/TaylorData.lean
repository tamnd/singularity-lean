/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Control.Lifting
import Singularity.Control.TaylorCoeff

/-!
# Taylor data

The proof of Proposition 9.3.5(1) of Volume 10 of the handbook spreads the data of a log Taylor map from a local ring to a neighbourhood. On the ring of sections of an affine open, and at the local rings of its other points, the monomials `e^a`, the parameters `y_l` and the lifts `b_m` of a `p`-basis no longer form a log chart, but the lifting property of Theorem 9.1.4, Step 3, still makes sense for them, and it is all that the comparison of Taylor coefficient ideals uses. This file sets up these data and proves the comparison for them.

A `TaylorData R` is a submonoid `Q` of `ℤ^r` that generates `ℤ^r` with a multiplicative map `e : Q → R`, elements `y_1, …, y_c` and elements `b_1, …, b_s` of `R`. A Taylor map for them is a ring map `τ : R → R[[X, Y, Z]]` with constant term the identity, `τ(e^a) = e^a ∏ (1 + X_i)^(a_i)`, `τ(y_l) = y_l + Y_l` and `τ(b_m) = b_m + Z_m`. A log chart with lifts of a `p`-basis gives Taylor data (`LogChart.toTaylorData`), its lifting property is the lifting property of these data, and its log Taylor maps are their Taylor maps.

## Main definitions

* `oneUnits σ R`: the units of `R[[σ]]` with constant coefficient `1`.
* `TaylorData R`: the data `Q`, `e`, `y` and `b` on a ring `R`.
* `TaylorData.IsTaylorMap D τ`: `τ` is a Taylor map for the data `D`.
* `TaylorData.HasLifting p D`: the lifting property of `R` for the data `D`.
* `TaylorData.map D φ`: the image of the data `D` under a ring map `φ`.
* `LogChart.toTaylorData C b`: the data of a log chart `C` and lifts `b` of a `p`-basis.

## Main results

* `exists_eq_prod_zpow`: a multiplicative map from a monoid `Q` that generates `ℤ^r` to a commutative group is `a ↦ ∏ w_i^(a_i)`.
* `exists_oneUnits_of_eq_unit_mul`: the first step of the proof of Lemma 9.3.6. If `ψ : R → R[[M]]` has constant term the identity and every `m(a)` of a multiplicative family is a unit times an element `g` with `ψ(g) = g V`, `V` a unit of constant coefficient `1`, then `ψ(m(a)) = m(a) W_a` with `W` multiplicative.
* `TaylorData.existsUnique_isTaylorMap`: Theorem 9.1.4, Step 4, for Taylor data with the lifting property.
* `TaylorData.ext_of_hasLifting`: the uniqueness half of the lifting property for maps to power series.
* `TaylorData.exists_subst_eq`: the substitution `σ` with `ψ = σ ∘ τ` in the proof of Lemma 9.1.6(1) and Lemma 9.3.6.
* `TaylorData.coeff_mem_map_taylorCoeffIdeal`: the core of Lemma 9.3.6 and Proposition 9.3.3 for Taylor data.
* `TaylorData.taylorCoeffIdeal_le`: Lemma 9.3.6 for `φ = id`. A ring map `ψ : R → R[[M]]` with constant term the identity that sends every `e^a` to `e^a` times a multiplicative unit up to units of `R` has `Tc_ψ(J) ⊆ Tc_τ(J)`.
* `taylorCoeffIdeal_map_of_comp`: `Tc_{τ'}(g(J) R') = g(Tc_τ(J)) R'` when `τ' ∘ g` is `τ` followed by `g` on coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

universe u

namespace Singularity

/-- Every element of `ℤ^r` is a difference of two elements of a submonoid `Q` that generates `ℤ^r` as a group. -/
theorem exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x : Fin r → ℤ) :
    ∃ q₁ q₂ : Q, x = q₁ - q₂ := by
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {x | ∃ q₁ q₂ : Q, x = q₁ - q₂}
      add_mem' := by
        rintro _ _ ⟨q₁, q₂, rfl⟩ ⟨q₃, q₄, rfl⟩
        exact ⟨q₁ + q₃, q₂ + q₄, by push_cast; abel⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨q₁, q₂, rfl⟩
        exact ⟨q₂, q₁, by abel⟩ }
  have hle : AddSubgroup.closure (Q : Set (Fin r → ℤ)) ≤ H :=
    (AddSubgroup.closure_le H).mpr fun q hq => ⟨⟨q, hq⟩, 0, by simp⟩
  rw [hQ] at hle
  exact hle (AddSubgroup.mem_top x)

/-- A multiplicative map `W` from a submonoid `Q` that generates `ℤ^r` to a commutative group is `a ↦ ∏ w_i^(a_i)` for some `w_1, …, w_r`. -/
theorem exists_eq_prod_zpow {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) {G : Type*} [CommGroup G]
    (W : Q → G)
    (h0 : W 0 = 1) (hadd : ∀ a a', W (a + a') = W a * W a') :
    ∃ w : Fin r → G, ∀ a : Q, W a = ∏ i, w i ^ ((a : Fin r → ℤ) i) := by
  choose q₁ q₂ hq using exists_sub_eq_of_closure_eq_top hQ
  let F : (Fin r → ℤ) → G := fun x => W (q₁ x) / W (q₂ x)
  have hF : ∀ (x : Fin r → ℤ) (a b : Q), x = a - b → F x = W a / W b := by
    intro x a b hx
    rw [div_eq_div_iff_mul_eq_mul, ← hadd, ← hadd]
    congr 1
    apply Subtype.ext
    push_cast
    have := (hq x).symm.trans hx
    linear_combination this
  let Fh : (Fin r → ℤ) →+ Additive G :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (F x)) fun x y => by
      rw [← ofMul_mul, hF (x + y) (q₁ x + q₁ y) (q₂ x + q₂ y)
        (by push_cast; linear_combination hq x + hq y), hadd, hadd, hF x (q₁ x) (q₂ x) (hq x),
        hF y (q₁ y) (q₂ y) (hq y)]
      congr 1
      rw [mul_div_mul_comm]
  refine ⟨fun i => F (Pi.single i 1), fun a => ?_⟩
  have ha : (a : Fin r → ℤ) = ∑ i, (a : Fin r → ℤ) i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : W a = Additive.toMul (Fh a) := by
    show W a = F a
    rw [hF a a 0 (by simp), h0, div_one]
  rw [h1]
  conv_lhs => rw [ha]
  rw [map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, toMul_zsmul]
  rfl

/-- `C r` cancels in `R[[N]]` when `r` is a nonzerodivisor of `R`. -/
theorem C_mul_cancel {σ T : Type*} [CommRing T] {r : T} (hr : r ∈ nonZeroDivisors T)
    {f g : MvPowerSeries σ T} (h : MvPowerSeries.C r * f = MvPowerSeries.C r * g) : f = g := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_C_mul, coeff_C_mul] at this
  exact (mul_cancel_left_mem_nonZeroDivisors hr).mp this

/-- The units of `R'[[N']]` with constant coefficient `1`. -/
noncomputable abbrev oneUnits (σ R' : Type*) [CommRing R'] : Subgroup (MvPowerSeries σ R')ˣ :=
  (Units.map (constantCoeff (σ := σ) (R := R') : MvPowerSeries σ R' →* R')).ker

/-- `∏ (1 + X_(f i))^(a_i)` has constant coefficient `1`. -/
theorem monoUnit_mem_oneUnits {σ R : Type*} [CommRing R] {r : ℕ} (f : Fin r → σ) (a : Fin r → ℤ) :
    monoUnit (R := R) f a ∈ oneUnits σ R :=
  MonoidHom.mem_ker.mpr (Units.ext (by
    rw [Units.coe_map, Units.val_one]
    exact constantCoeff_monoUnit f a))

/-- The first step of the proof of Lemma 9.3.6. Let `ψ : R → R[[M]]` be a ring map with constant term the identity and `m : Q → R` a multiplicative family. If every `m(a)` is `v g` with `v` a unit, `g` a nonzerodivisor and `ψ(g) = g V` for a unit `V` of constant coefficient `1`, then `ψ(m(a)) = m(a) W_a` with `W_a` a unit of constant coefficient `1`, and `W` is multiplicative. -/
theorem exists_oneUnits_of_eq_unit_mul {R : Type*} [CommRing R] {M : Type*}
    (ψ : R →+* MvPowerSeries M R) (hψ : ∀ x, constantCoeff (ψ x) = x) {Q : Type*} [AddMonoid Q]
    (m : Q → R) (hm0 : m 0 = 1) (hmadd : ∀ a a', m (a + a') = m a * m a')
    (hm : ∀ a, ∃ (v : Rˣ) (g : R), g ∈ nonZeroDivisors R ∧ m a = v * g ∧
      ∃ V : oneUnits M R, ψ g = MvPowerSeries.C g *
        (((V : oneUnits M R) : (MvPowerSeries M R)ˣ) : MvPowerSeries M R)) :
    ∃ W : Q → oneUnits M R,
      (∀ a, ψ (m a) = MvPowerSeries.C (m a) *
        (((W a : oneUnits M R) : (MvPowerSeries M R)ˣ) : MvPowerSeries M R)) ∧
        W 0 = 1 ∧ ∀ a a', W (a + a') = W a * W a' := by
  have key : ∀ a, m a ∈ nonZeroDivisors R ∧ ∃ W : oneUnits M R,
      ψ (m a) = MvPowerSeries.C (m a) *
        (((W : oneUnits M R) : (MvPowerSeries M R)ˣ) : MvPowerSeries M R) := by
    intro a
    obtain ⟨v, g, hg, hvg, V, hV⟩ := hm a
    refine ⟨hvg ▸ mul_mem_nonZeroDivisors.mpr ⟨v.isUnit.mem_nonZeroDivisors, hg⟩, ?_⟩
    have hV1 : constantCoeff (((V : oneUnits M R) : (MvPowerSeries M R)ˣ) :
        MvPowerSeries M R) = 1 := by
      have := congrArg Units.val (MonoidHom.mem_ker.mp V.2)
      simpa using this
    let W : (MvPowerSeries M R)ˣ :=
      Units.map ψ.toMonoidHom v *
        Units.map (MvPowerSeries.C (σ := M) (R := R)).toMonoidHom v⁻¹ *
        ((V : oneUnits M R) : (MvPowerSeries M R)ˣ)
    have hW : W ∈ oneUnits M R := by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      simp only [W, map_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
        RingHom.toMonoidHom_eq_coe, Units.val_one]
      rw [hV1, mul_one, hψ, constantCoeff_C, Units.mul_inv]
    refine ⟨⟨W, hW⟩, ?_⟩
    simp only [W, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
    rw [hvg, map_mul, hV, map_mul]
    have hC : MvPowerSeries.C (σ := M) (v : R) * MvPowerSeries.C ((v⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination (-ψ v * MvPowerSeries.C g *
      (((V : oneUnits M R) : (MvPowerSeries M R)ˣ) : MvPowerSeries M R)) * hC
  choose hnzd W hW using key
  have hmul : ∀ a a', W (a + a') = W a * W a' := by
    intro a a'
    apply Subtype.ext
    apply Units.ext
    apply C_mul_cancel (hnzd (a + a'))
    rw [← hW, hmadd, map_mul, map_mul, hW, hW, Subgroup.coe_mul, Units.val_mul]
    ring
  refine ⟨W, hW, ?_, hmul⟩
  apply Subtype.ext
  apply Units.ext
  have h := hW 0
  rw [hm0, map_one, map_one, one_mul] at h
  exact h.symm

/-- The data of a log Taylor map away from a log chart (Volume 10, Theorem 9.1.4 and Proposition 9.3.5(1) of the handbook): a submonoid `Q` of `ℤ^r` that generates `ℤ^r` as a group, a multiplicative map `e : Q → R`, elements `y_1, …, y_c` and elements `b_1, …, b_s` of `R`. -/
structure TaylorData (R : Type*) [CommRing R] where
  /-- The rank `r` of the monoid. -/
  rank : ℕ
  /-- The monoid `Q`. -/
  monoid : AddSubmonoid (Fin rank → ℤ)
  closure_eq_top : AddSubgroup.closure (monoid : Set (Fin rank → ℤ)) = ⊤
  /-- The monomial `e^a`. -/
  mono : monoid → R
  mono_zero : mono 0 = 1
  mono_add : ∀ a b, mono (a + b) = mono a * mono b
  /-- The number `c` of parameters. -/
  dim : ℕ
  /-- The parameters `y_1, …, y_c`. -/
  param : Fin dim → R
  /-- The number `s` of lifts of a `p`-basis. -/
  size : ℕ
  /-- The lifts `b_1, …, b_s` of a `p`-basis. -/
  pBasis : Fin size → R

namespace TaylorData

section Ring

variable {R : Type*} [CommRing R] (D : TaylorData R)

/-- The variables `X_1, …, X_r`, `Y_1, …, Y_c` and `Z_1, …, Z_s` of a Taylor map for the data `D`. -/
abbrev Vars : Type := Fin D.rank ⊕ Fin D.dim ⊕ Fin D.size

/-- `τ : R → R[[X, Y, Z]]` is a Taylor map for the data `D`: the constant coefficient of `τ f` is `f`, `τ(e^a) = e^a ∏ (1 + X_i)^(a_i)` for `a ∈ Q`, `τ(y_l) = y_l + Y_l` and `τ(b_m) = b_m + Z_m`. -/
structure IsTaylorMap (τ : R →+* MvPowerSeries D.Vars R) : Prop where
  constantCoeff_eq : ∀ f, constantCoeff (τ f) = f
  map_mono : ∀ a : D.monoid, τ (D.mono a) = MvPowerSeries.C (D.mono a) *
    ((monoUnit Sum.inl (a : Fin D.rank → ℤ) : (MvPowerSeries D.Vars R)ˣ) : MvPowerSeries D.Vars R)
  map_param : ∀ l, τ (D.param l) = MvPowerSeries.C (D.param l) + X (Sum.inr (Sum.inl l))
  map_pBasis : ∀ m, τ (D.pBasis m) = MvPowerSeries.C (D.pBasis m) + X (Sum.inr (Sum.inr m))

/-- The image of the data `D` under a ring map `φ : R → R'`: the same monoid, with `φ(e^a)`, `φ(y_l)` and `φ(b_m)`. -/
def map {R' : Type*} [CommRing R'] (φ : R →+* R') : TaylorData R' where
  rank := D.rank
  monoid := D.monoid
  closure_eq_top := D.closure_eq_top
  mono a := φ (D.mono a)
  mono_zero := by simp only [D.mono_zero, map_one]
  mono_add a b := by simp only [D.mono_add, map_mul]
  dim := D.dim
  param l := φ (D.param l)
  size := D.size
  pBasis m := φ (D.pBasis m)

end Ring

variable {R : Type u} [CommRing R]

/-- The lifting property of the ring `R` for the data `D` (Theorem 9.1.4, Step 3). Let `S` be an `𝔽_p`-algebra, complete and separated for the `𝔫`-adic topology of an ideal `𝔫`, and `u : R → S/𝔫` a ring map. Let `e : Q → S` be multiplicative and `y_l`, `z_m` elements of `S` that reduce to `u(e^a)`, `u(y_l)` and `u(b_m)` modulo `𝔫`. Then there is exactly one ring map `ũ : R → S` that reduces to `u` modulo `𝔫` and sends `e^a`, `y_l` and `b_m` to `e a`, `y_l` and `z_m`. -/
def HasLifting (p : ℕ) (D : TaylorData R) : Prop :=
  ∀ (S : Type u) [CommRing S] (𝔫 : Ideal S), IsAdicComplete 𝔫 S → (p : S) = 0 →
  ∀ (u : R →+* S ⧸ 𝔫) (e : D.monoid → S) (y : Fin D.dim → S) (z : Fin D.size → S),
    e 0 = 1 → (∀ a a', e (a + a') = e a * e a') →
    (∀ a, Ideal.Quotient.mk 𝔫 (e a) = u (D.mono a)) →
    (∀ l, Ideal.Quotient.mk 𝔫 (y l) = u (D.param l)) →
    (∀ m, Ideal.Quotient.mk 𝔫 (z m) = u (D.pBasis m)) →
    ∃! v : R →+* S, (Ideal.Quotient.mk 𝔫).comp v = u ∧ (∀ a, v (D.mono a) = e a) ∧
      (∀ l, v (D.param l) = y l) ∧ ∀ m, v (D.pBasis m) = z m

variable {D : TaylorData R} {p : ℕ}

/-- Theorem 9.1.4, Step 4, for Taylor data: if `R` has the lifting property for the data `D`, there is exactly one Taylor map for `D`. -/
theorem existsUnique_isTaylorMap (hL : D.HasLifting p) (hp : (p : R) = 0) :
    ∃! τ : R →+* MvPowerSeries D.Vars R, D.IsTaylorMap τ := by
  have hS : (p : MvPowerSeries D.Vars R) = 0 := by
    rw [← map_natCast (MvPowerSeries.C (σ := D.Vars) (R := R)), hp, map_zero]
  obtain ⟨τ, ⟨hred, hmono, hparam, hpb⟩, huniq⟩ := hL _ (varIdeal _ R) isAdicComplete_varIdeal hS
    ((Ideal.Quotient.mk _).comp MvPowerSeries.C)
    (fun a => MvPowerSeries.C (D.mono a) * ((monoUnit Sum.inl (a : Fin D.rank → ℤ) :
        (MvPowerSeries D.Vars R)ˣ) : MvPowerSeries _ R))
    (fun l => MvPowerSeries.C (D.param l) + X (Sum.inr (Sum.inl l)))
    (fun m => MvPowerSeries.C (D.pBasis m) + X (Sum.inr (Sum.inr m)))
    (by simp [D.mono_zero, monoUnit_zero])
    (fun a a' => by
      simp only [D.mono_add, AddSubmonoid.coe_add, monoUnit_add, map_mul, Units.val_mul]
      ring)
    (fun a => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr
      (by rw [map_mul, constantCoeff_monoUnit, mul_one])))
    (fun l => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr
      (by rw [map_add, constantCoeff_X, add_zero])))
    (fun m => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr
      (by rw [map_add, constantCoeff_X, add_zero])))
  refine ⟨τ, ⟨fun f => ?_, hmono, hparam, hpb⟩, fun τ' h' => huniq τ' ⟨?_, h'.map_mono,
    h'.map_param, h'.map_pBasis⟩⟩
  · have := congrArg (fun φ => φ f) hred
    simp only [RingHom.comp_apply] at this
    have h := sub_mem_varIdeal_iff.mp (Ideal.Quotient.eq.mp this)
    rwa [constantCoeff_C] at h
  · refine RingHom.ext fun f => ?_
    simp only [RingHom.comp_apply]
    exact Ideal.Quotient.eq.mpr
      (sub_mem_varIdeal_iff.mpr (by rw [constantCoeff_C, h'.constantCoeff_eq]))

/-- The uniqueness half of the lifting property (Theorem 9.1.4, Step 3) for maps to power series. If `R` has the lifting property for the data `D` and characteristic `p`, two ring maps `R → T[[M]]` with the same constant terms that agree on the `e^a`, the `y_l` and the `b_m` are equal. -/
theorem ext_of_hasLifting (hL : D.HasLifting p) (hp : (p : R) = 0) {T : Type u} [CommRing T]
    {M : Type} [Finite M] {ψ₁ ψ₂ : R →+* MvPowerSeries M T}
    (h0 : ∀ x, constantCoeff (ψ₁ x) = constantCoeff (ψ₂ x))
    (hmono : ∀ a, ψ₁ (D.mono a) = ψ₂ (D.mono a)) (hparam : ∀ l, ψ₁ (D.param l) = ψ₂ (D.param l))
    (hpb : ∀ m, ψ₁ (D.pBasis m) = ψ₂ (D.pBasis m)) : ψ₁ = ψ₂ := by
  have hS : (p : MvPowerSeries M T) = 0 := by rw [← map_natCast ψ₂, hp, map_zero]
  have huniq := hL _ (varIdeal M T) isAdicComplete_varIdeal hS ((Ideal.Quotient.mk _).comp ψ₂)
    (fun a => ψ₂ (D.mono a)) (fun l => ψ₂ (D.param l)) (fun m => ψ₂ (D.pBasis m))
    (by simp [D.mono_zero]) (fun a a' => by simp [D.mono_add]) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  exact huniq.unique
    ⟨RingHom.ext fun x => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr (h0 x)), hmono, hparam,
      hpb⟩
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The substitution in the proof of Lemma 9.1.6(1) and Lemma 9.3.6, for Taylor data. Let `R` have characteristic `p` and the lifting property for the data `D`, and let `τ` be a Taylor map for `D`. Let `φ : R → T` be a ring map and `ψ : R → T[[M]]` a ring map with `ψ(f) ≡ φ(f)` modulo `(M)`, such that `ψ(e^a) = φ(e^a) W_a` with `W_a` a unit of constant coefficient `1` that is multiplicative in `a`. Then `ψ = σ ∘ τ` for the substitution `σ` that is `φ` on coefficients and sends `X_j` to a power series `a_j` with constant coefficient `0`. -/
theorem exists_subst_eq (hL : D.HasLifting p) (hp : (p : R) = 0)
    {τ : R →+* MvPowerSeries D.Vars R} (hτ : D.IsTaylorMap τ) {T : Type u} [CommRing T]
    {M : Type} [Finite M] (φ : R →+* T) (ψ : R →+* MvPowerSeries M T)
    (hψ : ∀ x, constantCoeff (ψ x) = φ x) (W : D.monoid → oneUnits M T)
    (hW : ∀ a, ψ (D.mono a) = MvPowerSeries.C (φ (D.mono a)) *
      (((W a : oneUnits M T) : (MvPowerSeries M T)ˣ) : MvPowerSeries M T))
    (hW0 : W 0 = 1) (hWadd : ∀ a a', W (a + a') = W a * W a') :
    ∃ a : D.Vars → MvPowerSeries M T, (∀ j, constantCoeff (a j) = 0) ∧
      ∀ f, ψ f = subst a (MvPowerSeries.map φ (τ f)) := by
  obtain ⟨w, hw⟩ := exists_eq_prod_zpow D.closure_eq_top W hW0 hWadd
  -- the substitution
  let a : D.Vars → MvPowerSeries M T :=
    Sum.elim (fun i => (((w i : oneUnits M T) :
        (MvPowerSeries M T)ˣ) : MvPowerSeries M T) - 1)
      (Sum.elim (fun l => ψ (D.param l) - MvPowerSeries.C (φ (D.param l)))
        (fun m => ψ (D.pBasis m) - MvPowerSeries.C (φ (D.pBasis m))))
  have hw1 : ∀ i, constantCoeff (((w i : oneUnits M T) :
      (MvPowerSeries M T)ˣ) :
      MvPowerSeries M T) = 1 := fun i => by
    have := congrArg Units.val (MonoidHom.mem_ker.mp (w i).2)
    simpa using this
  have ha0 : ∀ j, constantCoeff (a j) = 0 := by
    rintro (i | l | m)
    · simp [a, hw1]
    · simp [a, hψ]
    · simp [a, hψ]
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  let σ : MvPowerSeries D.Vars R →+* MvPowerSeries M T :=
    (substAlgHom (R := T) ha).toRingHom.comp (MvPowerSeries.map φ)
  have hσ : ∀ g, σ g = subst a (MvPowerSeries.map φ g) := fun g => by
    simp [σ, coe_substAlgHom]
  have hσC : ∀ r, σ (MvPowerSeries.C r) = MvPowerSeries.C (φ r) := fun r => by
    rw [hσ, map_C, subst_C]
  have hσX : ∀ j, σ (X j) = a j := fun j => by
    rw [hσ, map_X, subst_X ha]
  have hσ0 : ∀ g, constantCoeff g = 0 → constantCoeff (σ g) = 0 := fun g hg => by
    rw [hσ]
    exact constantCoeff_subst_eq_zero ha ha0 (by rw [constantCoeff_map, hg, map_zero])
  -- `σ ∘ τ = ψ` by the lifting property of `R`
  have hcomp : σ.comp τ = ψ := by
    refine ext_of_hasLifting hL hp (fun x => ?_) (fun c => ?_) (fun l => ?_) (fun m => ?_)
    · have h1 : τ x = MvPowerSeries.C x + (τ x - MvPowerSeries.C x) := by ring
      rw [hψ, RingHom.comp_apply, h1, map_add, hσC, map_add, hσ0 _ (by rw [map_sub,
        constantCoeff_C, hτ.constantCoeff_eq, sub_self]), add_zero, constantCoeff_C]
    · rw [RingHom.comp_apply, hτ.map_mono, map_mul, hσC, hW c, hw c]
      congr 1
      have hU : Units.map σ.toMonoidHom (monoUnit Sum.inl (c : Fin D.rank → ℤ)) =
          ∏ i, ((w i : oneUnits M T) :
            (MvPowerSeries M T)ˣ) ^ ((c : Fin D.rank → ℤ) i) := by
        simp only [monoUnit, map_prod, map_zpow]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        apply Units.ext
        simp [hσX, a]
      have := congrArg Units.val hU
      simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] at this
      rw [this]
      simp only [SubmonoidClass.coe_finsetProd, SubgroupClass.coe_zpow]
    · rw [RingHom.comp_apply, hτ.map_param, map_add, hσC, hσX]
      simp [a]
    · rw [RingHom.comp_apply, hτ.map_pBasis, map_add, hσC, hσX]
      simp [a]
  exact ⟨a, ha0, fun f => by rw [← hσ, ← hcomp, RingHom.comp_apply]⟩

/-- The core of Lemma 9.3.6 and of Proposition 9.3.3 for Taylor data. In the situation of `exists_subst_eq`, `ψ = σ ∘ τ` for a substitution `σ`, so every coefficient of `ψ(f)` with `f ∈ J` lies in `φ(Tc_τ(J)) T`. -/
theorem coeff_mem_map_taylorCoeffIdeal (hL : D.HasLifting p) (hp : (p : R) = 0)
    {τ : R →+* MvPowerSeries D.Vars R} (hτ : D.IsTaylorMap τ) {T : Type u} [CommRing T]
    {M : Type} [Finite M] (φ : R →+* T) (ψ : R →+* MvPowerSeries M T)
    (hψ : ∀ x, constantCoeff (ψ x) = φ x) (W : D.monoid → oneUnits M T)
    (hW : ∀ a, ψ (D.mono a) = MvPowerSeries.C (φ (D.mono a)) *
      (((W a : oneUnits M T) : (MvPowerSeries M T)ˣ) : MvPowerSeries M T))
    (hW0 : W 0 = 1) (hWadd : ∀ a a', W (a + a') = W a * W a') {J : Ideal R} {f : R}
    (hf : f ∈ J) (n : M →₀ ℕ) : coeff n (ψ f) ∈ (taylorCoeffIdeal τ J).map φ := by
  obtain ⟨a, ha0, h⟩ := exists_subst_eq hL hp hτ φ ψ hψ W hW hW0 hWadd
  rw [h, coeff_subst (hasSubst_of_constantCoeff_zero ha0)]
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun d => ?_
  rw [coeff_map, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨f, hf, d, rfl⟩))

/-- Lemma 9.3.6 for `φ = id`, for Taylor data. Let `R` have the lifting property for the data `D` and let `τ` be a Taylor map for `D`. Let `ψ : R → R[[M]]` be a ring map with constant term the identity such that every `e^a` is `v g` with `v` a unit, `g` a nonzerodivisor and `ψ(g) = g V` for a unit `V` of constant coefficient `1`. Then `Tc_ψ(J) ⊆ Tc_τ(J)` for every ideal `J` of `R`. -/
theorem taylorCoeffIdeal_le (hL : D.HasLifting p) (hp : (p : R) = 0)
    {τ : R →+* MvPowerSeries D.Vars R} (hτ : D.IsTaylorMap τ) {M : Type} [Finite M]
    (ψ : R →+* MvPowerSeries M R) (hψ : ∀ x, constantCoeff (ψ x) = x)
    (hm : ∀ a, ∃ (v : Rˣ) (g : R), g ∈ nonZeroDivisors R ∧ D.mono a = v * g ∧
      ∃ V : oneUnits M R, ψ g = MvPowerSeries.C g *
        (((V : oneUnits M R) : (MvPowerSeries M R)ˣ) : MvPowerSeries M R))
    (J : Ideal R) : taylorCoeffIdeal ψ J ≤ taylorCoeffIdeal τ J := by
  obtain ⟨W, hW, hW0, hWadd⟩ := exists_oneUnits_of_eq_unit_mul ψ hψ D.mono D.mono_zero
    D.mono_add hm
  show Ideal.span _ ≤ _
  rw [Ideal.span_le]
  rintro _ ⟨f, hf, n, rfl⟩
  have h := coeff_mem_map_taylorCoeffIdeal hL hp hτ (RingHom.id R) ψ hψ W hW hW0 hWadd hf n
  rwa [Ideal.map_id] at h

end TaylorData

/-- `Tc_{τ'}(g(J) R') = g(Tc_τ(J)) R'` for ring maps `τ : R → R[[σ]]`, `τ' : R' → R'[[σ]]` and `g : R → R'` such that `τ'(g(f))` is `τ(f)` with `g` applied to the coefficients. -/
theorem taylorCoeffIdeal_map_of_comp {R R' : Type*} [CommRing R] [CommRing R'] {σ : Type*}
    {τ : R →+* MvPowerSeries σ R} {τ' : R' →+* MvPowerSeries σ R'} (g : R →+* R')
    (h : ∀ f, τ' (g f) = MvPowerSeries.map g (τ f)) (J : Ideal R) :
    taylorCoeffIdeal τ' (J.map g) = (taylorCoeffIdeal τ J).map g := by
  rw [Ideal.map, taylorCoeffIdeal_eq_span_generators, taylorCoeffIdeal, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, n, rfl⟩
    exact ⟨_, ⟨f, hf, n, rfl⟩, by rw [h, coeff_map]⟩
  · rintro ⟨_, ⟨f, hf, n, rfl⟩, rfl⟩
    exact ⟨g f, ⟨f, hf, rfl⟩, n, by rw [h, coeff_map]⟩

section LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R}

/-- The Taylor data of a log chart `C` and elements `b_1, …, b_s`: the monoid and the monomials of `C`, its regular parameters `y_l` and the `b_m`. -/
def LogChart.toTaylorData (C : LogChart R P) {s : ℕ} (b : Fin s → R) : TaylorData R where
  rank := C.rank
  monoid := C.monoid
  closure_eq_top := C.isToric.closure_eq_top
  mono := C.mono
  mono_zero := C.mono_zero
  mono_add := C.mono_add
  dim := C.dim
  param := C.param
  size := s
  pBasis := b

variable {C : LogChart R P} {s : ℕ} {b : Fin s → R}

/-- A log Taylor map is a Taylor map for the Taylor data of the chart. -/
theorem IsLogTaylorMap.isTaylorMap {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R}
    (hτ : IsLogTaylorMap C b τ) : (C.toTaylorData b).IsTaylorMap τ :=
  ⟨hτ.constantCoeff_eq, hτ.map_mono_eq, hτ.map_param, hτ.map_pBasis⟩

end LogChart

end Singularity
