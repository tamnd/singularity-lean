/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CoefficientFieldSmooth
import Singularity.Algebra.Completion
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.GRingPermanence
import Singularity.Algebra.MonoidAlgebraCohenMacaulay
import Singularity.Algebra.MonoidAlgebraCompletion
import Singularity.Algebra.MonoidAlgebraFlat
import Singularity.Control.LogPBasis
import Singularity.Control.PositiveForm

/-!
# Step 1 of Theorem 9.1.4: a log regular local ring is flat over `𝔽_p[Q]`

Let `R` be a Noetherian local ring of characteristic `p` with a log chart `C`: monoid `Q ⊆ ℤ^r`, monomials `e^a` and parameters `y_1, …, y_c`. Step 1 of the proof of Theorem 9.1.4 of Volume 10 of the handbook shows that `R` is flat over `𝔽_p[Q]`, by the map `e^a ↦ e^a`.

The proof follows the book. Choose a coefficient field `κ → R̂` (`exists_algHom_residue_section_of_formallySmooth`; each field of characteristic `p` is formally smooth over `𝔽_p`, and each field of characteristic `0` over `ℤ`). Let `M = Q ⊕ ℕ^c`. The map `θ : κ[M] → R̂` with `e^(a, t) ↦ e^a y^t` sends the ideal `𝔫` of the monomials of positive degree onto the maximal ideal of `R̂`, for the grading `(a, t) ↦ ℓ(a) + Σ t_l` given by a form `ℓ` that is positive on `Q ∖ 0` (`exists_pos_dotProduct`). The monoid `M` embeds in `ℤ^(r + c)` and `dim R̂ = dim R = r + c`. So `R̂` is flat over `κ[M]` (`flat_of_map_degIdeal_eq`). Also `κ[M]` is flat over `𝔽_p[Q]` (`flat_prodInclAlgHom`). So `R̂` is flat over `𝔽_p[Q]`, and since `R̂` is faithfully flat over `R`, so is `R`.

## Main definitions

* `LogChart.monoMap p C`: the ring map `𝔽_p[Q] → R`, `e^a ↦ e^a`.
* `LogChart.extDeg`, `LogChart.extEmb`, `LogChart.extMono`: the grading of `Q ⊕ ℕ^c`, its embedding in `ℤ^(r + c)` and the monomials `e^a y^t`.

## Main results

* `LogChart.flat_monoMap`: **Theorem 9.1.4, Step 1**: `R` is flat over `𝔽_p[Q]`.
* `LogChart.isDomain`: the domain part of Theorem 6.3.5(1) in characteristic `p`: `R` is a domain. The completion of `R̂` is isomorphic to the completion of `κ[Q ⊕ ℕ^c]` at its monomial ideal, which is a domain.
* `LogChart.flat_monoMap_and_isDomain_and_isIntegrallyClosed`: moreover `R` is integrally closed if `κ[Q ⊕ ℕ^c]` is, for every field `κ`, and Cohen-Macaulay if the localization of `κ[Q ⊕ ℕ^c]` at its monomial ideal is, for every field `κ` of characteristic `p`. The completion of `κ[Q ⊕ ℕ^c]` is then normal, and normality descends from `R̂^` to `R̂` to `R`. The file `Singularity/Control/ToricMonoidNormal.lean` supplies the hypothesis (`LogChart.isIntegrallyClosed`).
* `LogChart.exists_extMap_of_charZero`, `LogChart.isDomain_and_isIntegrallyClosed_and_isCohenMacaulay_of_charZero`: the same when the residue field of `R` has characteristic `0`, with a coefficient field over `ℤ` (`formallySmooth_int_of_field`). `R` is a domain, integrally closed if `κ[Q ⊕ ℕ^c]` is for every field `κ`, and Cohen-Macaulay if the localization of `κ[Q ⊕ ℕ^c]` at its monomial ideal is, for every field `κ` of characteristic `0`.
* `LogChart.flat_coordMap_comp_C`: the same, for the map `𝔽_p[Q] → A → R` of `LogChart.coordMap`.
-/

open IsLocalRing AddMonoidAlgebra

universe u

namespace Singularity

/-- If the residue field of a Noetherian local ring `R` has characteristic `0`, so does the residue field of its completion `R̂`. Each positive integer `n` is a unit of `R`, hence of `R̂`. -/
theorem charZero_residueField_adicCompletion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CharZero (ResidueField R)] :
    CharZero (ResidueField (AdicCompletion (maximalIdeal R) R)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  have hu : IsUnit (n : R) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    exact Nat.cast_ne_zero.mpr h0
  have := (residue_ne_zero_iff_isUnit _).mpr
    (hu.map (algebraMap R (AdicCompletion (maximalIdeal R) R)))
  rw [map_natCast, map_natCast] at this
  exact this hn

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- The monoid `Q ⊕ ℕ^c` of Step 1 of Theorem 9.1.4. -/
abbrev ExtMonoid : Type := C.monoid × (Fin C.dim → ℕ)

/-- A form `ℓ` positive on `Q ∖ 0` is nonnegative on `Q`. -/
theorem dotProduct_nonneg {ℓ : Fin C.rank → ℤ} (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (a : C.monoid) : 0 ≤ ℓ ⬝ᵥ (a : Fin C.rank → ℤ) := by
  by_cases h : (a : Fin C.rank → ℤ) = 0
  · simp [h]
  · exact (hℓ a a.2 h).le

/-- The grading `(a, t) ↦ ℓ(a) + Σ t_l` of `Q ⊕ ℕ^c`, for a form `ℓ` positive on `Q ∖ 0`. -/
def extDeg {ℓ : Fin C.rank → ℤ} (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) : C.ExtMonoid →+ ℕ where
  toFun x := (ℓ ⬝ᵥ (x.1 : Fin C.rank → ℤ)).toNat + ∑ l, x.2 l
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add, dotProduct_add, Pi.add_apply,
      Finset.sum_add_distrib]
    rw [Int.toNat_add (C.dotProduct_nonneg hℓ _) (C.dotProduct_nonneg hℓ _)]
    ring

/-- The degree of `(a, t)` is `ℓ(a) + Σ t_l`. -/
theorem extDeg_apply {ℓ : Fin C.rank → ℤ} (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (x : C.ExtMonoid) : C.extDeg hℓ x = (ℓ ⬝ᵥ (x.1 : Fin C.rank → ℤ)).toNat + ∑ l, x.2 l :=
  rfl

/-- The grading of `Q ⊕ ℕ^c` vanishes only at `0`. -/
theorem eq_zero_of_extDeg_eq_zero {ℓ : Fin C.rank → ℤ} (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (x : C.ExtMonoid) (h : C.extDeg hℓ x = 0) : x = 0 := by
  obtain ⟨a, t⟩ := x
  rw [extDeg_apply, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff] at h
  refine Prod.ext ?_ (funext fun l => h.2 l (Finset.mem_univ l))
  by_contra ha
  have := hℓ a a.2 fun h0 => ha (Subtype.ext h0)
  have h1 := h.1
  simp only at h1
  omega

/-- The embedding `(a, t) ↦ (a, t)` of `Q ⊕ ℕ^c` in `ℤ^(r + c)`. -/
def extEmb : C.ExtMonoid →+ (Fin C.rank ⊕ Fin C.dim → ℤ) where
  toFun x := Sum.elim (x.1 : Fin C.rank → ℤ) fun l => (x.2 l : ℤ)
  map_zero' := by
    ext (i | l) <;> simp
  map_add' x y := by
    ext (i | l) <;> simp

/-- The embedding of `Q ⊕ ℕ^c` in `ℤ^(r + c)` is injective. -/
theorem extEmb_injective : Function.Injective C.extEmb := fun x y h => by
  refine Prod.ext (Subtype.ext (funext fun i => congr_fun h (Sum.inl i))) (funext fun l => ?_)
  have := congr_fun h (Sum.inr l)
  simpa [extEmb] using this

/-- The monoid of a log chart is finitely generated. -/
instance addMonoidFG : AddMonoid.FG C.monoid :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr C.isToric.fg

/-- The monomials `e^a y^t` of `R`, for `(a, t) ∈ Q ⊕ ℕ^c`. -/
def extMono : Multiplicative C.ExtMonoid →* R where
  toFun x := C.mono x.toAdd.1 * ∏ l, C.param l ^ x.toAdd.2 l
  map_one' := by simp [C.mono_zero]
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, C.mono_add, Pi.add_apply, pow_add,
      Finset.prod_mul_distrib]
    ring

/-- The monomial of `(a, t)` is `e^a y^t`. -/
theorem extMono_apply (x : Multiplicative C.ExtMonoid) :
    C.extMono x = C.mono x.toAdd.1 * ∏ l, C.param l ^ x.toAdd.2 l :=
  rfl

/-- The monomial `e^a y^t` lies in the maximal ideal for `(a, t) ≠ 0`. -/
theorem extMono_mem_maximalIdeal (m : C.ExtMonoid) (hm : m ≠ 0) :
    C.extMono (Multiplicative.ofAdd m) ∈ maximalIdeal R := by
  classical
  obtain ⟨a, t⟩ := m
  rw [extMono_apply, toAdd_ofAdd]
  by_cases ha : a = 0
  · subst ha
    have ht : t ≠ 0 := fun h => hm (by rw [h]; rfl)
    obtain ⟨l, hl⟩ := Function.ne_iff.mp ht
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (C.param_mem_maximalIdeal l) _ (Nat.pos_of_ne_zero hl))
  · exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr (C.not_isUnit a ha))

variable (p : ℕ)

/-- The ring map `𝔽_p[Q] → R`, `e^a ↦ e^a`. -/
noncomputable def monoMap [CharP R p] : AddMonoidAlgebra (ZMod p) C.monoid →+* R :=
  liftNCRingHom (ZMod.castHom dvd_rfl R) C.monoHom fun _ _ => Commute.all _ _

/-- **The map `θ : κ[Q ⊕ ℕ^c] → R̂` of Step 1 of Theorem 9.1.4.** Let `R` be a Noetherian local ring with a log chart `C`, and `ℓ` a form positive on `Q ∖ 0`. For a coefficient field `τ : κ → R̂` of the completion, a section of the residue map, the map `θ : κ[Q ⊕ ℕ^c] → R̂`, `e^(a, t) ↦ e^a y^t`, sends `e^(a, 0)` to `e^a`, maps the ideal of the monomials of positive degree onto the maximal ideal of `R̂`, is onto the residue field, and `r + c ≤ dim R̂`. These are the hypotheses of `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`. -/
theorem exists_extMap_of_section [IsNoetherianRing R] {ℓ : Fin C.rank → ℤ}
    (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (τ : ResidueField (AdicCompletion (maximalIdeal R) R) →+* AdicCompletion (maximalIdeal R) R)
    (hτ : ∀ a, residue (AdicCompletion (maximalIdeal R) R) (τ a) = a) :
    ∃ θ : AddMonoidAlgebra (ResidueField (AdicCompletion (maximalIdeal R) R)) C.ExtMonoid →+*
        AdicCompletion (maximalIdeal R) R,
      (∀ a : C.monoid, θ (single (a, 0) 1) =
        algebraMap R (AdicCompletion (maximalIdeal R) R) (C.mono a)) ∧
      (Singularity.Algebra.degIdeal (C.extDeg hℓ) 1).map θ =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ∧
      (∀ t, ∃ x, t - θ x ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R)) ∧
      (Fintype.card (Fin C.rank ⊕ Fin C.dim) : WithBot ℕ∞) ≤
        ringKrullDim (AdicCompletion (maximalIdeal R) R) := by
  classical
  set Rh := AdicCompletion (maximalIdeal R) R
  let ι := algebraMap R Rh
  have hmax : maximalIdeal Rh = (maximalIdeal R).map ι := AdicCompletion.maximalIdeal_eq_map
  let K := ResidueField Rh
  let θ : AddMonoidAlgebra K C.ExtMonoid →+* Rh :=
    liftNCRingHom τ (ι.toMonoidHom.comp C.extMono) fun _ _ => Commute.all _ _
  have hθ (m : C.ExtMonoid) (c : K) :
      θ (single m c) = τ c * ι (C.extMono (Multiplicative.ofAdd m)) := by
    simp [θ, liftNCRingHom, liftNC_single]
  set deg := C.extDeg hℓ
  have hdeg1 (m : C.ExtMonoid) (hm : m ≠ 0) : 1 ≤ deg m :=
    Nat.one_le_iff_ne_zero.mpr fun h => hm (C.eq_zero_of_extDeg_eq_zero hℓ m h)
  have hmap : (Singularity.Algebra.degIdeal (k := K) deg 1).map θ = maximalIdeal Rh := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, ← sum_coeff_single x, Finsupp.sum, map_sum]
      refine Ideal.sum_mem _ fun m hm => ?_
      rw [hθ, hmax]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (C.extMono_mem_maximalIdeal m ?_))
      rintro rfl
      have := hx 0 hm
      rw [map_zero] at this
      omega
    · rw [hmax, Ideal.map_le_iff_le_comap]
      refine (le_of_eq C.maximalIdeal_eq).trans ?_
      rw [sup_le_iff, Ideal.span_le, Ideal.span_le]
      constructor
      · rintro _ ⟨a, rfl⟩
        have hm : ((a : C.monoid), (0 : Fin C.dim → ℕ)) ≠ 0 := fun h =>
          a.2 (congrArg Prod.fst h)
        have : ι (C.mono a) = θ (single ((a : C.monoid), (0 : Fin C.dim → ℕ)) 1) := by
          rw [hθ, map_one, one_mul, extMono_apply]
          simp
        rw [SetLike.mem_coe, Ideal.mem_comap, this]
        exact Ideal.mem_map_of_mem _ (Singularity.Algebra.single_mem_degIdeal deg (hdeg1 _ hm) _)
      · rintro _ ⟨l, rfl⟩
        have hm : ((0 : C.monoid), (Pi.single l 1 : Fin C.dim → ℕ)) ≠ 0 := fun h => by
          have := congr_fun (congrArg Prod.snd h) l
          simp at this
        have : ι (C.param l) = θ (single ((0 : C.monoid), (Pi.single l 1 : Fin C.dim → ℕ)) 1) := by
          rw [hθ, map_one, one_mul, extMono_apply]
          simp [C.mono_zero, Pi.single_apply]
        rw [SetLike.mem_coe, Ideal.mem_comap, this]
        exact Ideal.mem_map_of_mem _ (Singularity.Algebra.single_mem_degIdeal deg (hdeg1 _ hm) _)
  have hres (t : Rh) : ∃ x, t - θ x ∈ maximalIdeal Rh := by
    refine ⟨single 0 (residue Rh t), ?_⟩
    rw [hθ, ← residue_eq_zero_iff, map_sub, map_mul, hτ]
    simp [extMono_apply, C.mono_zero]
  have hdim : (Fintype.card (Fin C.rank ⊕ Fin C.dim) : WithBot ℕ∞) ≤ ringKrullDim Rh := by
    rw [Singularity.Algebra.ringKrullDim_adicCompletion R, ← C.ringKrullDim_eq]
    simp [Fintype.card_sum, add_comm]
  refine ⟨θ, fun a => ?_, hmap, hres, hdim⟩
  rw [hθ, map_one, one_mul, extMono_apply]
  simp [ι]
  rfl

/-- **The map `θ : κ[Q ⊕ ℕ^c] → R̂` of Step 1 of Theorem 9.1.4** in characteristic `p`: `exists_extMap_of_section` with a coefficient field `κ → R̂`, which exists because `κ` is formally smooth over `𝔽_p` (`formallySmooth_zmod_of_field`). -/
theorem exists_extMap [Fact p.Prime] [CharP R p] [IsNoetherianRing R] {ℓ : Fin C.rank → ℤ}
    (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) :
    ∃ θ : AddMonoidAlgebra (ResidueField (AdicCompletion (maximalIdeal R) R)) C.ExtMonoid →+*
        AdicCompletion (maximalIdeal R) R,
      (∀ a : C.monoid, θ (single (a, 0) 1) =
        algebraMap R (AdicCompletion (maximalIdeal R) R) (C.mono a)) ∧
      (Singularity.Algebra.degIdeal (C.extDeg hℓ) 1).map θ =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ∧
      (∀ t, ∃ x, t - θ x ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R)) ∧
      (Fintype.card (Fin C.rank ⊕ Fin C.dim) : WithBot ℕ∞) ≤
        ringKrullDim (AdicCompletion (maximalIdeal R) R) := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have := Singularity.Algebra.formallySmooth_zmod_of_field p
    (ResidueField (AdicCompletion (maximalIdeal R) R))
  obtain ⟨τ, hτ⟩ := Singularity.Algebra.exists_algHom_residue_section_of_formallySmooth
    (k := ZMod p) (R := AdicCompletion (maximalIdeal R) R)
  exact C.exists_extMap_of_section hℓ τ.toRingHom hτ

/-- **The map `θ : κ[Q ⊕ ℕ^c] → R̂` of Step 1 of Theorem 9.1.4** when the residue field of `R` has characteristic `0`: `exists_extMap_of_section` with a coefficient field `κ → R̂`, which exists because `κ` is formally smooth over `ℤ` (`formallySmooth_int_of_field`). -/
theorem exists_extMap_of_charZero [IsNoetherianRing R] [CharZero (ResidueField R)]
    {ℓ : Fin C.rank → ℤ} (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) :
    ∃ θ : AddMonoidAlgebra (ResidueField (AdicCompletion (maximalIdeal R) R)) C.ExtMonoid →+*
        AdicCompletion (maximalIdeal R) R,
      (∀ a : C.monoid, θ (single (a, 0) 1) =
        algebraMap R (AdicCompletion (maximalIdeal R) R) (C.mono a)) ∧
      (Singularity.Algebra.degIdeal (C.extDeg hℓ) 1).map θ =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ∧
      (∀ t, ∃ x, t - θ x ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R)) ∧
      (Fintype.card (Fin C.rank ⊕ Fin C.dim) : WithBot ℕ∞) ≤
        ringKrullDim (AdicCompletion (maximalIdeal R) R) := by
  have := charZero_residueField_adicCompletion R
  have := Singularity.Algebra.formallySmooth_int_of_field
    (ResidueField (AdicCompletion (maximalIdeal R) R))
  obtain ⟨τ, hτ⟩ := Singularity.Algebra.exists_algHom_residue_section_of_formallySmooth
    (k := ℤ) (R := AdicCompletion (maximalIdeal R) R)
  exact C.exists_extMap_of_section hℓ τ.toRingHom hτ

/-- **Theorem 9.1.4, Step 1, and Theorem 6.3.5(1)** (Volume 10 of the handbook). Let `R` be a Noetherian local ring of characteristic `p` with a log chart `C`. Then `R` is flat over `𝔽_p[Q]` by `e^a ↦ e^a`, and `R` is a domain, integrally closed if `κ[Q ⊕ ℕ^c]` is for every field `κ`. The completion `R̂` is flat over `κ[Q ⊕ ℕ^c]` for a coefficient field `κ`, which is flat over `𝔽_p[Q]`, and `R̂` is faithfully flat over `R`. The completion of `R̂` is isomorphic to the completion of `κ[Q ⊕ ℕ^c]` at its monomial ideal, a domain, normal if `κ[Q ⊕ ℕ^c]` is (`flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`), and both properties descend along `R → R̂ → R̂^` (`isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion`). Finally `R` is Cohen-Macaulay if `κ[Q ⊕ ℕ^c]` localized at its monomial ideal is, for every field `κ` of characteristic `p`: the property passes to `R̂` along the flat map from the localization (`isCohenMacaulayLocalRing_of_map_degIdeal_eq`) and descends to `R` (`IsCohenMacaulayLocalRing.of_flat`). -/
theorem flat_monoMap_and_isDomain_and_isIntegrallyClosed [Fact p.Prime] [CharP R p]
    [IsNoetherianRing R] : (C.monoMap p).Flat ∧ IsDomain R ∧
      ((∀ (K : Type u) [Field K], IsIntegrallyClosed (AddMonoidAlgebra K C.ExtMonoid)) →
        IsIntegrallyClosed R) ∧
      ((∀ (K : Type u) [Field K] [CharP K p] (deg : C.ExtMonoid →+ ℕ),
          (∀ m, deg m = 0 → m = 0) → ∀ [(Singularity.Algebra.degIdeal (k := K) deg 1).IsMaximal],
          Singularity.Algebra.IsCohenMacaulayLocalRing
            (Localization.AtPrime (Singularity.Algebra.degIdeal (k := K) deg 1))) →
        Singularity.Algebra.IsCohenMacaulayLocalRing R) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := C.exists_pos_dotProduct
  obtain ⟨θ, hθ, hmap, hres, hdim⟩ := C.exists_extMap p hℓ
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  set Rh := AdicCompletion (maximalIdeal R) R
  let ι := algebraMap R Rh
  have hmax : maximalIdeal Rh = (maximalIdeal R).map ι := AdicCompletion.maximalIdeal_eq_map
  let K := ResidueField Rh
  set deg := C.extDeg hℓ
  obtain ⟨hθflat, hdom, hnorm⟩ :=
    Singularity.Algebra.flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq deg
      (C.eq_zero_of_extDeg_eq_zero hℓ) C.extEmb C.extEmb_injective θ hmap hres hdim
  have := Singularity.Algebra.isDomain_of_isDomain_adicCompletion Rh
  refine ⟨?_, Singularity.Algebra.isDomain_of_isDomain_adicCompletion R, fun hK => ?_,
    fun hCM => ?_⟩
  swap
  · have := hnorm (hK K)
    obtain ⟨_, _⟩ := Singularity.Algebra.isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion Rh
    exact (Singularity.Algebra.isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion R).2
  swap
  · have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    have := Singularity.Algebra.isMaximal_degIdeal_one (K := K) deg
      (C.eq_zero_of_extDeg_eq_zero hℓ)
    have : Singularity.Algebra.IsCohenMacaulayLocalRing Rh :=
      Singularity.Algebra.isCohenMacaulayLocalRing_of_map_degIdeal_eq deg
        (C.eq_zero_of_extDeg_eq_zero hℓ) C.extEmb C.extEmb_injective θ hmap hres hdim
        (hCM K deg (C.eq_zero_of_extDeg_eq_zero hℓ))
    have := (Singularity.Algebra.faithfullyFlat_adicCompletion.{_, 0} R).1
    exact Singularity.Algebra.IsCohenMacaulayLocalRing.of_flat (R := R) (T := Rh) hmax.symm
  have hinc := Singularity.Algebra.flat_prodInclAlgHom (ZMod p) K C.monoid (Fin C.dim → ℕ)
  have hcomp : θ.comp (Singularity.Algebra.prodInclAlgHom (ZMod p) K C.monoid
      (Fin C.dim → ℕ)).toRingHom = ι.comp (C.monoMap p) := by
    refine ringHom_ext' (RingHom.ext_zmod _ _) (MonoidHom.ext fun a => ?_)
    simp [of_apply, hθ, monoMap, monoHom, ι]
    rfl
  have hRh : (ι.comp (C.monoMap p)).Flat := hcomp ▸ hinc.comp hθflat
  let _ : Algebra (AddMonoidAlgebra (ZMod p) C.monoid) R := (C.monoMap p).toAlgebra
  have := (Singularity.Algebra.faithfullyFlat_adicCompletion.{_, 0} R).1
  have : Module.Flat (AddMonoidAlgebra (ZMod p) C.monoid) Rh := by
    rw [← RingHom.flat_algebraMap_iff, IsScalarTower.algebraMap_eq _ R Rh]
    exact hRh
  exact Singularity.Algebra.flat_of_faithfullyFlat_of_flat _ R Rh

/-- **Theorem 6.3.5(1) in equal characteristic `0`, up to the toric input** (Volume 10 of the handbook; Kato [Kat94, Theorem 4.1]). Let `R` be a Noetherian local ring whose residue field has characteristic `0`, with a log chart `C`. Then `R` is a domain, integrally closed if `κ[Q ⊕ ℕ^c]` is for every field `κ`, and Cohen-Macaulay if `κ[Q ⊕ ℕ^c]` localized at its monomial ideal is, for every field `κ` of characteristic `0`. The proof is that of `flat_monoMap_and_isDomain_and_isIntegrallyClosed`, with the coefficient field of `exists_extMap_of_charZero`. -/
theorem isDomain_and_isIntegrallyClosed_and_isCohenMacaulay_of_charZero [IsNoetherianRing R]
    [CharZero (ResidueField R)] : IsDomain R ∧
      ((∀ (K : Type u) [Field K], IsIntegrallyClosed (AddMonoidAlgebra K C.ExtMonoid)) →
        IsIntegrallyClosed R) ∧
      ((∀ (K : Type u) [Field K] [CharZero K] (deg : C.ExtMonoid →+ ℕ),
          (∀ m, deg m = 0 → m = 0) → ∀ [(Singularity.Algebra.degIdeal (k := K) deg 1).IsMaximal],
          Singularity.Algebra.IsCohenMacaulayLocalRing
            (Localization.AtPrime (Singularity.Algebra.degIdeal (k := K) deg 1))) →
        Singularity.Algebra.IsCohenMacaulayLocalRing R) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := C.exists_pos_dotProduct
  obtain ⟨θ, -, hmap, hres, hdim⟩ := C.exists_extMap_of_charZero hℓ
  set Rh := AdicCompletion (maximalIdeal R) R
  have hmax : maximalIdeal Rh = (maximalIdeal R).map (algebraMap R Rh) :=
    AdicCompletion.maximalIdeal_eq_map
  let K := ResidueField Rh
  have : CharZero K := charZero_residueField_adicCompletion R
  set deg := C.extDeg hℓ
  obtain ⟨-, hdom, hnorm⟩ :=
    Singularity.Algebra.flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq deg
      (C.eq_zero_of_extDeg_eq_zero hℓ) C.extEmb C.extEmb_injective θ hmap hres hdim
  have := Singularity.Algebra.isDomain_of_isDomain_adicCompletion Rh
  refine ⟨Singularity.Algebra.isDomain_of_isDomain_adicCompletion R, fun hK => ?_,
    fun hCM => ?_⟩
  · have := hnorm (hK K)
    obtain ⟨_, _⟩ := Singularity.Algebra.isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion Rh
    exact (Singularity.Algebra.isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion R).2
  · have := Singularity.Algebra.isMaximal_degIdeal_one (K := K) deg
      (C.eq_zero_of_extDeg_eq_zero hℓ)
    have : Singularity.Algebra.IsCohenMacaulayLocalRing Rh :=
      Singularity.Algebra.isCohenMacaulayLocalRing_of_map_degIdeal_eq deg
        (C.eq_zero_of_extDeg_eq_zero hℓ) C.extEmb C.extEmb_injective θ hmap hres hdim
        (hCM K deg (C.eq_zero_of_extDeg_eq_zero hℓ))
    have := (Singularity.Algebra.faithfullyFlat_adicCompletion.{_, 0} R).1
    exact Singularity.Algebra.IsCohenMacaulayLocalRing.of_flat (R := R) (T := Rh) hmax.symm

/-- **Theorem 9.1.4, Step 1** (Volume 10 of the handbook). Let `R` be a Noetherian local ring of characteristic `p` with a log chart `C`. Then `R` is flat over `𝔽_p[Q]` by `e^a ↦ e^a`. -/
theorem flat_monoMap [Fact p.Prime] [CharP R p] [IsNoetherianRing R] : (C.monoMap p).Flat :=
  (C.flat_monoMap_and_isDomain_and_isIntegrallyClosed p).1

include C in
/-- **The domain part of Theorem 6.3.5(1) in characteristic `p`** (Volume 10 of the handbook; Kato [Kat94, Theorem 4.1]). A Noetherian local ring of characteristic `p` with a log chart is a domain. -/
theorem isDomain [Fact p.Prime] [CharP R p] [IsNoetherianRing R] : IsDomain R :=
  (C.flat_monoMap_and_isDomain_and_isIntegrallyClosed p).2.1

/-- **Theorem 9.1.4, Step 1**, for the map `𝔽_p[Q] → A → R` of `coordMap`: `R` is flat over `𝔽_p[Q]`. -/
theorem flat_coordMap_comp_C [Fact p.Prime] [CharP R p] [IsNoetherianRing R] {s : ℕ}
    (b : Fin s → R) :
    letI := ((C.coordMap p b).comp MvPolynomial.C).toAlgebra
    Module.Flat (AddMonoidAlgebra (ZMod p) C.monoid) R := by
  have h : (C.coordMap p b).comp MvPolynomial.C = C.monoMap p :=
    MvPolynomial.eval₂Hom_comp_C _ _
  change ((C.coordMap p b).comp MvPolynomial.C).Flat
  rw [h]
  exact C.flat_monoMap p

end LogChart

end Singularity
