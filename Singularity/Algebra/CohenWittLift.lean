/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Teichmuller
import Singularity.Algebra.CohenWitt

/-!
# The Witt vectors of a perfect field map to each complete local ring

This file proves Volume 1, Theorem 4.4.9, part 2 of the handbook for a perfect residue field. Let `k` be a perfect field of characteristic `p`, and let `(R, m)` be a complete Noetherian local ring with an isomorphism `e : R/m ≃ k`. Then there is a local homomorphism `φ : W(k) → R` that induces `e⁻¹` on the residue fields. The Cohen ring `W(k)` of `Singularity.Algebra.wittVector_isCohenRing` thus maps to `R`.

The proof uses the map `θ` of Fontaine from Mathlib, `WittVector.fontaineTheta`. Let `R♭` be the perfection of `R/pR`. If `R` is complete for the `p`-adic topology, then `θ` is a ring map `W(R♭) → R`, and `θ(x) ≡ x_0` modulo `p`. So it is sufficient to give a ring map `k → R♭`. Since `k` is perfect, this is the same as a ring map `k → R/pR`.

The ring map `k → R/pR` comes from the Teichmüller map `τ : k → R` of Mathlib, `Perfection.teichmuller₀`. Here `τ(a)` is the limit of the elements `(a_n)^(p^n)`, where `a_n ∈ R` lifts `a^(1/p^n)`. The map `τ` is multiplicative and `τ(a) ≡ a` modulo `m`. It is not additive, but it is additive modulo `p`. Indeed, `τ(a + b) - τ(a) - τ(b)` is congruent to `(a_n + b_n)^(p^n) - a_n^(p^n) - b_n^(p^n)` modulo `m^(n + 1)`, and this element is in `pR`. So `τ(a + b) - τ(a) - τ(b)` is in `pR + m^(n + 1)` for each `n`. By the intersection theorem of Krull for `R/pR`, it is in `pR`.

The file also proves that `R` is complete for the `I`-adic topology for each ideal `I ⊆ m`. In particular `R` is complete for the `p`-adic topology. The proof uses the intersection theorem of Krull for `R/J`: each ideal `J` is closed for the `m`-adic topology.

## Main results

* `Singularity.Algebra.mem_of_forall_mem_sup_maximalIdeal_pow`: in a Noetherian local ring, each ideal `J` is the intersection of the ideals `J + m^n`.
* `Singularity.Algebra.isAdicComplete_of_le_maximalIdeal`: a complete Noetherian local ring is complete for the `I`-adic topology for each ideal `I ⊆ m`.
* `Singularity.Algebra.teichmuller₀_add_sub_mem_span_natCast`: the Teichmüller map is additive modulo `p`.
* `Singularity.Algebra.teichmullerModP`: the Teichmüller map modulo `p`, as a ring map from the perfection of `R/m` to `R/pR`.
* `Singularity.Algebra.wittVectorLift`: the ring map `W(k) → R`.
* `Singularity.Algebra.residue_wittVectorLift`: the residue of `φ(x)` is `e⁻¹(x_0)`.
* `Singularity.Algebra.residueField_map_wittVectorLift`: the map of residue fields is the given isomorphism.
* `Singularity.Algebra.exists_isLocalHom_wittVector`: Volume 1, Theorem 4.4.9, part 2 of the handbook for a perfect residue field.
* `Singularity.Algebra.exists_isLocalHom_wittVector_residueField`: the same result for `k = R/m`.

## What is not proved

Part 2 of Theorem 4.4.9 for a residue field that is not perfect is not proved, because the Cohen ring of such a field is not constructed. The claim of part 2 that `R` is a quotient of `C[[X_1, ..., X_n]]` is proved in `Singularity/Algebra/CohenWittQuotient.lean`. The uniqueness of the Cohen ring in part 1 is proved in `Singularity/Algebra/CohenUnique.lean`. Part 3 for a perfect residue field is proved in `Singularity/Algebra/CohenWittRegular.lean`.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings.
* [Ser79] J.-P. Serre, Local fields, Chapter II, Section 5.
* [Fon94] J.-M. Fontaine, Le corps des périodes p-adiques.
-/

open IsLocalRing

namespace Singularity.Algebra

section Closed

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- In a Noetherian local ring `(R, m)`, each ideal `J` is closed for the `m`-adic topology. If `r ∈ J + m^n` for each `n`, then `r ∈ J`. This is the intersection theorem of Krull for the module `R/J`. -/
theorem mem_of_forall_mem_sup_maximalIdeal_pow {J : Ideal R} {r : R}
    (h : ∀ n : ℕ, r ∈ J ⊔ maximalIdeal R ^ n) : r ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus' (I := maximalIdeal R) (M := R ⧸ J) _ fun n => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h n)
  rw [SModEq.zero, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add]
  have hz' : Ideal.Quotient.mk J z = z • (1 : R ⧸ J) := Algebra.algebraMap_eq_smul_one z
  rw [hz']
  exact Submodule.smul_mem_smul hz Submodule.mem_top

/-- Let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, and let `I ⊆ m` be an ideal. Then `R` is complete for the `I`-adic topology. A Cauchy sequence for `I` is a Cauchy sequence for `m`, so it has a limit `L` for `m`. Then `f n - L` is in `I^n + m^k` for each `k`, so it is in `I^n`, because `I^n` is closed. -/
theorem isAdicComplete_of_le_maximalIdeal [IsAdicComplete (maximalIdeal R) R] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) : IsAdicComplete I R := by
  have hIt : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hI))
  have hH : IsHausdorff I R := IsHausdorff.of_isLocalRing I R hIt
  suffices hP : IsPrecomplete I R from { toIsHausdorff := hH, toIsPrecomplete := hP }
  refine ⟨fun f hf => ?_⟩
  have hf' : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] :=
    fun hmn => (hf hmn).mono (Submodule.smul_mono_left (Ideal.pow_right_mono hI _))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal R) f hf'
  refine ⟨L, fun n => ?_⟩
  simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hf hL ⊢
  refine mem_of_forall_mem_sup_maximalIdeal_pow fun k => ?_
  have h1 := hf (le_max_left n k)
  have h2 := hL (max n k)
  have he : f n - L = (f n - f (max n k)) + (f (max n k) - L) := by ring
  rw [he]
  exact Submodule.add_mem_sup h1 (Ideal.pow_le_pow_right (le_max_right n k) h2)

end Closed

section Lift

universe u v

variable (p : ℕ) [Fact p.Prime] {R : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]

omit [Fact p.Prime] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] in
/-- If the residue field of a local ring `R` has characteristic `p`, then `p` is in the maximal ideal of `R`. -/
theorem natCast_mem_maximalIdeal_of_charP_residueField : (p : R) ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_natCast]
  exact CharP.cast_eq_zero _ p

omit [Fact p.Prime] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] in
/-- If the residue field of a local ring `R` has characteristic `p`, then `p` is not a unit of `R`. -/
theorem fact_not_isUnit_natCast_of_charP_residueField : Fact (¬IsUnit (p : R)) :=
  ⟨(mem_maximalIdeal _).1 (natCast_mem_maximalIdeal_of_charP_residueField p)⟩

omit [Fact p.Prime] in
/-- A complete Noetherian local ring whose residue field has characteristic `p` is complete for the `p`-adic topology. -/
theorem isAdicComplete_span_natCast_of_charP_residueField :
    IsAdicComplete (Ideal.span {(p : R)}) R :=
  isAdicComplete_of_le_maximalIdeal
    ((Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_maximalIdeal_of_charP_residueField p))

omit [Fact p.Prime] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] in
/-- The ring `R ⧸ m` has characteristic `p`. This is the residue field of `R`, in the form that the Teichmüller map of Mathlib uses. -/
theorem charP_quotient_maximalIdeal_of_charP_residueField : CharP (R ⧸ maximalIdeal R) p :=
  ‹CharP (ResidueField R) p›

attribute [local instance] fact_not_isUnit_natCast_of_charP_residueField
  isAdicComplete_span_natCast_of_charP_residueField charP_quotient_maximalIdeal_of_charP_residueField

/-- The Teichmüller map `τ` from the perfection of `R/m` to `R` is additive modulo `p`. The element `τ(x + y) - τ(x) - τ(y)` is in `pR + m^(n + 1)` for each `n`, so it is in `pR`. -/
theorem teichmuller₀_add_sub_mem_span_natCast (x y : Perfection (R ⧸ maximalIdeal R) p) :
    Perfection.teichmuller₀ p (maximalIdeal R) (x + y) - Perfection.teichmuller₀ p (maximalIdeal R) x -
      Perfection.teichmuller₀ p (maximalIdeal R) y ∈ Ideal.span {(p : R)} := by
  refine mem_of_forall_mem_sup_maximalIdeal_pow fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n x)
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n y)
    have hzw : Ideal.Quotient.mk (maximalIdeal R) (z + w) = Perfection.coeff _ p n (x + y) := by
      rw [map_add, map_add, hz, hw]
    have h1 := SModEq.sub_mem.1 (Perfection.teichmuller₀_sModEq hzw)
    have h2 := SModEq.sub_mem.1 (Perfection.teichmuller₀_sModEq hz)
    have h3 := SModEq.sub_mem.1 (Perfection.teichmuller₀_sModEq hw)
    have h4 : (z + w) ^ p ^ n - z ^ p ^ n - w ^ p ^ n ∈ Ideal.span {(p : R)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_pow, map_add]
      rw [add_pow_char_pow]
      ring
    set τ := Perfection.teichmuller₀ p (maximalIdeal R)
    have he : τ (x + y) - τ x - τ y = ((z + w) ^ p ^ n - z ^ p ^ n - w ^ p ^ n) +
        ((τ (x + y) - (z + w) ^ p ^ n) - (τ x - z ^ p ^ n) - (τ y - w ^ p ^ n)) := by ring
    rw [he]
    exact Submodule.add_mem_sup h4 (sub_mem (sub_mem h1 h2) h3)

/-- The Teichmüller map modulo `p`, as a ring map from the perfection of `R/m` to `R/pR`. It sends `x` to the class of `τ(x)`. -/
noncomputable def teichmullerModP : Perfection (R ⧸ maximalIdeal R) p →+* ModP R p where
  toFun x := Ideal.Quotient.mk _ (Perfection.teichmuller₀ p (maximalIdeal R) x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by
    rw [← sub_eq_zero, ← map_add, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← sub_sub]
    exact teichmuller₀_add_sub_mem_span_natCast p x y

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] (e : ResidueField R ≃+* k)

/-- The ring map `k → R♭` to the perfection of `R/pR`. It lifts the ring map `k → R/pR` that sends `a` to the class of `τ(e⁻¹(a))`, where `τ` is the Teichmüller map. -/
noncomputable def toPreTiltOfResidueFieldEquiv : k →+* PreTilt R p :=
  Perfection.lift p k (ModP R p) ((teichmullerModP p).comp
    (Perfection.lift p k (R ⧸ maximalIdeal R) e.symm.toRingHom))

local notation "𝕎" => WittVector p

/-- The ring map `φ : W(k) → R`. It is the map `W(k) → W(R♭)` of the ring map `k → R♭`, followed by the map `θ : W(R♭) → R` of Fontaine. -/
noncomputable def wittVectorLift : 𝕎 k →+* R :=
  (WittVector.fontaineTheta R p).comp (WittVector.map (toPreTiltOfResidueFieldEquiv p e))

/-- The residue of `φ(x)` in `R/m` is `e⁻¹(x_0)`. -/
theorem residue_wittVectorLift (x : 𝕎 k) :
    residue R (wittVectorLift p e x) = e.symm (x.coeff 0) := by
  have h1 := WittVector.mk_fontaineTheta (WittVector.map (toPreTiltOfResidueFieldEquiv p e) x)
  rw [WittVector.map_coeff] at h1
  set a := x.coeff 0
  set σ := Perfection.lift p k (R ⧸ maximalIdeal R) e.symm.toRingHom
  have h2 : wittVectorLift p e x - Perfection.teichmuller₀ p (maximalIdeal R) (σ a) ∈
      Ideal.span {(p : R)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact h1
  have h3 := (Ideal.span_singleton_le_iff_mem _).2
    (natCast_mem_maximalIdeal_of_charP_residueField (R := R) p) h2
  change Ideal.Quotient.mk (maximalIdeal R) _ = _
  rw [Ideal.Quotient.eq.2 h3, Perfection.mk_teichmuller₀]
  rfl

/-- The map `φ : W(k) → R` is a local homomorphism. -/
instance isLocalHom_wittVectorLift : IsLocalHom (wittVectorLift p e) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hnu
  have hxm : x ∈ maximalIdeal (𝕎 k) := hnu
  have h0 : x.coeff 0 = 0 := by
    rw [← residueFieldWittVectorEquiv_residue, (residue_eq_zero_iff x).2 hxm, map_zero]
  have hm : wittVectorLift p e x ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, residue_wittVectorLift, h0, map_zero]
  exact (mem_maximalIdeal _).1 hm hx

/-- The map of residue fields of `φ : W(k) → R` is the given isomorphism. For each `b` in the residue field of `W(k)`, `e` sends the image of `b` to the image of `b` under `residueFieldWittVectorEquiv`. -/
theorem residueField_map_wittVectorLift (b : ResidueField (𝕎 k)) :
    e (ResidueField.map (wittVectorLift p e) b) = residueFieldWittVectorEquiv p k b := by
  obtain ⟨x, rfl⟩ := residue_surjective b
  rw [ResidueField.map_residue, residue_wittVectorLift, RingEquiv.apply_symm_apply,
    residueFieldWittVectorEquiv_residue]

/-- Volume 1, Theorem 4.4.9 of the handbook, part 2, for a perfect residue field. Let `k` be a perfect field of characteristic `p`, and let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, with an isomorphism `e : R/m ≃ k`. Then there is a local homomorphism `φ : W(k) → R` from the Cohen ring `W(k)` of `k` such that `e` sends the residue of `φ(x)` to the coordinate `x_0`. Thus the map of residue fields is the isomorphism `e⁻¹`, see `residueField_map_wittVectorLift`. -/
theorem exists_isLocalHom_wittVector :
    ∃ φ : 𝕎 k →+* R, IsLocalHom φ ∧ ∀ x : 𝕎 k, e (residue R (φ x)) = x.coeff 0 :=
  ⟨wittVectorLift p e, inferInstance, fun x => by
    rw [residue_wittVectorLift, RingEquiv.apply_symm_apply]⟩

/-- Volume 1, Theorem 4.4.9 of the handbook, part 2, for a perfect residue field, with `k = R/m`. Let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, and let its residue field be perfect of characteristic `p`. Then there is a local homomorphism `φ : W(R/m) → R` such that the residue of `φ(x)` is the coordinate `x_0`. -/
theorem exists_isLocalHom_wittVector_residueField [PerfectRing (ResidueField R) p] :
    ∃ φ : 𝕎 (ResidueField R) →+* R, IsLocalHom φ ∧
      ∀ x : 𝕎 (ResidueField R), residue R (φ x) = x.coeff 0 :=
  exists_isLocalHom_wittVector p (RingEquiv.refl (ResidueField R))

end Lift

end Singularity.Algebra
