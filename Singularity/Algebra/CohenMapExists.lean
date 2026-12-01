/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.RingHom
import Singularity.Algebra.CoefficientFieldSmooth
import Singularity.Algebra.CohenRingDirectLimit

/-!
# A Cohen ring maps to each complete local ring

This file proves Volume 1, Theorem 4.4.9, part 2 of the handbook for each residue field of characteristic `p`. The residue field need not be perfect. Let `(R, m, K)` be a local ring that is complete and separated for the `m`-adic topology, and let `K` have characteristic `p`. Then there is a Cohen ring `C` for `K` and a local homomorphism `φ : C → R` that induces an isomorphism of residue fields. More generally, let `C` be a discrete valuation ring with maximal ideal `(p)` and residue field `k`, and let `ι : k → K` be a ring map. Then there is a local homomorphism `φ : C → R` that induces `ι` on the residue fields. This is Theorem 29.2 of Matsumura. The ring `C` need not be complete. The ring `R` need not be Noetherian. For a perfect residue field, the result with `C = W(k)` is `Singularity.Algebra.exists_isLocalHom_wittVector`.

The proof follows the idea of Stacks Project, Tag 0328. The Cohen ring `C` is formally smooth over `ℤ` for the square-zero extensions that are killed by `p`. We lift `C → R/m` step by step to maps `C → R/m^n`, and the limit of these maps is a map `C → R`. The kernel `I = m^n/m^(n+1)` of `R/m^(n+1) → R/m^n` satisfies `I^2 = 0` and `p I = 0`, because `p ∈ m`.

The lifting lemma. Let `C` be a ring in which `p` is a nonzerodivisor, and let `ρ : C → k` be a surjection to a field `k` of characteristic `p` with kernel `p C`. Let `π : T → U` be a surjective ring map whose kernel `I` satisfies `I^2 = 0` and `p I = 0`, and let `ψ : C → U` be a ring map. Then `ψ` lifts to a ring map `C → T`. The proof uses the fibre product `E = T ×_U C`. The map `E → C` is surjective, and its kernel is `I`. In `E` we have `p E ∩ I = 0`. Indeed, if `p x` is in `I`, then `p` times the image of `x` in `C` is `0`, so this image is `0`, the element `x` is in `I`, and `p x = 0`. So the kernel of `E/pE → k` is the image of `I`, and its square is `0`. Each field of characteristic `p` is formally smooth over `𝔽_p`, by `Singularity.Algebra.formallySmooth_zmod_of_field`. This gives a section `s : k → E/pE`. For each `c ∈ C` there is exactly one `x ∈ E` with image `c` in `C` and image `s (ρ c)` in `E/pE`, because `p E ∩ I = 0`. By the uniqueness, the map `c ↦ x` is a ring map `C → E`. Its composition with `E → T` lifts `ψ`.

The completeness of `R` is used through `IsAdicComplete.StrictMono.liftRingHom` of Mathlib. A Cohen ring for `K` exists by `Singularity.Algebra.exists_isCohenRing_of_charP`.

## Main results

* `Singularity.Algebra.exists_ringHom_lift_of_sq_eq_zero`: the lifting lemma for a surjection `T → U` whose kernel `I` satisfies `I^2 = 0` and `p I = 0`.
* `Singularity.Algebra.exists_ringHom_lift_of_isAdicComplete`: the lift of a map `C → S/I` to a map `C → S`, for a ring `S` that is complete for the `I`-adic topology with `p ∈ I`.
* `Singularity.Algebra.exists_isLocalHom_residue_of_maximalIdeal_eq_span`: Matsumura, Theorem 29.2. Each ring map from the residue field of a discrete valuation ring `C` with maximal ideal `(p)` to the residue field of a complete local ring `R` comes from a local homomorphism `C → R`.
* `Singularity.Algebra.exists_isCohenRing_isLocalHom`: Volume 1, Theorem 4.4.9, part 2 of the handbook. Each complete local ring whose residue field has characteristic `p` receives a local homomorphism from a Cohen ring that induces an isomorphism of residue fields.

## What is not proved

The claim of part 2 that `R` is a quotient of `C[[X_1, ..., X_n]]` is in the file `Singularity/Algebra/CohenQuotientExists.lean`. The uniqueness of the map `φ` is not stated. The map `φ` is not unique in general when the residue field is not perfect.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings.
* [Mat86] H. Matsumura, Commutative ring theory, Theorem 29.2.
* [EGA4-1] A. Grothendieck, Éléments de géométrie algébrique IV, Chapitre 0, Section 19.8.
* [Stacks] The Stacks Project, Tag 0328.
-/

open IsLocalRing

namespace Singularity.Algebra

universe u

variable (p : ℕ) [hp : Fact p.Prime]

/-- The lifting lemma. Let `C` be a ring in which `p` is a nonzerodivisor, and let `ρ : C → k` be a surjection onto a field of characteristic `p` whose kernel is `p C`. Let `π : T → U` be a surjective ring map whose kernel `I` satisfies `I^2 = 0` and `p I = 0`. Then each ring map `ψ : C → U` lifts to a ring map `C → T`. The proof uses the fibre product `E = T ×_U C` and a section of `E/pE → k`, which exists because `k` is formally smooth over `𝔽_p`. -/
theorem exists_ringHom_lift_of_sq_eq_zero {C k : Type*} [CommRing C] [Field k] [CharP k p]
    (ρ : C →+* k) (hρ : Function.Surjective ρ) (hker : ∀ x, ρ x = 0 → ∃ c, x = p * c)
    (hreg : ∀ x : C, (p : C) * x = 0 → x = 0) {T U : Type*} [CommRing T] [CommRing U]
    (π : T →+* U) (hπ : Function.Surjective π) (hsq : ∀ x y, π x = 0 → π y = 0 → x * y = 0)
    (hpk : ∀ x, π x = 0 → (p : T) * x = 0) (ψ : C →+* U) :
    ∃ φ : C →+* T, π.comp φ = ψ := by
  classical
  let E : Subring (T × C) := (π.comp (RingHom.fst T C)).eqLocus (ψ.comp (RingHom.snd T C))
  let sn : E →+* C := (RingHom.snd T C).comp E.subtype
  let fs : E →+* T := (RingHom.fst T C).comp E.subtype
  have hfs : ∀ x : E, π (fs x) = ψ (sn x) := fun x => RingHom.mem_eqLocus.1 x.2
  have hsn : ∀ c, ∃ x : E, sn x = c := fun c => by
    obtain ⟨t, ht⟩ := hπ (ψ c)
    exact ⟨⟨(t, c), RingHom.mem_eqLocus.2 ht⟩, rfl⟩
  have hE0 : ∀ x : E, sn x = 0 → π (fs x) = 0 := fun x hx => by rw [hfs, hx, map_zero]
  have hext : ∀ x y : E, fs x = fs y → sn x = sn y → x = y := fun x y h1 h2 =>
    Subtype.ext (Prod.ext h1 h2)
  have hpz : ∀ z : E, sn ((p : E) * z) = 0 → (p : E) * z = 0 := by
    intro z hz
    rw [map_mul, map_natCast] at hz
    have hz0 := hreg _ hz
    apply hext
    · rw [map_mul, map_natCast, map_zero]
      exact hpk _ (hE0 z hz0)
    · rw [map_mul, map_natCast, hz0, mul_zero, map_zero]
  let P : Ideal E := Ideal.span {(p : E)}
  have hpP : ∀ y : E, (p : E) * y ∈ P := fun y =>
    Ideal.mul_mem_right y P (Ideal.mem_span_singleton_self _)
  have hρp : ρ (p : C) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero k p
  let πB : E ⧸ P →+* k := Ideal.Quotient.lift P (ρ.comp sn) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_mul, map_natCast sn, hρp, mul_zero]
  have hπB : ∀ x, πB (Ideal.Quotient.mk P x) = ρ (sn x) := fun x => rfl
  have hπBs : Function.Surjective πB := fun a => by
    obtain ⟨c, rfl⟩ := hρ a
    obtain ⟨x, rfl⟩ := hsn c
    exact ⟨Ideal.Quotient.mk P x, rfl⟩
  have hJ : ∀ b, πB b = 0 → ∃ x : E, Ideal.Quotient.mk P x = b ∧ sn x = 0 := by
    intro b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hπB] at hb
    obtain ⟨c, hc⟩ := hker _ hb
    obtain ⟨y, hy⟩ := hsn c
    refine ⟨x - p * y, ?_, ?_⟩
    · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (hpP y), sub_zero]
    · rw [map_sub, map_mul, map_natCast, hy, hc, sub_self]
  have hnil : IsNilpotent (RingHom.ker πB) := by
    refine ⟨2, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    refine (pow_two (RingHom.ker πB)).le.trans (Ideal.mul_le.2 fun a ha b hb => ?_)
    obtain ⟨x, rfl, hx⟩ := hJ a ha
    obtain ⟨y, rfl, hy⟩ := hJ b hb
    have hxy : x * y = 0 := hext _ _
      (by rw [map_mul, map_zero]; exact hsq _ _ (hE0 x hx) (hE0 y hy))
      (by rw [map_mul, hx, zero_mul, map_zero])
    rw [← map_mul, hxy, map_zero]
    exact Submodule.zero_mem _
  have : Nontrivial (E ⧸ P) := πB.domain_nontrivial
  have : CharP (E ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)
  let _ : Algebra (ZMod p) (E ⧸ P) := ZMod.algebra (E ⧸ P) p
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have := formallySmooth_zmod_of_field p k
  let πA : (E ⧸ P) →ₐ[ZMod p] k :=
    { πB with
      commutes' := fun z => congr($(Subsingleton.elim (πB.comp (algebraMap (ZMod p) (E ⧸ P)))
        (algebraMap (ZMod p) k)) z) }
  have hnil' : IsNilpotent (RingHom.ker (πA : (E ⧸ P) →+* k)) := hnil
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (ZMod p) k) πA hπBs hnil'
  have hs : ∀ a, πB (s a) = a := fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (ZMod p) k) πA hπBs hnil' a
  have hex : ∀ c : C, ∃ x : E, Ideal.Quotient.mk P x = s (ρ c) ∧ sn x = c := by
    intro c
    obtain ⟨x₁, hx₁⟩ := Ideal.Quotient.mk_surjective (s (ρ c))
    have h1 : ρ (sn x₁ - c) = 0 := by rw [map_sub, ← hπB, hx₁, hs, sub_self]
    obtain ⟨d, hd⟩ := hker _ h1
    obtain ⟨y, hy⟩ := hsn d
    refine ⟨x₁ - p * y, ?_, ?_⟩
    · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (hpP y), sub_zero, hx₁]
    · rw [map_sub, map_mul, map_natCast, hy, ← hd, sub_sub_cancel]
  have huniq : ∀ x y : E, Ideal.Quotient.mk P x = Ideal.Quotient.mk P y → sn x = sn y →
      x = y := by
    intro x y h1 h2
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
    obtain ⟨z, hz⟩ := h1
    have hz0 : (p : E) * z = 0 := hpz z (by rw [mul_comm, hz, map_sub, h2, sub_self])
    rw [← sub_eq_zero, ← hz, mul_comm, hz0]
  choose Φ hΦ1 hΦ2 using hex
  let Ψ : C →+* E :=
    { toFun := Φ
      map_one' := huniq _ _ (by simp only [hΦ1, map_one]) (by simp only [hΦ2, map_one])
      map_mul' := fun x y => huniq _ _ (by simp only [hΦ1, map_mul])
        (by simp only [hΦ2, map_mul])
      map_zero' := huniq _ _ (by simp only [hΦ1, map_zero]) (by simp only [hΦ2, map_zero])
      map_add' := fun x y => huniq _ _ (by simp only [hΦ1, map_add])
        (by simp only [hΦ2, map_add]) }
  refine ⟨fs.comp Ψ, RingHom.ext fun c => ?_⟩
  change π (fs (Φ c)) = ψ c
  rw [hfs, hΦ2]

/-- The lift to a complete ring. Let `C` be a ring in which `p` is a nonzerodivisor, and let `ρ : C → k` be a surjection onto a field of characteristic `p` whose kernel is `p C`. Let `S` be a ring that is complete and separated for the `I`-adic topology, where `p ∈ I`. Then each ring map `C → S/I` lifts to a ring map `C → S`. The proof lifts step by step to `C → S/I^n` with `exists_ringHom_lift_of_sq_eq_zero` and takes the limit. -/
theorem exists_ringHom_lift_of_isAdicComplete {C k : Type*} [CommRing C] [Field k] [CharP k p]
    (ρ : C →+* k) (hρ : Function.Surjective ρ) (hker : ∀ x, ρ x = 0 → ∃ c, x = p * c)
    (hreg : ∀ x : C, (p : C) * x = 0 → x = 0) {S : Type*} [CommRing S] (I : Ideal S)
    [IsAdicComplete I S] (hpI : (p : S) ∈ I) (ψ : C →+* S ⧸ I) :
    ∃ φ : C →+* S, (Ideal.Quotient.mk I).comp φ = ψ := by
  have hstep : ∀ (n : ℕ) (g : C →+* S ⧸ I ^ (n + 1)), ∃ g' : C →+* S ⧸ I ^ (n + 1 + 1),
      (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))).comp g' = g := by
    intro n g
    refine exists_ringHom_lift_of_sq_eq_zero p ρ hρ hker hreg _
      (Ideal.Quotient.factor_surjective _) (fun x y hx hy => ?_) (fun x hx => ?_) g
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have hxy := Ideal.mul_mem_mul hx hy
      rw [← pow_add] at hxy
      exact Ideal.pow_le_pow_right (by omega) hxy
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      rw [← map_natCast (Ideal.Quotient.mk (I ^ (n + 1 + 1))), ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, pow_succ' I (n + 1)]
      exact Ideal.mul_mem_mul hpI hx
  have h01 : I = I ^ (0 + 1) := by rw [zero_add, pow_one]
  let f : (n : ℕ) → C →+* S ⧸ I ^ (n + 1) := fun n =>
    Nat.rec (motive := fun n => C →+* S ⧸ I ^ (n + 1))
      ((Ideal.quotEquivOfEq h01).toRingHom.comp ψ) (fun n g => Classical.choose (hstep n g)) n
  have ha : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ_lt_succ h
  have hf : ∀ {m : ℕ}, (Ideal.Quotient.factorPow I (ha.monotone m.le_succ)).comp (f (m + 1)) =
      f m := fun {m} => Classical.choose_spec (hstep m (f m))
  refine ⟨IsAdicComplete.StrictMono.liftRingHom I ha f hf, RingHom.ext fun x => ?_⟩
  have h0 := IsAdicComplete.StrictMono.mk_liftRingHom I ha f hf (n := 0) x
  apply (Ideal.quotEquivOfEq h01).injective
  rw [RingHom.comp_apply, Ideal.quotEquivOfEq_mk]
  exact h0

/-- Matsumura, Theorem 29.2. Let `C` be a discrete valuation ring with maximal ideal `(p)`, and let `(R, m)` be a local ring that is complete and separated for the `m`-adic topology. Then each ring map `ι` from the residue field of `C` to the residue field of `R` comes from a local homomorphism `φ : C → R`. The ring `C` need not be complete, and `R` need not be Noetherian. -/
theorem exists_isLocalHom_residue_of_maximalIdeal_eq_span {C : Type*} [CommRing C] [IsDomain C]
    [IsDiscreteValuationRing C] (hC : maximalIdeal C = Ideal.span {(p : C)}) {R : Type*}
    [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (ι : ResidueField C →+* ResidueField R) :
    ∃ φ : C →+* R, IsLocalHom φ ∧ ∀ x, residue R (φ x) = ι (residue C x) := by
  have hpC : (p : C) ∈ maximalIdeal C := hC ▸ Ideal.mem_span_singleton_self _
  have hp0 : (p : C) ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field C
    rw [hC, h, Ideal.span_singleton_eq_bot]
  have hreg : ∀ x : C, (p : C) * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.1 hx).resolve_left hp0
  have : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue C)]
    exact (residue_eq_zero_iff _).2 hpC)
  have hker : ∀ x, residue C x = 0 → ∃ c, x = p * c := by
    intro x hx
    have hxm := (residue_eq_zero_iff x).1 hx
    rw [hC, Ideal.mem_span_singleton'] at hxm
    obtain ⟨c, hc⟩ := hxm
    exact ⟨c, by rw [← hc, mul_comm]⟩
  have hpR : (p : R) ∈ maximalIdeal R := by
    have h : residue R (p : R) = ι (residue C (p : C)) := by
      rw [map_natCast, map_natCast, map_natCast]
    rw [← residue_eq_zero_iff, h, (residue_eq_zero_iff _).2 hpC, map_zero]
  obtain ⟨φ, hφ⟩ := exists_ringHom_lift_of_isAdicComplete p (residue C) residue_surjective hker
    hreg (maximalIdeal R) hpR (ι.comp (residue C))
  have hres : ∀ x, residue R (φ x) = ι (residue C x) := fun x => congr($hφ x)
  refine ⟨φ, ⟨fun x hx => ?_⟩, hres⟩
  by_contra hxu
  have hxm : x ∈ maximalIdeal C := (mem_maximalIdeal x).2 (mem_nonunits_iff.2 hxu)
  have hφm : φ x ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, hres, (residue_eq_zero_iff x).2 hxm, map_zero]
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hφm)) hx

/-- Volume 1, Theorem 4.4.9 of the handbook, part 2, for each residue field of characteristic `p`. Let `(R, m, K)` be a local ring that is complete and separated for the `m`-adic topology, and let `K` have characteristic `p`. Then there is a Cohen ring `C` for `K`, that is, a complete discrete valuation ring of characteristic `0` with maximal ideal `(p)`, together with an isomorphism `e` from the residue field of `C` to `K` and a local homomorphism `φ : C → R` that induces `e` on the residue fields. The field `K` need not be perfect, and `R` need not be Noetherian. -/
theorem exists_isCohenRing_isLocalHom (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C),
      CharZero C ∧ maximalIdeal C = Ideal.span {(p : C)} ∧ IsAdicComplete (maximalIdeal C) C ∧
        ∃ (e : ResidueField C ≃+* ResidueField R) (φ : C →+* R) (_ : IsLocalHom φ),
          (∀ x, residue R (φ x) = e (residue C x)) ∧ ∀ y, ResidueField.map φ y = e y := by
  obtain ⟨C, _, _, _, h1, h2, h3, ⟨e⟩⟩ := exists_isCohenRing_of_charP p (ResidueField R)
  obtain ⟨φ, hφ, hres⟩ :=
    exists_isLocalHom_residue_of_maximalIdeal_eq_span p h2 (R := R) e.toRingHom
  refine ⟨C, inferInstance, inferInstance, inferInstance, h1, h2, h3, e, φ, hφ, hres,
    fun y => ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective y
  rw [ResidueField.map_residue, hres]
  rfl

end Singularity.Algebra
