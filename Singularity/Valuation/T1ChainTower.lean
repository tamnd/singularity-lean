/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1ChainTameDescent
import Singularity.Valuation.T1RamificationCharacter

/-!
# The tower of the chain for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1ChainTameDescent.lean` reduces the hypothesis `ChainExists` to the density `HenselizationDense` and to the hypothesis `ChainTower` (Volume 9, Proposition 4.5.14, part 2 of the handbook, steps (b), (c) and (e) of the proof). This file proves `ChainTower` from `HenselizationDense`, for `p` prime. So `ChainExists` follows from `HenselizationDense` alone.

## The setting

We use the notation of `Singularity/Valuation/T1ChainTameDescent.lean`. The field `Ω` is an algebraic closure of `K`, and `W` is a valuation subring of `Ω` with `W ∩ K = V`. We write `F^h` for the henselization of the image of `K` in `Ω`, `N` for the henselization of the image of `k(x, t)`, and `N(y) = N ⊔ k(y)`.

## Main results

* `Singularity.T1ChainTower.chainTower_holds`: for `p` prime, `HenselizationDense` gives `ChainTower`.
* `Singularity.T1ChainTower.chainExists_of_henselizationDense`: for `p` prime, `HenselizationDense` gives `ChainExists`.
* `Singularity.T1ChainTower.isGalois_isPGroup_sup` (Proposition 4.5.14, step (e)): if the tame part of a finite Galois extension `M / N` is absorbed by `N'`, then `M N' / N'` is finite Galois with a `p`-group.
* `Singularity.T1ChainTower.isAlgClosed_residueField`: a valuation whose residues all come from an algebraically closed field `k` has the residue field `k`.
* `Singularity.T1ChainTower.toField_sup_adjoin`: a step `E ⊆ E(θ)` of a tower of intermediate fields of `C / B` is the step `E ⊆ E(θ)` over `k`.

## The proof

Step (b), the Galois closure. The field `K` is finite and separable over `K_0 = k(x, t)`, so `K = K_0(α)` for a primitive element `α`. The field `N(α)` is henselian and contains the image of `K`, so `F^h ⊆ N(α)`. Let `g` be the image in `N[X]` of the minimal polynomial of `α` over `K_0`. It is separable. Let `M` be the field generated over `N` by the roots of `g` in `Ω`. Then `M / N` is finite Galois and `F^h ⊆ M`.

Lemma 4.5.16. The field `N` is henselian, so conjugates over `N` have the same value (`Singularity.valuation_eq_of_isConjRoot_of_henselian`). The residue field of `W` is `k` (`Singularity.T1ChainTameDescent.exists_sub_lt_one`). So the ramification character of `M / N` is defined (`Singularity.ramificationCharacter`). Let `q` be the index of its kernel. Then `q` is prime to `p` (`Singularity.finrank_fixedField_ker_ramificationCharacter_coprime`). We take `n₀ = q`.

Step (c), Kummer theory and the 1-units. Let `y_i ^ q = x_i`. The field `N(y)` is henselian, and its residue field is `k`. Each value of `N` is the value of a Laurent monomial in `x` (Lemma 4.5.1), so it is the `q`-th power of the value of a Laurent monomial in `y`. So `Singularity.tamePartAbsorbed_of_henselian` gives a `p`-subgroup of `Gal(M / N)` whose fixed field lies in `N(y)`.

Step (e), the tower. Let `C = M N(y)`. Then `C / N(y)` is finite Galois with a `p`-group (`isGalois_isPGroup_sup`). The field `F^h(y)` lies in `C`. So `Singularity.exists_artinSchreier_tower_le_of_isPGroup` gives a tower of Artin-Schreier steps from `N(y)` to `F^h(y)` inside `C`. The last part of the proof moves this tower from intermediate fields of `C / N(y)` to intermediate fields of `Ω / k`.

## The hypotheses

* `HenselizationDense` (Lemma 4.5.1) is a hypothesis of the main results. It is one of the eight hypotheses of `Singularity/Valuation/T1DescentAssembly.lean`.
* The number `p` is prime. The statement `ChainTower p r` has no such hypothesis. For `p = 0` it asks for `n₀ = 1` and a tower with no step, so `F^h = N`. This file does not treat that case.

## What is not proved

* `HenselizationDense` is not proved in this file.
* The case `p = 0` of `ChainTower` is not proved.
* Target T1 is not proved here.

## References

* The handbook, Volume 9, Section 4.5 (Lemma 4.5.1, Proposition 4.5.14, the facts (St1) to (St5), Lemma 4.5.16).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T1ChainTower

universe u

open T1DescentAssembly T1RationalChart T1LocalUniformization T1ChainTameDescent

/-! ### Intermediate fields of an intermediate field -/

section Lift

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {N : IntermediateField k Ω}
  {C : IntermediateField N Ω} {B : IntermediateField N C}

/-- An intermediate field of `C / B` as an intermediate field of `Ω / k`. -/
def toField (E : IntermediateField B C) : IntermediateField k Ω :=
  (lift (E.restrictScalars N)).restrictScalars k

theorem mem_toField {E : IntermediateField B C} {z : Ω} :
    z ∈ toField E ↔ ∃ h : z ∈ C, (⟨z, h⟩ : C) ∈ E := by
  constructor
  · intro hz
    have hC : z ∈ C := lift_le _ hz
    exact ⟨hC, (mem_lift (E := E.restrictScalars N) ⟨z, hC⟩).1 hz⟩
  · rintro ⟨hC, hE⟩
    exact (mem_lift (E := E.restrictScalars N) ⟨z, hC⟩).2 hE

theorem coe_mem_toField {E : IntermediateField B C} (c : C) :
    (c : Ω) ∈ toField E ↔ c ∈ E :=
  mem_toField.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨c.2, h⟩⟩

theorem toField_bot : toField (⊥ : IntermediateField B C) = (lift B).restrictScalars k := by
  ext z
  rw [mem_toField, mem_restrictScalars]
  constructor
  · rintro ⟨hC, hz⟩
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 hz
    refine (mem_lift (E := B) ⟨z, hC⟩).2 ?_
    rw [← hb]
    exact b.2
  · intro hz
    have hC : z ∈ C := lift_le _ hz
    exact ⟨hC, IntermediateField.mem_bot.2
      ⟨⟨⟨z, hC⟩, (mem_lift (E := B) ⟨z, hC⟩).1 hz⟩, rfl⟩⟩

/-- Adjoining an element to an intermediate field of `C / B` adjoins it over `k`. -/
theorem toField_sup_adjoin (E : IntermediateField B C) (θ : C) :
    toField (E ⊔ B⟮θ⟯) = toField E ⊔ k⟮(θ : Ω)⟯ := by
  have hB : B ≤ E.restrictScalars N := fun c hc => E.algebraMap_mem ⟨c, hc⟩
  have hN : N ≤ toField E := fun z hz =>
    (coe_mem_toField (E := E) (algebraMap N C ⟨z, hz⟩)).2
      ((E.restrictScalars N).algebraMap_mem ⟨z, hz⟩)
  have h1 : (E ⊔ B⟮θ⟯).restrictScalars N = E.restrictScalars N ⊔ N⟮θ⟯ := by
    rw [← restrictScalars_sup, restrictScalars_adjoin_eq_sup, ← sup_assoc, sup_eq_left.2 hB]
  rw [toField, h1, lift_sup, lift_adjoin_simple, ← restrictScalars_sup,
    restrictScalars_adjoin_eq_sup, ← sup_assoc]
  exact congrArg (· ⊔ k⟮(θ : Ω)⟯) (sup_eq_left.2 hN)

end Lift

/-! ### The compositum with the base change -/

section Compositum

variable (p : ℕ) [hp : Fact p.Prime] {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω]

omit hp in
/-- **The base change of the Galois closure.** Let `M / N` be finite Galois inside `Ω`, and let `TamePartAbsorbed p M N'` hold. Let `C = M N'`. Then `C / N'` is finite Galois, and its group is a `p`-group. -/
theorem isGalois_isPGroup_sup (M N' : IntermediateField N Ω) [FiniteDimensional N M]
    [IsGalois N M] (h : TamePartAbsorbed p M N') :
    IsGalois (restrict (le_sup_right : N' ≤ M ⊔ N')) (M ⊔ N' : IntermediateField N Ω) ∧
      FiniteDimensional (restrict (le_sup_right : N' ≤ M ⊔ N'))
        (M ⊔ N' : IntermediateField N Ω) ∧
      IsPGroup p ((M ⊔ N' : IntermediateField N Ω) ≃ₐ[restrict (le_sup_right : N' ≤ M ⊔ N')]
        (M ⊔ N' : IntermediateField N Ω)) := by
  obtain ⟨P, hP, hE⟩ := h
  set C := M ⊔ N' with hC
  set e := restrictAlgEquiv (le_sup_left : M ≤ C) with he
  have : IsGalois N (restrict (le_sup_left : M ≤ C)) := IsGalois.of_algEquiv e
  have : FiniteDimensional N (restrict (le_sup_left : M ≤ C)) := e.toLinearEquiv.finiteDimensional
  have hsup : restrict (le_sup_left : M ≤ C) ⊔ restrict (le_sup_right : N' ≤ C) = ⊤ :=
    lift_injective C (by rw [lift_sup, lift_restrict, lift_restrict, lift_top])
  have he' : ∀ m : M, (((e m : restrict (le_sup_left : M ≤ C)) : C) : Ω) = m := fun _ => rfl
  refine isGalois_isPGroup_of_fixedField_le p _ _ hsup
    (P := P.map (AlgEquiv.autCongr e).toMonoidHom) (hP.map _) ?_
  intro z hz
  rw [mem_restrict]
  have hz' : e.symm z ∈ fixedField P := by
    rw [mem_fixedField_iff] at hz ⊢
    intro σ hσ
    have h1 := hz (AlgEquiv.autCongr e σ) (Subgroup.mem_map_of_mem _ hσ)
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact h1
  have h2 := hE _ hz'
  rw [← he' (e.symm z), AlgEquiv.apply_symm_apply] at h2
  exact h2

end Compositum

/-! ### The residue field -/

section Residue

variable {k F : Type u} [Field k] [IsAlgClosed k] [Field F] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **The residue field is `k`.** Let `v` be a valuation of `F` and let `ι : k → F` be a ring homomorphism with `v (ι e) ≤ 1`. If each `u` with `v(u) ≤ 1` has `e` with `v(u - ι e) < 1`, then the residue field of `v` is isomorphic to `k`, so it is algebraically closed. -/
theorem isAlgClosed_residueField (v : Valuation F Γ₀) (ι : k →+* F)
    (h1 : ∀ e, v (ι e) ≤ 1)
    (h : ∀ u, v u ≤ 1 → ∃ e, v (u - ι e) < 1) :
    IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) := by
  let f : k →+* v.valuationSubring := ι.codRestrict v.valuationSubring h1
  let φ := (IsLocalRing.residue v.valuationSubring).comp f
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨e, he⟩ := h a a.2
    refine ⟨e, ?_⟩
    show Ideal.Quotient.mk _ (f e) = Ideal.Quotient.mk _ a
    rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]
    show v (ι e - (a : F)) < 1
    rw [Valuation.map_sub_swap]
    exact he
  exact IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩)

end Residue

/-! ### The tower -/

section Tower

variable {p r : ℕ}

/-- **The tower of the chain** (Volume 9, Proposition 4.5.14, part 2 of the handbook, steps (b), (c) and (e) of the proof). Let `p` be prime. Then the density `HenselizationDense` gives `ChainTower`.

Proof. Let `M` be the splitting field over `N` of the minimal polynomial of a primitive element of `K` over `k(x, t)`. Then `M / N` is finite Galois and `F^h ⊆ M`. Let `q` be the index of the kernel of the ramification character of `M / N`, and let `y_i ^ q = x_i`. The tame part of `M / N` is absorbed by `N(y)`. So `M N(y) / N(y)` is finite Galois with a `p`-group, and it contains `F^h(y)`. The tower of Artin-Schreier steps from `N(y)` to `F^h(y)` comes from `Singularity.exists_artinSchreier_tower_le_of_isPGroup`. -/
theorem chainTower_holds [hp : Fact p.Prime] (hD : HenselizationDense.{u} p r) :
    ChainTower.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x t hx hind hsep hdist
  classical
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set K₀ := adjoin k (insert t (Set.range x)) with hK₀
  set N := henselization W.valuation (K₀.map ι) with hN
  set Fh := henselization W.valuation ι.fieldRange with hFh
  have hNhens : IsHenselianIn W.valuation N := (isHenselizationIn_henselization _ _).isHenselianIn
  have hK₀N : ∀ a ∈ K₀, algebraMap K Ω a ∈ N := fun a ha =>
    (isHenselizationIn_henselization W.valuation _).le ⟨a, ha, rfl⟩
  have hNFh : N ≤ Fh := by
    refine IsHenselizationIn.mono ?_ (isHenselizationIn_henselization _ _)
      (isHenselizationIn_henselization _ _)
    intro z hz
    obtain ⟨a, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
  -- The finiteness of `K` over `K₀`.
  have hfin : FiniteDimensional K₀ K := by
    obtain ⟨S, hS'⟩ := hS.data.isFunctionField
    have htop : adjoin K₀ (S : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ adjoin k (S : Set K) := hS' ▸ IntermediateField.mem_top
      exact (adjoin_le_iff.2 (subset_adjoin K₀ (S : Set K)) :
        adjoin k (S : Set K) ≤ (adjoin K₀ (S : Set K)).restrictScalars k) ha
    have : FiniteDimensional K₀ (adjoin K₀ (S : Set K)) :=
      finiteDimensional_adjoin fun a _ => (Algebra.IsSeparable.isSeparable K₀ a).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  -- A primitive element `α` of `K` over `K₀`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ K
  set α' := algebraMap K Ω α with hα'
  let φ : K₀ →+* N := ((algebraMap K Ω).comp (algebraMap K₀ K)).codRestrict N fun a =>
    hK₀N a a.2
  set g : N[X] := (minpoly K₀ α).map φ with hg
  have hgsep : g.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K₀ α)
  have hg0 : g ≠ 0 := hgsep.ne_zero
  have hgα : aeval α' g = 0 := by
    have hcomp : (algebraMap N Ω).comp φ = (algebraMap K Ω).comp (algebraMap K₀ K) := rfl
    rw [hg, aeval_def, eval₂_map, hcomp, hα', ← hom_eval₂, ← aeval_def, minpoly.aeval,
      map_zero]
  have hαalg : IsAlgebraic N α' := ⟨g, hg0, hgα⟩
  -- The field `F^h` is `N(α)`.
  have hFhα : Fh ≤ N ⊔ k⟮α'⟯ := by
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      (isHenselianIn_sup_adjoin W.valuation hNhens hαalg) ?_
    intro z hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have htop : K₀ ⊔ k⟮α⟯ = ⊤ := by
      rw [← restrictScalars_adjoin_eq_sup, hα, restrictScalars_top]
    have hle : K₀ ⊔ k⟮α⟯ ≤ (N ⊔ k⟮α'⟯).comap ι := by
      refine sup_le (fun b hb => (le_sup_left : N ≤ N ⊔ k⟮α'⟯) (hK₀N b hb)) ?_
      rw [adjoin_simple_le_iff]
      exact (le_sup_right : k⟮α'⟯ ≤ N ⊔ k⟮α'⟯) (mem_adjoin_simple_self k α')
    exact hle (htop ▸ IntermediateField.mem_top : a ∈ K₀ ⊔ k⟮α⟯)
  -- The Galois closure `M` of `F^h` over `N`.
  set M : IntermediateField N Ω := adjoin N (g.rootSet Ω) with hM
  have : IsSplittingField N M g := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : IsGalois N M := IsGalois.of_separable_splitting_field hgsep
  have : FiniteDimensional N M := IsSplittingField.finiteDimensional M g
  have hαM : α' ∈ M := subset_adjoin _ _ ((mem_rootSet).2 ⟨hg0, hgα⟩)
  have hFhM : Fh ≤ M.restrictScalars k :=
    hFhα.trans (sup_le (fun z hz => M.algebraMap_mem ⟨z, hz⟩) (adjoin_simple_le_iff.2 hαM))
  -- The ramification character.
  have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
  have : HenselianLocalRing (W.comap (algebraMap N Ω)) := by
    have h := hNhens
    unfold IsHenselianIn at h
    rwa [ValuationSubring.valuationSubring_valuation] at h
  have hinv : ∀ (σ : M ≃ₐ[N] M) (z : M),
      W.valuation.comap (algebraMap M Ω) (σ z) = W.valuation.comap (algebraMap M Ω) z := by
    intro σ z
    simp only [Valuation.comap_apply]
    refine valuation_eq_of_isConjRoot_of_henselian W
      (IsIntegral.algebraMap (IsIntegral.of_finite N z)) ?_
    show minpoly N ((z : M) : Ω) = minpoly N ((σ z : M) : Ω)
    rw [← IntermediateField.minpoly_eq, ← IntermediateField.minpoly_eq]
    exact (minpoly.algEquiv_eq σ z).symm
  have hres : ∀ u : M, W.valuation.comap (algebraMap M Ω) u = 1 →
      ∃ c : N, W.valuation.comap (algebraMap M Ω) (u - algebraMap N M c) < 1 := by
    intro u hu
    obtain ⟨e, he⟩ := exists_sub_lt_one hS (le_of_eq hu)
    refine ⟨algebraMap k N e, ?_⟩
    have h1 : algebraMap M Ω (u - algebraMap N M (algebraMap k N e)) =
        algebraMap M Ω u - algebraMap k Ω e := by
      rw [map_sub]
      rfl
    rw [Valuation.comap_apply, h1]
    exact he
  have hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n := fun n hn =>
    exists_isPrimitiveRoot_of_isSepClosed p k hn
  set q := (ramificationCharacter (W.valuation.comap (algebraMap M Ω)) hinv hres).ker.index
    with hq
  have hqp : q.Coprime p := by
    have h := finrank_fixedField_ker_ramificationCharacter_coprime
      (W.valuation.comap (algebraMap M Ω)) hinv hres p
    rwa [finrank_fixedField_eq_index] at h
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.coprime_zero_left] at hqp
    exact hp.out.one_lt.ne' hqp
  -- The roots `y_i` and the field `N(y)`.
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (x i)) hq0
  set Y := adjoin k (Set.range y) with hY
  have hyN : ∀ i, y i ^ q ∈ N := fun i => by
    rw [hy i]
    exact hK₀N _ (subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hNYhens : IsHenselianIn W.valuation (N ⊔ Y) := isHenselianIn_sup hNhens hq0 hyN
  set N' : IntermediateField N Ω := extendScalars (le_sup_left : N ≤ N ⊔ Y) with hN'
  have : HenselianLocalRing (W.valuation.comap (algebraMap N' Ω)).valuationSubring := hNYhens
  have : IsSepClosed (IsLocalRing.ResidueField
      (W.valuation.comap (algebraMap N' Ω)).valuationSubring) := by
    let ιN : k →+* N' := (algebraMap k Ω).codRestrict N' fun e => (N ⊔ Y).algebraMap_mem e
    have : IsAlgClosed (IsLocalRing.ResidueField
        (W.valuation.comap (algebraMap N' Ω)).valuationSubring) := by
      refine isAlgClosed_residueField _ ιN (fun e => ?_) fun u hu => ?_
      · rcases eq_or_ne e 0 with rfl | he
        · rw [map_zero, map_zero]
          exact zero_le_one
        · exact le_of_eq (valuation_algebraMap_eq_one hS he)
      · obtain ⟨e, he⟩ := exists_sub_lt_one hS hu
        exact ⟨e, he⟩
    infer_instance
  have hyN' : ∀ i, y i ∈ N' := fun i =>
    (le_sup_right : Y ≤ N ⊔ Y) (subset_adjoin k _ ⟨i, rfl⟩)
  have hdiv : ∀ b : N, b ≠ 0 →
      ∃ y' ∈ N', W.valuation y' ^ q = W.valuation (algebraMap N Ω b) := by
    intro b hb
    have hbΩ : (b : Ω) ≠ 0 := fun h => hb (Subtype.ext h)
    obtain ⟨a, ha⟩ := exists_valuation_eq_laurentMonomial hD hS hx (hNFh b.2) hbΩ
    rw [valuation_laurentMonomial] at ha
    exact exists_valuation_pow_eq_of_monomial N' W.valuation (fun i => algebraMap K Ω (x i)) y
      hyN' hy a ha
  have htame : TamePartAbsorbed p M N' :=
    tamePartAbsorbed_of_henselian p M N' W.valuation hinv hres hroots dvd_rfl hqp hdiv
  -- The base change to `N(y)` and the tower.
  obtain ⟨hGal, hfin', hpg⟩ := isGalois_isPGroup_sup p M N' htame
  set C := M ⊔ N' with hC
  set N₁ := restrict (le_sup_right : N' ≤ C) with hN₁
  have hC1 : M.restrictScalars k ≤ C.restrictScalars k := fun z hz => (le_sup_left : M ≤ C) hz
  have hC2 : N ⊔ Y ≤ C.restrictScalars k := fun z hz => (le_sup_right : N' ≤ C) hz
  have hFYC : Fh ⊔ Y ≤ C.restrictScalars k := sup_le (hFhM.trans hC1) (le_sup_right.trans hC2)
  set F₀ : IntermediateField N Ω := extendScalars (le_sup_of_le_left hNFh : N ≤ Fh ⊔ Y)
    with hF₀
  have hF₀C : F₀ ≤ C := fun z hz => hFYC hz
  have hN₁F₁ : N₁ ≤ restrict hF₀C := by
    intro c hc
    rw [mem_restrict] at hc ⊢
    exact sup_le_sup_right hNFh Y hc
  have : CharP N₁ p := charP_of_injective_algebraMap (algebraMap N N₁).injective p
  obtain ⟨n, E, θ, hE0, hEn, hstep⟩ :=
    exists_artinSchreier_tower_le_of_isPGroup p hpg (extendScalars hN₁F₁)
  refine ⟨q, y, n, fun i => ((θ i : C) : Ω), fun i => toField (E i), hq0, hqp, hy, ?_, ?_, ?_⟩
  · show toField (E 0) = _
    rw [hE0, toField_bot, lift_restrict]
    rfl
  · intro i hi
    obtain ⟨h1, h2, h3, -⟩ := hstep i hi
    refine ⟨?_, fun h => h2 ((coe_mem_toField _).1 h), ?_⟩
    · have h := (coe_mem_toField (E := E i) (θ i ^ p - θ i)).2 h3
      push_cast at h
      exact h
    · show toField (E (i + 1)) = toField (E i) ⊔ k⟮((θ i : C) : Ω)⟯
      rw [h1, toField_sup_adjoin]
  · show toField (E n) = _
    rw [hEn]
    ext z
    rw [mem_toField]
    constructor
    · rintro ⟨hz, hzF⟩
      exact (mem_restrict hF₀C ⟨z, hz⟩).1 hzF
    · intro hz
      exact ⟨hFYC hz, (mem_restrict hF₀C ⟨z, hFYC hz⟩).2 hz⟩

/-- **The chain** (Volume 9, Proposition 4.5.14, parts 2 and 3 of the handbook). Let `p` be prime. Then the density `HenselizationDense` gives `ChainExists`. -/
theorem chainExists_of_henselizationDense [Fact p.Prime] (hD : HenselizationDense.{u} p r) :
    ChainExists.{u} p r :=
  chainExists_of_chainTower hD (chainTower_holds hD)

end Tower

end T1ChainTower

end Singularity
