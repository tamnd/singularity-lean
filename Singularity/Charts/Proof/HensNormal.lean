/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Bridges
import Singularity.Charts.Proof.StableTorus
import Singularity.Monomialization.Wild.HenselDatumOut
import Singularity.Monomialization.Wild.NormalModel

/-!
# Normality of Hensel closures

This file proves that the Hensel closure of a normal subring of `𝒪` is normal. It is the bridge from the normality of the ring `C.ring[a]` of a chart and a tuple to the normality of `H(C, a)`, which the existence of specializations of patch rings needs (route Θ for Statement C♭, item Θ3, existence part).

## Main results

* `Charts.div_mem_of_isIntegral`: in a normal subalgebra `R` of `Ω`, a quotient of elements of `R` that is integral over `R` lies in `R`.
* `Charts.isIntegrallyClosed_iSup_of_isChain`: the union of a nonempty chain of normal subalgebras of `Ω` is normal.
* `Charts.isIntegrallyClosed_hensClosure_toSubring`, `Charts.isIntegrallyClosed_hensClosure`: the Hensel closure of a normal subring of `𝒪` that contains `k` is normal.
* `Charts.isIntegrallyClosed_chartHenselSubring`: `H(C, a)` is normal when `C.ring[a]` is normal and lies in `𝒪`.

## The proof

Take the subalgebras `A` of `Hens(B)` that are normal and equal to their local ring at the centre, so that they hold the inverses of their elements of absolute value `1`. The local ring of `B` is one of them, by the étale ascent of normality with the polynomial `X` (`Monomialization.isIntegrallyClosed_localRing_adjoin_insert_of_monic`). A nonempty chain of them has its union among them: an integral equation of a quotient has finitely many coefficients, and they lie in one member of the chain. By Zorn's lemma there is a maximal one, `M`. It is Hensel closed: the inverses are there since `M` is its own local ring, and for a Hensel root `ϑ` over `M` the local ring of `M[ϑ]` is again normal by the étale ascent, and lies in `Hens(B)`, so it is `M` by maximality. So `Hens(B) ≤ M`, and `M = Hens(B)` is normal.
-/

open NNReal Polynomial Singularity.Monomialization

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- In a normal subalgebra `R` of `Ω`, a quotient `a / b` of elements of `R` that is integral over `R` lies in `R`. -/
theorem div_mem_of_isIntegral {R : Subalgebra k Ω} [IsIntegrallyClosed R] {a b : Ω}
    (ha : a ∈ R) (hb : b ∈ R) (h : IsIntegral R (a / b)) : a / b ∈ R := by
  set K := IntermediateField.adjoin k (R : Set Ω)
  have hRK : R ≤ K.toSubalgebra := fun x hx => IntermediateField.subset_adjoin k _ hx
  let : Algebra R K := (Subalgebra.inclusion hRK).toRingHom.toAlgebra
  have : IsScalarTower R K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).2 (Subalgebra.inclusion_injective hRK)
  have hdiv : ∀ z : K, ∃ a ∈ R, ∃ b ∈ R, (z : Ω) = a / b := fun z => by
    obtain ⟨a, ha, b, hb, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_eq] at ha hb
    exact ⟨a, ha, b, hb, hz⟩
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨a, ha, b, hb, hz⟩ := hdiv z
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz
  have hz : a / b ∈ K :=
    div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)
  have hzI : IsIntegral R (⟨a / b, hz⟩ : K) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K Ω) Subtype.val_injective).1 h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzI
  have hya : (y : Ω) = a / b := congrArg Subtype.val hy
  exact hya ▸ y.2

/-- An element of the union of a nonempty chain of subalgebras lies in one of them. -/
theorem mem_iSup_of_isChain {c : Set (Subalgebra k Ω)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (x : Ω) :
    x ∈ (⨆ A : c, (A : Subalgebra k Ω)) ↔ ∃ A ∈ c, x ∈ A := by
  have : Nonempty c := hne.to_subtype
  rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed (directedOn_iff_directed.1 hc.directedOn),
    Set.mem_iUnion]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, A.2, hA⟩, fun ⟨A, hA, hx⟩ => ⟨⟨A, hA⟩, hx⟩⟩

/-- Finitely many elements of the union of a nonempty chain of subalgebras lie in one of them. -/
theorem exists_finset_subset_of_isChain {c : Set (Subalgebra k Ω)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ (⨆ A : c, (A : Subalgebra k Ω))) :
    ∃ A ∈ c, ∀ x ∈ s, x ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, hA, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert x s _ ih =>
    obtain ⟨A, hA, hsA⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨B, hB, hxB⟩ := (mem_iSup_of_isChain hc hne x).1 (hs x (Finset.mem_insert_self x s))
    rcases hc.total hA hB with h | h
    · exact ⟨B, hB, fun y hy => (Finset.mem_insert.1 hy).elim (fun h' => h' ▸ hxB)
        fun hy => h (hsA y hy)⟩
    · exact ⟨A, hA, fun y hy => (Finset.mem_insert.1 hy).elim (fun h' => h' ▸ h hxB)
        fun hy => hsA y hy⟩

/-- **Normality of a union.** The union of a nonempty chain of normal subalgebras of `Ω` is normal: an integral equation of a quotient has finitely many coefficients, which lie, with the numerator and the denominator, in one member of the chain. -/
theorem isIntegrallyClosed_iSup_of_isChain {c : Set (Subalgebra k Ω)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (hn : ∀ A ∈ c, IsIntegrallyClosed A) :
    IsIntegrallyClosed (⨆ A : c, (A : Subalgebra k Ω)) := by
  classical
  refine isIntegrallyClosed_of_forall_div_mem fun a ha b hb hab => ?_
  obtain ⟨p, hpm, hp⟩ := hab
  obtain ⟨A, hA, hsA⟩ := exists_finset_subset_of_isChain hc hne
    (insert a (insert b (p.support.image fun n => (p.coeff n : Ω)))) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨n, -, rfl⟩
      · exact ha
      · exact hb
      · exact (p.coeff n).2)
  have haA : a ∈ A := hsA a (Finset.mem_insert_self _ _)
  have hbA : b ∈ A := hsA b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcA : ∀ n, (p.coeff n : Ω) ∈ A := fun n => by
    by_cases hn : n ∈ p.support
    · exact hsA _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hn)))
    · rw [Polynomial.notMem_support_iff.1 hn, ZeroMemClass.coe_zero]
      exact A.zero_mem
  have := hn A hA
  have hI : IsIntegral A (a / b) := by
    refine isIntegral_of_monic_of_coeff_mem_range (hpm.map (algebraMap _ Ω))
      (fun n => ⟨⟨_, hcA n⟩, ?_⟩) ?_
    · rw [Polynomial.coeff_map]
      rfl
    · rw [Polynomial.eval_map]
      exact hp
  exact (mem_iSup_of_isChain hc hne _).2 ⟨A, hA, div_mem_of_isIntegral haA hbA hI⟩

/-- **Normality of a Hensel closure.** If `B` is a normal subalgebra of `Ω` with `|b| ≤ 1` on `B`, then the Hensel closure of `B` is normal. -/
theorem isIntegrallyClosed_hensClosure_toSubring {B : Subalgebra k Ω} [IsIntegrallyClosed B]
    (hB : ∀ b ∈ B, absVal b ≤ 1) : IsIntegrallyClosed (hensClosure B.toSubring) := by
  set H := hensClosure B.toSubring
  have hH := isHenselClosed_hensClosure B.toSubring
  have hH1 : ∀ x ∈ H, absVal x ≤ 1 := fun x hx =>
    (Valuation.mem_integer_iff _ _).1 (hensClosure_le_integer
      (fun y hy => (Valuation.mem_integer_iff _ _).2 (hB y hy)) hx)
  let HA : Subalgebra k Ω :=
    { H with algebraMap_mem' := fun c => le_hensClosure _ (B.algebraMap_mem c) }
  let 𝒜 : Set (Subalgebra k Ω) :=
    {A | (A : Set Ω) ⊆ H ∧ localRing A = A ∧ IsIntegrallyClosed A}
  -- the local ring of `B` is in `𝒜`
  have hbase : localRing B ∈ 𝒜 := by
    have hX : ∀ n, (X : Ω[X]).coeff n ∈ B := fun n => by
      rw [coeff_X]
      split_ifs
      exacts [B.one_mem, B.zero_mem]
    have h := isIntegrallyClosed_localRing_adjoin_insert_of_monic hB monic_X hX
      (eval_X (x := (0 : Ω))) (by rw [derivative_X, eval_one, map_one])
    rw [Set.insert_eq_of_mem B.zero_mem, Algebra.adjoin_eq] at h
    exact ⟨hH.localRing_subset fun x hx => le_hensClosure _ hx, localRing_localRing B, h⟩
  -- a nonempty chain in `𝒜` has its union in `𝒜`
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒜, ∀ z ∈ c, z ≤ ub := by
    intro c hc𝒜 hc y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨⨆ A : c, (A : Subalgebra k Ω), ⟨fun x hx => ?_, ?_,
      isIntegrallyClosed_iSup_of_isChain hc hne fun A hA => (hc𝒜 hA).2.2⟩,
      fun z hz => le_iSup (fun A : c => (A : Subalgebra k Ω)) ⟨z, hz⟩⟩
    · obtain ⟨A, hA, hxA⟩ := (mem_iSup_of_isChain hc hne x).1 hx
      exact (hc𝒜 hA).1 hxA
    · refine le_antisymm ?_ fun x hx => mem_localRing_of_mem hx
      rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
      obtain ⟨A, hA, haA⟩ := (mem_iSup_of_isChain hc hne a).1 ha
      obtain ⟨A', hA', hsA'⟩ := (mem_iSup_of_isChain hc hne s).1 hs
      have key : ∀ A'' ∈ c, a ∈ A'' → s ∈ A'' →
          a / s ∈ (⨆ A : c, (A : Subalgebra k Ω)) := fun A'' h'' ha'' hs'' => by
        refine (mem_iSup_of_isChain hc hne _).2 ⟨A'', h'', ?_⟩
        rw [← (hc𝒜 h'').2.1]
        exact mem_localRing.2 ⟨a, ha'', s, hs'', hs1, rfl⟩
      rcases hc.total hA hA' with h | h
      exacts [key A' hA' (h haA) hsA', key A hA haA (h hsA')]
  obtain ⟨M, hBM, hM⟩ := zorn_le_nonempty₀ 𝒜 hchain _ hbase
  obtain ⟨hMH, hMl, hMn⟩ := hM.1
  have hM1 : ∀ x ∈ M, absVal x ≤ 1 := fun x hx => hH1 x (hMH hx)
  -- `M` is Hensel closed
  have hMc : IsHenselClosed M.toSubring := by
    refine ⟨fun s hs hs1 => ?_, fun P hPm hP ϑ hϑ hP' hϑ₀ => ?_⟩
    · show s⁻¹ ∈ M
      rw [← hMl]
      exact mem_localRing.2 ⟨1, M.one_mem, s, hs, hs1, (one_div s).symm⟩
    · obtain ⟨ϑ₀, hϑ₀M, hϑϑ₀⟩ := hϑ₀
      have hϑH : ϑ ∈ H := hH.2 P hPm (fun i => hMH (hP i)) ϑ hϑ hP' ⟨ϑ₀, hMH hϑ₀M, hϑϑ₀⟩
      have hadj : Algebra.adjoin k (insert ϑ (M : Set Ω)) ≤ HA :=
        Algebra.adjoin_le (Set.insert_subset hϑH fun x hx => hMH hx)
      have hM' : localRing (Algebra.adjoin k (insert ϑ (M : Set Ω))) ∈ 𝒜 :=
        ⟨hH.localRing_subset fun x hx => hadj hx, localRing_localRing _,
          isIntegrallyClosed_localRing_adjoin_insert_of_monic hM1 hPm hP hϑ hP'⟩
      have hMM' : M ≤ localRing (Algebra.adjoin k (insert ϑ (M : Set Ω))) := fun x hx =>
        mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
      exact hM.2 hM' hMM' (mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hHM : H ≤ M.toSubring := hensClosure_le (fun x hx => hBM (mem_localRing_of_mem hx)) hMc
  let e : M ≃+* H :=
    { toFun := fun x => ⟨x, hMH x.2⟩
      invFun := fun x => ⟨x, hHM x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegrallyClosed.of_equiv e

/-- **Normality of a Hensel closure**, for subrings. If `D` is a normal subring of `𝒪` that contains the image of `k`, then `Hens(D)` is normal. -/
theorem isIntegrallyClosed_hensClosure {D : Subring Ω} (hD : D ≤ (absVal (κ := κ)).integer)
    (hk : ∀ c : k, algebraMap k Ω c ∈ D) (hn : IsIntegrallyClosed D) :
    IsIntegrallyClosed (hensClosure D) := by
  let B : Subalgebra k Ω := { D with algebraMap_mem' := hk }
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv (R := D)
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact isIntegrallyClosed_hensClosure_toSubring (B := B) fun b hb =>
    (Valuation.mem_integer_iff _ _).1 (hD hb)

/-- **Normality of `H(C, a)`.** If the ring `C.ring[a]` of a chart `C` and a tuple `a` is normal and lies in `𝒪`, then `H(C, a)` is normal. -/
theorem isIntegrallyClosed_chartHenselSubring {C : Chart k κ} {N : ℕ} {a : Fin N → Ω}
    (hC : ∀ f ∈ C.ring, absVal f ≤ 1) (ha : ∀ i, absVal (a i) ≤ 1)
    (hn : IsIntegrallyClosed (Subring.closure ((C.ring : Set Ω) ∪ Set.range a))) :
    IsIntegrallyClosed (chartHenselSubring C a) := by
  refine isIntegrallyClosed_hensClosure (k := k) (Subring.closure_le.2 (Set.union_subset
    (fun f hf => (Valuation.mem_integer_iff _ _).2 (hC f hf)) ?_))
    (fun c => Subring.subset_closure (Or.inl (C.ring.algebraMap_mem c))) hn
  rintro _ ⟨i, rfl⟩
  exact (Valuation.mem_integer_iff _ _).2 (ha i)

end Singularity.Charts
