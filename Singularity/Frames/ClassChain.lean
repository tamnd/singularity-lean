/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameGluingStep
import Singularity.Frames.FrameSliceCoeff
import Singularity.Frames.StableIdeals
import Singularity.Scheme.IdealSheafColon

/-!
# The class chain of a sequence of ideal sheaves

Let `P 0, P 1, …` be ideal sheaves on `X`, `𝔞` an ideal sheaf and `N` a natural number. The class chain is `Q 0 = P 0` and `Q (k + 1) = Q k 𝔞^N + P (k + 1)`. It is stable when the `P l` and `𝔞` are.

Let `ρ : Z ⟶ X` be a map from a Noetherian integral scheme. There is one `k₀` such that at every point `z` of `Z` where `𝔞` pulls back to `(w)` with `w ≠ 0`, every `P l` pulls back into `w^(l N) I` and some `P M` pulls back to `w^(M N) I`, the chain pulls back to `w^(k₀ N) I` at step `k₀`.

## The proof

The colons `K k = (Q k 𝒪_Z : 𝔞^(k N) 𝒪_Z)` increase with `k`, since `Q k 𝔞^N ⊆ Q (k + 1)`. As `Z` is Noetherian they are constant from some `k₀` on, and `k₀` can be chosen for finitely many sequences at once. At a point `z` as above, `Q k 𝒪_z ⊆ w^(k N) I` by induction on `k`, so `K k₀ 𝒪_z ⊆ I` because `w` is not a zero divisor. And `I ⊆ K M 𝒪_z ⊆ K k₀ 𝒪_z`, since `P M ⊆ Q M`. So `K k₀ 𝒪_z = I`, and `Q k₀ 𝒪_z = w^(k₀ N) K k₀ 𝒪_z = w^(k₀ N) I`.

## Main definitions

* `Singularity.classChain`: the chain `Q 0 = P 0`, `Q (k + 1) = Q k 𝔞^N + P (k + 1)`.

## Main results

* `Singularity.LinkFrame.IsStable.classChain`: the class chain of stable ideals is stable.
* `Singularity.exists_pullbackIdealAt_classChain_eq`: one step `k₀` at which the chain pulls back to `w^(k₀ N) I` at every point `z` as above.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Ring

variable {R : Type*} [CommRing R]

/-- `(I : J) J ⊆ I`. -/
theorem colon_mul_le_self (I J : Ideal R) : I.colon (J : Set R) * J ≤ I :=
  Ideal.mul_le.2 fun g hg h hh => by
    simpa [smul_eq_mul] using (Submodule.mem_colon.1 hg) h hh

/-- `H ⊆ (I : J)` when `H J ⊆ I`. -/
theorem le_colon_of_mul_le {H I J : Ideal R} (h : H * J ≤ I) : H ≤ I.colon (J : Set R) :=
  fun g hg => Submodule.mem_colon.2 fun x hx => by
    rw [smul_eq_mul]
    exact h (Ideal.mul_mem_mul hg hx)

end Ring

variable {X : Scheme.{u}}

/-- The class chain of a sequence `P` of ideal sheaves: `Q 0 = P 0` and `Q (k + 1) = Q k 𝔞^N + P (k + 1)`. -/
noncomputable def classChain (P : ℕ → X.IdealSheafData) (𝔞 : X.IdealSheafData) (N : ℕ) :
    ℕ → X.IdealSheafData
  | 0 => P 0
  | k + 1 => classChain P 𝔞 N k * 𝔞 ^ N ⊔ P (k + 1)

@[simp]
theorem classChain_zero (P : ℕ → X.IdealSheafData) (𝔞 : X.IdealSheafData) (N : ℕ) :
    classChain P 𝔞 N 0 = P 0 :=
  rfl

theorem classChain_succ (P : ℕ → X.IdealSheafData) (𝔞 : X.IdealSheafData) (N k : ℕ) :
    classChain P 𝔞 N (k + 1) = classChain P 𝔞 N k * 𝔞 ^ N ⊔ P (k + 1) :=
  rfl

/-- `P k ⊆ Q k`. -/
theorem le_classChain (P : ℕ → X.IdealSheafData) (𝔞 : X.IdealSheafData) (N : ℕ) :
    ∀ k, P k ≤ classChain P 𝔞 N k
  | 0 => le_rfl
  | _ + 1 => le_sup_right

/-- `Q k 𝔞^N ⊆ Q (k + 1)`. -/
theorem classChain_mul_le (P : ℕ → X.IdealSheafData) (𝔞 : X.IdealSheafData) (N k : ℕ) :
    classChain P 𝔞 N k * 𝔞 ^ N ≤ classChain P 𝔞 N (k + 1) :=
  le_sup_left

/-- The class chain of stable ideals is stable. -/
theorem LinkFrame.IsStable.classChain {k : Type u} [Field k] {A : LinkFrame.{u} k}
    {P : ℕ → A.X.IdealSheafData} {𝔞 : A.X.IdealSheafData} (hP : ∀ l, A.IsStable (P l))
    (h𝔞 : A.IsStable 𝔞) (N : ℕ) : ∀ m, A.IsStable (Singularity.classChain P 𝔞 N m)
  | 0 => hP 0
  | m + 1 => ((LinkFrame.IsStable.classChain hP h𝔞 N m).mul (h𝔞.pow N)).sup (hP (m + 1))

section Pullback

variable {Z : Scheme.{u}} (ρ : Z ⟶ X)

/-- The colon `K k = (Q k 𝒪_Z : 𝔞^(k N) 𝒪_Z)` on `Z`. -/
noncomputable def classChainColon [IsLocallyNoetherian Z] (P : ℕ → X.IdealSheafData)
    (𝔞 : X.IdealSheafData) (N k : ℕ) : Z.IdealSheafData :=
  ((classChain P 𝔞 N k).comap ρ).colon ((𝔞.comap ρ) ^ (k * N))

theorem stalkIdeal_classChainColon [IsLocallyNoetherian Z] (P : ℕ → X.IdealSheafData)
    (𝔞 : X.IdealSheafData) (N k : ℕ) (z : Z) :
    stalkIdeal (classChainColon ρ P 𝔞 N k) z = (pullbackIdealAt ρ (classChain P 𝔞 N k) z).colon
      ((pullbackIdealAt ρ 𝔞 z ^ (k * N) : Ideal _) : Set (Z.presheaf.stalk z)) := by
  rw [classChainColon, stalkIdeal_colon, stalkIdeal_comap, stalkIdeal_pow, stalkIdeal_comap]

/-- The colons `K k` increase with `k`. -/
theorem classChainColon_mono [IsLocallyNoetherian Z] (P : ℕ → X.IdealSheafData)
    (𝔞 : X.IdealSheafData) (N : ℕ) : Monotone (classChainColon ρ P 𝔞 N) := by
  refine monotone_nat_of_le_succ fun k => le_of_stalkIdeal_le fun z => ?_
  rw [stalkIdeal_classChainColon, stalkIdeal_classChainColon]
  refine le_colon_of_mul_le ?_
  calc _ = (pullbackIdealAt ρ (classChain P 𝔞 N k) z).colon
          ((pullbackIdealAt ρ 𝔞 z ^ (k * N) : Ideal _) : Set (Z.presheaf.stalk z)) *
          pullbackIdealAt ρ 𝔞 z ^ (k * N) * pullbackIdealAt ρ 𝔞 z ^ N := by
        rw [add_mul, one_mul, pow_add, mul_assoc]
    _ ≤ pullbackIdealAt ρ (classChain P 𝔞 N k) z * pullbackIdealAt ρ 𝔞 z ^ N :=
        Ideal.mul_mono_left (colon_mul_le_self _ _)
    _ = pullbackIdealAt ρ (classChain P 𝔞 N k * 𝔞 ^ N) z := by
        rw [pullbackIdealAt_mul, pullbackIdealAt_pow]
    _ ≤ _ := pullbackIdealAt_mono (classChain_mul_le P 𝔞 N k) ρ z

/-- At a point where `𝔞` pulls back to `(w)` and every `P l` pulls back into `w^(l N) I`, the chain pulls back into `w^(k N) I`. -/
theorem pullbackIdealAt_classChain_le {P : ℕ → X.IdealSheafData} {𝔞 : X.IdealSheafData} {N : ℕ}
    {z : Z} {w : Z.presheaf.stalk z} {I : Ideal (Z.presheaf.stalk z)}
    (hw : pullbackIdealAt ρ 𝔞 z = Ideal.span {w})
    (hP : ∀ l, pullbackIdealAt ρ (P l) z ≤ Ideal.span {w ^ (l * N)} * I) :
    ∀ k, pullbackIdealAt ρ (classChain P 𝔞 N k) z ≤ Ideal.span {w ^ (k * N)} * I
  | 0 => hP 0
  | k + 1 => by
    rw [classChain_succ, pullbackIdealAt_sup, pullbackIdealAt_mul, pullbackIdealAt_pow, hw]
    refine sup_le ?_ (hP (k + 1))
    calc _ ≤ Ideal.span {w ^ (k * N)} * I * Ideal.span {w} ^ N :=
          Ideal.mul_mono_left (pullbackIdealAt_classChain_le hw hP k)
      _ = Ideal.span {w ^ ((k + 1) * N)} * I := by
          rw [Ideal.span_singleton_pow, mul_right_comm, Ideal.span_singleton_mul_span_singleton,
            ← pow_add, add_mul, one_mul]

/-- **One step for all centres** (8c2). Let `ρ : Z ⟶ X` be a map from a Noetherian integral scheme, `P i` finitely many sequences of ideal sheaves on `X`, `𝔞` an ideal sheaf and `N` a natural number. There is one `k₀` such that at every point `z` of `Z` where `𝔞` pulls back to `(w)` with `w ≠ 0`, every `P i l` pulls back into `w^(l N) I_i` and some `P i M` pulls back to `w^(M N) I_i`, the class chain of `P i` pulls back to `w^(k₀ N) I_i`. -/
theorem exists_pullbackIdealAt_classChain_eq {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z]
    (ρ : Z ⟶ X) {ι : Type*} [Finite ι] (P : ι → ℕ → X.IdealSheafData) (𝔞 : X.IdealSheafData)
    (N : ℕ) : ∃ k₀ : ℕ, ∀ (z : Z) (w : Z.presheaf.stalk z) (I : ι → Ideal (Z.presheaf.stalk z)),
      w ≠ 0 → pullbackIdealAt ρ 𝔞 z = Ideal.span {w} →
      (∀ i l, pullbackIdealAt ρ (P i l) z ≤ Ideal.span {w ^ (l * N)} * I i) →
      (∀ i, ∃ M, pullbackIdealAt ρ (P i M) z = Ideal.span {w ^ (M * N)} * I i) →
      ∀ i, pullbackIdealAt ρ (classChain (P i) 𝔞 N k₀) z = Ideal.span {w ^ (k₀ * N)} * I i := by
  choose K hK using fun i => exists_forall_le_of_monotone (classChainColon_mono ρ (P i) 𝔞 N)
  obtain ⟨k₀, hk₀⟩ := Finite.exists_le K
  have hstab (i : ι) (n : ℕ) : classChainColon ρ (P i) 𝔞 N n ≤ classChainColon ρ (P i) 𝔞 N k₀ :=
    (hK i n).trans (classChainColon_mono ρ (P i) 𝔞 N (hk₀ i))
  refine ⟨k₀, fun z w I hw0 hw hle hM i => ?_⟩
  set m := k₀ * N
  have hcol := stalkIdeal_classChainColon ρ (P i) 𝔞 N k₀ z
  rw [hw, Ideal.span_singleton_pow] at hcol
  have hQ := pullbackIdealAt_classChain_le ρ hw (hle i) k₀
  -- `K k₀ 𝒪_z ⊆ I`.
  have hKI : stalkIdeal (classChainColon ρ (P i) 𝔞 N k₀) z ≤ I i := by
    intro g hg
    rw [hcol, Submodule.mem_colon] at hg
    have h := hQ (hg _ (Ideal.mem_span_singleton_self _))
    rw [smul_eq_mul, Ideal.mem_span_singleton_mul] at h
    obtain ⟨x, hx, hxg⟩ := h
    have hgx : g = x := mul_left_cancel₀ (pow_ne_zero _ hw0) (by rw [hxg, mul_comm])
    exact hgx ▸ hx
  -- `I ⊆ K M 𝒪_z ⊆ K k₀ 𝒪_z`.
  have hIK : I i ≤ stalkIdeal (classChainColon ρ (P i) 𝔞 N k₀) z := by
    obtain ⟨M, hPM⟩ := hM i
    refine le_trans ?_ (stalkIdeal_mono (hstab i M) z)
    rw [stalkIdeal_classChainColon, hw, Ideal.span_singleton_pow]
    refine le_colon_of_mul_le ?_
    rw [mul_comm, ← hPM]
    exact pullbackIdealAt_mono (le_classChain (P i) 𝔞 N M) ρ z
  have hKeq := le_antisymm hKI hIK
  refine le_antisymm hQ ?_
  rw [← hKeq, hcol, mul_comm]
  exact colon_mul_le_self _ _

end Pullback

end Singularity
