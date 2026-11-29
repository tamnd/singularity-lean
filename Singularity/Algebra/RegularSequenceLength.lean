/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Maximal regular sequences have the same length

This file proves a part of the local theory that Volume 1, Theorem 5.2.5 of the handbook needs. Let `R` be a Noetherian local ring with maximal ideal `m`, and let `M` be a finite nonzero `R`-module. The file proves that all the maximal `M`-regular sequences in `m` have the same length, the depth of `M`. It also proves the inequality `depth M ≤ dim R/p` for each associated prime `p` of `M` ([Mat, Theorem 17.2]). Thus `depth M ≤ dim M`. For a local ring `R` with `depth R = dim R`, it follows that `dim R/p = dim R` for each associated prime `p` of `R`, and that each associated prime of `R` is a minimal prime ([Mat, Theorem 17.3 (i)]).

Mathlib defines the depth `IsLocalRing.depth M` with `Ext`: it is the least `n` with `Ext^n(k, M) ≠ 0`, where `k` is the residue field. By the theorem of Rees in Mathlib, it is also the supremum of the lengths of the `M`-regular sequences in `m`. Mathlib does not prove that a maximal regular sequence has this length. This file proves it.

The proof is by induction on the length of the sequence. A sequence `x_1, ..., x_n` in `m` is maximal if no element of `m` is regular on `M/(x_1, ..., x_n)M`. For `n = 0`, the depth is `0` if and only if no element of `m` is regular on `M`. This follows from `Hom(k, M) = Ext^0(k, M)` and from the theorem of Mathlib that `Hom(N, M) = 0` if and only if the annihilator of `N` contains an `M`-regular element. For the inductive step, let `x` be `M`-regular in `m`. The long exact sequence of `Ext(k, -)` for `0 → M → M → M/xM → 0` gives `depth M - 1 ≤ depth M/xM`. If `x, x_2, ..., x_n` is a maximal `M`-regular sequence, then `x_2, ..., x_n` is a maximal `M/xM`-regular sequence, so `depth M/xM = n - 1` by induction. Thus `depth M ≤ n`. The sequence itself gives `n ≤ depth M`.

The inequality `depth M ≤ dim R/p` is also proved by induction on the length of a regular sequence. Let `x` be `M`-regular in `m`, and let `p` be an associated prime of `M`. Let `H` be the submodule of the elements of `M` killed by `p`. Then `H ≠ 0`, so `H ≠ xH` by the lemma of Nakayama. Let `u` be in `H` and not in `xH`. Then `u` is not in `xM`, because `x` is `M`-regular. So the image of `u` in `M/xM` is not zero, and `p + xR` kills it. Thus `p + xR` is contained in an associated prime `q` of `M/xM`. The element `x` is not in `p`, so `p < q`, and `dim R/q + 1 ≤ dim R/p`.

## Main results

* `Singularity.Algebra.ringKrullDim_quotient_add_one_le_of_lt`: if `p < q` are primes, then `dim R/q + 1 ≤ dim R/p`.
* `Singularity.Algebra.exists_isAssociatedPrime_quotSMulTop_of_isSMulRegular`: if `p` is an associated prime of `M` and `x ∈ m` is `M`-regular, then there is an associated prime `q` of `M/xM` that contains `p` and `x`.
* `Singularity.Algebra.length_le_ringKrullDim_quotient_of_isRegular`: the length of an `M`-regular sequence in `m` is at most `dim R/p` for each associated prime `p` of `M`.
* `Singularity.Algebra.depth_le_ringKrullDim_quotient_of_isAssociatedPrime`: `depth M ≤ dim R/p` for each associated prime `p` of `M` ([Mat, Theorem 17.2]).
* `Singularity.Algebra.depth_le_supportDim`, `Singularity.Algebra.depth_lt_top`: `depth M ≤ dim M`, so the depth is finite.
* `Singularity.Algebra.depth_eq_zero_iff_forall_not_isSMulRegular`: `depth M = 0` if and only if no element of `m` is `M`-regular.
* `Singularity.Algebra.depth_sub_one_le_depth_quotSMulTop`: `depth M - 1 ≤ depth M/xM` for each `x`.
* `Singularity.Algebra.depth_eq_length_of_isRegular_of_maximal`: a maximal `M`-regular sequence in `m` has length `depth M`.
* `Singularity.Algebra.length_eq_length_of_isRegular_of_maximal`: two maximal `M`-regular sequences in `m` have the same length.
* `Singularity.Algebra.exists_isRegular_append_maximal`: each `M`-regular sequence in `m` extends to a maximal one. So maximal sequences exist.
* `Singularity.Algebra.ringKrullDim_quotient_eq_of_depth_eq`, `Singularity.Algebra.mem_minimalPrimes_of_depth_eq`: if `depth R = dim R`, then `dim R/p = dim R` for each associated prime `p` of `R`, and `p` is a minimal prime ([Mat, Theorem 17.3 (i)]).

## What is not proved

The dimension formula `ht P + dim R/P = dim R` for a Cohen-Macaulay local ring `R` is not proved. Its proof in [Mat, Theorem 17.4] needs two more facts. The first is that `R/(x_1, ..., x_n)` is Cohen-Macaulay of dimension `dim R - n` for an `R`-regular sequence `x_1, ..., x_n`. This follows from the results here and from `Module.supportDim_add_length_eq_supportDim_of_isRegular` of Mathlib. The second is that the localization `R_P` is Cohen-Macaulay, with `ht P = depth R_P`. This needs the behaviour of regular sequences and of depth under localization, which is not in this file. The results here are stated for a module `M` in a universe `v` with `Small.{v} R`, as in Mathlib. This holds when `M` and `R` are in the same universe.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Section 16 and Section 17.
* [BH] W. Bruns, J. Herzog, Cohen-Macaulay rings, Section 1.2.
-/

universe v u

open IsLocalRing RingTheory.Sequence Ideal Module Pointwise

namespace Singularity.Algebra

variable {R : Type u} [CommRing R]

/-! ### Dimension of quotients by primes -/

/-- Let `p < q` be primes of `R`. Then `dim R/q + 1 ≤ dim R/p`. -/
theorem ringKrullDim_quotient_add_one_le_of_lt {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (h : p < q) : ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨x, hxq, hxp⟩ := IsConcreteLE.exists_of_lt h
  rw [← supportDim_quotient_eq_ringKrullDim, ← supportDim_quotient_eq_ringKrullDim]
  have hmin : ∀ P ∈ (annihilator R (R ⧸ p)).minimalPrimes, x ∉ P := by
    intro P hP hxP
    rw [Ideal.annihilator_quotient] at hP
    have hPp : P ≤ p := hP.2 ⟨inferInstance, le_rfl⟩ hP.1.2
    exact hxp (hPp hxP)
  refine le_trans ?_ (supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes hmin)
  have hsub : support R (R ⧸ q) ⊆ support R (QuotSMulTop x (R ⧸ p)) := by
    rw [support_quotSMulTop, support_eq_zeroLocus, support_eq_zeroLocus,
      Ideal.annihilator_quotient, Ideal.annihilator_quotient]
    intro P hP
    refine ⟨fun r hr => hP (h.le hr), ?_⟩
    simpa [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] using hP hxq
  gcongr
  exact Order.krullDim_le_of_strictMono (fun a ↦ ⟨a.1, hsub a.2⟩) (fun {_ _} lt ↦ lt)

/-! ### Associated primes and regular elements -/

/-- An associated prime of `M` contains no `M`-regular element. -/
theorem notMem_of_isAssociatedPrime_of_isSMulRegular [IsNoetherianRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {p : Ideal R} (hp : IsAssociatedPrime p M) {x : R}
    (reg : IsSMulRegular M x) : x ∉ p := by
  intro hx
  have hmem : x ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := Set.mem_biUnion hp hx
  rw [biUnion_associatedPrimes_eq_compl_regular] at hmem
  exact hmem reg

/-- Let `p` be an associated prime of a finite module `M` over a Noetherian local ring, and let `x` in the maximal ideal be `M`-regular. Then there is an associated prime `q` of `M/xM` that contains `p` and `x` ([Mat, proof of Theorem 17.2]). -/
theorem exists_isAssociatedPrime_quotSMulTop_of_isSMulRegular [IsLocalRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] {p : Ideal R}
    (hp : IsAssociatedPrime p M) {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    ∃ q : Ideal R, IsAssociatedPrime q (QuotSMulTop x M) ∧ p ≤ q ∧ x ∈ q := by
  obtain ⟨hpp, m0, hm0⟩ := (isAssociatedPrime_iff).mp hp
  let H := Submodule.torsionBySet R M (p : Set R)
  have hm0H : m0 ∈ H := by
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    have ha' : a ∈ (⊥ : Submodule R M).colon {m0} := hm0 ▸ ha
    simpa [Submodule.mem_colon_singleton] using ha'
  have hm0ne : m0 ≠ 0 := by
    rintro rfl
    apply hpp.ne_top
    rw [hm0]
    ext r
    simp [Submodule.mem_colon_singleton]
  have : Nontrivial H := ⟨⟨⟨m0, hm0H⟩, 0, fun h => hm0ne (congrArg Subtype.val h)⟩⟩
  have hne := Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator (M := H)
    (maximalIdeal_le_jacobson _ hx)
  obtain ⟨u, hu⟩ : ∃ u : H, u ∉ x • (⊤ : Submodule R H) := by
    by_contra! hall
    exact hne (Eq.symm (eq_top_iff.mpr fun u _ => hall u))
  have hu0 : (Submodule.Quotient.mk (u : M) : QuotSMulTop x M) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h0
    obtain ⟨v, -, hv⟩ := h0
    apply hu
    rw [Submodule.mem_smul_pointwise_iff_exists]
    have hvH : v ∈ H := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      refine reg ?_
      change x • a • v = x • (0 : M)
      rw [smul_zero, smul_comm, hv]
      exact (Submodule.mem_torsionBySet_iff _ _).mp u.2 ⟨a, ha⟩
    exact ⟨⟨v, hvH⟩, Submodule.mem_top, Subtype.ext hv⟩
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hu0
  refine ⟨q, hq, fun a ha => hle ?_, hle ?_⟩
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      (Submodule.mem_torsionBySet_iff _ _).mp u.2 ⟨a, ha⟩, Submodule.Quotient.mk_zero]
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-! ### Regular sequences and the dimension of `R/p` -/

/-- Let `M` be a finite module over a Noetherian local ring `R`, and let `p` be an associated prime of `M`. Then the length of each `M`-regular sequence in the maximal ideal is at most `dim R/p`. -/
theorem length_le_ringKrullDim_quotient_of_isRegular [IsLocalRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (rs : List R)
    (reg : IsRegular M rs) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) {p : Ideal R}
    (hp : IsAssociatedPrime p M) : (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs generalizing M p with
  | nil =>
    have := hp.isPrime
    have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.isPrime.ne_top
    simpa using ringKrullDim_nonneg_of_nontrivial
  | cons x rs ih =>
    rw [isRegular_cons_iff] at reg
    have hx : x ∈ maximalIdeal R := mem x List.mem_cons_self
    obtain ⟨q, hq, hpq, hxq⟩ := exists_isAssociatedPrime_quotSMulTop_of_isSMulRegular hp hx reg.1
    have hxp := notMem_of_isAssociatedPrime_of_isSMulRegular hp reg.1
    have hlt : p < q := lt_of_le_of_ne hpq (fun h => hxp (h ▸ hxq))
    have := hp.isPrime
    have := hq.isPrime
    have h1 := ih reg.2 (fun r hr => mem r (List.mem_cons_of_mem _ hr)) hq
    have h2 := ringKrullDim_quotient_add_one_le_of_lt hlt
    calc ((x :: rs).length : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by simp
      _ ≤ ringKrullDim (R ⧸ q) + 1 := by gcongr
      _ ≤ ringKrullDim (R ⧸ p) := h2

/-! ### Depth -/

section Depth

variable [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]

/-- Let `M` be a finite module over a Noetherian local ring `R`, and let `p` be an associated prime of `M`. Then `depth M ≤ dim R/p` ([Mat, Theorem 17.2]). -/
theorem depth_le_ringKrullDim_quotient_of_isAssociatedPrime (M : ModuleCat.{v} R)
    [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M) :
    (IsLocalRing.depth M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact not_isAssociatedPrime_of_subsingleton hp
  have := hp.isPrime
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.isPrime.ne_top
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)))
  rw [← hd, WithBot.coe_le_coe, IsLocalRing.depth_eq_sSup_length_isRegular]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, mem, rfl⟩
  have h := length_le_ringKrullDim_quotient_of_isRegular rs reg mem hp
  rw [← hd] at h
  exact_mod_cast h

/-- Let `M` be a finite nonzero module over a Noetherian local ring. Then `depth M ≤ dim M`. -/
theorem depth_le_supportDim (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    (IsLocalRing.depth M : WithBot ℕ∞) ≤ supportDim R M := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R M
  refine (depth_le_ringKrullDim_quotient_of_isAssociatedPrime M hp).trans ?_
  rw [supportDim_eq_ringKrullDim_quotient_annihilator]
  have hle : annihilator R M ≤ p := by
    rw [← Submodule.annihilator_top]
    exact hp.annihilator_le
  exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle)

/-- The depth of a finite nonzero module over a Noetherian local ring is finite. -/
theorem depth_lt_top (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M < ⊤ := by
  have h := (depth_le_supportDim M).trans_lt
    ((supportDim_le_ringKrullDim R M).trans_lt ringKrullDim_lt_top)
  rw [← WithBot.coe_top, WithBot.coe_lt_coe] at h
  exact h

/-- The depth of a finite module `M` over a Noetherian local ring is `0` if and only if no element of the maximal ideal is `M`-regular. -/
theorem depth_eq_zero_iff_forall_not_isSMulRegular (M : ModuleCat.{v} R) [Module.Finite R M] :
    IsLocalRing.depth M = 0 ↔ ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular M x := by
  have hfin : Module.Finite R (Shrink.{v} (R ⧸ maximalIdeal R)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).symm
  have hann : annihilator R (Shrink.{v} (R ⧸ maximalIdeal R)) = maximalIdeal R := by
    rw [(Shrink.linearEquiv R (R ⧸ maximalIdeal R)).annihilator_eq, Ideal.annihilator_quotient]
  have h := ModuleCat.depth_eq_zero_iff_nontrivial_linearMap
    (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M
  have h2 := IsSMulRegular.subsingleton_linearMap_iff (R := R) (M := M)
    (N := Shrink.{v} (R ⧸ maximalIdeal R))
  rw [hann] at h2
  refine h.trans ?_
  rw [← not_subsingleton_iff_nontrivial]
  change ¬ Subsingleton (Shrink.{v} (R ⧸ maximalIdeal R) →ₗ[R] M) ↔ _
  rw [h2]
  exact ⟨fun h x hx hr => h ⟨x, hx, hr⟩, fun h ⟨x, hx, hr⟩ => h x hx hr⟩

omit [IsNoetherianRing R] in
/-- Let `x` be an `M`-regular element. Then `depth M - 1 ≤ depth M/xM`. This comes from the long exact sequence of `Ext(k, -)` for `0 → M → M → M/xM → 0`. -/
theorem depth_sub_one_le_depth_quotSMulTop (M : ModuleCat.{v} R) {x : R}
    (reg : IsSMulRegular M x) :
    IsLocalRing.depth M - 1 ≤ IsLocalRing.depth (ModuleCat.of R (QuotSMulTop x M)) := by
  have h := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) _ reg.smulShortComplex_shortExact
  exact le_trans (le_inf tsub_le_self le_rfl) h

/-- Let `M` be a finite module over a Noetherian local ring `R`. Let `rs` be an `M`-regular sequence in the maximal ideal that is maximal: no element of the maximal ideal is regular on `M/(rs)M`. Then the length of `rs` is `depth M`. -/
theorem depth_eq_length_of_isRegular_of_maximal (M : ModuleCat.{v} R) [Module.Finite R M]
    (rs : List R) (reg : IsRegular M rs) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hmax : ∀ x ∈ maximalIdeal R,
      ¬ IsSMulRegular (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) x) :
    IsLocalRing.depth M = rs.length := by
  induction rs generalizing M with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, depth_eq_zero_iff_forall_not_isSMulRegular]
    intro x hx hreg
    refine hmax x hx ?_
    exact ((Submodule.quotEquivOfEqBot _ (by simp)).isSMulRegular_congr x).mpr hreg
  | cons x rs ih =>
    have : Nontrivial M := reg.nontrivial
    have reg' := (isRegular_cons_iff M x rs).mp reg
    have h1 := ih (ModuleCat.of R (QuotSMulTop x M)) reg'.2
      (fun r hr => mem r (List.mem_cons_of_mem _ hr))
      (fun y hy hreg => hmax y hy
        (((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs).isSMulRegular_congr
          y).mpr hreg))
    have h2 := depth_sub_one_le_depth_quotSMulTop M reg'.1
    have h3 : ((x :: rs).length : ℕ∞) ≤ IsLocalRing.depth M := by
      rw [IsLocalRing.depth_eq_sSup_length_isRegular]
      exact le_sSup ⟨x :: rs, reg, mem, rfl⟩
    rw [h1] at h2
    refine le_antisymm ?_ h3
    have h4 := tsub_le_iff_right.mp h2
    simpa using h4

/-- Let `M` be a finite module over a Noetherian local ring `R`. Then any two maximal `M`-regular sequences in the maximal ideal have the same length. -/
theorem length_eq_length_of_isRegular_of_maximal (M : ModuleCat.{v} R) [Module.Finite R M]
    (rs rs' : List R) (reg : IsRegular M rs) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hmax : ∀ x ∈ maximalIdeal R,
      ¬ IsSMulRegular (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) x)
    (reg' : IsRegular M rs') (mem' : ∀ r ∈ rs', r ∈ maximalIdeal R)
    (hmax' : ∀ x ∈ maximalIdeal R,
      ¬ IsSMulRegular (M ⧸ Ideal.ofList rs' • (⊤ : Submodule R M)) x) :
    rs.length = rs'.length := by
  have h := (depth_eq_length_of_isRegular_of_maximal M rs reg mem hmax).symm.trans
    (depth_eq_length_of_isRegular_of_maximal M rs' reg' mem' hmax')
  exact_mod_cast h

/-- Let `M` be a finite module over a Noetherian local ring `R`. Then each `M`-regular sequence `rs` in the maximal ideal extends to a maximal one `rs ++ rs'`. -/
theorem exists_isRegular_append_maximal (M : ModuleCat.{v} R) [Module.Finite R M]
    (rs : List R) (reg : IsRegular M rs) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    ∃ rs' : List R, IsRegular M (rs ++ rs') ∧ (∀ r ∈ rs ++ rs', r ∈ maximalIdeal R) ∧
      ∀ x ∈ maximalIdeal R,
        ¬ IsSMulRegular (M ⧸ Ideal.ofList (rs ++ rs') • (⊤ : Submodule R M)) x := by
  have : Nontrivial M := reg.nontrivial
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (depth_lt_top M).ne
  have hlen : ∀ ss : List R, IsRegular M ss → (∀ r ∈ ss, r ∈ maximalIdeal R) →
      ss.length ≤ d := by
    intro ss hss hmem
    have h : (ss.length : ℕ∞) ≤ IsLocalRing.depth M := by
      rw [IsLocalRing.depth_eq_sSup_length_isRegular]
      exact le_sSup ⟨ss, hss, hmem, rfl⟩
    rw [← hd] at h
    exact_mod_cast h
  suffices key : ∀ k : ℕ, ∀ ss : List R, IsRegular M ss → (∀ r ∈ ss, r ∈ maximalIdeal R) →
      d ≤ ss.length + k → ∃ ss' : List R, IsRegular M (ss ++ ss') ∧
        (∀ r ∈ ss ++ ss', r ∈ maximalIdeal R) ∧ ∀ x ∈ maximalIdeal R,
          ¬ IsSMulRegular (M ⧸ Ideal.ofList (ss ++ ss') • (⊤ : Submodule R M)) x from
    key d rs reg mem (by omega)
  intro k
  induction k with
  | zero =>
    intro ss hss hmem hk
    refine ⟨[], by simpa using hss, by simpa using hmem, ?_⟩
    intro x hx hreg
    rw [List.append_nil] at hreg
    have hss' : IsRegular M (ss ++ [x]) := by
      have : Nontrivial (M ⧸ Ideal.ofList ss • (⊤ : Submodule R M)) :=
        hss.quot_ofList_smul_nontrivial ⊤
      refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M ?_ ?_
      · intro r hr
        rw [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hmem r hr
        · exact hx
      · rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
        exact ⟨hss.toIsWeaklyRegular, hreg⟩
    have := hlen _ hss' (fun r hr => by
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hmem r hr
      · exact hx)
    simp at this
    omega
  | succ k ih =>
    intro ss hss hmem hk
    by_cases hmax : ∀ x ∈ maximalIdeal R,
        ¬ IsSMulRegular (M ⧸ Ideal.ofList ss • (⊤ : Submodule R M)) x
    · refine ⟨[], by simpa using hss, by simpa using hmem, ?_⟩
      rw [List.append_nil]
      exact hmax
    push Not at hmax
    obtain ⟨x, hx, hreg⟩ := hmax
    have hmem' : ∀ r ∈ ss ++ [x], r ∈ maximalIdeal R := by
      intro r hr
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hmem r hr
      · exact hx
    have hss' : IsRegular M (ss ++ [x]) := by
      refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M hmem' ?_
      rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
      exact ⟨hss.toIsWeaklyRegular, hreg⟩
    obtain ⟨ss', h1, h2, h3⟩ := ih (ss ++ [x]) hss' hmem' (by simp; omega)
    refine ⟨x :: ss', ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · rw [show ss ++ x :: ss' = ss ++ [x] ++ ss' by simp]
      exact h3

end Depth

/-! ### Rings whose depth is the dimension -/

section CohenMacaulay

variable [IsLocalRing R] [IsNoetherianRing R]

/-- Let `R` be a Noetherian local ring with `depth R = dim R`. Then `dim R/p = dim R` for each associated prime `p` of `R` ([Mat, Theorem 17.3 (i)]). -/
theorem ringKrullDim_quotient_eq_of_depth_eq
    (h : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) {p : Ideal R}
    (hp : IsAssociatedPrime p R) : ringKrullDim (R ⧸ p) = ringKrullDim R :=
  le_antisymm (ringKrullDim_quotient_le p)
    (h ▸ depth_le_ringKrullDim_quotient_of_isAssociatedPrime (ModuleCat.of R R) hp)

/-- Let `R` be a Noetherian local ring with `depth R = dim R`. Then each associated prime of `R` is a minimal prime of `R` ([Mat, Theorem 17.3 (i)]). So `R` has no embedded primes. -/
theorem mem_minimalPrimes_of_depth_eq
    (h : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) {p : Ideal R}
    (hp : IsAssociatedPrime p R) : p ∈ minimalPrimes R := by
  have := hp.isPrime
  refine ⟨⟨hp.isPrime, bot_le⟩, fun q hq hqp => ?_⟩
  have := hq.1
  by_contra hpq
  have hlt : q < p := lt_of_le_of_ne hqp (fun e => hpq (e ▸ le_rfl))
  have h1 := ringKrullDim_quotient_add_one_le_of_lt hlt
  rw [ringKrullDim_quotient_eq_of_depth_eq h hp] at h1
  have h2 := h1.trans (ringKrullDim_quotient_le q)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := R)))
  have hdtop : d ≠ ⊤ := by
    intro e
    have := (ringKrullDim_lt_top (R := R)).ne
    rw [← hd, e] at this
    exact this rfl
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hdtop
  rw [← hd] at h2
  have h3 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by exact_mod_cast h2
  have h4 : n + 1 ≤ n := by exact_mod_cast h3
  omega

end CohenMacaulay

end Singularity.Algebra
