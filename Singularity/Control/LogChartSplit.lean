/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundaryValuation
import Singularity.Control.LogChartFlat

/-!
# Splitting a free factor off a log chart

Let `R` be a Noetherian local ring with a log chart `C` (Definition 9.1.1 of Volume 10 of the handbook) whose monoid splits as `Q × ℕ^m`: an isomorphism `e : Q × ℕ^m ≅ Q_C` with `Q ⊆ ℤ^r` toric and `rank C = r + m`. Write `z_k = e^(0, δ_k)` for the monomials of the free factor. Then `Q`, with the monomials `e^(a, 0)`, and the parameters `y_1, …, y_c, z_1, …, z_m` is a log chart of `R` (`LogChart.split`). So the free factor of the monoid moves into the regular parameters.

The split itself comes from `Singularity.exists_freeSplit`: elements `w_l ∈ Q_C` and linear forms `ℓ_l` with `ℓ_k(w_l) = δ_kl`, `ℓ_l ≥ 0` on `Q_C` and `a - ∑_l ℓ_l(a) w_l ∈ Q_C` for `a ∈ Q_C` give `Q_C ≅ Q × ℕ^m`, with `Q` the image of `Q_C ∩ K` in `ℤ^r ≅ K` for the common kernel `K` of the `ℓ_l`.

This is the last step of the class zero split (DS.3c) of the plan for Statement P2 (issue #1432): in the chart of the blowup at the centre of the valuation, the free factor of the monoid has monomials of class zero, and they become free parameters.

* The monomials `e^b`, `b ≠ 0`, generate `I_Q + (z_1, …, z_m)`: for `b = (a, n)`, either `a ≠ 0` and `e^b ∈ (e^(a, 0))`, or `n ≠ 0` and `e^b ∈ (z_k)` for any `k` with `n_k ≠ 0` (`LogChart.span_mono_eq_split`). So `𝔪_R = I_Q + (y, z)`.
* The map `𝕜[Q] → 𝕜[Q × ℕ^m] ≅ 𝕜[Q_C] → R` is flat (`Singularity.Algebra.flat_prodInclAlgHom`, `LogChart.flat_monoMap`), so `dim R = dim R / I_Q + r` (`LogChart.ringKrullDim_eq_of_flat`). With `dim R = c + r + m` this gives `dim R / I_Q = c + m`.

## Main definitions

* `Singularity.freeProj`, `Singularity.freeKer`: the projection `a ↦ a - ∑_l ℓ_l(a) w_l` and the common kernel `K` of the forms `ℓ_l`.
* `LogChart.splitMono`, `LogChart.splitFree`: the monomials `e^(a, 0)` and `z_k = e^(0, δ_k)`.
* `LogChart.splitMonoMap`: the ring map `𝕜[Q] → R`, `t^a ↦ e^(a, 0)`.
* `LogChart.split`: the log chart of `R` with monoid `Q` and parameters `y, z`.

## Main results

* `Singularity.exists_freeSplit`: a toric monoid `Q` with elements `w_l` and forms `ℓ_l`, `ℓ_k(w_l) = δ_kl`, nonnegative on `Q` and with `a - ∑_l ℓ_l(a) w_l ∈ Q` on `Q`, is `Q' × ℕ^m` for a toric `Q'`.
* `LogChart.span_mono_eq_split`: `I_{Q_C} = I_Q + (z_1, …, z_m)`.
* `LogChart.flat_splitMonoMap`: `R` is flat over `𝕜[Q]`.
* `LogChart.ringKrullDim_quotient_split`: `dim R / I_Q = c + m`.
-/

universe u

namespace Singularity

/-! ### A free factor of a toric monoid -/

section FreeSplit

variable {d m : ℕ} {Q : AddSubmonoid (Fin d → ℤ)} (ℓ : Fin m → (Fin d → ℤ) →+ ℤ)
  (w : Fin m → Fin d → ℤ)

/-- The projection `a ↦ a - ∑_l ℓ_l(a) w_l`. -/
def freeProj : (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun a := a - ∑ l, ℓ l a • w l
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    abel

theorem freeProj_apply (a : Fin d → ℤ) : freeProj ℓ w a = a - ∑ l, ℓ l a • w l :=
  rfl

/-- The common kernel `K` of the `ℓ_l`. -/
def freeKer : Submodule ℤ (Fin d → ℤ) where
  carrier := {a | ∀ l, ℓ l a = 0}
  add_mem' ha hb l := by rw [map_add, ha l, hb l, add_zero]
  zero_mem' l := map_zero _
  smul_mem' c a ha l := by rw [map_zsmul, ha l, smul_zero]

theorem mem_freeKer {a : Fin d → ℤ} : a ∈ freeKer ℓ ↔ ∀ l, ℓ l a = 0 :=
  Iff.rfl

variable {ℓ w} (hℓw : ∀ k l, ℓ k (w l) = if k = l then 1 else 0)
include hℓw

theorem apply_sum_smul (n : Fin m → ℤ) (k : Fin m) : ℓ k (∑ l, n l • w l) = n k := by
  simp only [map_sum, map_zsmul, hℓw, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem freeProj_mem (a : Fin d → ℤ) : freeProj ℓ w a ∈ freeKer ℓ := fun k => by
  rw [freeProj_apply, map_sub, apply_sum_smul hℓw, sub_self]

omit hℓw in
theorem freeProj_of_mem {a : Fin d → ℤ} (ha : a ∈ freeKer ℓ) : freeProj ℓ w a = a := by
  simp only [freeProj_apply, ha _, zero_smul, Finset.sum_const_zero, sub_zero]

theorem freeProj_sum_smul (n : Fin m → ℤ) : freeProj ℓ w (∑ l, n l • w l) = 0 := by
  rw [freeProj_apply]
  simp only [apply_sum_smul hℓw, sub_self]

/-- `ℤ^d ≅ K × ℤ^m`, `a ↦ (a - ∑_l ℓ_l(a) w_l, ℓ(a))`. -/
def freeKerEquiv : (Fin d → ℤ) ≃+ freeKer ℓ × (Fin m → ℤ) where
  toFun a := (⟨freeProj ℓ w a, freeProj_mem hℓw a⟩, fun k => ℓ k a)
  invFun x := (x.1 : Fin d → ℤ) + ∑ l, x.2 l • w l
  left_inv a := sub_add_cancel _ _
  right_inv x := by
    refine Prod.ext (Subtype.ext ?_) (funext fun k => ?_)
    · change freeProj ℓ w (_ + _) = _
      rw [map_add, freeProj_of_mem x.1.2, freeProj_sum_smul hℓw, add_zero]
    · change ℓ k (_ + _) = _
      rw [map_add, x.1.2 k, apply_sum_smul hℓw, zero_add]
  map_add' a b := Prod.ext (Subtype.ext (map_add _ a b)) (funext fun k => map_add (ℓ k) a b)

/-- **Splitting off a free factor of a toric monoid.** Let `Q ⊆ ℤ^d` be toric, `w_1, …, w_m ∈ Q` and `ℓ_1, …, ℓ_m` linear forms, nonnegative on `Q`, with `ℓ_k(w_l) = δ_kl` and `a - ∑_l ℓ_l(a) w_l ∈ Q` for `a ∈ Q`. Then `Q ≅ Q' × ℕ^m` for a toric monoid `Q' ⊆ ℤ^r`, `d = r + m`, by `(b, n) ↦ ι(b) + ∑_l n_l w_l` for a linear `ι`, with `ℓ(e(b, n)) = n`. Here `Q'` is the image of `Q ∩ K` for the common kernel `K` of the `ℓ_l`, and an element `a₀` of `Q ∩ K` that is interior relative to `Q ∩ K` gives an interior element of `Q'`. -/
theorem exists_freeSplit (hQ : IsToricMonoid Q) (hw : ∀ l, w l ∈ Q)
    (hℓ : ∀ l, ∀ a ∈ Q, 0 ≤ ℓ l a) (hsub : ∀ a ∈ Q, a - ∑ l, ℓ l a • w l ∈ Q) :
    ∃ (r : ℕ) (Q' : AddSubmonoid (Fin r → ℤ)) (e : Q' × (Fin m →₀ ℕ) ≃+ Q)
      (ι : (Fin r → ℤ) →+ (Fin d → ℤ)), IsToricMonoid Q' ∧ d = r + m ∧
      (∀ b, (e (b, 0) : Fin d → ℤ) = ι b) ∧ (∀ k, (e (0, Finsupp.single k 1) : Fin d → ℤ) = w k) ∧
      (∀ b n k, ℓ k (e (b, n)) = n k) ∧
      ∀ a₀ ∈ Q, (∀ k, ℓ k a₀ = 0) → (∀ a ∈ Q, (∀ k, ℓ k a = 0) → ∃ n : ℕ, n • a₀ - a ∈ Q) →
        ∃ (b₀ : Fin r → ℤ) (h : IsInteriorElement Q' b₀), (e (⟨b₀, h.1⟩, 0) : Fin d → ℤ) = a₀ := by
  classical
  obtain ⟨r, bK⟩ := (freeKer ℓ).basisOfPid (Pi.basisFun ℤ (Fin d))
  let g : (Fin d → ℤ) →+ (Fin r → ℤ) :=
    (bK.equivFun.toLinearMap ∘ₗ LinearMap.codRestrict (freeKer ℓ) (freeProj ℓ w).toIntLinearMap
      (freeProj_mem hℓw)).toAddMonoidHom
  let h : (Fin r → ℤ) →+ (Fin d → ℤ) :=
    ((freeKer ℓ).subtype ∘ₗ bK.equivFun.symm.toLinearMap).toAddMonoidHom
  have hK : ∀ x, h x ∈ freeKer ℓ := fun x => (bK.equivFun.symm x).2
  have hgh : ∀ x, g (h x) = x := fun x => by
    change bK.equivFun ⟨freeProj ℓ w (h x), _⟩ = x
    rw [show (⟨freeProj ℓ w (h x), freeProj_mem hℓw (h x)⟩ : freeKer ℓ) = bK.equivFun.symm x from
      Subtype.ext (freeProj_of_mem (hK x))]
    exact bK.equivFun.apply_symm_apply x
  have hhg : ∀ a, h (g a) = freeProj ℓ w a := fun a =>
    congrArg Subtype.val (bK.equivFun.symm_apply_apply ⟨freeProj ℓ w a, freeProj_mem hℓw a⟩)
  have hgsum : ∀ n : Fin m → ℤ, g (∑ l, n l • w l) = 0 := fun n => by
    change bK.equivFun ⟨freeProj ℓ w _, _⟩ = 0
    rw [show (⟨freeProj ℓ w (∑ l, n l • w l), freeProj_mem hℓw _⟩ : freeKer ℓ) = 0 from
      Subtype.ext (freeProj_sum_smul hℓw n)]
    exact map_zero _
  have hgproj : ∀ a, g (freeProj ℓ w a) = g a := fun a => by
    rw [freeProj_apply, map_sub, hgsum, sub_zero]
  have hprojQ : ∀ a ∈ Q, freeProj ℓ w a ∈ Q := hsub
  have hsumQ : ∀ n : Fin m →₀ ℕ, ∑ l, ((n l : ℕ) : ℤ) • w l ∈ Q := fun n =>
    AddSubmonoid.sum_mem _ fun l _ => by
      rw [natCast_zsmul]
      exact AddSubmonoid.nsmul_mem _ (hw l) _
  let Q' : AddSubmonoid (Fin r → ℤ) := Q.map g
  have hhQ : ∀ b ∈ Q', h b ∈ Q := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := hb
    rw [hhg]
    exact hprojQ a ha
  let e : Q' × (Fin m →₀ ℕ) ≃+ Q :=
    { toFun := fun x => ⟨h x.1 + ∑ l, ((x.2 l : ℕ) : ℤ) • w l,
        add_mem (hhQ _ x.1.2) (hsumQ x.2)⟩
      invFun := fun a => (⟨g a, a, a.2, rfl⟩,
        Finsupp.equivFunOnFinite.symm fun l => (ℓ l a).toNat)
      left_inv := fun x => by
        refine Prod.ext (Subtype.ext ?_) (Finsupp.ext fun k => ?_)
        · change g (h x.1 + _) = x.1
          rw [map_add, hgh, hgsum (fun l => ((x.2 l : ℕ) : ℤ)), add_zero]
        · change (ℓ k (h x.1 + _)).toNat = x.2 k
          rw [map_add, hK x.1 k, apply_sum_smul hℓw (fun l => ((x.2 l : ℕ) : ℤ)), zero_add,
            Int.toNat_natCast]
      right_inv := fun a => by
        apply Subtype.ext
        change h (g a) + ∑ l, (((ℓ l a).toNat : ℕ) : ℤ) • w l = a
        rw [hhg, freeProj_apply]
        simp only [Int.toNat_of_nonneg (hℓ _ a a.2), sub_add_cancel]
      map_add' := fun x y => by
        apply Subtype.ext
        change h (x.1 + y.1) + ∑ l, (((x.2 + y.2) l : ℕ) : ℤ) • w l =
          (h x.1 + ∑ l, ((x.2 l : ℕ) : ℤ) • w l) + (h y.1 + ∑ l, ((y.2 l : ℕ) : ℤ) • w l)
        simp only [map_add, Finsupp.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]
        abel }
  have he : ∀ b n, (e (b, n) : Fin d → ℤ) = h b + ∑ l, ((n l : ℕ) : ℤ) • w l := fun _ _ => rfl
  have : Module.Free ℤ (freeKer ℓ) := Module.Free.of_basis bK
  have : Module.Finite ℤ (freeKer ℓ) := Module.Finite.of_basis bK
  have hrank := (freeKerEquiv hℓw).toIntLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_eq_card_basis bK, Fintype.card_fin] at hrank
  refine ⟨r, Q', e, h, ⟨hQ.fg.map g, ?_, ?_⟩, hrank, fun b => ?_, fun k => ?_, fun b n k => ?_,
    ?_⟩
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, hQ.closure_eq_top]
    exact AddSubgroup.map_top_of_surjective g fun x => ⟨h x, hgh x⟩
  · intro n b hn hnb
    obtain ⟨a, ha, hab⟩ := hnb
    have hnh : n • h b ∈ Q := by
      rw [← map_nsmul, ← hab, hhg]
      exact hprojQ a ha
    exact ⟨h b, hQ.saturated n _ hn hnh, hgh b⟩
  · rw [he]
    simp
  · rw [he, AddSubmonoid.coe_zero, map_zero, zero_add]
    simp only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [he, map_add, hK b.1 k, apply_sum_smul hℓw (fun l => ((n l : ℕ) : ℤ)), zero_add]
  · intro a₀ ha₀ hK₀ hint
    refine ⟨g a₀, ⟨⟨a₀, ha₀, rfl⟩, fun b hb => ?_⟩, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨n, hn⟩ := hint (freeProj ℓ w a) (hprojQ a ha) (freeProj_mem hℓw a)
      refine ⟨n, n • a₀ - freeProj ℓ w a, hn, ?_⟩
      rw [map_sub, map_nsmul, hgproj]
    · rw [he, hhg, freeProj_of_mem hK₀]
      simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_smul, Finset.sum_const_zero,
        add_zero]

end FreeSplit

namespace LogChart

open IsLocalRing AddMonoidAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P) {r m : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} (e : Q × (Fin m →₀ ℕ) ≃+ C.monoid)

/-- The monomial `e^(a, 0)` for `a ∈ Q`. -/
def splitMono (a : Q) : R :=
  C.mono (e (a, 0))

/-- The monomial `z_k = e^(0, δ_k)` of the free factor. -/
noncomputable def splitFree (k : Fin m) : R :=
  C.mono (e (0, Finsupp.single k 1))

theorem mono_eq_splitMono_mul (a : Q) (n : Fin m →₀ ℕ) :
    C.mono (e (a, n)) = C.splitMono e a * C.mono (e (0, n)) := by
  rw [splitMono, ← C.mono_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem splitMono_zero : C.splitMono e 0 = 1 := by
  rw [splitMono, Prod.mk_zero_zero, map_zero, C.mono_zero]

theorem splitMono_add (a b : Q) :
    C.splitMono e (a + b) = C.splitMono e a * C.splitMono e b := by
  rw [splitMono, splitMono, splitMono, ← C.mono_add, ← map_add, Prod.mk_add_mk, add_zero]

theorem splitMono_ne_zero {a : Q} (ha : a ≠ 0) : e (a, 0) ≠ 0 := fun h =>
  ha (congrArg Prod.fst (e.injective (h.trans e.map_zero.symm)))

theorem splitFree_ne_zero (k : Fin m) : e (0, Finsupp.single k 1) ≠ 0 := fun h =>
  Finsupp.single_ne_zero.2 one_ne_zero
    (congrArg Prod.snd (e.injective (h.trans e.map_zero.symm)))

theorem not_isUnit_splitMono {a : Q} (ha : a ≠ 0) : ¬ IsUnit (C.splitMono e a) :=
  C.not_isUnit _ (C.splitMono_ne_zero e ha)

/-- **The boundary ideal splits**: the `e^b`, `b ≠ 0`, generate `I_Q + (z_1, …, z_m)`. -/
theorem span_mono_eq_split :
    Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) =
      Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => C.splitMono e a) ⊔
        Ideal.span (Set.range (C.splitFree e)) := by
  classical
  refine le_antisymm (Ideal.span_le.2 ?_) (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))
  · rintro _ ⟨⟨b, hb⟩, rfl⟩
    obtain ⟨⟨a, n⟩, rfl⟩ := e.surjective b
    change C.mono (e (a, n)) ∈ _
    rw [C.mono_eq_splitMono_mul e]
    by_cases ha : a = 0
    · subst ha
      have hn : n ≠ 0 := fun hn => hb (by rw [hn, Prod.mk_zero_zero, map_zero])
      obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := Finsupp.ne_iff.1 hn
      have hle : Finsupp.single k 1 ≤ n := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
      have hsplit : C.mono (e (0, n)) =
          C.splitFree e k * C.mono (e (0, n - Finsupp.single k 1)) := by
        rw [splitFree, ← C.mono_add, ← map_add, Prod.mk_add_mk, add_zero,
          add_tsub_cancel_of_le hle]
      rw [splitMono_zero, one_mul, hsplit]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩))
    · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩))
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact Ideal.subset_span ⟨⟨e (a, 0), C.splitMono_ne_zero e ha⟩, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact Ideal.subset_span ⟨⟨_, C.splitFree_ne_zero e k⟩, rfl⟩

section MonoMap

variable (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]

/-- The ring map `𝕜[Q] → 𝕜[Q × ℕ^m] ≅ 𝕜[Q_C] → R`, `t^a ↦ e^(a, 0)`. -/
noncomputable def splitMonoMap : AddMonoidAlgebra 𝕜 Q →+* R :=
  (C.monoMap 𝕜).comp ((mapDomainRingEquiv 𝕜 e).toRingHom.comp
    (Algebra.prodInclAlgHom 𝕜 𝕜 Q (Fin m →₀ ℕ)).toRingHom)

theorem splitMonoMap_single (a : Q) : C.splitMonoMap e 𝕜 (single a 1) = C.splitMono e a := by
  have h1 : Algebra.prodInclAlgHom 𝕜 𝕜 Q (Fin m →₀ ℕ) (single a 1) = single (a, 0) 1 := by
    rw [Algebra.prodInclAlgHom_single, map_one]
  have h2 : mapDomainRingEquiv 𝕜 e (single (a, 0) (1 : 𝕜)) = single (e (a, 0)) 1 :=
    mapDomainRingEquiv_single _ _ _
  change C.monoMap 𝕜 (mapDomainRingEquiv 𝕜 e
    (Algebra.prodInclAlgHom 𝕜 𝕜 Q (Fin m →₀ ℕ) (single a 1))) = _
  rw [h1, h2, monoMap_single_one]
  rfl

theorem flatBoundaryIdeal_splitMonoMap :
    flatBoundaryIdeal (C.splitMonoMap e 𝕜) =
      Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => C.splitMono e a) := by
  unfold flatBoundaryIdeal
  congr 2
  funext a
  exact C.splitMonoMap_single e 𝕜 a

end MonoMap

/-- **`R` is flat over `𝕜[Q]`** by `t^a ↦ e^(a, 0)`: `𝕜[Q × ℕ^m]` is flat over `𝕜[Q]`, and `R` is flat over `𝕜[Q_C]` (`LogChart.flat_monoMap`). -/
theorem flat_splitMonoMap (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R] :
    (C.splitMonoMap e 𝕜).Flat :=
  RingHom.Flat.comp (RingHom.Flat.comp (Algebra.flat_prodInclAlgHom 𝕜 𝕜 Q (Fin m →₀ ℕ))
    (RingHom.Flat.of_bijective (mapDomainRingEquiv 𝕜 e).bijective)) (C.flat_monoMap 𝕜)

/-- An element of `WithBot ℕ∞` between `0` and a natural number is a natural number. -/
theorem exists_nat_eq_of_le {x : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ x) (hn : x ≤ n) :
    ∃ c : ℕ, x = c := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      refine absurd hn (not_le.2 ?_)
      exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top n)
    | coe c => exact ⟨c, rfl⟩

/-- **The dimension count** `dim R / I_Q = c + m`: `dim R = dim R / I_Q + r` by flatness over `𝕜[Q]`, and `dim R = c + r + m`. -/
theorem ringKrullDim_quotient_split (hQ : IsToricMonoid Q) (hrank : C.rank = r + m)
    (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    [IsNoetherianRing R] :
    ringKrullDim (R ⧸ Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => C.splitMono e a)) =
      ((C.dim + m : ℕ) : WithBot ℕ∞) := by
  have hne : ∀ a : Q, a ≠ 0 → C.splitMonoMap e 𝕜 (single a 1) ∈ maximalIdeal R := fun a ha =>
    (C.splitMonoMap_single e 𝕜 a).symm ▸ (mem_maximalIdeal _).2 (C.not_isUnit_splitMono e ha)
  have hle := flatBoundaryIdeal_le_maximalIdeal hne
  rw [flatBoundaryIdeal_splitMonoMap] at hle
  have : Nontrivial (R ⧸ Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => C.splitMono e a)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hle)
  obtain ⟨c, hc⟩ := exists_nat_eq_of_le (ringKrullDim_nonneg_of_nontrivial
    (R := R ⧸ Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => C.splitMono e a)))
    ((ringKrullDim_quotient_le _).trans C.ringKrullDim_eq.symm.le)
  have h := ringKrullDim_eq_of_flat hne hQ (C.flat_splitMonoMap e 𝕜) c
    ((congrArg (fun I => ringKrullDim (R ⧸ I)) (C.flatBoundaryIdeal_splitMonoMap e 𝕜)).trans hc)
  rw [← C.ringKrullDim_eq, hrank] at h
  have h' : c + r = C.dim + (r + m) := by exact_mod_cast h
  rw [hc, show c = C.dim + m by omega]

omit [IsLocalRing R] in
theorem span_range_append {s t : ℕ} (u : Fin s → R) (w : Fin t → R) :
    Ideal.span (Set.range (Fin.append u w)) =
      Ideal.span (Set.range u) ⊔ Ideal.span (Set.range w) := by
  rw [← Ideal.span_union]
  congr 1
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left u w i).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right u w j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd t i, Fin.append_left u w i⟩
    · exact ⟨Fin.natAdd s j, Fin.append_right u w j⟩

/-- **Splitting a free factor off a log chart.** Let `C` be a log chart of the Noetherian local ring `R` and `e : Q × ℕ^m ≅ Q_C` with `Q ⊆ ℤ^r` toric and `rank C = r + m`. Then `Q` with the monomials `e^(a, 0)` and the parameters `y_1, …, y_c, z_1, …, z_m`, `z_k = e^(0, δ_k)`, is a log chart of `R` for every ideal `P'` with `√P' = √(e^(a₀, 0))`, `a₀` interior in `Q`. -/
noncomputable def split (hQ : IsToricMonoid Q) (hrank : C.rank = r + m)
    (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    [IsNoetherianRing R] (P' : Ideal R)
    (hP' : ∃ (a₀ : Fin r → ℤ) (h : IsInteriorElement Q a₀),
      P'.radical = (Ideal.span {C.splitMono e ⟨a₀, h.1⟩}).radical) :
    LogChart R P' where
  rank := r
  monoid := Q
  isToric := hQ
  mono := C.splitMono e
  mono_zero := C.splitMono_zero e
  mono_add := C.splitMono_add e
  mono_mem a := C.mono_mem _
  not_isUnit _ ha := C.not_isUnit_splitMono e ha
  dim := C.dim + m
  param := Fin.append C.param (C.splitFree e)
  maximalIdeal_eq := by
    rw [C.maximalIdeal_eq, C.span_mono_eq_split e, span_range_append, sup_assoc,
      sup_comm (Ideal.span (Set.range (C.splitFree e)))]
  ringKrullDim_quotient := C.ringKrullDim_quotient_split e hQ hrank 𝕜
  ringKrullDim_eq := by
    rw [← C.ringKrullDim_eq, hrank, show C.dim + m + r = C.dim + (r + m) by omega]
  radical_eq := hP'

section Split

variable (hQ : IsToricMonoid Q) (hrank : C.rank = r + m) (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R] (P' : Ideal R)
  (hP' : ∃ (a₀ : Fin r → ℤ) (h : IsInteriorElement Q a₀),
    P'.radical = (Ideal.span {C.splitMono e ⟨a₀, h.1⟩}).radical)

@[simp]
theorem split_rank : (C.split e hQ hrank 𝕜 P' hP').rank = r :=
  rfl

@[simp]
theorem split_monoid : (C.split e hQ hrank 𝕜 P' hP').monoid = Q :=
  rfl

theorem split_mono (a : Q) : (C.split e hQ hrank 𝕜 P' hP').mono a = C.mono (e (a, 0)) :=
  rfl

theorem split_dim : (C.split e hQ hrank 𝕜 P' hP').dim = C.dim + m :=
  rfl

theorem split_param_castAdd (l : Fin C.dim) :
    (C.split e hQ hrank 𝕜 P' hP').param (Fin.castAdd m l) = C.param l :=
  Fin.append_left _ _ l

theorem split_param_natAdd (k : Fin m) :
    (C.split e hQ hrank 𝕜 P' hP').param (Fin.natAdd C.dim k) =
      C.mono (e (0, Finsupp.single k 1)) :=
  Fin.append_right _ _ k

end Split

end LogChart

end Singularity
