/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FlatDescent
import Singularity.Algebra.MonoidAlgebraCompletionRegular
import Singularity.Control.LogCompletionFlat
import Singularity.Scheme.ToricAffine

/-!
# A log regular local ring is regular off its boundary

Let `R` be a Noetherian local ring that contains a field, with a log chart `C`: monoid `Q ⊆ ℤ^r`, monomials `e^a` and parameters `y_1, …, y_c`. Let `𝔭` be a prime of `R` that contains no monomial `e^a`. If `κ[Q ⊕ ℕ^c]` is a G-ring for the residue field `κ` of `R̂`, for instance if `R` is F-finite of characteristic `p`, then `R_𝔭` is a regular local ring. This is a step of the proof of Appendix A.3.2 (`KatoChartNear`) of Volume 10 of the handbook, for schemes of finite type over a field: at a point where the boundary is empty, the log chart is the trivial one.

The proof goes through the completion. Step 1 of Theorem 9.1.4 gives a map `θ : κ[M] → R̂`, `M = Q ⊕ ℕ^c`, with `e^(a, 0) ↦ e^a` (`LogChart.exists_extMap`). Lift `𝔭` to a prime `P` of the completion `T̂` of `R̂`; the maps `R → R̂ → T̂` are faithfully flat. Let `q` be the prime of `κ[M]` under `P`. It does not contain `e^(a₀, 0)` for an interior element `a₀` of `Q`, so `κ[M]_q` is a local ring of `κ[M][e^(-a₀, 0)] = κ[ℤ^r × ℕ^c]`, which is regular. So `T̂_P` is regular when `κ[M]` is a G-ring (`isRegularLocalRing_localization_of_map_degIdeal_eq_of_isGRing`), and regularity descends along the flat local map `R_𝔭 → T̂_P`. The map `θ` exists whenever `R` contains a field. In characteristic `p` the G-ring property holds since `κ` is F-finite (Kunz).

The mixed characteristic case of the book is not covered here.

## Main results

* `isLocalization_away_mapDomain`: for `φ : M → N` injective such that each element of `N` is `φ m - n φ(s)` and `φ(s)` is a unit, `k[N]` is the localization of `k[M]` away from `e^s`.
* `isRegularLocalRing_localization_of_single_notMem`: then `k[M]_q` is regular for a prime `q` not containing `e^s`, when `k[N]` is a regular ring.
* `IsToricMonoid.exists_add_nsmul_mem`: for an interior element `a₀` of a toric monoid `Q ⊆ ℤ^r`, each `b ∈ ℤ^r` has `b + n a₀ ∈ Q` for some `n`.
* `isRegularRing_torusMonoid`: `k[ℤ^r × ℕ^c]` is a regular ring.
* `LogChart.isRegularLocalRing_localization_extMonoid`: `κ[Q ⊕ ℕ^c]_q` is regular when `q` does not contain `e^(a₀, 0)`.
* `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem_of_isGRing`: `R_𝔭` is regular when `𝔭` contains no monomial, `R` contains a field and `κ[Q ⊕ ℕ^c]` is a G-ring.
* `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem`: the same when `R` is F-finite of characteristic `p`.
-/

open IsLocalRing AddMonoidAlgebra

universe u

namespace Singularity

/-! ### Localizing a monoid algebra at a monomial -/

section MapDomain

variable {k : Type*} [CommRing k] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- **Inverting a monomial.** Let `φ : M → N` be an injective map of commutative monoids, and `s ∈ M` with `φ(s)` a unit of `N` such that each `g ∈ N` has `g + n φ(s) = φ(m)` for some `n` and `m`. Then `k[N]` is the localization of `k[M]` away from `e^s`. -/
theorem isLocalization_away_mapDomain (φ : M →+ N) (hφ : Function.Injective φ) (s : M)
    (hs₀ : IsAddUnit (φ s)) (hs : ∀ g : N, ∃ n : ℕ, ∃ m : M, φ m = g + n • φ s) :
    letI := (mapDomainRingHom k φ).toAlgebra
    IsLocalization.Away (single s (1 : k)) (AddMonoidAlgebra k N) := by
  let := (mapDomainRingHom k φ).toAlgebra
  have hmap (m : M) (c : k) :
      algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k N) (single m c) = single (φ m) c := by
    simp [RingHom.algebraMap_toAlgebra, mapDomain_single]
  obtain ⟨t, ht⟩ := hs₀.exists_neg
  refine IsLocalization.Away.mk _ ?_ (fun z => ?_) fun a b h => ⟨0, ?_⟩
  · rw [hmap]
    refine isUnit_iff_exists_inv.2 ⟨single t 1, ?_⟩
    rw [single_mul_single, ht, mul_one, one_def]
  · suffices H : ∃ n, ∀ j, n ≤ j → ∃ a : AddMonoidAlgebra k M,
        z * single (φ s) 1 ^ j = algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k N) a by
      obtain ⟨n, hn⟩ := H
      obtain ⟨a, ha⟩ := hn n le_rfl
      exact ⟨n, a, by rw [hmap, ha]⟩
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun j _ => ⟨0, by rw [zero_mul, map_zero]⟩⟩
    | add x y hx hy =>
      obtain ⟨n₁, h₁⟩ := hx
      obtain ⟨n₂, h₂⟩ := hy
      refine ⟨max n₁ n₂, fun j hj => ?_⟩
      obtain ⟨a, ha⟩ := h₁ j (le_of_max_le_left hj)
      obtain ⟨b, hb⟩ := h₂ j (le_of_max_le_right hj)
      exact ⟨a + b, by rw [add_mul, ha, hb, map_add]⟩
    | single g c =>
      obtain ⟨n, m, hm⟩ := hs g
      refine ⟨n, fun j hj => ⟨single (m + (j - n) • s) c, ?_⟩⟩
      rw [hmap, single_pow, one_pow, single_mul_single, mul_one, map_add, map_nsmul, hm,
        add_assoc, ← add_nsmul, Nat.add_sub_cancel' hj]
  · rw [pow_zero, one_mul, one_mul]
    exact AddMonoidAlgebra.mapDomain_injective hφ h

/-- **Local rings of a monoid algebra away from a monomial.** In the setting of `isLocalization_away_mapDomain`, if `k[N]` is a regular ring, then `k[M]_q` is a regular local ring for each prime `q` of `k[M]` that does not contain `e^s`. -/
theorem isRegularLocalRing_localization_of_single_notMem (φ : M →+ N)
    (hφ : Function.Injective φ) (s : M) (hs₀ : IsAddUnit (φ s))
    (hs : ∀ g : N, ∃ n : ℕ, ∃ m : M, φ m = g + n • φ s) [IsRegularRing (AddMonoidAlgebra k N)]
    (q : Ideal (AddMonoidAlgebra k M)) [hq : q.IsPrime] (hsq : single s 1 ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let := (mapDomainRingHom k φ).toAlgebra
  have := isLocalization_away_mapDomain (k := k) φ hφ s hs₀ hs
  let S := Submonoid.powers (single s (1 : k))
  have hdisj : Disjoint (S : Set (AddMonoidAlgebra k M)) q := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨n, rfl⟩ h
    exact hsq (hq.mem_of_pow_mem n h)
  obtain ⟨Q, _, rfl⟩ : ∃ Q : Ideal (AddMonoidAlgebra k N), Q.IsPrime ∧
      Q.comap (algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k N)) = q :=
    ⟨_, IsLocalization.isPrime_of_isPrime_disjoint S _ q hq hdisj,
      IsLocalization.under_map_of_isPrime_disjoint S _ hq hdisj⟩
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S
    (Localization.AtPrime Q) Q
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (Q.comap (algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k N))).primeCompl
    (Localization.AtPrime Q) (Localization.AtPrime _)).toRingEquiv

end MapDomain

/-! ### Interior elements -/

/-- For an interior element `a₀` of a toric monoid `Q ⊆ ℤ^r`, each `b ∈ ℤ^r` has `b + n a₀ ∈ Q` for some `n`. The elements `b` with this property and with `-b + n a₀ ∈ Q` for some `n` form a subgroup containing `Q`, and `Q` spans `ℤ^r`. -/
theorem IsToricMonoid.exists_add_nsmul_mem {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : IsToricMonoid Q) {a₀ : Fin r → ℤ} (h : IsInteriorElement Q a₀) (b : Fin r → ℤ) :
    ∃ n : ℕ, b + n • a₀ ∈ Q := by
  have hb : b ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ.closure_eq_top ▸ trivial
  suffices H : (∃ n : ℕ, b + n • a₀ ∈ Q) ∧ ∃ n : ℕ, -b + n • a₀ ∈ Q from H.1
  induction hb using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn⟩ := h.2 x hx
    exact ⟨⟨0, by rwa [zero_smul, add_zero]⟩, ⟨n, by rwa [neg_add_eq_sub]⟩⟩
  | zero => exact ⟨⟨0, by simp [Q.zero_mem]⟩, ⟨0, by simp [Q.zero_mem]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨n₁, h₁⟩, ⟨m₁, k₁⟩⟩ := hx
    obtain ⟨⟨n₂, h₂⟩, ⟨m₂, k₂⟩⟩ := hy
    refine ⟨⟨n₁ + n₂, ?_⟩, ⟨m₁ + m₂, ?_⟩⟩
    · convert Q.add_mem h₁ h₂ using 1
      rw [add_nsmul]
      abel
    · convert Q.add_mem k₁ k₂ using 1
      rw [add_nsmul]
      abel
  | neg x _ hx => exact ⟨hx.2, by rw [neg_neg]; exact hx.1⟩

/-! ### The monoid `ℤ^r × ℕ^c` -/

/-- The monoid `ℤ^r × ℕ^c` of the maps `Fin r ⊕ Fin c → ℤ` that are nonnegative on `Fin c`. -/
def torusMonoid (r c : ℕ) : AddSubmonoid (Fin r ⊕ Fin c → ℤ) where
  carrier := {f | ∀ j, 0 ≤ f (Sum.inr j)}
  add_mem' ha hb j := add_nonneg (ha j) (hb j)
  zero_mem' _ := le_rfl

theorem mem_torusMonoid {r c : ℕ} {f : Fin r ⊕ Fin c → ℤ} :
    f ∈ torusMonoid r c ↔ ∀ j, 0 ≤ f (Sum.inr j) :=
  Iff.rfl

/-- The monoid `ℤ^r × ℕ^c` is the monoid `Toric.coordMonoid t` of `ℤ^(r + c)` for the last `c` coordinates `t`. -/
def torusMonoidEquiv (r c : ℕ) :
    torusMonoid r c ≃+ Toric.coordMonoid (Finset.univ.image (Fin.natAdd r : Fin c → Fin (r + c))) where
  toFun f := ⟨f.1 ∘ finSumFinEquiv.symm, fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    simpa using f.2 j⟩
  invFun g := ⟨g.1 ∘ finSumFinEquiv, fun j => by
    simpa using g.2 (Fin.natAdd r j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  left_inv f := Subtype.ext (by ext; simp)
  right_inv g := Subtype.ext (by ext; simp)
  map_add' _ _ := rfl

/-- **`k[ℤ^r × ℕ^c]` is a regular ring** for a regular ring `k` (Proposition 6.4.4(4)). -/
theorem isRegularRing_torusMonoid (k : Type u) [CommRing k] [IsRegularRing k] (r c : ℕ) :
    IsRegularRing (AddMonoidAlgebra k (torusMonoid r c)) :=
  have := Toric.isRegularRing_coordMonoid k (Finset.univ.image (Fin.natAdd r : Fin c → Fin (r + c)))
  IsRegularRing.of_ringEquiv (AddMonoidAlgebra.domCongr k k (torusMonoidEquiv r c).symm).toRingEquiv

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- The embedding of `Q ⊕ ℕ^c` in `ℤ^r × ℕ^c`. -/
def extTorusEmb : C.ExtMonoid →+ torusMonoid C.rank C.dim :=
  C.extEmb.codRestrict _ fun x => mem_torusMonoid.2 fun j => by simp [extEmb]

/-- **The torus part of `κ[Q ⊕ ℕ^c]` is regular.** Let `a₀` be an interior element of `Q`. For a field `κ`, the local ring of `κ[Q ⊕ ℕ^c]` at a prime `q` that does not contain `e^(a₀, 0)` is regular: inverting `e^(a₀, 0)` gives `κ[ℤ^r × ℕ^c]`. -/
theorem isRegularLocalRing_localization_extMonoid {K : Type u} [Field K] {a₀ : Fin C.rank → ℤ}
    (h₀ : IsInteriorElement C.monoid a₀) (q : Ideal (AddMonoidAlgebra K C.ExtMonoid)) [q.IsPrime]
    (hq : single ((⟨a₀, h₀.1⟩ : C.monoid), (0 : Fin C.dim → ℕ)) 1 ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have := isRegularRing_torusMonoid K C.rank C.dim
  refine isRegularLocalRing_localization_of_single_notMem C.extTorusEmb
    (fun x y h => C.extEmb_injective (congrArg Subtype.val h)) _ ?_ ?_ q hq
  · refine isAddUnit_iff_exists_neg.2 ⟨⟨-C.extEmb (⟨a₀, h₀.1⟩, 0),
      mem_torusMonoid.2 fun j => by simp [extEmb]⟩, ?_⟩
    exact Subtype.ext (add_neg_cancel _)
  · intro g
    obtain ⟨n, hn⟩ := C.isToric.exists_add_nsmul_mem h₀ fun i => g.1 (Sum.inl i)
    refine ⟨n, (⟨_, hn⟩, fun j => (g.1 (Sum.inr j)).toNat), Subtype.ext (funext fun i => ?_)⟩
    rcases i with i | j
    · simp [extTorusEmb, extEmb]
    · simpa [extTorusEmb, extEmb] using mem_torusMonoid.1 g.2 j

end LogChart

/-- **Regularity descends along a flat map.** Let `f : A → B` be a flat map with `A` Noetherian, and `P` a prime of `B` with `B_P` regular. Then `A_p` is regular for `p = f⁻¹(P)`. -/
theorem isRegularLocalRing_localization_comap_of_flat {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hf : f.Flat) (P : Ideal B) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)] :
    IsRegularLocalRing (Localization.AtPrime (P.comap f)) := by
  let _ := (Localization.localRingHom (P.comap f) P f rfl).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime (P.comap f)) (Localization.AtPrime P)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.Flat (Localization.AtPrime (P.comap f)) (Localization.AtPrime P) :=
    hf.localRingHom P _ rfl
  have : IsNoetherianRing (Localization.AtPrime (P.comap f)) :=
    IsLocalization.isNoetherianRing (P.comap f).primeCompl _ inferInstance
  exact Singularity.Algebra.isRegularLocalRing_of_flat (B := Localization.AtPrime P)

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- **A log regular local ring is regular off its boundary, given a G-ring** (a step of the proof of Appendix A.3.2 of Volume 10 of the handbook). Let `R` be a Noetherian local ring that contains a field `𝕜`, with a log chart `C`, and `𝔭` a prime of `R` that contains no monomial `e^a`. Let `κ` be the residue field of `R̂`, and suppose that `κ[Q ⊕ ℕ^c]` is a G-ring. Then `R_𝔭` is a regular local ring. -/
theorem isRegularLocalRing_localization_of_forall_mono_notMem_of_isGRing (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 R] [IsNoetherianRing R]
    (hG : Singularity.Algebra.IsGRing
      (AddMonoidAlgebra (ResidueField (AdicCompletion (maximalIdeal R) R)) C.ExtMonoid))
    (𝔭 : Ideal R) [𝔭.IsPrime] (h𝔭 : ∀ a, C.mono a ∉ 𝔭) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) := by
  obtain ⟨a₀, h₀, -⟩ := C.radical_eq
  obtain ⟨ℓ, hℓ⟩ := C.exists_pos_dotProduct
  obtain ⟨θ, hθ, hmap, hres, hdim⟩ := C.exists_extMap 𝕜 hℓ
  let Rh := AdicCompletion (maximalIdeal R) R
  let Th := AdicCompletion (maximalIdeal Rh) Rh
  have := (Singularity.Algebra.faithfullyFlat_adicCompletion.{_, 0} R).1
  have := (Singularity.Algebra.faithfullyFlat_adicCompletion.{_, 0} Rh).1
  obtain ⟨P₁, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := Rh) 𝔭
  obtain ⟨Q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := Th) P₁
  let f : R →+* Th := (algebraMap Rh Th).comp (algebraMap R Rh)
  have hQf : Q.comap f = 𝔭 := by
    rw [← Ideal.comap_comap]
    change (Q.under Rh).under R = 𝔭
    rw [← Ideal.over_def Q P₁, ← Ideal.over_def P₁ 𝔭]
  have hf : f.Flat :=
    (RingHom.flat_algebraMap_iff.2 inferInstance).comp (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : IsRegularLocalRing (Localization.AtPrime Q) := by
    refine Singularity.Algebra.isRegularLocalRing_localization_of_map_degIdeal_eq_of_isGRing
      (C.extDeg hℓ) (C.eq_zero_of_extDeg_eq_zero hℓ) C.extEmb C.extEmb_injective θ hmap hres hdim
      hG Q ?_
    refine C.isRegularLocalRing_localization_extMonoid h₀ _ fun h => h𝔭 ⟨a₀, h₀.1⟩ ?_
    rw [← hQf, Ideal.mem_comap]
    rwa [Ideal.mem_comap, RingHom.comp_apply, hθ] at h
  have := isRegularLocalRing_localization_comap_of_flat f hf Q
  subst hQf
  exact this

/-- **A log regular local ring is regular off its boundary** (a step of the proof of Appendix A.3.2 of Volume 10 of the handbook, in characteristic `p`). Let `R` be an F-finite Noetherian local ring of characteristic `p` with a log chart `C`, and `𝔭` a prime of `R` that contains no monomial `e^a`. Then `R_𝔭` is a regular local ring: the residue field `κ` of `R̂` is F-finite, so `κ[Q ⊕ ℕ^c]` is F-finite, hence a G-ring. -/
theorem isRegularLocalRing_localization_of_forall_mono_notMem (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsNoetherianRing R] (hR : IsFFinite R p) (𝔭 : Ideal R) [𝔭.IsPrime]
    (h𝔭 : ∀ a, C.mono a ∉ 𝔭) : IsRegularLocalRing (Localization.AtPrime 𝔭) := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  let Rh := AdicCompletion (maximalIdeal R) R
  let K := ResidueField Rh
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hK : IsFFinite K p :=
    hR.of_surjective ((ResidueField.map (algebraMap R Rh)).comp (residue R))
      ((AdicCompletion.residueField_map_bijective R).2.comp residue_surjective)
  have : IsNoetherianRing (AddMonoidAlgebra K C.ExtMonoid) :=
    Algebra.FiniteType.isNoetherianRing K (AddMonoidAlgebra K C.ExtMonoid)
  have : CharP (AddMonoidAlgebra K C.ExtMonoid) p :=
    charP_of_injective_algebraMap (algebraMap K (AddMonoidAlgebra K C.ExtMonoid)).injective p
  exact C.isRegularLocalRing_localization_of_forall_mono_notMem_of_isGRing (ZMod p)
    (Singularity.Algebra.isGRing_of_isFFinite
      (hK.of_finiteType (B := AddMonoidAlgebra K C.ExtMonoid))) 𝔭 h𝔭

end LogChart

end Singularity
