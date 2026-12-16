/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Conjugation
import Singularity.Charts.IsometricEmbedding
import Singularity.Charts.ValuedField
import Singularity.Valuation.Abhyankar.Basic

/-!
# Isometric embeddings of Abhyankar function fields in every characteristic

Theorem 5.2.5(a) of Volume 10 of the handbook, for a function field `K` over `k` with a real absolute value `v` trivial on `k` for which equality holds in Abhyankar's inequality: `trdeg_k K = rr(v) + td(v)`. Then `(K, v)` has an isometric `k`-embedding into `Ω = κ((t^ℝ))` for every algebraically closed `κ ⊇ k` of infinite transcendence degree, in every characteristic. The general Theorem 5.2.5(a), `Charts.exists_algHom_absVal_eq` of `Singularity/Charts/IsometricEmbedding.lean`, is proved in characteristic `p` only, since it uses Kaplansky's uniqueness theorem under hypothesis A.

## Main results

* `Charts.valuation_aeval_sub_lt_one`: a polynomial over `k` takes congruent values at congruent arguments.
* `Charts.exists_absVal_eq_of_representatives_of_isAlgebraic`: Step 4 of the proof of Theorem 5.2.5(a), without Kaplansky's theorem, when `L` is algebraic over every subfield that contains the representatives and has all the values.
* `Charts.isAlgebraic_of_trdeg_le`: this holds for the algebraic closure of a function field when equality holds in Abhyankar's inequality.
* `Charts.exists_algHom_absVal_eq_of_trdeg_le`: Theorem 5.2.5(a) for such a function field, in every characteristic.

## The proof

Steps 1 to 3 are those of the book, as in `Charts.exists_algHom_absVal_eq`: `L` is an algebraic closure of `K` with a real valuation `w` extending `v`, `F ⊆ L` is an algebraically closed field of representatives, and `s` is a section of the valuation on the value group `Γ` of `w`. The fraction field `E` of the group algebra `F[Γ]` maps into `L` by `t^γ ↦ s(γ)` and into `F((t^Γ))` by `t^γ ↦ t^γ`, with the same values.

Step 4 is different. Equality in Abhyankar's inequality makes `L` algebraic over `E`: let `r = rr(v)` and `d = td(v)`. Pick `f_1, …, f_r ∈ K` with values independent over `ℤ` and `y_1, …, y_d` in the valuation ring of `v` with residues algebraically independent over `k`. Then `E` contains elements `t_i` with the values of the `f_i`, and representatives `c_j ∈ F` of the residues of the `y_j`. The `t_i` and the `c_j` are algebraically independent over `k` (`Singularity.algebraicIndependent_sumElim_of_valuation`), and there are `r + d = trdeg_k L` of them, so they form a transcendence basis of `L`. Since `Ω = F((t^ℝ))` is algebraically closed, `L` embeds into `Ω` over `E`, and by the conjugation theorem (`Charts.exists_algEquiv_eq_comap`, Appendix A.4.8) it does so with the valuation ring of `w`. The two values agree on `E`, which has the whole value group `Γ`, so the embedding keeps the real values. This replaces Kaplansky's uniqueness theorem, so the characteristic plays no role.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal MvPolynomial

universe u

namespace Singularity

namespace Charts

section Polynomial

variable {k L : Type*} [CommRing k] [Field L] [Algebra k L] (w : Valuation L ℝ≥0)

/-- **A polynomial takes congruent values at congruent arguments.** Let `w` be a real valuation of `L` with `w ≤ 1` on the image of `k`. If `w(y_i) ≤ 1`, `w(c_i) ≤ 1` and `w(y_i - c_i) < 1` for all `i`, then `w(P(y) - P(c)) < 1` for every polynomial `P` over `k`. -/
theorem valuation_aeval_sub_lt_one (hk : ∀ a : k, w (algebraMap k L a) ≤ 1) {ι : Type*}
    {y c : ι → L} (hy : ∀ i, w (y i) ≤ 1) (hc : ∀ i, w (c i) ≤ 1) (h : ∀ i, w (y i - c i) < 1)
    (P : MvPolynomial ι k) : w (aeval y P - aeval c P) < 1 := by
  suffices w (aeval y P) ≤ 1 ∧ w (aeval c P) ≤ 1 ∧ w (aeval y P - aeval c P) < 1 from this.2.2
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, sub_self, map_zero]
    exact ⟨hk a, hk a, zero_lt_one⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨w.map_add_le hp.1 hq.1, w.map_add_le hp.2.1 hq.2.1, ?_⟩
    rw [add_sub_add_comm]
    exact w.map_add_lt hp.2.2 hq.2.2
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    refine ⟨(mul_le_of_le_one_right zero_le (hy i)).trans hp.1,
      (mul_le_of_le_one_right zero_le (hc i)).trans hp.2.1, ?_⟩
    have : aeval y p * y i - aeval c p * c i =
        (aeval y p - aeval c p) * y i + aeval c p * (y i - c i) := by ring
    rw [this]
    refine w.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_right zero_le (hy i)).trans_lt hp.2.2
    · exact (mul_le_of_le_one_left zero_le hp.2.1).trans_lt (h i)

end Polynomial

section Representatives

variable {L : Type u} [Field L] {w : Valuation L ℝ≥0} {F : Type u} [Field F] [Algebra F L]

/-- **Theorem 5.2.5(a), Step 4, without Kaplansky's theorem.** Let `L` be an algebraically closed field with a real valuation `w`, and `F ⊆ L` an algebraically closed field on which `w = 1`. Suppose that `L` is algebraic over every subring that contains `F` and has all the values of `w`. Then there is an embedding `φ : L → F((t^ℝ))` over `F` with `|φ(y)| = w(y)` for all `y`, in every characteristic.

The fraction field `E` of the group algebra `F[Γ]` of the value group maps into `L` and into `F((t^Γ))` with the same values, as in `Charts.exists_absVal_eq_of_representatives`. Its image in `L` has all the values, so `L` is algebraic over `E`. The field `F((t^ℝ))` is algebraically closed, so `L` embeds into it over `E`, and the conjugation theorem (`Charts.exists_algEquiv_eq_comap`) corrects the embedding to keep the valuation ring of `w`. As `E` has all the values, the embedding keeps the real values. -/
theorem exists_absVal_eq_of_representatives_of_isAlgebraic [IsAlgClosed L] [IsAlgClosed F]
    (hF1 : ∀ c : F, c ≠ 0 → w (algebraMap F L c) = 1)
    (halg : ∀ S : Subring L, (∀ c : F, algebraMap F L c ∈ S) →
      (∀ y : L, y ≠ 0 → ∃ x ∈ S, w x = w y) → ∀ x : L, IsAlgebraic S x) :
    ∃ φ : L →ₐ[F] HahnSeries ℝ F, ∀ y, absVal (φ y) = w y := by
  set Γ := valueGroup w
  obtain ⟨s, hs⟩ := exists_valueSection w
  let A := AddMonoidAlgebra F Γ
  let E := FractionRing A
  let H := HahnSeries ℝ F
  let ε : HahnSeries Γ F →ₐ[F] H :=
    HahnSeries.embDomainAlgHom Γ.subtype Subtype.val_injective fun _ _ => Iff.rfl
  let α : E →+* L := IsFractionRing.lift (ofSection_injective hs hF1)
  let β : E →+* HahnSeries Γ F := IsFractionRing.lift (toHahn_injective (Γ := Γ) (F := F))
  let : Algebra E L := α.toAlgebra
  let : Algebra E H := ((ε : HahnSeries Γ F →+* H).comp β).toAlgebra
  have hα : ∀ a, α (algebraMap A E a) = ofSection s a := fun a =>
    IsFractionRing.lift_algebraMap (ofSection_injective hs hF1) a
  have hβ : ∀ a, β (algebraMap A E a) = toHahn Γ F a := fun a =>
    IsFractionRing.lift_algebraMap (toHahn_injective (Γ := Γ) (F := F)) a
  have hαβ : ∀ e, w (α e) = hahnVal Γ F (β e) := fun e => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) e
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hα, hα, hβ, hβ,
      valuation_ofSection_eq hs hF1, valuation_ofSection_eq hs hF1]
  have hε : ∀ f, absVal (ε f) = hahnVal Γ F f := fun _ => rfl
  -- the monomial `c t^γ` of `E`
  have hmono : ∀ (g : Γ) (c : F), α (algebraMap A E (AddMonoidAlgebra.single g c)) =
      algebraMap F L c * (s (.ofAdd g) : L) := fun g c => by
    rw [hα, ofSection, AddMonoidAlgebra.lift_single, Algebra.smul_def]
    rfl
  have htF : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F L c = α (algebraMap F E c)
    rw [IsScalarTower.algebraMap_apply F A E, hα, AlgHom.commutes]
  have htH : IsScalarTower F E H := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F H c = ε (β (algebraMap F E c))
    rw [IsScalarTower.algebraMap_apply F A E, hβ, AlgHom.commutes, AlgHom.commutes]
  -- `L` is algebraic over `E`: the image of `E` contains `F` and has all the values.
  have : Algebra.IsAlgebraic E L := by
    let e : E ≃+* α.range := RingEquiv.ofBijective α.rangeRestrict
      ⟨fun a b h => α.injective (congrArg Subtype.val h), α.rangeRestrict_surjective⟩
    let : Algebra α.range E := e.symm.toRingHom.toAlgebra
    have : IsScalarTower α.range E L := IsScalarTower.of_algebraMap_eq fun r =>
      (congrArg Subtype.val (e.apply_symm_apply r)).symm
    refine ⟨fun x =>
      (halg α.range (fun c => ⟨algebraMap F E c, ?_⟩) (fun y hy => ?_) x).extendScalars
        e.symm.injective⟩
    · exact (IsScalarTower.algebraMap_apply F E L c).symm
    · obtain ⟨γ, hγ, hyγ⟩ := exists_mem_valueGroup w hy
      refine ⟨_, ⟨algebraMap A E (AddMonoidAlgebra.single ⟨γ, hγ⟩ 1), rfl⟩, ?_⟩
      rw [hmono, map_one, one_mul]
      exact NNReal.eq ((hs _).trans hyγ.symm)
  have : IsAlgClosure E L := ⟨inferInstance, inferInstance⟩
  -- An embedding over `E`, corrected by the conjugation theorem to keep the valuation ring.
  let φ₀ : L →ₐ[E] H := IsAlgClosed.lift (R := E) (S := L) (M := H)
  obtain ⟨g, hg⟩ := exists_algEquiv_eq_comap E L
    (absVal.valuationSubring.comap (φ₀ : L →+* H)) w.valuationSubring (by
      ext e
      change absVal (φ₀ (algebraMap E L e)) ≤ 1 ↔ w (α e) ≤ 1
      rw [AlgHom.commutes]
      change absVal (ε (β e)) ≤ 1 ↔ w (α e) ≤ 1
      rw [hε, hαβ])
  let φ : L →ₐ[E] H := φ₀.comp (g : L →ₐ[E] L)
  have hmem : ∀ x, w x ≤ 1 → absVal (φ x) ≤ 1 := fun x hx =>
    (SetLike.ext_iff.1 hg x).1 hx
  -- The two values agree on `E`, which has all the values.
  have hφv : ∀ y, absVal (φ y) = w y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨γ, hγ, hyγ⟩ := exists_mem_valueGroup w hy
    set e := algebraMap A E (AddMonoidAlgebra.single ⟨γ, hγ⟩ 1)
    have het : α e = (s (.ofAdd ⟨γ, hγ⟩) : Lˣ) := by
      rw [hmono, map_one, one_mul]
    set t : L := Units.val (s (.ofAdd ⟨γ, hγ⟩))
    have ht : w t = w y := NNReal.eq ((hs _).trans hyγ.symm)
    have ht0 : t ≠ 0 := Units.ne_zero _
    set z := y / t
    have hz : w z = 1 := by
      rw [map_div₀, ht, div_self (w.ne_zero_iff.2 hy)]
    have h1 := hmem z hz.le
    have h2 := hmem z⁻¹ (by rw [map_inv₀, hz, inv_one])
    have hφz : absVal (φ z) = 1 := by
      refine le_antisymm h1 ?_
      calc (1 : ℝ≥0) = absVal (φ z) * absVal (φ z⁻¹) := by
            rw [← map_mul, ← map_mul, mul_inv_cancel₀ (div_ne_zero hy ht0), map_one, map_one]
        _ ≤ absVal (φ z) := mul_le_of_le_one_right zero_le h2
    have hyz : y = z * algebraMap E L e := by
      change y = y / t * α e
      rw [het, div_mul_cancel₀ _ ht0]
    rw [hyz, map_mul, AlgHom.commutes, map_mul, hφz, one_mul]
    change absVal (ε (β e)) = w (z * α e)
    rw [hε, ← hαβ, map_mul, hz, one_mul]
  exact ⟨φ.restrictScalars F, hφv⟩

end Representatives

section Count

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {L : Type u} [Field L]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]

/-- **Equality in Abhyankar's inequality bounds the transcendence degree over the values.** Let `L / K` be algebraic, `K` a field of finite transcendence degree over `k` with a real absolute value `v` trivial on `k`, and `w` a real valuation of `L` extending `v`. Let `F` be a field of representatives for `w` over `k`. If `trdeg_k K ≤ rr(v) + td(v)`, then `L` is algebraic over every subring `S` of `L` that contains `F` and has all the values of `w`.

Let `f_1, …, f_r ∈ K` have values `log v(f_i)` that are independent over `ℚ`, with `r = rr(v)`, and `y_1, …, y_d` be elements of the valuation ring of `v` with residues independent over `k`, with `d = td(v)`. Pick `t_i ∈ S` with the value of `f_i` and `c_j ∈ F` with `w(y_j - c_j) < 1`. The `t_i` and the `c_j` are algebraically independent over `k` (`Singularity.algebraicIndependent_sumElim_of_valuation`): a nonzero polynomial in the `c_j` is congruent to the same polynomial in the `y_j`, which has value `1` (`Charts.valuation_aeval_sub_lt_one`). There are `r + d ≥ trdeg_k L` of them, so they form a transcendence basis of `L`. -/
theorem isAlgebraic_of_trdeg_le (v : ValuedField.AbsValue k K) (w : Valuation L ℝ≥0)
    (hw : w.comap (algebraMap K L) = v.val) (F : IntermediateField k L)
    (hF1 : ∀ x ∈ F, x ≠ 0 → w x = 1) (hF2 : ∀ y, w y ≤ 1 → ∃ c ∈ F, w (y - c) < 1)
    (hfin : Algebra.trdeg k K < ℵ₀)
    (hA : Algebra.trdeg k K ≤ Cardinal.lift.{u} v.ratRank + v.residueTrdeg)
    (S : Subring L) (hSF : ∀ c ∈ F, c ∈ S) (hSv : ∀ y : L, y ≠ 0 → ∃ x ∈ S, w x = w y)
    (x : L) : IsAlgebraic S x := by
  classical
  have hwv : ∀ a : K, w (algebraMap K L a) = v.val a := fun a => by
    rw [← Valuation.comap_apply, hw]
  -- A basis over `ℚ` of the span of the numbers `log v(f)`.
  obtain ⟨b, hbG, hspan, hb⟩ :=
    exists_linearIndependent ℚ {x : ℝ | ∃ f : K, f ≠ 0 ∧ Real.log (v.val f : ℝ) = x}
  have hbr : #b = v.ratRank := by
    rw [← rank_span_set hb, hspan]
    rfl
  -- A transcendence basis of the residue field.
  have : FaithfulSMul k v.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis k v.ResidueField
  have hTr : #T = v.residueTrdeg := hT.cardinalMk_eq_trdeg
  -- The elements `t_i` of `S` and `c_j` of `F`.
  choose f hf0 hflog using fun β : b =>
    (hbG β.2 : ∃ f : K, f ≠ 0 ∧ Real.log (v.val f : ℝ) = β)
  choose t htS htw using fun β : b =>
    hSv (algebraMap K L (f β)) ((map_ne_zero _).2 (hf0 β))
  have ht0 : ∀ β, t β ≠ 0 := fun β h => hf0 β (by
    have h' := (htw β).trans (hwv _)
    rwa [h, map_zero, eq_comm, Valuation.zero_iff] at h')
  choose y hyτ using fun τ : T => IsLocalRing.residue_surjective (R := v.ring) τ.1
  choose c hcF hcy using fun τ : T => hF2 (algebraMap K L (y τ)) (by
    rw [hwv]
    exact v.mem_ring.1 (y τ).2)
  -- A nonzero polynomial in the `y_j` has value `1`, since their residues are independent.
  have hres : ∀ P : MvPolynomial T k, P ≠ 0 → v.val (aeval (fun τ => (y τ : K)) P) = 1 := by
    intro P hP
    let Q : v.ring := MvPolynomial.eval₂ v.groundHom y P
    have hQK : (Q : K) = aeval (fun τ => (y τ : K)) P := by
      have hsub : v.ring.subtype.comp v.groundHom = algebraMap k K := RingHom.ext fun _ => rfl
      rw [aeval_def, ← hsub]
      exact MvPolynomial.eval₂_comp_left v.ring.subtype v.groundHom y P
    have hres0 : IsLocalRing.residue v.ring Q ≠ 0 := by
      have hQ : IsLocalRing.residue v.ring Q = aeval (fun τ : T => (τ : v.ResidueField)) P := by
        change IsLocalRing.residue v.ring (MvPolynomial.eval₂ v.groundHom y P) = _
        rw [MvPolynomial.eval₂_comp_left, aeval_def]
        have hfun : (IsLocalRing.residue v.ring ∘ y) = fun τ : T => (τ : v.ResidueField) :=
          funext hyτ
        rw [hfun]
        rfl
      rw [hQ]
      exact fun h => hP (algebraicIndependent_iff.1 hT.1 P h)
    rw [← hQK]
    refine le_antisymm (v.mem_ring.1 Q.2) (not_lt.1 fun hlt => hres0 ?_)
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have h := (v.val.isEquiv_valuation_valuationSubring).lt_iff_lt.1
      (show v.val (Q : K) < v.val 1 by rwa [map_one])
    rw [map_one] at h
    exact h
  -- The `t_i` and the `c_j` are algebraically independent over `k`.
  let tU : b → Lˣ := fun β => Units.mk0 (t β) (ht0 β)
  let u : b ⊕ T → L := Sum.elim (fun β => t β) fun τ => c τ
  have hind : AlgebraicIndependent k u := by
    refine algebraicIndependent_sumElim_of_valuation w tU ?_ (fun τ => c τ) fun P hP => ?_
    · let lg : Additive ℝ≥0ˣ →+ ℝ :=
        AddMonoidHom.mk' (fun x => Real.log ((x.toMul : ℝ≥0) : ℝ)) fun x y => by
          rw [toMul_add, Units.val_mul, NNReal.coe_mul,
            Real.log_mul (NNReal.coe_ne_zero.2 x.toMul.ne_zero)
              (NNReal.coe_ne_zero.2 y.toMul.ne_zero)]
      refine LinearIndependent.of_comp lg.toIntLinearMap ?_
      convert hb.restrict_scalars' ℤ using 1
      funext β
      change Real.log ((w (t β) : ℝ≥0) : ℝ) = β
      rw [htw, hwv, hflog]
    · have hk : ∀ a : k, w (algebraMap k L a) ≤ 1 := fun a => by
        rw [IsScalarTower.algebraMap_apply k K L, hwv]
        exact v.mem_ring.1 (v.algebraMap_mem_ring a)
      have hyw : ∀ τ, w (algebraMap K L (y τ)) ≤ 1 := fun τ => by
        rw [hwv]
        exact v.mem_ring.1 (y τ).2
      have hcw : ∀ τ, w (c τ) ≤ 1 := fun τ => by
        rcases eq_or_ne (c τ) 0 with h | h
        · rw [h, map_zero]
          exact zero_le
        · exact (hF1 _ (hcF τ) h).le
      have h1 := valuation_aeval_sub_lt_one w hk (y := fun τ => algebraMap K L (y τ))
        (c := fun τ => c τ) hyw hcw hcy P
      have h2 : w (aeval (fun τ => algebraMap K L (y τ)) P) = 1 := by
        rw [show (fun τ => algebraMap K L (y τ)) = algebraMap K L ∘ fun τ => (y τ : K) from
          rfl, MvPolynomial.aeval_algebraMap_apply, hwv]
        exact hres P hP
      rw [w.map_eq_of_sub_lt (by rw [w.map_sub_swap, h2]; exact h1), h2]
  -- There are at least `trdeg_k L` of them, so they form a transcendence basis.
  have hLK : Algebra.trdeg k L = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k K (A := L), trdeg_eq_zero (R := K), add_zero]
  have hbasis : IsTranscendenceBasis k u := by
    refine hind.isTranscendenceBasis_of_trdeg_le (hLK ▸ hfin) ?_
    rw [hLK, Cardinal.mk_sum, hbr, hTr, Cardinal.lift_uzero]
    exact hA
  have hle : ∀ z ∈ Algebra.adjoin k (Set.range u), z ∈ S := by
    let S' : Subalgebra k L :=
      { S with algebraMap_mem' := fun a => hSF _ (F.algebraMap_mem a) }
    refine fun z hz => (Algebra.adjoin_le (S := S') ?_) hz
    rintro _ ⟨β | τ, rfl⟩
    · exact htS β
    · exact hSF _ (hcF τ)
  let ι : Algebra.adjoin k (Set.range u) →+* S :=
    { toFun := fun z => ⟨z, hle z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin k (Set.range u)) S := ι.toAlgebra
  have : IsScalarTower (Algebra.adjoin k (Set.range u)) S L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := hbasis.isAlgebraic
  have hx := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range u)) x
  have hinj : Function.Injective (algebraMap (Algebra.adjoin k (Set.range u)) S) := fun a b h =>
    Subtype.ext (congrArg (fun z : S => (z : L)) h)
  exact hx.extendScalars hinj

end Count

/-- **Theorem 5.2.5(a) for Abhyankar function fields, in every characteristic.** Let `κ ⊇ k` be algebraically closed of infinite transcendence degree. Let `K ⊇ k` have finite transcendence degree, with a real absolute value `v` trivial on `k` such that `trdeg_k K ≤ rr(v) + td(v)`. Then `(K, v)` has an isometric `k`-embedding into `Ω = κ((t^ℝ))`. The proof is that of `Charts.exists_algHom_absVal_eq`, with Step 4 from `Charts.exists_absVal_eq_of_representatives_of_isAlgebraic` and `Charts.isAlgebraic_of_trdeg_le` instead of Kaplansky's theorem. -/
theorem exists_algHom_absVal_eq_of_trdeg_le {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] (hκ : ℵ₀ ≤ Algebra.trdeg k κ) {K : Type u} [Field K] [Algebra k K]
    (hKt : Algebra.trdeg k K < ℵ₀) (v : ValuedField.AbsValue k K)
    (hA : Algebra.trdeg k K ≤ Cardinal.lift.{u} v.ratRank + v.residueTrdeg) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, ∀ a : K, absVal (σ a) = v.val a := by
  obtain ⟨w, hw⟩ := exists_comap_eq_of_isAlgebraic (AlgebraicClosure K) v.val
  have hwk : ∀ c : k, c ≠ 0 → w (algebraMap k (AlgebraicClosure K) c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K), ← Valuation.comap_apply, hw]
    exact v.map_algebraMap c hc
  obtain ⟨F, hF1, hF, hF2⟩ := exists_fieldOfRepresentatives k w hwk
  have := hF
  obtain ⟨ψ, hψ⟩ := exists_absVal_eq_of_representatives_of_isAlgebraic (w := w) (F := F)
    (fun c hc => hF1 c c.2 fun h => hc (Subtype.ext h)) fun S hSF hSv x =>
      isAlgebraic_of_trdeg_le v w hw F hF1 hF2 hKt hA S (fun c hc => hSF ⟨c, hc⟩) hSv x
  -- `trdeg_k F ≤ trdeg_k L = trdeg_k K < ℵ₀ ≤ trdeg_k κ`.
  have hL : Algebra.trdeg k (AlgebraicClosure K) = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k K (A := AlgebraicClosure K), trdeg_eq_zero (R := K), add_zero]
  have hFL : Algebra.trdeg k F ≤ Algebra.trdeg k (AlgebraicClosure K) := by
    simpa using lift_trdeg_le_of_injective (IntermediateField.val F) Subtype.val_injective
  have hFκ : Algebra.trdeg k F ≤ Algebra.trdeg k κ := (hFL.trans hL.le).trans (hKt.le.trans hκ)
  set ι := (nonempty_algHom_of_trdeg_le k (F := F) (κ := κ) (by simpa using hFκ)).some
  let σ : K →+* HahnSeries ℝ κ := (mapCoeff (ι : F →+* κ)).comp
    ((ψ : AlgebraicClosure K →+* HahnSeries ℝ F).comp (algebraMap K (AlgebraicClosure K)))
  refine ⟨{ σ with commutes' := fun c => ?_ }, fun a => ?_⟩
  · change mapCoeff (ι : F →+* κ)
      (ψ (algebraMap K (AlgebraicClosure K) (algebraMap k K c))) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k F, ψ.commutes]
    simp only [HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      mapCoeff_C, RingHom.coe_coe, AlgHom.commutes]
  · change absVal (mapCoeff (ι : F →+* κ)
      (ψ (algebraMap K (AlgebraicClosure K) a))) = v.val a
    rw [absVal_mapCoeff, hψ, ← Valuation.comap_apply, hw]

end Charts

end Singularity
