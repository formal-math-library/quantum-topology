import Canon.Other.Proofs.Lemmas.Algebra.Adic.Product
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.InvariantTable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LegAdjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Ext
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LegTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.SlotPairing
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Partial evaluations of fixed elements by invariant tables

If an element of a completed tensor power of the core subalgebra is fixed by the adjoint action,
its evaluation in all legs but one by invariant tables is fixed too, so it commutes with
everything and has weight zero.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_partialEvaluation`: the evaluation exists in
  the core subalgebra.
* `Canon.FormalQuantumGroup.IsStandardData.commute_partialEvaluation`: it is central.
* `Canon.FormalQuantumGroup.IsStandardData.isRootWeight_partialEvaluation`: it has weight zero.
-/

open PowerSeries Finsupp

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- One element in each of the legs that satisfy `p` is a tensor over the legs. -/
theorem legsProduct_filter_eq (p : Fin n → Bool) (u : FormalQuantumGroup a d) :
    legsProduct a d ((List.finRange n).filter p) u =
      legTensor a d n fun l ↦ if p l then rootLeg a d 0 u else 1 := by
  rw [legsProduct, legTensor_apply, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp
  | cons l L ih =>
    rcases hl : p l with - | -
    · simp [hl, ih]
    · simp [hl, ih, rootPlace_rootLeg, singleLeg]

namespace IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {n : ℕ}
  {c : (Fin n → PBWIndex w) → PowerSeries k}

omit [CharZero k] in
/-- A partial evaluation exists in the core subalgebra. -/
theorem exists_partialEvaluation (hc : IsAdicNull (X : PowerSeries k) c)
    (f : Fin n → PBWIndex w → PowerSeries k) (i : Fin n) :
    ∃ y ∈ coreTensorPower D d w h 1, HasAdicSum (X : PowerSeries k)
      (fun p ↦ partialPairing hc f i p • coreTensorBasis D d w h fun _ : Fin 1 ↦ p) y := by
  obtain ⟨y, hy⟩ := exists_hasAdicSum (k := k) (a := D.a) (d := d) PBWIndex.degree
    (finite_degree_lt_one (w := w)) fun J ↦ partialPairing hc f i J •
      rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w J.1 J.2.1 J.2.2)
  have hy' : HasAdicSum (X : PowerSeries k)
      (fun p ↦ partialPairing hc f i p • (h.coreMonomial p : RootPower D.a d 1)) y := by
    refine (iff_of_eq (congrArg (fun g ↦ HasAdicSum (X : PowerSeries k) g y)
      (funext fun J ↦ ?_))).1 hy
    rw [coe_coreMonomial, smul_smul, smul_smul, mul_comm]
  exact ⟨y, h.mem_coreTensorPower_of_hasAdicSum (isAdicNull_partialPairing hc f i)
    (fun J ↦ (h.coreMonomial J).2) hy', hy'⟩

variable (hc : IsAdicNull (X : PowerSeries k) c) {x : RootPower D.a d n}
  (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
  {f : Fin n → PBWIndex w → PowerSeries k} (hf : ∀ l, IsAdjointInvariantTable h (f l)) (i : Fin n)
  {y : RootPower D.a d 1}
  (hy : HasAdicSum (X : PowerSeries k)
    (fun p ↦ partialPairing hc f i p • coreTensorBasis D d w h fun _ : Fin 1 ↦ p) y)
include hx hf hy

/-- **The partial evaluation is fixed** by a generator `u` if maps that act by `u ▷` in one leg
and by factors unseen by the tables in the others add up to zero at the element. -/
theorem adjoint_partialEvaluation_eq_zero {u : FormalQuantumGroup D.a d}
    (hu : u ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d))
    (T : Fin n → Module.End (PowerSeries k) (RootPower D.a d n)) (h0 : ∑ j, T j x = 0)
    (hT : ∀ j (J : Fin n → PBWIndex w), ∃ v : Fin n → RootPower D.a d 1,
      T j (coreTensorBasis D d w h J) = legTensor D.a d n v ∧
        v j = rootExtend (h.adjoint u) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J j) ∧
        ∀ l ≠ j, ∃ s : PowerSeries k, v l = s • coreTensorBasis D d w h (fun _ : Fin 1 ↦ J l) ∧
          s * f l (J l) = f l (J l)) :
    rootExtend (h.adjoint u) y = 0 := by
  classical
  have hym : y ∈ coreTensorPower D d w h 1 := h.mem_coreTensorPower_of_hasAdicSum
    (isAdicNull_partialPairing hc f i) (fun J ↦ (h.coreMonomial J).2) hy
  set y' : coreTensorPower D d w h 1 :=
    ⟨_, h.rootExtend_adjoint_mem_coreTensorPower u hym⟩
  obtain ⟨e, he, hey⟩ := h.exists_coreExpansion y'
  suffices key : ∀ (g : PBWIndex w → PowerSeries k)
      (G : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k),
      (∀ (x : coreTensorPower D d w h 1) (c : PBWIndex w → PowerSeries k),
        IsAdicNull (X : PowerSeries k) c →
        HasAdicSum (X : PowerSeries k) (fun J ↦ c J • (h.coreMonomial J : RootPower D.a d 1))
          (x : RootPower D.a d 1) →
        HasAdicSum (X : PowerSeries k) (fun J ↦ c J * g J) (G x)) → G y' = 0 by
    have e0 : ∀ p, e p = 0 := fun p ↦ by
      obtain ⟨G, hG⟩ := h.exists_tableFunctional (Pi.single p 1)
      have := hG y' e he hey
      rw [key _ G hG] at this
      refine (this.unique series_eq_zero ?_).symm
      convert hasAdicSum_single (t := (X : PowerSeries k)) p (e p) using 1
      funext J
      rcases eq_or_ne J p with rfl | hJ
      · simp
      · simp [hJ]
    simp only [e0, zero_smul] at hey
    exact hasAdicSum_rootPower_unique hey HasAdicSum.zero
  intro g G hG
  -- the functionals of the tables in the legs
  set tab : Fin n → PBWIndex w → PowerSeries k := Function.update f i g with htab
  choose L hL using fun l ↦ h.exists_tableFunctional (tab l)
  have hLb : ∀ l K, L l (h.coreMonomial K) = tab l K := fun l K ↦ by
    have := hL l (h.coreMonomial K) (Pi.single K 1) (isAdicNull_single _ _) (by
      convert hasAdicSum_single (t := (X : PowerSeries k)) K
        (h.coreMonomial K : RootPower D.a d 1) using 1
      funext J
      rcases eq_or_ne J K with rfl | hJ
      · simp
      · simp [hJ])
    refine this.unique series_eq_zero ?_
    convert hasAdicSum_single (t := (X : PowerSeries k)) K (tab l K) using 1
    funext J
    rcases eq_or_ne J K with rfl | hJ
    · simp
    · simp [hJ]
  have hLG : ∀ z, L i z = G z := fun z ↦ by
    obtain ⟨b, hb, hbz⟩ := h.exists_coreExpansion z
    have := hL i z b hb hbz
    rw [htab, Function.update_self] at this
    exact this.unique series_eq_zero (hG z b hb hbz)
  choose v hv hvj hvl using hT
  have hmem : ∀ j J l, v j J l ∈ coreTensorPower D d w h 1 := fun j J l ↦ by
    rcases eq_or_ne l j with rfl | hl
    · rw [hvj]
      exact h.rootExtend_adjoint_mem_coreTensorPower u (h.coreTensorBasis_mem_coreTensorPower _)
    · obtain ⟨s, hs, -⟩ := hvl j J l hl
      rw [hs]
      exact Submodule.smul_mem _ _ (h.coreTensorBasis_mem_coreTensorPower _)
  set z : Fin n → (Fin n → PBWIndex w) → PowerSeries k :=
    fun j J ↦ ∏ l, L l ⟨v j J l, hmem j J l⟩ with hz
  choose e' he' hev using fun j J l ↦ h.exists_coreExpansion ⟨v j J l, hmem j J l⟩
  set E : Fin n → (Fin n → PBWIndex w) → (Fin n → PBWIndex w) → PowerSeries k :=
    fun j J K ↦ ∏ l, e' j J l (K l)
  have hE : ∀ j J, HasAdicSum (X : PowerSeries k)
      (fun K ↦ E j J K • coreTensorBasis D d w h K) (T j (coreTensorBasis D d w h J)) :=
    fun j J ↦ by
    rw [hv j J]
    convert hasAdicSum_multilinearMap (legTensor D.a d n) (he' j J)
      (v := fun _ K ↦ (h.coreMonomial K : RootPower D.a d 1)) (hev j J) using 3 with K
    rw [h.coreTensorBasis_eq_prod, legTensor_apply]
    rfl
  have hEz : ∀ j J, HasAdicSum (X : PowerSeries k)
      (fun K ↦ E j J K • ∏ l, tab l (K l)) (z j J) := fun j J ↦ by
    convert hasAdicSum_multilinearMap
      (MultilinearMap.mkPiAlgebra (PowerSeries k) (Fin n) (PowerSeries k)) (he' j J)
      (v := fun l K ↦ tab l K) (fun l ↦ by simpa using hL l _ _ (he' j J l) (hev j J l)) using 2
    all_goals rfl
  choose Z hZ using fun j ↦ exists_hasAdicSum_series hc (z j)
  have hsumT := fun j ↦ hx.map (T j)
  simp only [map_smul] at hsumT
  have hZ0 : ∑ j, Z j = 0 := by
    have hEnull : ∀ j, IsAdicNull (X : PowerSeries k) (combinedCoefficient hc (E j)) := fun j ↦
      isAdicNull_combinedCoefficient hc fun J ↦ isAdicNull_prod (he' j J)
    have h1 := hasAdicSum_finset_sum Finset.univ fun j _ ↦
      hasAdicSum_combinedCoefficient hc (hE j) (hsumT j)
    rw [h0] at h1
    simp only [← Finset.sum_smul] at h1
    have h2 := hasAdicSum_finset_sum Finset.univ fun j _ ↦
      hasAdicSum_combinedCoefficient hc (hEz j) (hZ j)
    simp only [← Finset.sum_smul] at h2
    have hzero : (fun K ↦ ∑ j, combinedCoefficient hc (E j) K) = fun _ ↦ 0 :=
      coreTensorBasis_coeff_unique h.isTopologicalBasis h1
        (by simpa [Pi.zero_def] using HasAdicSum.zero)
    simp only [fun K ↦ congrFun hzero K, zero_smul] at h2
    exact h2.unique series_eq_zero HasAdicSum.zero
  have hji : ∀ j ≠ i, Z j = 0 := fun j hj ↦ by
    refine (hZ j).unique series_eq_zero ?_
    have hzero : ∀ J, z j J = 0 := fun J ↦ Finset.prod_eq_zero (Finset.mem_univ j) (by
      have := hL j ⟨v j J j, hmem j J j⟩ _ (he' j J j) (hev j J j)
      refine this.unique series_eq_zero ?_
      rw [htab, Function.update_of_ne hj]
      have hs := hev j J j
      simp only [hvj j J] at hs
      exact hf j u hu (J j) _ (he' j J j) hs)
    simpa [hzero, Pi.zero_def] using HasAdicSum.zero
  have hZi : Z i = 0 := by rwa [Finset.sum_eq_single i (fun j _ hj ↦ hji j hj) (by simp)] at hZ0
  -- the functional of `u ▷` followed by the table
  set σ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k := G.comp
    ((rootExtend (h.adjoint u)).restrict fun z hz ↦
      h.rootExtend_adjoint_mem_coreTensorPower u hz)
  have hσy := h.hasAdicSum_apply σ (isAdicNull_partialPairing hc f i) (x := ⟨y, hym⟩) hy
  simp only [smul_eq_mul] at hσy
  have hup := hasAdicSum_tensorPairing_update hc f i fun p ↦ σ (h.coreMonomial p)
  rw [show G y' = σ ⟨y, hym⟩ from rfl, hσy.unique series_eq_zero hup, ← hZi]
  refine (hasAdicSum_tensorPairing hc _).unique series_eq_zero ?_
  convert hZ i using 2 with J
  rw [smul_eq_mul]
  refine congrArg (c J * ·) ?_
  simp only [hz]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l hl ↦ ?_)
  · rw [hLG]
    exact congrArg G (Subtype.ext (hvj i J).symm)
  · obtain ⟨s, hs, hsf⟩ := hvl i J l (Finset.ne_of_mem_erase hl)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), show (⟨v i J l, hmem i J l⟩ :
      coreTensorPower D d w h 1) = s • h.coreMonomial (J l) from Subtype.ext hs, map_smul, hLb,
      htab, Function.update_of_ne (Finset.ne_of_mem_erase hl), smul_eq_mul, hsf]

variable (hfix : IsAdjointFixed D.a d x)
include hfix

/-- The partial evaluation commutes with the `H j`. -/
theorem adjoint_H_partialEvaluation (m : I) :
    rootExtend (h.adjoint (H D.a d m)) y = 0 := by
  refine h.adjoint_partialEvaluation_eq_zero hc hx hf i hy (Or.inl (Or.inl ⟨m, rfl⟩))
    (fun j ↦ LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d j (H D.a d m)) -
      LinearMap.mulRight (PowerSeries k) (rootLeg D.a d j (H D.a d m)))
    (by simpa using hfix.adjoint_H m) fun j J ↦ ?_
  set g : Fin n → RootPower D.a d 1 := fun l ↦ coreTensorBasis D d w h fun _ : Fin 1 ↦ J l
  refine ⟨Function.update g j (rootExtend (h.adjoint (H D.a d m)) (g j)), ?_,
    Function.update_self .., fun l hl ↦ ⟨1, by rw [Function.update_of_ne hl, one_smul], one_mul _⟩⟩
  rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    h.coreTensorBasis_eq_prod, ← legTensor_apply g,
    show rootLeg D.a d j (H D.a d m) = legTensor D.a d n (Pi.mulSingle j (rootLeg D.a d 0
      (H D.a d m))) by rw [legTensor_mulSingle, rootPlace_rootLeg]; rfl,
    legTensor_mul, legTensor_mul, h.rootExtend_adjoint_H, MultilinearMap.map_update_sub]
  congr 2 <;>
    (funext l; rcases eq_or_ne l j with rfl | hl
     · simp
     · simp [hl])

/-- The partial evaluation has weight zero. -/
theorem isRootWeight_partialEvaluation : IsRootWeight D d 0 y := fun m ↦ by
  have e := h.adjoint_H_partialEvaluation hc hx hf i hy hfix m
  rw [h.rootExtend_adjoint_H] at e
  simpa using e

/-- The partial evaluation is fixed by `E m` and `F m`. -/
theorem adjoint_generators_partialEvaluation (m : I) :
    rootExtend (h.adjoint (E D.a d m)) y = 0 ∧ rootExtend (h.adjoint (F D.a d m)) y = 0 := by
  set K₁ := rootLeg D.a d (0 : Fin 1) (K D.a d (single m (1 : ℤ)))
  set K₂ := rootLeg D.a d (0 : Fin 1) (K D.a d (-single m (1 : ℤ)))
  have hk : kElement D.a d m true = K D.a d (single m (1 : ℤ)) ∧
      kElement D.a d m false = K D.a d (-single m (1 : ℤ)) :=
    ⟨by rw [K_single_one]; rfl, by rw [← Finsupp.single_neg, K_single_neg_one]; rfl⟩
  have hleg : ∀ (j : Fin n) (z : FormalQuantumGroup D.a d),
      rootLeg D.a d j z = legTensor D.a d n (Pi.mulSingle j (rootLeg D.a d 0 z)) := fun j z ↦ by
    rw [legTensor_mulSingle, rootPlace_rootLeg]; rfl
  constructor
  · refine h.adjoint_partialEvaluation_eq_zero hc hx hf i hy (Or.inl (Or.inr ⟨m, rfl⟩))
      (fun j ↦ LinearMap.mulLeft (PowerSeries k)
          (legsProduct D.a d ((List.finRange n).filter (· < j)) (kElement D.a d m true)) ∘ₗ
        LinearMap.mulRight (PowerSeries k)
          (legsProduct D.a d ((List.finRange n).filter (· < j)) (kElement D.a d m false)) ∘ₗ
        (LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d j (E D.a d m)) -
          LinearMap.mulRight (PowerSeries k)
              (rootLeg D.a d j (kElement D.a d m false * E D.a d m)) ∘ₗ
            LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d j (kElement D.a d m true))))
      (by simpa [mul_assoc] using hfix.adjoint_E m) fun j J ↦ ?_
    set g : Fin n → RootPower D.a d 1 := fun l ↦ coreTensorBasis D d w h fun _ : Fin 1 ↦ J l
    refine ⟨Function.update (fun l ↦ (if l < j then K₁ else 1) * g l * if l < j then K₂ else 1) j
      (rootExtend (h.adjoint (E D.a d m)) (g j)), ?_, Function.update_self .., fun l hl ↦ ?_⟩
    · rw [h.coreTensorBasis_eq_prod, ← legTensor_apply g]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, hleg, legsProduct_filter_eq, decide_eq_true_eq, hk, legTensor_mul,
        mul_sub, sub_mul,
        h.rootExtend_adjoint_E, MultilinearMap.map_update_sub]
      congr 2 <;>
        (funext l; rcases eq_or_ne l j with rfl | hl
         · simp [g]
         · simp [hl, g, K₁, K₂, mul_assoc])
    · rw [Function.update_of_ne hl]
      by_cases hlt : l < j
      · obtain ⟨s, hs, hs'⟩ := (hf l).exists_conj_K (single m (1 : ℤ)) (J l)
        exact ⟨s, by rw [if_pos hlt, if_pos hlt]; exact hs, hs'⟩
      · exact ⟨1, by rw [if_neg hlt, if_neg hlt, one_mul, mul_one, one_smul], one_mul _⟩
  · refine h.adjoint_partialEvaluation_eq_zero hc hx hf i hy (Or.inr ⟨m, rfl⟩)
      (fun j ↦ LinearMap.mulLeft (PowerSeries k)
          (legsProduct D.a d ((List.finRange n).filter (j < ·)) (kElement D.a d m false)) ∘ₗ
        LinearMap.mulRight (PowerSeries k)
          (legsProduct D.a d ((List.finRange n).filter (j < ·)) (kElement D.a d m true)) ∘ₗ
        (LinearMap.mulRight (PowerSeries k) (rootLeg D.a d j (kElement D.a d m true)) ∘ₗ
            LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d j (F D.a d m)) -
          LinearMap.mulRight (PowerSeries k)
            (rootLeg D.a d j (F D.a d m * kElement D.a d m true))))
      (by simpa [mul_assoc] using hfix.adjoint_F m) fun j J ↦ ?_
    set g : Fin n → RootPower D.a d 1 := fun l ↦ coreTensorBasis D d w h fun _ : Fin 1 ↦ J l
    refine ⟨Function.update (fun l ↦ (if j < l then K₂ else 1) * g l * if j < l then K₁ else 1) j
      (rootExtend (h.adjoint (F D.a d m)) (g j)), ?_, Function.update_self .., fun l hl ↦ ?_⟩
    · rw [h.coreTensorBasis_eq_prod, ← legTensor_apply g]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, hleg, legsProduct_filter_eq, decide_eq_true_eq, hk, legTensor_mul,
        mul_sub, sub_mul,
        h.rootExtend_adjoint_F, MultilinearMap.map_update_sub]
      congr 2 <;>
        (funext l; rcases eq_or_ne l j with rfl | hl
         · simp [g]
         · simp [hl, g, K₁, K₂, mul_assoc])
    · rw [Function.update_of_ne hl]
      by_cases hlt : j < l
      · obtain ⟨s, hs, hs'⟩ := (hf l).exists_conj_K (-single m (1 : ℤ)) (J l)
        rw [neg_neg] at hs
        exact ⟨s, by rw [if_pos hlt, if_pos hlt]; exact hs, hs'⟩
      · exact ⟨1, by rw [if_neg hlt, if_neg hlt, one_mul, mul_one, one_smul], one_mul _⟩

/-- **The partial evaluation is central.** -/
theorem commute_partialEvaluation (z : RootPower D.a d 1) : Commute y z := by
  have hw := h.isRootWeight_partialEvaluation hc hx hf i hy hfix
  have hK : ∀ γ, rootLeg D.a d 0 (K D.a d γ) * y = y * rootLeg D.a d 0 (K D.a d γ) := fun γ ↦ by
    rw [hw.K_mul h.coe_scaling, map_zero, Int.cast_zero, zero_mul,
      show QuantumGroup.formalExp (0 : k) = 1 by
        simpa using QuantumGroup.formalExp_intCast_mul (0 : ℤ) (1 : k),
      Units.val_one, map_one, one_smul]
  have hgen : ∀ s : I ⊕ I ⊕ I, Commute y
      (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (PowerSeries.C (FreeAlgebra.ι k s)))) := by
    rintro (m | m | m)
    · exact (sub_eq_zero.1 ((hw m).trans (by simp))).symm
    · have e := (h.adjoint_generators_partialEvaluation hc hx hf i hy hfix m).1
      rw [h.rootExtend_adjoint_E, hK, mul_assoc, ← map_mul, ← mul_assoc, K_mul_K, add_neg_cancel,
        K_zero_eq_one, one_mul, sub_eq_zero] at e
      exact e.symm
    · have e := (h.adjoint_generators_partialEvaluation hc hx hf i hy hfix m).2
      rw [h.rootExtend_adjoint_F, map_mul, mul_assoc, ← hK, ← mul_assoc, ← mul_assoc,
        mul_assoc (rootLeg D.a d 0 (F D.a d m)), sub_eq_zero] at e
      have e' := congrArg (· * rootLeg D.a d 0 (K D.a d (-single m (1 : ℤ)))) e
      beta_reduce at e'
      simp only [hK, ← mul_assoc] at e'
      simp only [mul_assoc, rootLeg_K_mul_neg, mul_one] at e'
      exact e'.symm
  refine (LinearMap.congr_fun (rootPower_linearMap_ext (L := LinearMap.mulLeft (PowerSeries k) y)
    (L' := LinearMap.mulRight (PowerSeries k) y) fun b ↦ ?_) z)
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  induction b using PiTensorProduct.induction_on with
  | add b b' hb hb' => rw [map_add, map_add, mul_add, add_mul, hb, hb']
  | smul_tprod r g =>
    rw [← smul_constant, map_smul, mul_smul_comm, smul_mul_assoc, rootMk_C_tprod, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    congr 1
    let φ : Free I k →ₐ[k] RootPower D.a d 1 :=
      (rootLeg D.a d 0).comp ((FormalQuantumGroup.mk D.a d).comp (constSeries k _))
    change y * φ (g 0) = φ (g 0) * y
    induction g 0 using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, Algebra.commutes]
    | grade1 s => exact (hgen s).eq
    | mul p q hp hq => rw [map_mul, ← mul_assoc, hp, mul_assoc, hq, mul_assoc]
    | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]

end IsStandardData

end Canon.FormalQuantumGroup

end
