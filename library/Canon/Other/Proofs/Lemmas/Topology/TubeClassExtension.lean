import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ZeroSurgeryHomology
import Canon.Other.Proofs.Lemmas.Topology.AxisComplement
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider

/-!
# Extending first classes over the core of a tube

A homomorphism on the first homology of the complement of the core of an open tube that vanishes
on the small circle around the core extends over the core, into a divisible group.

## Main results

* `Canon.exists_hom_extend_of_tube`
* `Canon.loopHomologyClass_eq_of_homotopic`
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- Homotopic loops have one class. -/
theorem loopHomologyClass_eq_of_homotopic {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    loopHomologyClass γ = loopHomologyClass γ' := by
  rw [loopHomologyClass_eq_map γ, loopHomologyClass_eq_map γ']
  obtain ⟨x, hx⟩ := (reducedHomologyEquiv Circle 0).surjective
    (loopHomologyClass (ContinuousMap.id Circle))
  rw [← hx, ← reducedHomologyEquiv_naturality, ← reducedHomologyEquiv_naturality,
    reducedMap_eq_of_homotopic h]

/-- A loop homotopic to a point has the zero class. -/
theorem loopHomologyClass_eq_zero_of_homotopic_const {γ : C(Circle, X)} {c : X}
    (h : γ.Homotopic (ContinuousMap.const _ c)) : loopHomologyClass γ = 0 := by
  rw [loopHomologyClass_eq_of_homotopic h, loopHomologyClass_eq_map]
  obtain ⟨x, hx⟩ := (reducedHomologyEquiv Circle 0).surjective
    (loopHomologyClass (ContinuousMap.id Circle))
  rw [← hx, ← reducedHomologyEquiv_naturality, reducedMap_const, map_zero]

/-- A homomorphism on the first homology of the complement of the core of an open tube that
vanishes on the circle around the core extends to one of the whole space. -/
theorem exists_hom_extend_of_tube [DivisibleBy A ℤ] {e : Circle × ℂ → X} (he : IsOpenEmbedding e)
    {K : Set X} (hK : IsClosed K) (hmem : ∀ p, e p ∈ K ↔ p.2 = 0)
    (hsub : K ⊆ range e) (u : singularHomology 1 ↥Kᶜ →+ A) (m : C(Circle, ↥Kᶜ))
    (hm : ∀ w : Circle, (m w : X) = e (1, w)) (hu : u (loopHomologyClass m) = 0) :
    ∃ χ : singularHomology 1 X →+ A,
      ∀ x, χ (singularHomologyMap 1 (subtypeInclusion Kᶜ) x) = u x := by
  classical
  have hV : IsOpen (range e) := he.isOpen_range
  have hcover : Kᶜ ∪ range e = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ K
    exacts [Or.inr (hsub hx), Or.inl hx]
  let E : (Circle × ℂ) ≃ₜ range e := he.isEmbedding.toHomeomorph
  -- the parallel of radius one
  let push : C(range e, ↥Kᶜ) := ⟨fun x => ⟨e ((E.symm x).1, 1), fun h =>
      one_ne_zero ((hmem _).1 h)⟩,
    (he.continuous.comp ((E.symm.continuous.fst).prodMk continuous_const)).subtype_mk _⟩
  let j : C(Torus, ↥(Kᶜ ∩ range e)) := ⟨fun p => ⟨e (p.1, p.2), fun h =>
    Circle.coe_ne_zero p.2 ((hmem _).1 h), mem_range_self _⟩,
    (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  let crd : C(↥(Kᶜ ∩ range e), Circle × ℂ) := ⟨fun x => E.symm ⟨x, x.2.2⟩,
    E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hcrd : ∀ x, e (crd x) = x := fun x =>
    congrArg Subtype.val (E.apply_symm_apply ⟨x, x.2.2⟩)
  have hne : ∀ x, (crd x).2 ≠ 0 := fun x h => x.2.1 (hcrd x ▸ (hmem _).2 h)
  have hunit : ∀ x, (crd x).2 / ‖(crd x).2‖ ∈ Submonoid.unitSphere ℂ := fun x => by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 (hne x)]
  let q : C(↥(Kᶜ ∩ range e), Torus) := ⟨fun x => ((crd x).1, ⟨_, hunit x⟩),
    crd.continuous.fst.prodMk ((crd.continuous.snd.div
      (Complex.continuous_ofReal.comp crd.continuous.snd.norm) fun x => by
        simpa using hne x).subtype_mk hunit)⟩
  have hjq : (j.comp q).Homotopic (ContinuousMap.id _) := by
    have hpos : ∀ t : unitInterval, ∀ x : ↥(Kᶜ ∩ range e),
        0 < (1 - (t : ℝ)) * ‖(crd x).2‖⁻¹ + t := fun t x => by
      have h := inv_pos.2 (norm_pos_iff.2 (hne x))
      rcases t.2.1.lt_or_eq with h0 | h0
      · have : 0 ≤ (1 - (t : ℝ)) * ‖(crd x).2‖⁻¹ := mul_nonneg (by linarith [t.2.2]) h.le
        linarith
      · rw [← h0]; simpa using h
    let sc : C(unitInterval × ↥(Kᶜ ∩ range e), ℂ) :=
      ⟨fun z => (((1 - (z.1 : ℝ)) * ‖(crd z.2).2‖⁻¹ + z.1 : ℝ) : ℂ) * (crd z.2).2,
        (Complex.continuous_ofReal.comp (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul
            ((crd.continuous.snd.norm.comp continuous_snd).inv₀ fun z => by
              simpa using hne z.2)).add
          (continuous_subtype_val.comp continuous_fst))).mul
            (crd.continuous.snd.comp continuous_snd)⟩
    have hsc : ∀ z, e ((crd z.2).1, sc z) ∈ Kᶜ ∩ range e := fun z =>
      ⟨fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos z.1 z.2).ne') (hne z.2) ((hmem _).1 h),
        mem_range_self _⟩
    let R : C(unitInterval × ↥(Kᶜ ∩ range e), ↥(Kᶜ ∩ range e)) :=
      ⟨fun z => ⟨_, hsc z⟩, (he.continuous.comp
        ((crd.continuous.fst.comp continuous_snd).prodMk sc.continuous)).subtype_mk hsc⟩
    refine ⟨{
      toContinuousMap := R
      map_zero_left := fun x => Subtype.ext (congrArg e (Prod.ext rfl ?_))
      map_one_left := fun x => Subtype.ext ?_ }⟩
    · simp [sc, q, div_eq_inv_mul]
    · simp [R, sc, hcrd]
  have htor : ∀ y : singularHomology 1 Torus, y =
      singularHomologyMap 1 torusLongitude (singularHomologyMap 1 ContinuousMap.fst y) +
        singularHomologyMap 1 torusMeridian (singularHomologyMap 1 ContinuousMap.snd y) := by
    intro y
    obtain ⟨y, rfl⟩ := (reducedHomologyEquiv Torus 0).surjective y
    simp only [← reducedHomologyEquiv_naturality, ← map_add]
    rw [reducedMap_torus_decomposition]
  let iL : C(↥(Kᶜ ∩ range e), ↥Kᶜ) := ContinuousMap.inclusion inter_subset_left
  let iR : C(↥(Kᶜ ∩ range e), range e) := ContinuousMap.inclusion inter_subset_right
  have hagree : ∀ x, u (singularHomologyMap 1 iL x) =
      (u.comp (singularHomologyMap 1 push)) (singularHomologyMap 1 iR x) := by
    intro x
    have hx : x = singularHomologyMap 1 j (singularHomologyMap 1 q x) := by
      obtain ⟨x, rfl⟩ := (reducedHomologyEquiv _ 0).surjective x
      rw [← singularHomologyMap_comp, ← reducedHomologyEquiv_naturality,
        reducedMap_eq_of_homotopic hjq, reducedMap_id]
    rw [hx]
    generalize singularHomologyMap 1 q x = y
    show u _ = u (singularHomologyMap 1 push _)
    simp only [← singularHomologyMap_comp]
    have hR : push.comp (iR.comp j) = ((iL.comp j).comp torusLongitude).comp ContinuousMap.fst := by
      refine ContinuousMap.ext fun p => Subtype.ext ?_
      show e ((E.symm ⟨e (p.1, p.2), _⟩).1, 1) = e (p.1, ((1 : Circle) : ℂ))
      rw [show (⟨e (p.1, p.2), mem_range_self _⟩ : range e) = E (p.1, p.2) from rfl,
        E.symm_apply_apply, Circle.coe_one]
    conv_lhs => rw [htor y]
    simp only [map_add, ← singularHomologyMap_comp, hR]
    refine (add_eq_left).2 ?_
    obtain ⟨n, hn⟩ := exists_eq_zsmul_loopHomologyClass_id
      (singularHomologyMap 1 ContinuousMap.snd y)
    rw [← ContinuousMap.comp_assoc, singularHomologyMap_comp, hn, map_zsmul,
      singularHomologyMap_loopHomologyClass]
    rw [show (((iL.comp j).comp torusMeridian).comp (ContinuousMap.id Circle)) = m from
      ContinuousMap.ext fun w => Subtype.ext (hm w).symm, map_zsmul, hu, smul_zero]
  obtain ⟨χ, hχ, -⟩ := exists_singularHomology_hom_extension hK.isOpen_compl hV hcover u
    (u.comp (singularHomologyMap 1 push)) hagree
  exact ⟨χ, hχ⟩

end Canon

end
