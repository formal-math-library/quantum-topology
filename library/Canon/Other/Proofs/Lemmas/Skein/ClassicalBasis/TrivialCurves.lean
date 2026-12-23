import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Invariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.LocalMove
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.MonogonSweep
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Push
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureLoop

/-!
# A trivial curve together with a diagram without crossings

A single curve that bounds a disc with few marked points can be moved by an isotopy off a given
diagram, or onto a small circle round the puncture. So its union with a diagram without crossings
has the value of that diagram times the factor of the curve.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface} {A B B' H C : CurveDiagram S}

namespace CrossingCalculus

/-- The union of two diagrams has one value in both orders. -/
lemma value_union_symm (hS : CrossingCalculus S) (h : A.IsInGeneralPosition B) :
    h.symm.union.value = h.union.value :=
  hS.value_eq_of_image_eq (by rw [h.symm.image_union, h.image_union, union_comm])

open Classical in
/-- The value of a union with a diagram without crossings is an isotopy invariant of the other
diagram without crossings. -/
theorem value_union_eq_of_isIsotopic (hS : CrossingCalculus S)
    (hA : A.IsCrossingless) (hB : B.IsCrossingless) (hiso : B.IsIsotopic B')
    (h : A.IsInGeneralPosition B) (h' : A.IsInGeneralPosition B') :
    h.union.value = h'.union.value := by
  let F : CurveDiagram S → ClassModule S := fun D =>
    if hD : A.IsInGeneralPosition D then hD.union.value else 0
  have himg : ∀ D D' : CurveDiagram S, D.IsCrossingless → D.image = D'.image → F D = F D' := by
    intro D D' _ e
    simp only [F]
    by_cases hD : A.IsInGeneralPosition D
    · rw [dif_pos hD, dif_pos (hD.of_image_eq e)]
      exact hS.value_eq_of_image_eq (by
        rw [hD.image_union, (hD.of_image_eq e).image_union, e])
    · rw [dif_neg hD, dif_neg fun hD' => hD (hD'.of_image_eq e.symm)]
  have := eq_of_isIsotopic_of_isGraphMove hA himg (fun D D' hD hD' g g' hm => by
    simp only [F, dif_pos g, dif_pos g']
    exact hm.value_union_eq hS hA hD hD' g g') hB h h' hiso
  simpa only [F, dif_pos h, dif_pos h'] using this

end CrossingCalculus

namespace CurveDiagram

/-- A diagram without crossings united with a disjoint trivial loop. -/
lemma IsInGeneralPosition.crossinglessValue_union_of_trivial (h : H.IsInGeneralPosition C)
    (hH : H.IsCrossingless) (hn : C.numCurves = 1) (i : Fin C.numCurves)
    (hi : C.IsTrivialLoop i) :
    h.union.crossinglessValue = C.curveFactor i • H.crossinglessValue := by
  have hd : ∀ k, h.union.BoundsDisc (Fin.natAdd H.numCurves i) k ↔ C.BoundsDisc i k := fun k => by
    simp [BoundsDisc, component, IsInGeneralPosition.union]
  have ha : h.union.isArc (Fin.natAdd H.numCurves i) = C.isArc i := by
    simp [IsInGeneralPosition.union]
  have hr : range (Fin.castAdd C.numCurves (n := H.numCurves)) =
      ({Fin.natAdd H.numCurves i}ᶜ : Set (Fin (H.numCurves + C.numCurves))) := by
    have : Subsingleton (Fin C.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
    ext j
    induction j using Fin.addCases with
    | left j => simp [Fin.ext_iff]; omega
    | right j => simp [Subsingleton.elim j i, Fin.ext_iff]; omega
  rw [crossinglessValue_eq_smul_select (D := h.union)
    (by simpa [IsTrivialLoop, hd, ha] using hi) (Fin.castAdd_injective _ _) hr]
  congr 1
  · simp only [curveFactor, ha]
    split_ifs <;> simp_all
  · refine (hH.crossinglessValue_eq ?_).symm
    exact iUnion_congr fun j => by simp [component, select, IsInGeneralPosition.union]

end CurveDiagram

namespace CrossingCalculus

variable (hS : CrossingCalculus S)

include hS

/-- A loop bounding a disc without marked points gives the factor `-2`. -/
theorem value_union_loop_zero (hH : H.IsCrossingless) (hC : C.IsCrossingless)
    (hn : C.numCurves = 1) {i : Fin C.numCurves} (hi : C.isArc i = false) (hd : C.BoundsDisc i 0)
    (h : H.IsInGeneralPosition C) : h.union.value = (-2 : ℤ) • H.crossinglessValue := by
  obtain ⟨C', hn', hiso, hC', hdis⟩ := exists_isotopic_boundsDisc_zero_disjoint hn hi hd H
  have hC'c := (hS.crossinglessValue_eq hiso hC).1
  obtain ⟨h', hc⟩ := hH.exists_union hC'c (fun a b s hs t ht e => disjoint_left.1 hdis
      (e ▸ apply_mem_image b (innerDomain_subset _ ht))
      (apply_mem_image a (innerDomain_subset _ hs)))
    fun a b _ hb => by simp [(hC' b).1] at hb
  rw [hS.value_union_eq_of_isIsotopic hH hC hiso h h', value_of_isCrossingless hc]
  set j : Fin C'.numCurves := ⟨0, hn' ▸ zero_lt_one⟩
  rw [h'.crossinglessValue_union_of_trivial hH hn' j ⟨(hC' j).1, .inl (hC' j).2⟩]
  simp [curveFactor, (hC' j).1, (hC' j).2]

/-- A loop bounding a disc with one marked point gives the factor `2`. -/
theorem value_union_loop_one (hS₁ : ¬S.HasOncePuncturedSphereComponent) (hH : H.IsCrossingless)
    (hC : C.IsCrossingless) (hn : C.numCurves = 1) {i : Fin C.numCurves}
    (hi : C.isArc i = false) (hd : C.BoundsDisc i 1) (h : H.IsInGeneralPosition C) :
    h.union.value = (2 : ℤ) • H.crossinglessValue := by
  obtain ⟨f, hf, hfe, hk⟩ := hd
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hk
  -- a chart of the puncture
  obtain ⟨hpf, hpm⟩ := hp.ge (mem_singleton p)
  obtain ⟨g, hg, hgD, -, hgm⟩ := exists_disc_param hi hf hfe
    (S.marked.finite_toSet.sdiff (t := {p})).isClosed.isOpen_compl (by
      rw [range_disc_eq]
      refine union_subset (fun x hx hxm => hxm.2 (hp.le ⟨hx, hxm.1⟩)) fun x hx hxm => ?_
      obtain ⟨t, -, rfl⟩ := hfe.le hx
      exact C.isTransverse.notMem_marked (t := t) (i := i) (by rw [hi]; trivial) hxm.1)
  obtain ⟨a, -, ha⟩ := hgD.ge (image_subset_range _ _ hpf)
  have honly : ∀ z, g z ∈ S.marked → g z = p := fun z hz =>
    by_contra fun hne => hgm (mem_range_self z) ⟨hz, hne⟩
  set J := Complex.orthonormalBasisOneI.repr.symm
  let T : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => a + J z
  have hT : ContDiff ℝ ∞ T := contDiff_const.add J.toContinuousLinearEquiv.contDiff
  have hTd : ∀ z, fderiv ℝ T z = J.toContinuousLinearEquiv.toContinuousLinearMap := fun z =>
    ((J.toContinuousLinearEquiv.hasFDerivAt).const_add a).fderiv
  let Q : PunctureChart S :=
    { toFun := g ∘ T
      contMDiff := hg.contMDiff.comp hT.contMDiff
      injective := hg.injective.comp ((add_right_injective a).comp J.injective)
      injective_mfderiv := fun z => by
        rw [mfderiv_comp z ((hg.contMDiff _).mdifferentiableAt (by simp))
          (hT.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hTd]
        exact (hg.injective_mfderiv _).comp J.injective
      zero_mem_marked := by simpa [T, ha] using hpm
      range_inter_marked := by
        refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self 0, by
          simpa [T, ha] using hpm⟩)
        rintro _ ⟨⟨z, rfl⟩, hz⟩
        simpa [T, ha] using honly _ hz }
  have hQ0 : Q.toFun 0 = p := by simp [Q, T, ha]
  obtain ⟨ε₁, hε₁, hcirc⟩ := exists_isotopic_puncture_circle hn hi hf hfe Q (by rw [hQ0, hp])
  obtain ⟨ε₀, hε₀, hbound⟩ := hH.exists_puncture_bound hS Q.contMDiff Q.injective
    Q.injective_mfderiv Q.zero_mem_marked Q.range_inter_marked hS₁
  obtain ⟨ε, hε, hεlt⟩ : ∃ ε, 0 < ε ∧ ε < min ε₀ ε₁ := exists_between (lt_min hε₀ hε₁)
  obtain ⟨C', -, hiso, -, himg⟩ := hcirc ε ⟨hε, hεlt.trans_le (min_le_right _ _)⟩
  obtain ⟨h', hv⟩ := hbound ε hε (hεlt.trans_le (min_le_left _ _)) C' himg
  rw [hS.value_union_eq_of_isIsotopic hH hC hiso h h', hv]

/-- An arc bounding a disc without marked points gives zero. -/
theorem value_union_monogon
    (hH : H.IsCrossingless) (hC : C.IsCrossingless) (hn : C.numCurves = 1) {i : Fin C.numCurves}
    (hi : C.isArc i = true) (hd : C.BoundsDisc i 0) (h : H.IsInGeneralPosition C) :
    h.union.value = 0 := by
  obtain ⟨C', hiso, ⟨j, hj, hjd⟩, hinter, hdir⟩ :=
    exists_isotopic_monogon_off hn hi hd H
  have hC'c := (hS.crossinglessValue_eq hiso hC).1
  obtain ⟨h', hc⟩ := hH.exists_union hC'c (fun a b s hs t ht e => H.isTransverse.notMem_marked hs
      (hinter ⟨e ▸ apply_mem_image b (innerDomain_subset _ ht),
        apply_mem_image a (innerDomain_subset _ hs)⟩)) (fun a b ha hb α β e r hr hv => by
    refine (hdir (H.curve a (endParam α))).notMem_of_mem_left
      (a := endVelocity S (H.curve a) α) ⟨a, endParam α, ha ▸ endParam_mem_paramDomain α, rfl,
        ⟨bif α then -1 else 1, by cases α <;> simp, fun _ => by cases α <;> simp [endParam],
          by rw [endVelocity, ha]⟩⟩
      ⟨b, endParam β, hb ▸ endParam_mem_paramDomain β, e.symm, r * (bif β then -1 else 1),
        by cases β <;> simp [hr.ne'], fun _ => by cases β <;> simp [endParam, hr],
        by rw [hv, endVelocity, hb, smul_smul]⟩)
  rw [hS.value_union_eq_of_isIsotopic hH hC hiso h h', value_of_isCrossingless hc]
  refine crossinglessValue_eq_zero_of_boundsDisc (i := Fin.natAdd _ j) ?_ ?_
  · simpa [IsInGeneralPosition.union] using hj
  · simpa [BoundsDisc, component, IsInGeneralPosition.union] using hjd

end CrossingCalculus

end Canon.MarkedSurface

end
