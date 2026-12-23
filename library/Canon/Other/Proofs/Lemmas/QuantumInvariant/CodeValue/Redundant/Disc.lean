import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy

/-!
# A further curve bounding a disc

A further lower curve which bounds a disc off the family multiplies the value by the
factor: it may be moved, off the family, to a small circle missing the upper family.

## Main results

* `CodeValue.IsCurveValue.snoc_isotopic`: the further curve may be moved off the family;
* `CodeValue.IsCurveValue.snoc_of_disjoint`: a further curve missing the upper family;
* `CodeValue.IsCurveValue.snoc_disc`: a further curve bounding a free disc.
-/

noncomputable section

open Set Function Metric Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {k : Type u} [Field k] {E : CodeValue k} {l m : ℕ}
  {o : ManifoldOrientation (𝓡 2) F} {a : Fin l → SimpleClosedCurve (𝓡 2) F}
  {b : Fin m → SimpleClosedCurve (𝓡 2) F} {T T' : SimpleClosedCurve (𝓡 2) F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Disjoint curves and one more off them are disjoint. -/
theorem pairwise_disjoint_snoc (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hT : ∀ j, Disjoint (a j).range T.range) :
    Pairwise fun i j => Disjoint ((Fin.snoc a T : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F) i).range
      ((Fin.snoc a T : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F) j).range := fun i j hij => by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp at hij ⊢
  exacts [(hT _).symm, hT _, ha hij]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Transversality of a family and one more curve. -/
theorem isTransverse_snoc (hab : ∀ i j, (a j).IsTransverse (b i))
    (hT : ∀ i, T.IsTransverse (b i)) (i : Fin m) (j : Fin (l + 1)) :
    ((Fin.snoc a T : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F) j).IsTransverse (b i) := by
  cases j using Fin.lastCases <;> simp [hab i, hT i]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A family with one more curve contains a cut system if it does. -/
theorem containsCutSystem_snoc (hA : ContainsCutSystem a) (T : SimpleClosedCurve (𝓡 2) F) :
    ContainsCutSystem (Fin.snoc a T : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F) :=
  hA.of_range_eq fun i => ⟨i.castSucc, by simp⟩

variable [CompactSpace F] [ConnectedSpace F]

/-- The further curve may be moved in the complement of the family. -/
theorem IsCurveValue.snoc_isotopic {z : k}
    (h : IsCurveValue E o (Fin.snoc a T) b z) (hA : ContainsCutSystem a)
    (hB : ContainsCutSystem b)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hTa : ∀ j, Disjoint (a j).range T.range)
    (hT : ∀ i, T.IsTransverse (b i)) (hT' : ∀ i, T'.IsTransverse (b i)) {φ : F → F}
    (hφ : IsIsotopicToIdIn (𝓡 2) (⋃ j, (a j).range)ᶜ φ) (hr : φ '' T.range = T'.range) :
    IsCurveValue E o (Fin.snoc a T') b z := by
  refine h.of_isotopy_lower hφ.isCompactlyIsotopicToId (pairwise_disjoint_snoc ha hTa) hb
    (containsCutSystem_snoc hA T) hB (isTransverse_snoc hab hT)
        (isTransverse_snoc hab hT') fun j => ?_
  cases j using Fin.lastCases with
  | last => simp [hr]
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (image_congr fun y hy => hφ.apply_of_notMem fun h' => h' (mem_iUnion.2 ⟨j, hy⟩)).trans
      (image_id _) |>.symm

omit [T2Space F] [CompactSpace F] [ConnectedSpace F] in
/-- A further curve missing the upper family multiplies the value by the factor. -/
theorem IsCurveValue.snoc_of_disjoint {z : k} (h : IsCurveValue E o a b z)
    (hT : ∀ i, Disjoint T.range (b i).range) :
    IsCurveValue E o (Fin.snoc a T) b (E.lowerFactor * z) := by
  obtain ⟨n, upper, lower, s, tA, tB, hc, rfl⟩ := h
  have hcons : IsCurveValue E o (Fin.cons T a) b
      (E.lowerFactor * E.value ⟨upper, lower, s⟩) := by
    refine ⟨n, upper, Fin.cons [] lower, s, tA, tB, ⟨hc.mem_Ico, hc.existsUnique_upper,
      fun p => ?_, hc.pairwise_upper, fun j => ?_, fun i j p hi hj => ?_,
      fun i j s' hs' t ht he => ?_, fun i j p hi hj => ?_⟩, E.value_addEmptyLower ⟨upper, lower,
          s⟩ hc.isSimple⟩
    · obtain ⟨j, hj, hu⟩ := hc.existsUnique_lower p
      refine ⟨j.succ, by simpa using hj, fun j' hj' => ?_⟩
      cases j' using Fin.cases with
      | zero => simp at hj'
      | succ j' => exact congrArg Fin.succ (hu j' (by simpa using hj'))
    · cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using hc.pairwise_lower j
    · cases j using Fin.cases with
      | zero => simp at hj
      | succ j => simpa using hc.eq_point i j p hi (by simpa using hj)
    · cases j using Fin.cases with
      | zero => exact (disjoint_left.1 (hT i) ⟨t, he.symm⟩ ⟨s', rfl⟩).elim
      | succ j => simpa using hc.existsUnique_crossing i j s' hs' t ht (by simpa using he)
    · cases j using Fin.cases with
      | zero => simp at hj
      | succ j => simpa using hc.isPositive_iff i j p hi (by simpa using hj)
  have h' := hcons.comp_equiv (finRotate (l + 1)) (Equiv.refl _)
  rwa [show (Fin.cons T a : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F) ∘ finRotate (l + 1) =
    Fin.snoc a T from (Fin.snoc_eq_cons_rotate a T).symm, Equiv.coe_refl, comp_id] at h'

/-- A further curve bounding a disc off the family multiplies the value by the factor. -/
theorem IsCurveValue.snoc_disc {z : k} (h : IsCurveValue E o a b z) (hA : ContainsCutSystem a)
    (hB : ContainsCutSystem b)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hT : ∀ i, T.IsTransverse (b i)) {D : ℂ → F}
    (hD : IsDiscMap D) (hDT : D '' sphere 0 1 = T.range)
    (hDa : ∀ j, Disjoint (D '' closedBall 0 1) (a j).range) :
    IsCurveValue E o (Fin.snoc a T) b (E.lowerFactor * z) := by
  let S : ClosedOrientedManifold 2 := { carrier := F, orientation := o }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace F›
  obtain ⟨G, hG, hGs, hGd, hGD, hGc⟩ :=
    SimpleClosedCurve.exists_planeChart_of_isDiscMap (S := S) T hD hDT
  have hGl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ G :=
    isLocalDiffeomorph_of_bijective_mfderiv hGs fun y =>
      bijective_mfderiv_of_injective (S := S) (hGd y)
  set L := Complex.orthonormalBasisOneI.repr.symm
  set f : EuclideanSpace ℝ (Fin 2) → F := G ∘ L with hfdef
  have hfl : ∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v := fun v =>
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (g := G) (hg := hGl (L v))
  have hfi : Injective f := hG.injective.comp L.injective
  have hfs : f '' sphere 0 1 = T.range := by
    rw [hfdef, image_comp, L.image_sphere, map_zero, hGc]
  have hfc : f '' closedBall 0 1 = D '' closedBall 0 1 := by
    rw [hfdef, image_comp, L.image_closedBall, map_zero, hGD]
  -- a point off the upper family
  obtain ⟨p, hp, hpb⟩ : ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ i, f p ∉ (b i).range := by
    by_contra! hcov
    have hopen : IsOpen (f '' ball 0 1) :=
      (show IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f from hfl).isOpenMap _ isOpen_ball
    have hint : interior (f '' ball 0 1) = ∅ :=
      interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (b i).toFun)
        (s := fun _ => univ) (by simp) (fun i t _ => ((b i).contMDiff_toFun t).of_le (by simp))
        (by
          rintro _ ⟨v, hv, rfl⟩
          obtain ⟨i, t, ht⟩ := hcov v hv
          exact mem_iUnion.2 ⟨i, t, mem_univ t, ht⟩)
    rw [hopen.interior_eq] at hint
    exact (nonempty_ball.2 one_pos).image f |>.ne_empty hint
  -- a small circle about it
  have hev : ∀ᶠ v in 𝓝 p, v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ ∀ i, f v ∉ (b i).range :=
    (eventually_mem_set.2 (isOpen_ball.mem_nhds hp)).and (eventually_all.2 fun i =>
      (hfl p).contMDiffAt.continuousAt.eventually
        ((b i).isCompact_range.isClosed.isOpen_compl.mem_nhds (hpb i)))
  obtain ⟨ε, hε, hεp⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  have hp1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - p‖ < 1 := by
    rw [zero_sub, norm_neg]; exact mem_ball_zero_iff.1 hp
  obtain ⟨T₀, hT₀⟩ := exists_curve_starPoint (f := f) (z := p) (r := fun _ => ε) contDiff_const
    (fun _ => rfl) (fun _ => hε) (fun t => hfl _) hfi.injOn
  have hTr : T₀.range = f '' sphere p ε := by
    rw [← range_starPoint_const p hε, ← range_comp, ← hT₀]
    rfl
  have hT₀b : ∀ i, Disjoint T₀.range (b i).range := fun i => by
    rw [hTr, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩
    exact (hεp (sphere_subset_closedBall hv)).2 i
  have hmapsU : MapsTo f (closedBall 0 1) (⋃ j, (a j).range)ᶜ := fun v hv hv' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv'
    exact disjoint_left.1 (hDa j) (hfc ▸ mem_image_of_mem f hv) hj
  obtain ⟨φ, hφ, hφr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o (f := f) (S := closedBall 0 1)
    (fun v _ => hfl v) hfi.injOn
    (isClosed_iUnion_of_finite fun j => (a j).isCompact_range.isClosed).isOpen_compl hmapsU
    (r := fun _ => ε) contDiff_const (fun _ => rfl) (fun _ => hε) hp1 fun t s hs h₁ _ => by
      rw [mem_closedBall_iff_norm]
      rcases h₁ with h₁ | h₁
      · exact h₁
      · refine (mem_ball_iff_norm.1 (hεp ?_).1).le
        rwa [mem_closedBall_iff_norm, add_sub_cancel_left, norm_turnPolar, abs_of_pos hs]
  rw [range_starPoint_const p hε, hfs, ← hTr] at hφr
  obtain ⟨χ, hχ, hχl, -⟩ := hφ.exists_inverse
  refine (h.snoc_of_disjoint hT₀b).snoc_isotopic hA hB ha hb hab (fun j => ?_)
    (fun i => SimpleClosedCurve.isTransverse_of_disjoint (hT₀b i)) hT hχ
    (by rw [← hφr, hχl.image_image])
  rw [hTr, disjoint_right]
  rintro _ ⟨v, hv, rfl⟩ hv'
  exact hmapsU (ball_subset_closedBall (hεp (sphere_subset_closedBall hv)).1)
    (mem_iUnion.2 ⟨j, hv'⟩)

end Canon.CodeValue

end
