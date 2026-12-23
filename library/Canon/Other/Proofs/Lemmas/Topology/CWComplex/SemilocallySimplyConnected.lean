import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SkeletonHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.Contractible

/-!
# A finite CW complex is semilocally simply connected

Every point has an open neighbourhood whose inclusion in the complex is null-homotopic, and so
paths in it with the same end points are homotopic in the complex. Away from the centres of the
top cells a skeleton is deformed onto the one below, and around a centre an open cell is a chart.
-/

noncomputable section

open Metric Set Topology

/-- The images of two paths with the same end points under a null-homotopic map are homotopic. -/
theorem ContinuousMap.Nullhomotopic.path_map_homotopic {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (hf : f.Nullhomotopic) {a b : X} (p q : Path a b) :
    (p.map f.continuous).Homotopic (q.map f.continuous) := by
  obtain ⟨y, ⟨F⟩⟩ := hf
  have h : ∀ r : Path a b, Path.Homotopic.Quotient.mk (r.map f.continuous) =
      ((Path.Homotopic.Quotient.mk (F.evalAt a)).trans
        (Path.Homotopic.Quotient.refl y)).trans
          (Path.Homotopic.Quotient.mk (F.evalAt b)).symm := by
    intro r
    have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F r)
    simp only [Path.Homotopic.Quotient.mk_trans] at e
    replace e : (Path.Homotopic.Quotient.mk (r.map f.continuous)).trans
        (Path.Homotopic.Quotient.mk (F.evalAt b)) =
        (Path.Homotopic.Quotient.mk (F.evalAt a)).trans (Path.Homotopic.Quotient.refl y) := e
    refine Eq.trans ?_ (congrArg
      (fun z ↦ z.trans (Path.Homotopic.Quotient.mk (F.evalAt b)).symm) e)
    exact ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans ((congrArg _
      (Path.Homotopic.Quotient.trans_symm _)).trans (Path.Homotopic.Quotient.trans_refl _))).symm
  exact Path.Homotopic.Quotient.eq.1 ((h p).trans (h q).symm)

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)]

/-- Every point of a skeleton has an open neighbourhood with null-homotopic inclusion. -/
theorem exists_nullhomotopic_subtypeInclusion_skeletonLT (k : ℕ)
    (y : (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) :
    ∃ W : Set (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X),
      IsOpen W ∧ y ∈ W ∧ (subtypeInclusion W).Nullhomotopic := by
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := y
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hy
    exact hy.elim
  | succ k ih =>
    have := finite_cell (X := X) k
    by_cases hy : y ∈ cellCenters X k
    · obtain ⟨a, rfl⟩ := hy
      obtain ⟨φ, hφ⟩ := exists_chart_mem_source a
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hφ)
      let W := φ.source ∩ φ ⁻¹' ball (φ (cellsMap X k (.inl
        ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩))) r
      refine ⟨W, φ.isOpen_inter_preimage isOpen_ball, ⟨hφ, mem_ball_self hr⟩, ?_⟩
      have : ContractibleSpace (ball (φ (cellsMap X k (.inl
          ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩))) r) :=
        (convex_ball _ r).contractibleSpace (nonempty_ball.2 hr)
      let g : C(ball (φ (cellsMap X k (.inl ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩))) r,
          (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)) :=
        ⟨fun v ↦ φ.symm v, (φ.continuousOn_symm.mono hrs).domRestrict⟩
      let f : C(W, ball (φ (cellsMap X k (.inl ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩))) r) :=
        ⟨fun w ↦ ⟨φ w, w.2.2⟩,
          (φ.continuousOn.mono inter_subset_left).domRestrict.subtype_mk _⟩
      have e : subtypeInclusion W = g.comp f :=
        ContinuousMap.ext fun w ↦ (φ.left_inv w.2.1).symm
      rw [e]
      exact ((id_nullhomotopic _).comp_right g).comp_left f
    · obtain ⟨g, ⟨hg⟩, hgS⟩ := exists_homotopicRel_mapsTo_skeletonLT (X := X) (k := k)
      let g' : C(↥(cellCenters X k)ᶜ,
          (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) :=
        ⟨fun w ↦ ⟨g w, hgS w⟩, (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
      obtain ⟨V, hV, hyV, hV0⟩ := ih (g' ⟨y, hy⟩)
      have hC : IsOpen (cellCenters X k)ᶜ := (finite_range _).isClosed.isOpen_compl
      refine ⟨Subtype.val '' (g' ⁻¹' V), hC.isOpenMap_subtype_val _ (hV.preimage g'.continuous),
        ⟨⟨y, hy⟩, hyV, rfl⟩, ?_⟩
      have hmem : ∀ w ∈ Subtype.val '' (g' ⁻¹' V), ∃ h : w ∉ cellCenters X k, g' ⟨w, h⟩ ∈ V := by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨v.2, hv⟩
      let f : C(↥(Subtype.val '' (g' ⁻¹' V)), ↥(cellCenters X k)ᶜ) :=
        ⟨fun w ↦ ⟨w.1, (hmem w.1 w.2).1⟩, continuous_subtype_val.subtype_mk _⟩
      let fV : C(↥(Subtype.val '' (g' ⁻¹' V)), V) :=
        ⟨fun w ↦ ⟨g' (f w), (hmem w.1 w.2).2⟩, (g'.comp f).continuous.subtype_mk _⟩
      let inc : C((RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X),
          (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)) :=
        ⟨inclusion (RelCWComplex.skeletonLT_mono (by norm_cast; exact k.le_succ)),
          continuous_inclusion _⟩
      obtain ⟨c, hc⟩ := (hV0.comp_right inc).comp_left fV
      exact ⟨c, (ContinuousMap.Homotopic.comp ⟨hg.toHomotopy⟩ (.refl f)).trans hc⟩

variable (X) in
/-- A finite CW complex is one of its own skeleta. -/
theorem exists_skeletonLT_eq_univ :
    ∃ k : ℕ, (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) = univ := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X))
      (D := (∅ : Set X)))
  refine ⟨k, eq_univ_of_forall fun y ↦ ?_⟩
  obtain ⟨n, a, v, hv, rfl⟩ : ∃ n, ∃ a : Cell X n, y ∈ RelCWComplex.closedCell n a := by
    have hy : y ∈ (univ : Set X) := mem_univ y
    rw [← CWComplex.union (C := (univ : Set X))] at hy
    simpa only [mem_iUnion] using hy
  have hn : n < k := lt_of_not_ge fun h ↦ (hk n h).false a
  exact RelCWComplex.skeletonLT_mono (by exact_mod_cast hn)
    (RelCWComplex.closedCell_subset_skeletonLT n a ⟨v, hv, rfl⟩)

/-- Every point of a finite CW complex has an open neighbourhood in which paths with the same end
points are homotopic in the complex. -/
theorem exists_isOpen_forall_path_homotopic (y : X) :
    ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
      ∀ {a b : X} (p q : Path a b), range p ⊆ U → range q ⊆ U → p.Homotopic q := by
  obtain ⟨k, hk⟩ := exists_skeletonLT_eq_univ X
  obtain ⟨W, hW, hyW, hW0⟩ :=
    exists_nullhomotopic_subtypeInclusion_skeletonLT (X := X) k
      ⟨y, (Set.ext_iff.1 hk y).2 (mem_univ y)⟩
  let i : C(X, (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) :=
    ⟨fun z ↦ ⟨z, (Set.ext_iff.1 hk z).2 (mem_univ z)⟩, continuous_id.subtype_mk _⟩
  refine ⟨i ⁻¹' W, hW.preimage i.continuous, hyW, fun {a b} p q hp hq ↦ ?_⟩
  have hpath : ∀ r : Path a b, range r ⊆ i ⁻¹' W → ∃ r' : Path (X := W)
      ⟨i a, hp ⟨0, p.source⟩⟩ ⟨i b, hp ⟨1, p.target⟩⟩, ∀ t, ((r' t : _) : X) = r t := fun r hr ↦
    ⟨{  toFun := fun t ↦ ⟨i (r t), hr ⟨t, rfl⟩⟩
        continuous_toFun := (i.continuous.comp r.continuous).subtype_mk _
        source' := Subtype.ext (congrArg i r.source)
        target' := Subtype.ext (congrArg i r.target) }, fun _ ↦ rfl⟩
  obtain ⟨p', hp'⟩ := hpath p hp
  obtain ⟨q', hq'⟩ := hpath q hq
  have h := (hW0.comp_right (subtypeInclusion
    (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))).path_map_homotopic p' q'
  let j := (subtypeInclusion (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)).comp
    (subtypeInclusion W)
  rw [show p = p'.map j.continuous from Path.ext (funext fun t ↦ (hp' t).symm),
    show q = q'.map j.continuous from Path.ext (funext fun t ↦ (hq' t).symm)]
  exact h

end Canon

end
