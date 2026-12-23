/-
Tests for sutured and pointed Heegaard diagrams.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Links2.Heegaard.CircleEmbeddings
import Canon.Lemmas.Links2.Heegaard.CircleComplements
import Canon.Lemmas.Links2.Heegaard.Velocity
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold.Orientation.Interval
import Canon.Published2.Heegaard.Diagram
import Canon.Published2.Heegaard.DualCurves
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Tests for sutured and pointed Heegaard diagrams

* Sutured diagrams: an annulus with its core, and two meridians and two longitudes of the torus.
  None are the circle, which is no surface, the plane, which is not compact, a meridian run twice,
  two equal meridians in one family, and a boundary circle of an annulus.
* Pointed diagrams: a meridian and a longitude of the torus.  None are the torus without circles,
  two equal circles, which are not transverse, a basepoint on a circle, and a circle that bounds a
  disc.
* Properties: the order of the families, the numbering and the orientation do not matter; a pointed
  diagram has finitely many crossings.
* Links: the pointed diagrams on Riemann surfaces, with one basepoint, and dual systems of disjoint
  circles.
-/

namespace Published2.Heegaard.DiagramSanity

open scoped Manifold ContDiff
open Set Function Module HeegaardFloer FloerAnalysis.TorusCircles

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold J ∞ S] {ι κ : Type*} [Finite ι] [Finite κ] {o : Manifold.Orientation J S}
  {α : ι → Circle → S} {β : κ → Circle → S}

/-- Property. The order of the two families does not matter. -/
theorem isSuturedDiagram_comm : IsSuturedDiagram o α β ↔ IsSuturedDiagram o β α :=
  ⟨fun h => ⟨h.1, h.2, h.4, h.3, h.6, h.5, h.8, h.7⟩,
    fun h => ⟨h.1, h.2, h.4, h.3, h.6, h.5, h.8, h.7⟩⟩

/-- Property. Nor does the orientation of the surface. -/
theorem isSuturedDiagram_neg : IsSuturedDiagram (-o) α β ↔ IsSuturedDiagram o α β :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩

/-- Property. Some of the circles of both families, in any order, are again such a diagram. -/
theorem isSuturedDiagram_comp {ι' κ' : Type*} [Finite ι'] [Finite κ'] {σ : ι' → ι} {τ : κ' → κ}
    (hσ : Injective σ) (hτ : Injective τ) (h : IsSuturedDiagram o α β) :
    IsSuturedDiagram o (α ∘ σ) (β ∘ τ) :=
  ⟨h.1, h.2, fun _ => h.3 _, fun _ => h.4 _, fun _ => h.5 _, fun _ => h.6 _,
    fun _ _ hi => h.7 (hσ.ne hi), fun _ _ hj => h.8 (hτ.ne hj)⟩

/-- Link. Two dual systems of disjoint circles on a closed surface are a sutured diagram. -/
theorem isSuturedDiagram_of_isGeometricallyDual [CompactSpace S] [BoundarylessManifold J S]
    (hE : finrank ℝ E = 2) {β : ι → Circle → S} (h : IsGeometricallyDual J α β)
    (hα : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')))
    (hβ : Pairwise fun i i' => Disjoint (range (β i)) (range (β i'))) : IsSuturedDiagram o α β :=
  ⟨hE, ‹_›, h.1, h.2, fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun _ _ => BoundarylessManifold.isInteriorPoint, hα, hβ⟩

variable {g : ℕ} {a b : Fin g → Circle → S} {z : S}

/-- Property. The families of a pointed diagram may be exchanged. -/
theorem isPointedDiagram_comm : IsPointedDiagram o a b z ↔ IsPointedDiagram o b a z := by
  have key {a b : Fin g → Circle → S} (h : IsPointedDiagram o a b z) : IsPointedDiagram o b a z :=
    ⟨isSuturedDiagram_comm.1 h.1, h.2, fun i j => (h.3 j i).symm, union_comm _ _ ▸ h.4, h.6, h.5⟩
  exact ⟨key, key⟩

/-- Property. The circles of a pointed diagram have finitely many crossings. -/
theorem finite_crossings (h : IsPointedDiagram o a b z) :
    ((⋃ i, range (a i)) ∩ ⋃ j, range (b j)).Finite := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by simp [h.finrank_eq_two])
  have hf : ∀ i j, {p : Circle × Circle | a i p.1 = b j p.2}.Finite := fun i j =>
    (h.transverse i j).finite_setOf_eq ((h.isSmoothEmbedding_left i).contMDiff.of_le (by simp))
      ((h.isSmoothEmbedding_right j).contMDiff.of_le (by simp)) (by simp [h.finrank_eq_two])
  refine (finite_iUnion fun i => finite_iUnion fun j =>
    (hf i j).image fun p => a i p.1).subset ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx'
  exact mem_iUnion₂.2 ⟨i, j, (s, t), ht.symm, rfl⟩

end General

/-! ### Pointed diagrams on Riemann surfaces -/

/-- Link. A pointed diagram with one basepoint on a Riemann surface is a pointed diagram. -/
theorem isPointedDiagram_pointedDiagram (D : FloerAnalysis.PointedDiagram) (hk : D.k = 1)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) D.Surface) (e : Fin D.genus ≃ Fin D.d) :
    IsPointedDiagram o (D.lower ∘ e) (D.upper ∘ e) (D.w ⟨0, by omega⟩) := by
  have hl : ⋃ i, range ((D.lower ∘ e) i) = ⋃ i, range (D.lower i) :=
    e.surjective.iUnion_comp fun i => range (D.lower i)
  have hu : ⋃ i, range ((D.upper ∘ e) i) = ⋃ i, range (D.upper i) :=
    e.surjective.iUnion_comp fun i => range (D.upper i)
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  have key {A : Set D.Surface} (hA : ∀ p ∉ A, ∃! m, D.w m ∈ connectedComponentIn Aᶜ p)
      (h0 : D.w ⟨0, by omega⟩ ∉ A) : IsConnected Aᶜ :=
    isConnected_of_mem_component h0 fun p hp =>
      let ⟨m, hm, _⟩ := hA p hp
      Subsingleton.elim m ⟨0, by omega⟩ ▸ hm
  refine ⟨⟨by simp, inferInstance, fun _ => D.lower_isSmoothEmbedding _,
    fun _ => D.upper_isSmoothEmbedding _, fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun _ _ h => D.lower_disjoint (e.injective.ne h),
    fun _ _ h => D.upper_disjoint (e.injective.ne h)⟩, D.isOfType, fun i j => ?_, ?_, ?_, ?_⟩
  · exact (transverse_iff_velocity (D.lower_isSmoothEmbedding _).contMDiff
      (D.upper_isSmoothEmbedding _).contMDiff).2 (D.transverse _ _)
  · rw [hl, hu]
    exact D.w_notMem _
  · rw [hl]
    exact key D.lower_component fun h => D.w_notMem _ (Or.inl h)
  · rw [hu]
    exact key D.upper_component fun h => D.w_notMem _ (Or.inr h)

/-- Link. A pointed diagram of positive genus on a Riemann surface, as one with one basepoint. -/
@[reducible] noncomputable def toPointedDiagram {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g : ℕ} (hg : 0 < g) {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    {α β : Fin g → Circle → S} {z : S} (h : IsPointedDiagram o α β z) :
    FloerAnalysis.PointedDiagram where
  genus := g
  k := 1
  d := g
  d_add_one := rfl
  d_pos := hg
  Surface := S
  nonemptySurface := ⟨z⟩
  isOfType := h.isOfType
  lower := α
  upper := β
  w _ := z
  lower_isSmoothEmbedding := h.isSmoothEmbedding_left
  upper_isSmoothEmbedding := h.isSmoothEmbedding_right
  lower_disjoint := h.disjoint_left
  upper_disjoint := h.disjoint_right
  transverse i j := (transverse_iff_velocity (h.isSmoothEmbedding_left i).contMDiff
    (h.isSmoothEmbedding_right j).contMDiff).1 (h.transverse i j)
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem _ := h.basepoint_notMem
  lower_component _ hp := ⟨0, h.isConnected_left.isPreconnected.subset_connectedComponentIn hp
    subset_rfl fun hz => h.basepoint_notMem (Or.inl hz), fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hp := ⟨0, h.isConnected_right.isPreconnected.subset_connectedComponentIn hp
    subset_rfl fun hz => h.basepoint_notMem (Or.inr hz), fun _ _ => Subsingleton.elim _ _⟩

/-! ### Sutured diagrams -/

/-- The circles in the interior of an annulus, parallel to its boundary, are smoothly embedded. -/
theorem isSmoothEmbedding_annulus {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) ∞ (fun z : Circle => (z, t)) ∧
      ∀ z : Circle, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint (z, t) := by
  have hi (z : Circle) : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint (z, t) := by
    show (z, t) ∈ ((𝓡 1).prod (𝓡∂ 1)).interior (Circle × Icc (0 : ℝ) 1)
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior ht⟩
  refine ⟨⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun z =>
    Checks.isImmersionAtOfComplement_of_isInteriorPoint (by simp) (by simp)
      (contMDiff_id.prodMk contMDiff_const) (hi z) ?_, isEmbedding_prodMkLeft t⟩, hi⟩
  rw [mfderiv_prod_left]
  exact fun v w h => congrArg Prod.fst h

/-- Example. An annulus with one circle of each family, both parallel to the boundary. -/
theorem isSuturedDiagram_annulus {s t : Icc (0 : ℝ) 1} (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : IsSuturedDiagram
      (Surface.circleOrientation.prod (.icc 0 1))
      (fun (_ : Fin 1) z => (z, s)) (fun (_ : Fin 1) z => (z, t)) :=
  ⟨by simp, inferInstance, fun _ => (isSmoothEmbedding_annulus hs).1,
    fun _ => (isSmoothEmbedding_annulus ht).1, fun _ => (isSmoothEmbedding_annulus hs).2,
    fun _ => (isSmoothEmbedding_annulus ht).2, fun i j h => absurd (Subsingleton.elim i j) h,
    fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- The points `1` and `-1` of the circle are different. -/
theorem injective_ite : Injective fun i : Fin 2 => if i = 0 then (1 : Circle) else -1 := by
  have h : (1 : Circle) ≠ -1 := fun h =>
    absurd (congrArg (Subtype.val : Circle → ℂ) h) (by norm_num)
  intro i j hij
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · rw [hi, hj]
  · exact absurd (by simpa [hi, hj] using hij) h
  · exact absurd (by simpa [hi, hj] using hij.symm) h
  · omega

/-- Example. Two meridians and two longitudes of the torus. -/
theorem isSuturedDiagram_torus : IsSuturedDiagram Surface.torusOrientation
    (fun (i : Fin 2) (z : Circle) => (z, if i = 0 then (1 : Circle) else -1))
    (fun (j : Fin 2) z => (if j = 0 then (1 : Circle) else -1, z)) where
  finrank_eq_two := by simp
  compactSpace := inferInstance
  isSmoothEmbedding_left _ := Torus.isSmoothEmbedding_prodMk_const _
  isSmoothEmbedding_right _ := isSmoothEmbedding_longitude _
  isInteriorPoint_left _ _ := BoundarylessManifold.isInteriorPoint
  isInteriorPoint_right _ _ := BoundarylessManifold.isInteriorPoint
  disjoint_left i i' h := disjoint_iff_forall_ne.2 (by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
    exact h (injective_ite (congrArg Prod.snd hzw)))
  disjoint_right i i' h := disjoint_iff_forall_ne.2 (by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
    exact h (injective_ite (congrArg Prod.fst hzw)))

/-- Non-example. The circle is no surface. -/
theorem not_isSuturedDiagram_circle : ¬ IsSuturedDiagram Surface.circleOrientation
    (Fin.elim0 : Fin 0 → Circle → Circle) (Fin.elim0 : Fin 0 → Circle → Circle) := fun h => by
  simpa using h.finrank_eq_two

/-- Non-example. The plane is not compact. -/
theorem not_isSuturedDiagram_plane : ¬ IsSuturedDiagram (Manifold.Orientation.euclidean 2)
    (Fin.elim0 : Fin 0 → Circle → EuclideanSpace ℝ (Fin 2))
    (Fin.elim0 : Fin 0 → Circle → EuclideanSpace ℝ (Fin 2)) := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 2)) h.compactSpace.isCompact_univ

/-- The curve that runs twice round a meridian is not injective. -/
theorem not_isSmoothEmbedding_double :
    ¬ Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞
      (fun z : Circle => (z ^ (2 : ℤ), (1 : Circle))) := by
  intro h
  have h1 := h.isEmbedding.injective
    (show ((1 : Circle) ^ (2 : ℤ), (1 : Circle)) = ((-1) ^ (2 : ℤ), 1) by simp [zpow_ofNat])
  exact absurd (congrArg (Subtype.val : Circle → ℂ) h1) (by norm_num)

/-- Non-example. A meridian run twice is no embedded circle. -/
theorem not_isSuturedDiagram_double_left : ¬ IsSuturedDiagram Surface.torusOrientation
    (fun (_ : Fin 1) (z : Circle) => (z ^ (2 : ℤ), (1 : Circle)))
    (fun (_ : Fin 1) z => ((1 : Circle), z)) := fun h =>
  not_isSmoothEmbedding_double (h.isSmoothEmbedding_left 0)

/-- Non-example. The same two curves in the other order. -/
theorem not_isSuturedDiagram_double_right : ¬ IsSuturedDiagram Surface.torusOrientation
    (fun (_ : Fin 1) (z : Circle) => ((1 : Circle), z))
    (fun (_ : Fin 1) z => (z ^ (2 : ℤ), (1 : Circle))) := fun h =>
  not_isSmoothEmbedding_double (h.isSmoothEmbedding_right 0)

/-- Non-example. Two circles of the first family may not meet. -/
theorem not_isSuturedDiagram_equal_left : ¬ IsSuturedDiagram Surface.torusOrientation
    (fun (_ : Fin 2) (z : Circle) => (z, (1 : Circle)))
    (fun (_ : Fin 1) z => ((1 : Circle), z)) := fun h =>
  disjoint_iff_forall_ne.1 (h.disjoint_left (i := 0) (j := 1) (by decide)) (mem_range_self 1)
    (mem_range_self 1) rfl

/-- Non-example. Two circles of the second family may not meet. -/
theorem not_isSuturedDiagram_equal_right : ¬ IsSuturedDiagram Surface.torusOrientation
    (fun (_ : Fin 1) (z : Circle) => (z, (1 : Circle)))
    (fun (_ : Fin 2) z => ((1 : Circle), z)) := fun h =>
  disjoint_iff_forall_ne.1 (h.disjoint_right (i := 0) (j := 1) (by decide)) (mem_range_self 1)
    (mem_range_self 1) rfl

/-- The points `(z, ⊥)` of an annulus lie on its boundary. -/
theorem not_isInteriorPoint_annulus (z : Circle) :
    ¬ ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint (z, (⊥ : Icc (0 : ℝ) 1)) := by
  intro h
  have h1 : (z, (⊥ : Icc (0 : ℝ) 1)) ∈ ((𝓡 1).prod (𝓡∂ 1)).interior (Circle × Icc (0 : ℝ) 1) := h
  rw [ModelWithCorners.interior_prod] at h1
  exact ((𝓡∂ 1).isBoundaryPoint_iff_not_isInteriorPoint _).1 Icc_isBoundaryPoint_bot h1.2

/-- Non-example. A boundary circle of an annulus is no circle of the first family. -/
theorem not_isSuturedDiagram_boundary_left : ¬ IsSuturedDiagram
    (Surface.circleOrientation.prod (.icc 0 1))
    (fun (_ : Fin 1) (z : Circle) => (z, (⊥ : Icc (0 : ℝ) 1)))
    (Fin.elim0 : Fin 0 → Circle → Circle × Icc (0 : ℝ) 1) := fun h =>
  not_isInteriorPoint_annulus 1 (h.isInteriorPoint_left 0 1)

/-- Non-example. Nor is it one of the second family. -/
theorem not_isSuturedDiagram_boundary_right : ¬ IsSuturedDiagram
    (Surface.circleOrientation.prod (.icc 0 1))
    (Fin.elim0 : Fin 0 → Circle → Circle × Icc (0 : ℝ) 1)
    (fun (_ : Fin 1) (z : Circle) => (z, (⊥ : Icc (0 : ℝ) 1))) := fun h =>
  not_isInteriorPoint_annulus 1 (h.isInteriorPoint_right 0 1)

/-! ### Pointed diagrams -/

section Pointed

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) AngleTorus)

/-- Example. A meridian and a longitude of the torus with a basepoint off them. -/
theorem isPointedDiagram_torus : IsPointedDiagram o (meridianCurve 1) (longitudeCurve 1)
    (AngleTorus.mk (-1) (-1)) where
  finrank_eq_two := by simp
  compactSpace := inferInstance
  isSmoothEmbedding_left := isSmoothEmbedding_meridianCurve 1
  isSmoothEmbedding_right := isSmoothEmbedding_longitudeCurve 1
  isInteriorPoint_left _ _ := BoundarylessManifold.isInteriorPoint
  isInteriorPoint_right _ _ := BoundarylessManifold.isInteriorPoint
  disjoint_left i j h := absurd (Subsingleton.elim i j) h
  disjoint_right i j h := absurd (Subsingleton.elim i j) h
  isOfType := Surface.isOfType_torus
  transverse i j := (transverse_iff_velocity (isSmoothEmbedding_meridianCurve 1 i).contMDiff
    (isSmoothEmbedding_longitudeCurve 1 j).contMDiff).2 fun s t _ => velocity_cross 1 1 i j s t
  basepoint_notMem h := h.elim (fun h => neg_ne_self 1 (mem_meridian.1 h))
    fun h => neg_ne_self 1 (mem_longitude.1 h)
  isConnected_left := isConnected_compl_meridian 1
  isConnected_right := isConnected_compl_longitude 1

/-- The torus has an orientation. -/
theorem exists_isPointedDiagram : ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) AngleTorus,
    IsPointedDiagram o (meridianCurve 1) (longitudeCurve 1) (AngleTorus.mk (-1) (-1)) :=
  let ⟨o, _⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation AngleTorus
  ⟨o, isPointedDiagram_torus o⟩

/-- Non-example. The torus without circles, since its genus is not zero. -/
theorem not_isPointedDiagram_empty (z : AngleTorus) :
    ¬ IsPointedDiagram o (Fin.elim0 : Fin 0 → Circle → AngleTorus) Fin.elim0 z := fun h =>
  Surface.not_isOfType_torus_zero h.isOfType

/-- Non-example. A circle is not transverse to itself. -/
theorem not_isPointedDiagram_equal :
    ¬ IsPointedDiagram o (meridianCurve 1) (meridianCurve 1) (AngleTorus.mk (-1) (-1)) := by
  intro h
  have h1 := (transverse_iff_velocity (isSmoothEmbedding_meridianCurve 1 0).contMDiff
    (isSmoothEmbedding_meridianCurve 1 0).contMDiff).1 (h.transverse 0 0) 1 1 rfl
  simp [velocity_meridianCurve] at h1

/-- Non-example. The basepoint may not lie on a circle of the first family. -/
theorem not_isPointedDiagram_basepoint_left :
    ¬ IsPointedDiagram o (meridianCurve 1) (longitudeCurve 1) (AngleTorus.mk (-1) 1) := fun h =>
  h.basepoint_notMem (Or.inl (mem_iUnion.2 ⟨0, -1, rfl⟩))

/-- Non-example. Nor may it lie on one of the second family. -/
theorem not_isPointedDiagram_basepoint_right :
    ¬ IsPointedDiagram o (meridianCurve 1) (longitudeCurve 1) (AngleTorus.mk 1 (-1)) := fun h =>
  h.basepoint_notMem (Or.inr (mem_iUnion.2 ⟨0, -1, rfl⟩))

/-- Non-example. A circle of the first family that bounds a disc. -/
theorem not_isPointedDiagram_smallCircle_left (z : AngleTorus) :
    ¬ IsPointedDiagram o smallCircle (longitudeCurve (Circle.exp Real.pi)) z := fun h =>
  not_isPreconnected_compl_smallCircle h.isConnected_left.isPreconnected

/-- Non-example. A circle of the second family that bounds a disc. -/
theorem not_isPointedDiagram_smallCircle_right (z : AngleTorus) :
    ¬ IsPointedDiagram o (longitudeCurve (Circle.exp Real.pi)) smallCircle z := fun h =>
  not_isPreconnected_compl_smallCircle h.isConnected_right.isPreconnected

end Pointed

end Published2.Heegaard.DiagramSanity
