/-
Tests for the double of a triangulated surface with boundary.
-/
import Canon.Published.Surface.DoubleTriangulation
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Surface.IdealTriangulation.Vertex
import Canon.TopManifold.Double

/-!
# Tests for the double of a triangulated surface

* The double is the double of the surface as a manifold: the surface and a second copy of it are
  embedded as the triangles and as their mirror images, and the two copies meet exactly in the
  boundary.
* The double has no boundary.  Its Euler characteristic is twice that of the surface, minus the
  number of boundary edges.
* The double of the ideal triangle is a sphere with three punctures: two triangles, three edges and
  three ideal vertices.
-/

namespace Published.Surface

namespace DoubleTriangulationSanity

open _root_.Surface _root_.Surface.IdealTriangulation Set Topology

universe u

section

variable {S : Type*} {F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

variable {T} in
/-- A point of a triangle glued to a point of a mirror image is the mirror image of that point. -/
theorem eq_mirror_of_sideGlued {f g : F} {x y : idealTriangle}
    (h : SideGlued (doubleSide T) ⟨.inl f, x⟩ ⟨.inr g, y⟩) : f = g ∧ x = mirror y := by
  obtain ⟨k, l, -, hs, hx, hy, h1, h2⟩ := h
  obtain ⟨-, hfg⟩ := doubleSide_inl_eq_inr hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfg
  have e1 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 2) = k + 2 := by decide
  have e2 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 := by decide
  have e3 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide
  refine ⟨rfl, Subtype.ext (fin3_ext_cyclic (-l) ?_ ?_ ?_)⟩
  · rw [mirror_apply, e2]
    exact h2.symm
  · rw [mirror_apply, e3]
    exact h1.symm
  · rw [mirror_apply, e1]
    exact hx.trans hy.symm

/-- The fold map of the double, which sends a triangle and its mirror image to the triangle. -/
noncomputable def fold : IdealRealization (doubleSide T) → S :=
  IdealRealization.lift
    (Sum.elim (fun f x => T.faceMap f x) fun f x => T.faceMap f (mirror x)) <| by
    rintro ⟨f | f, x⟩ ⟨g | g, y⟩ h
    · obtain ⟨k, l, hne, hs, rest⟩ := h
      exact T.faceMap_eq_faceMap_iff.2 (.inr ⟨k, l, by simpa using hne, Sum.inl_injective hs, rest⟩)
    · obtain ⟨rfl, rfl⟩ := eq_mirror_of_sideGlued h
      rfl
    · obtain ⟨rfl, rfl⟩ := eq_mirror_of_sideGlued h.symm
      rfl
    · obtain ⟨k, l, hne, hs, rest⟩ := h
      have h' : SideGlued (fun f k => T.side f (-k)) ⟨f, x⟩ ⟨g, y⟩ :=
        ⟨k, l, by simpa using hne, mirrorEdge_injective hs, rest⟩
      exact T.faceMap_eq_faceMap_iff.2 (.inr h'.mirrorImage)

/-- The inclusion of the surface in its double. -/
noncomputable def inclusion (s : S) : IdealRealization (doubleSide T) :=
  IdealRealization.lift (fun f x => IdealRealization.mk (doubleSide T) (.inl f) x) (by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, hne, hs, rest⟩
    exact IdealRealization.mk_eq_mk_of_glued ⟨k, l, by simpa using hne, congrArg Sum.inl hs, rest⟩)
    (T.toHomeomorph.symm s)

/-- The inclusion of the second copy of the surface in its double. -/
noncomputable def mirrorInclusion (s : S) : IdealRealization (doubleSide T) :=
  IdealRealization.lift (fun f x => IdealRealization.mk (doubleSide T) (.inr f) (mirror x)) (by
    rintro ⟨f, x⟩ ⟨g, y⟩ h
    have h' : SideGlued (fun f k => T.side f (-k)) ⟨f, mirror x⟩ ⟨g, mirror y⟩ :=
      SideGlued.mirrorImage (side := fun f k => T.side f (-k)) (by simpa only [neg_neg] using h)
    obtain ⟨k, l, hne, hs, rest⟩ := h'
    exact IdealRealization.mk_eq_mk_of_glued
      ⟨k, l, by simpa using hne, congrArg (mirrorEdge T) hs, rest⟩)
    (T.toHomeomorph.symm s)

/-- The inclusion sends each triangle to itself. -/
theorem inclusion_faceMap (f : F) (x : idealTriangle) :
    inclusion T (T.faceMap f x) = (doubleTriangulation T).faceMap (.inl f) x := by
  rw [inclusion, faceMap, T.toHomeomorph.symm_apply_apply]
  rfl

/-- The inclusion of the second copy sends each triangle to its mirror image. -/
theorem mirrorInclusion_faceMap (f : F) (x : idealTriangle) :
    mirrorInclusion T (T.faceMap f x) = (doubleTriangulation T).faceMap (.inr f) (mirror x) := by
  rw [mirrorInclusion, faceMap, T.toHomeomorph.symm_apply_apply]
  rfl

/-- The fold map is a left inverse of the inclusion. -/
theorem fold_inclusion : Function.LeftInverse (fold T) (inclusion T) := by
  intro s
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  rw [inclusion_faceMap]
  rfl

/-- The fold map is a left inverse of the inclusion of the second copy. -/
theorem fold_mirrorInclusion : Function.LeftInverse (fold T) (mirrorInclusion T) := by
  intro s
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  rw [mirrorInclusion_faceMap]
  exact congrArg (T.faceMap f) (mirror_mirror x)

/-- The fold map is continuous. -/
theorem continuous_fold : Continuous (fold T) := by
  refine IdealRealization.continuous_lift _ ?_
  rintro (f | f)
  · exact T.continuous_faceMap f
  · exact (T.continuous_faceMap f).comp mirror.continuous

/-- Property. The double is the double of the surface as a manifold: two copies of the surface,
embedded as the triangles and as their mirror images, cover it and meet exactly in the boundary. -/
theorem isGluedDouble : TopManifold.IsGluedDouble 2 (inclusion T) (mirrorInclusion T) := by
  have := (doubleTriangulation T).finite_faces
  have : T2Space (IdealRealization (doubleSide T)) := (doubleTriangulation T).t2Space
  refine ⟨(fold_inclusion T).isClosedEmbedding (continuous_fold T) ?_,
    (fold_mirrorInclusion T).isClosedEmbedding (continuous_fold T) ?_, ?_, fun s t => ?_⟩
  · exact (IdealRealization.continuous_lift _ fun f => IdealRealization.continuous_mk _ _).comp
      T.toHomeomorph.symm.continuous
  · exact (IdealRealization.continuous_lift _ fun f =>
      (IdealRealization.continuous_mk _ _).comp mirror.continuous).comp
        T.toHomeomorph.symm.continuous
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨f | f, x, rfl⟩ := IdealRealization.exists_rep z
    · exact .inl ⟨T.faceMap f x, inclusion_faceMap T f x⟩
    · refine .inr ⟨T.faceMap f (mirror x), ?_⟩
      rw [mirrorInclusion_faceMap, mirror_mirror]
      rfl
  · rw [T.topBoundary_eq_iUnion_edgeSet]
    constructor
    · intro h
      have hst : s = t := by
        rw [← fold_inclusion T s, h, fold_mirrorInclusion T t]
      subst hst
      refine ⟨rfl, ?_⟩
      obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
      rw [inclusion_faceMap, mirrorInclusion_faceMap] at h
      rcases (doubleTriangulation T).faceMap_eq_faceMap_iff.1 h with ⟨h, -⟩ | ⟨k, l, -, hs, hx, -⟩
      · exact absurd h Sum.inl_ne_inr
      · exact mem_iUnion.2 ⟨⟨_, (doubleSide_inl_eq_inr hs).1⟩, f, k, x, rfl, hx, rfl⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨⟨e, he⟩, f, k, x, rfl, hx, rfl⟩ := mem_iUnion.1 h
      rw [inclusion_faceMap, mirrorInclusion_faceMap]
      have e1 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 2) = k + 2 := by decide
      have e2 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 := by decide
      have e3 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide
      refine (doubleTriangulation T).faceMap_eq_faceMap_iff.2
        (.inr ⟨k, -k, by simp, ?_, hx, ?_, ?_, ?_⟩)
      · simp [doubleTriangulation, doubleSide, mirrorEdge, he]
      · rw [mirror_apply, e1]
        exact hx
      · rw [mirror_apply, e2]
      · rw [mirror_apply, e3]

/-- Property. The double has no boundary edges. -/
theorem not_isBoundaryEdge (e : E ⊕ {e : E // ¬ T.IsBoundaryEdge e}) :
    ¬ (doubleTriangulation T).IsBoundaryEdge e := by
  intro h
  have key {p q : (F ⊕ F) × Fin 3} (hp : doubleSide T p.1 p.2 = e)
      (hq : doubleSide T q.1 q.2 = e) : p = q := h.unique hp hq
  obtain e | ⟨e, he⟩ := e
  · by_cases hb : T.IsBoundaryEdge e
    · obtain ⟨f, k, rfl⟩ := T.side_surjective e
      have := key (p := (.inl f, k)) (q := (.inr f, -k)) rfl (by simp [doubleSide, mirrorEdge, hb])
      simp at this
    · obtain ⟨f, k, rfl⟩ := T.side_surjective e
      refine hb ⟨(f, k), rfl, fun q hq => ?_⟩
      have := key (p := (.inl q.1, q.2)) (q := (.inl f, k)) (congrArg Sum.inl hq) rfl
      simpa [Prod.ext_iff] using this
  · obtain ⟨f, k, rfl⟩ := T.side_surjective e
    refine he ⟨(f, k), rfl, fun q hq => ?_⟩
    have hm : mirrorEdge T (T.side f k) = .inr ⟨T.side f k, he⟩ := by simp [mirrorEdge, he]
    have := key (p := (.inr q.1, -q.2)) (q := (.inr f, -k))
      (by rw [doubleSide, neg_neg, hq, hm]) (by rw [doubleSide, neg_neg, hm])
    simpa [Prod.ext_iff] using this

/-- Property. The double is a surface without boundary. -/
theorem boundary_eq_empty : TopManifold.boundary 2 (IdealRealization (doubleSide T)) = ∅ := by
  rw [(doubleTriangulation T).topBoundary_eq_iUnion_edgeSet]
  exact iUnion_eq_empty.2 fun e => absurd e.2 (not_isBoundaryEdge T e)

/-- Property. Without boundary edges the double consists of two disjoint copies. -/
theorem disjoint_range (h : ∀ e, ¬ T.IsBoundaryEdge e) :
    Disjoint (range (inclusion T)) (range (mirrorInclusion T)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have := (((isGluedDouble T).2.2.2 s t).1 ht.symm).2
  rw [T.topBoundary_eq_iUnion_edgeSet] at this
  obtain ⟨e, -⟩ := mem_iUnion.1 this
  exact h _ e.2

end

/-- Property. The Euler characteristic of the double is twice that of the surface, minus the number
of boundary edges. -/
theorem eulerCharacteristic_double {S : Type u} {F E : Type u} [TopologicalSpace S]
    (T : IdealTriangulation S F E) :
    AlgebraicTopology.eulerCharacteristic (IdealRealization (doubleSide T)) =
      2 * AlgebraicTopology.eulerCharacteristic S - Nat.card {e : E // T.IsBoundaryEdge e} := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  have h := Nat.card_congr (Equiv.sumCompl (T.IsBoundaryEdge))
  rw [Nat.card_sum] at h
  rw [(doubleTriangulation T).eulerCharacteristic_eq, T.eulerCharacteristic_eq, Nat.card_sum,
    Nat.card_sum]
  push_cast
  rw [← h]
  push_cast
  ring

section

variable (T : IdealTriangulation (IdealRealization triangleSide) Unit (Fin 3))

/-- Every edge of a single triangle is a boundary edge. -/
theorem isBoundaryEdge_triangle (hT : T.side = triangleSide) (e : Fin 3) : T.IsBoundaryEdge e := by
  refine ⟨((), e), congrFun₂ hT () e, fun q hq => Prod.ext rfl ?_⟩
  exact (congrFun₂ hT q.1 q.2).symm.trans hq

/-- The sides of a single triangle and of its mirror image lie on the same edges, in opposite
order. -/
theorem doubleSide_triangle (hT : T.side = triangleSide) (f : Unit ⊕ Unit) (k : Fin 3) :
    doubleSide T f k = .inl (Sum.elim (fun _ => k) (fun _ => -k) f) := by
  obtain _ | _ := f
  · exact congrArg Sum.inl (congrFun₂ hT () k)
  · rw [doubleSide, mirrorEdge, dif_pos (isBoundaryEdge_triangle T hT _), hT]
    rfl

/-- Example. The double of the ideal triangle has the Euler characteristic `-1` of a sphere with
three punctures. -/
theorem eulerCharacteristic_double_triangle (hT : T.side = triangleSide) :
    AlgebraicTopology.eulerCharacteristic (IdealRealization (doubleSide T)) = -1 := by
  rw [eulerCharacteristic_double, T.eulerCharacteristic_eq,
    Nat.card_congr (Equiv.subtypeUnivEquiv (isBoundaryEdge_triangle T hT))]
  simp

/-- Example. The double of the ideal triangle has three ideal vertices, those of the triangle. -/
theorem card_vertex_double_triangle (hT : T.side = triangleSide) :
    Nat.card (doubleTriangulation T).Vertex = 3 := by
  let φ : (Unit ⊕ Unit) × Fin 3 → Fin 3 := fun p => Sum.elim (fun _ => p.2) (fun _ => 1 - p.2) p.1
  have key : ∀ p q : (Unit ⊕ Unit) × Fin 3, (p.1, p.2) ≠ (q.1, q.2 + 2) →
      Sum.elim (fun _ => p.2) (fun _ => -p.2) p.1 =
        Sum.elim (fun _ => q.2 + 2) (fun _ => -(q.2 + 2)) q.1 → φ p = φ q := by decide
  have hφ (p q : (Unit ⊕ Unit) × Fin 3) (h : CornerGlued (doubleSide T) p q) : φ p = φ q := by
    obtain ⟨hne, h⟩ := h
    rw [doubleSide_triangle T hT, doubleSide_triangle T hT] at h
    exact key p q hne (Sum.inl_injective h)
  let φ' : (doubleTriangulation T).Vertex ≃ Fin 3 :=
    { toFun := Quot.lift φ hφ
      invFun := (doubleTriangulation T).vertex (.inl ())
      left_inv := by
        rintro ⟨_ | _, k⟩
        · rfl
        · refine Quot.sound ⟨by simp, ?_⟩
          change doubleSide T (.inl ()) (1 - k) = doubleSide T (.inr ()) (k + 2)
          rw [doubleSide_triangle T hT, doubleSide_triangle T hT]
          refine congrArg Sum.inl ?_
          revert k
          decide
      right_inv := fun _ => rfl }
  rw [Nat.card_congr φ', Nat.card_fin]

end

end DoubleTriangulationSanity

end Published.Surface
