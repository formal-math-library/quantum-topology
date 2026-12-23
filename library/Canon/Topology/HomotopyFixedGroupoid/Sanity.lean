import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Topology.HomotopyFixedMaps
import Canon.Topology.HomotopyFixedGroupoid
import Canon.Topology.HomotopyFixedPoint.Sanity
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Tests for the homotopy fixed ∞-groupoid

The homotopy fixed ∞-groupoid is a Kan complex whose vertices are the homotopy fixed points and
whose edges are the paths of homotopy fixed points. For a totally disconnected space it is the
set of fixed points; for the trivial group it is homotopy equivalent to the fundamental
∞-groupoid of the space; for the rotations of the complex plane it is connected and has a vertex
that is no fixed point.

An equivariant map induces a map of homotopy fixed ∞-groupoids and an equivariant homotopy a
homotopy, so that the homotopy fixed ∞-groupoid is invariant under equivariant homotopy
equivalences; it is a point for a one-point space and contractible for a space that contracts
to a point through equivariant maps, such as the complex plane with its rotations. For a trivial
action its vertices are the maps from the classifying space `B G` to the space, and for a compact
group it is the fundamental ∞-groupoid of the space of these maps.
-/

namespace MulAction.homotopyFixedGroupoid

open CategoryTheory Simplicial Set

universe u v

section General

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The vertices of the homotopy fixed ∞-groupoid are the homotopy fixed points. -/
noncomputable def vertexEquiv : (homotopyFixedGroupoid G X) _⦋0⦌ ≃ homotopyFixedPoints G X :=
  TopCat.toSSetObj₀Equiv

/-- The homotopy fixed ∞-groupoid is an ∞-groupoid: a Kan complex. -/
theorem kanComplex : SSet.KanComplex (homotopyFixedGroupoid G X) :=
  TopCat.kanComplex_toSSet_obj _

/-- Two vertices of the homotopy fixed ∞-groupoid are the ends of an edge exactly when the two
homotopy fixed points are joined by a path of homotopy fixed points. -/
theorem nonempty_edge_iff_joined (f₀ f₁ : homotopyFixedPoints G X) :
    Nonempty (SSet.Edge (vertexEquiv.symm f₀) (vertexEquiv.symm f₁)) ↔ Joined f₀ f₁ :=
  ⟨fun ⟨e⟩ => ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv e)⟩,
    fun ⟨p⟩ => ⟨TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm p)⟩⟩

/-- Two vertices of the homotopy fixed ∞-groupoid lie in one component exactly when the two
homotopy fixed points are joined by a path of homotopy fixed points. -/
theorem π₀_mk_eq_iff_joined (f₀ f₁ : homotopyFixedPoints G X) :
    SSet.π₀.mk (vertexEquiv.symm f₀) = SSet.π₀.mk (vertexEquiv.symm f₁) ↔ Joined f₀ f₁ := by
  change TopCat.zerothHomotopyEquiv (X := homotopyFixedPoints G X) (.mk f₀) =
    TopCat.zerothHomotopyEquiv (X := homotopyFixedPoints G X) (.mk f₁) ↔ _
  exact (TopCat.zerothHomotopyEquiv (X := homotopyFixedPoints G X)).apply_eq_iff_eq.trans
    Quotient.eq

/-- The universal space has a homotopy fixed point: its homotopy fixed ∞-groupoid has a
vertex. -/
theorem nonempty_vertices_milnorJoin : Nonempty ((homotopyFixedGroupoid G (MilnorJoin G)) _⦋0⦌) :=
  ⟨vertexEquiv.symm ⟨ContinuousMap.id _, fun _ _ => rfl⟩⟩

/-- The fundamental ∞-groupoid of the fixed points of the universal space of a group with more
than one element is empty. -/
theorem isEmpty_vertices_fixedPoints_milnorJoin [Nontrivial G] :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of (fixedPoints G (MilnorJoin G)))) _⦋0⦌) :=
  ⟨fun v => homotopyFixedPoints.isEmpty_fixedPoints_and_nonempty_milnorJoin.1.false
    (TopCat.toSSetObj₀Equiv v)⟩

end General

section SameUniverse

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The canonical map from the fundamental ∞-groupoid of the fixed points to the homotopy fixed
∞-groupoid. -/
noncomputable def ofFixedPoints :
    TopCat.toSSet.obj (TopCat.of (fixedPoints G X)) ⟶ homotopyFixedGroupoid G X :=
  TopCat.toSSet.map (TopCat.ofHom ⟨homotopyFixedPoints.ofFixedPoints,
    homotopyFixedPoints.isEmbedding_ofFixedPoints.continuous⟩)

/-- On vertices, the canonical map sends a fixed point to the constant map at it. -/
theorem vertexEquiv_ofFixedPoints (x : fixedPoints G X) :
    vertexEquiv ((ofFixedPoints (G := G) (X := X)).app _ (TopCat.toSSetObj₀Equiv.symm x)) =
      homotopyFixedPoints.ofFixedPoints x :=
  rfl

/-- For a totally disconnected space, such as a discrete one, the homotopy fixed ∞-groupoid is
the set of fixed points, as a constant simplicial set. -/
theorem nonempty_iso_const [TotallyDisconnectedSpace X] :
    Nonempty (homotopyFixedGroupoid G X ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (fixedPoints G X)) := by
  obtain ⟨e⟩ := homotopyFixedPoints.nonempty_homeomorph_fixedPoints (G := G) (X := X)
  exact ⟨TopCat.toSSet.mapIso (TopCat.isoOfHomeo (Y := TopCat.of (fixedPoints G X)) e.symm) ≪≫
    TopCat.toSSetIsoConst (TopCat.of (fixedPoints G X))⟩

/-- For the trivial group, the homotopy fixed ∞-groupoid is homotopy equivalent to the
fundamental ∞-groupoid of the space, by the map that sends a point to the constant map at
it. -/
theorem exists_homotopy_of_subsingleton [Subsingleton G] :
    ∃ (i : TopCat.toSSet.obj (TopCat.of X) ⟶ homotopyFixedGroupoid G X)
      (r : homotopyFixedGroupoid G X ⟶ TopCat.toSSet.obj (TopCat.of X)),
      Nonempty (SSet.Homotopy (i ≫ r) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (r ≫ i) (𝟙 _)) ∧
        ∀ x : X, (vertexEquiv (i.app _ (TopCat.toSSetObj₀Equiv.symm x))).1 =
          ContinuousMap.const (MilnorJoin G) x := by
  obtain ⟨h, hh⟩ := homotopyFixedPoints.exists_homotopyEquiv (G := G) (X := X)
  obtain ⟨H₁⟩ := h.left_inv
  obtain ⟨H₂⟩ := h.right_inv
  have h₁ : Nonempty (SSet.Homotopy (TopCat.toSSet.map (TopCat.ofHom h.toFun ≫
      TopCat.ofHom h.invFun)) (TopCat.toSSet.map (𝟙 (TopCat.of X)))) :=
    ⟨TopCat.Homotopy.toSSet (f := TopCat.ofHom h.toFun ≫ TopCat.ofHom h.invFun)
      (g := 𝟙 (TopCat.of X)) H₁⟩
  have h₂ : Nonempty (SSet.Homotopy (TopCat.toSSet.map (TopCat.ofHom h.invFun ≫
      TopCat.ofHom h.toFun)) (TopCat.toSSet.map (𝟙 (homotopyFixedPoints G X)))) :=
    ⟨TopCat.Homotopy.toSSet (f := TopCat.ofHom h.invFun ≫ TopCat.ofHom h.toFun)
      (g := 𝟙 (homotopyFixedPoints G X)) H₂⟩
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h₁ h₂
  exact ⟨TopCat.toSSet.map (TopCat.ofHom h.toFun), TopCat.toSSet.map (TopCat.ofHom h.invFun),
    h₁, h₂, fun x => hh x⟩

end SameUniverse

section Functorial

variable {G : Type u} {X Y Z : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- The map of homotopy fixed ∞-groupoids induced by an equivariant map of spaces. -/
noncomputable def map (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    homotopyFixedGroupoid G X ⟶ homotopyFixedGroupoid G Y :=
  TopCat.toSSet.map (TopCat.ofHom (homotopyFixedPoints.map φ hφ))

/-- On vertices, the induced map composes a homotopy fixed point with the equivariant map. -/
theorem vertexEquiv_map (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (v : (homotopyFixedGroupoid G X) _⦋0⦌) :
    (vertexEquiv ((map φ hφ).app _ v)).1 = φ.comp (vertexEquiv v).1 :=
  rfl

/-- The identity of a space induces the identity of its homotopy fixed ∞-groupoid. -/
theorem map_id :
    map (ContinuousMap.id X) (fun (_ : G) _ => rfl) = 𝟙 (homotopyFixedGroupoid G X) :=
  TopCat.toSSet.map_id _

/-- The map induced by a composite of equivariant maps is the composite of the induced maps. -/
theorem map_comp (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (ψ : C(Y, Z))
    (hψ : ∀ (g : G) (y : Y), ψ (g • y) = g • ψ y) :
    map (ψ.comp φ) (fun g x => by
      rw [ContinuousMap.comp_apply, hφ, hψ, ContinuousMap.comp_apply]) =
      map φ hφ ≫ map ψ hψ :=
  TopCat.toSSet.map_comp (TopCat.ofHom (homotopyFixedPoints.map φ hφ))
    (TopCat.ofHom (homotopyFixedPoints.map ψ hψ))

/-- Two equivariant maps that are homotopic through equivariant maps induce homotopic maps of
homotopy fixed ∞-groupoids. -/
theorem nonempty_homotopy_map {φ ψ : C(X, Y)} (H : ContinuousMap.Homotopy φ ψ)
    (hH : ∀ (t : unitInterval) (g : G) (x : X), H (t, g • x) = g • H (t, x))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hψ : ∀ (g : G) (x : X), ψ (g • x) = g • ψ x) :
    Nonempty (SSet.Homotopy (map φ hφ) (map ψ hψ)) :=
  ⟨TopCat.Homotopy.toSSet (f := TopCat.ofHom (homotopyFixedPoints.map φ hφ))
    (g := TopCat.ofHom (homotopyFixedPoints.map ψ hψ))
    (homotopyFixedPoints.mapHomotopy H hH hφ hψ)⟩

/-- Homotopy invariance: an equivariant map that has an inverse up to homotopy, the inverse
and the two homotopies being equivariant, induces a homotopy equivalence of homotopy fixed
∞-groupoids. -/
theorem nonempty_homotopy_of_homotopyEquiv (φ : C(X, Y)) (ψ : C(Y, X))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hψ : ∀ (g : G) (y : Y), ψ (g • y) = g • ψ y)
    (H₁ : ContinuousMap.Homotopy (ψ.comp φ) (ContinuousMap.id X))
    (hH₁ : ∀ (t : unitInterval) (g : G) (x : X), H₁ (t, g • x) = g • H₁ (t, x))
    (H₂ : ContinuousMap.Homotopy (φ.comp ψ) (ContinuousMap.id Y))
    (hH₂ : ∀ (t : unitInterval) (g : G) (y : Y), H₂ (t, g • y) = g • H₂ (t, y)) :
    Nonempty (SSet.Homotopy (map φ hφ ≫ map ψ hψ) (𝟙 (homotopyFixedGroupoid G X))) ∧
      Nonempty (SSet.Homotopy (map ψ hψ ≫ map φ hφ) (𝟙 (homotopyFixedGroupoid G Y))) := by
  rw [← map_comp, ← map_comp, ← map_id, ← map_id]
  exact ⟨nonempty_homotopy_map H₁ hH₁ _ _, nonempty_homotopy_map H₂ hH₂ _ _⟩

/-- A space that contracts to a point through equivariant maps has a contractible homotopy
fixed ∞-groupoid: the point is fixed, and the identity of the homotopy fixed ∞-groupoid is
homotopic to the constant map at the vertex that is the constant map at this point. -/
theorem exists_homotopy_id_const {x₀ : X}
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (hH : ∀ (t : unitInterval) (g : G) (x : X), H (t, g • x) = g • H (t, x)) :
    ∃ v₀ : (homotopyFixedGroupoid G X) _⦋0⦌,
      (vertexEquiv v₀).1 = ContinuousMap.const (MilnorJoin G) x₀ ∧
        Nonempty (SSet.Homotopy (𝟙 (homotopyFixedGroupoid G X)) (SSet.const v₀)) := by
  have hx₀ : ∀ g : G, g • x₀ = x₀ := fun g => by
    have h := hH 1 g x₀
    rw [H.apply_one, H.apply_one] at h
    exact h.symm
  have hc : ∀ (g : G) (x : X), ContinuousMap.const X x₀ (g • x) = g • ContinuousMap.const X x₀ x :=
    fun g _ => (hx₀ g).symm
  let c₀ : homotopyFixedPoints G X :=
    ⟨ContinuousMap.const (MilnorJoin G) x₀, fun g _ => (hx₀ g).symm⟩
  refine ⟨vertexEquiv.symm c₀, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
  · have h := nonempty_homotopy_map H hH (fun (_ : G) _ => rfl) hc
    rw [map_id] at h
    exact h

end Functorial

section Point

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a group acting on a one-point space, the homotopy fixed ∞-groupoid is a point: it has
exactly one simplex in each dimension. -/
theorem nonempty_unique_obj [Unique X] (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((homotopyFixedGroupoid G X).obj n)) := by
  have hs : Subsingleton (homotopyFixedPoints G X) :=
    ⟨fun f f' => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  let c₀ : homotopyFixedPoints G X :=
    ⟨ContinuousMap.const (MilnorJoin G) default, fun _ _ => Subsingleton.elim _ _⟩
  have hu : Unique C(stdSimplex ℝ (Fin (n.unop.len + 1)), homotopyFixedPoints G X) :=
    { default := ContinuousMap.const _ c₀
      uniq := fun f => ContinuousMap.ext fun _ => Subsingleton.elim _ _ }
  exact ⟨(TopCat.toSSetObjEquiv (homotopyFixedPoints G X) n).unique⟩

end Point

section Trivial

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a trivial action, the vertices of the homotopy fixed ∞-groupoid are the maps from the
classifying space `B G` to the space: every homotopy fixed point is such a map composed with the
projection `E G → B G`. -/
theorem exists_vertexEquiv_of_trivial (h : ∀ (g : G) (x : X), g • x = x) :
    ∃ e : (homotopyFixedGroupoid G X) _⦋0⦌ ≃ C(MilnorJoin.Base G, X),
      ∀ (v : (homotopyFixedGroupoid G X) _⦋0⦌) (p : MilnorJoin G),
        (vertexEquiv v).1 p = e v (MilnorJoin.proj G p) := by
  refine ⟨vertexEquiv.trans (Equiv.ofBijective _ (homotopyFixedPoints.bijective_ofBase h)).symm,
    fun v p => ?_⟩
  have hv := (Equiv.ofBijective _ (homotopyFixedPoints.bijective_ofBase h)).apply_symm_apply
    (vertexEquiv v)
  exact congrArg (fun f : homotopyFixedPoints G X => f.1 p) hv.symm

/-- For a compact group acting trivially, the homotopy fixed ∞-groupoid is the fundamental
∞-groupoid of the space of maps from the classifying space `B G` to the space, by composition
with the projection `E G → B G`. -/
theorem exists_iso_of_trivial [CompactSpace G] (h : ∀ (g : G) (x : X), g • x = x) :
    ∃ e : TopCat.toSSet.obj (TopCat.of C(MilnorJoin.Base G, X)) ≅ homotopyFixedGroupoid G X,
      ∀ (φ : C(MilnorJoin.Base G, X)) (p : MilnorJoin G),
        (vertexEquiv (e.hom.app _ (TopCat.toSSetObj₀Equiv.symm φ))).1 p =
          φ (MilnorJoin.proj G p) :=
  ⟨TopCat.toSSet.mapIso (TopCat.isoOfHomeo
    ((Equiv.ofBijective _ (homotopyFixedPoints.bijective_ofBase h)).toHomeomorphOfIsInducing
      (homotopyFixedPoints.isInducing_ofBase h))), fun _ _ => rfl⟩

end Trivial

section Examples

/-- The group `{±1}` acting on itself by translations has an empty homotopy fixed
∞-groupoid. -/
theorem isEmpty_vertices_units_int : IsEmpty ((homotopyFixedGroupoid ℤˣ ℤˣ) _⦋0⦌) :=
  ⟨fun v => homotopyFixedPoints.isEmpty_units_int_self.false (vertexEquiv v)⟩

/-- The homotopy fixed ∞-groupoid of the rotations of the complex plane is connected. -/
theorem isConnected_circle : (homotopyFixedGroupoid Circle ℂ).IsConnected := by
  have : PathConnectedSpace (homotopyFixedPoints Circle ℂ) :=
    homotopyFixedPoints.pathConnectedSpace_circle
  exact inferInstanceAs (TopCat.toSSet.obj (homotopyFixedPoints Circle ℂ)).IsConnected

/-- The homotopy fixed ∞-groupoid of the rotations of the complex plane has a vertex that does
not come from a fixed point. -/
theorem exists_vertex_circle_notMem_range :
    ∃ v : (homotopyFixedGroupoid Circle ℂ) _⦋0⦌,
      v ∉ range ((ofFixedPoints (G := Circle) (X := ℂ)).app _) := by
  refine ⟨vertexEquiv.symm homotopyFixedPoints.circleCoord, ?_⟩
  rintro ⟨w, hw⟩
  refine homotopyFixedPoints.circleCoord_notMem_range_ofFixedPoints
    ⟨TopCat.toSSetObj₀Equiv w, ?_⟩
  have h := congrArg vertexEquiv hw
  rw [Equiv.apply_symm_apply] at h
  rw [← h, ← vertexEquiv_ofFixedPoints, Equiv.symm_apply_apply]

/-- The complex plane contracts to the origin through maps that commute with the rotations, so
that the homotopy fixed ∞-groupoid of the rotations of the complex plane is contractible: its
identity is homotopic to the constant map at the vertex of the origin. -/
theorem nonempty_homotopy_id_const_circle :
    ∃ v₀ : (homotopyFixedGroupoid Circle ℂ) _⦋0⦌,
      (vertexEquiv v₀).1 = ContinuousMap.const (MilnorJoin Circle) 0 ∧
        Nonempty (SSet.Homotopy (𝟙 (homotopyFixedGroupoid Circle ℂ)) (SSet.const v₀)) := by
  let H : ContinuousMap.Homotopy (ContinuousMap.id ℂ) (ContinuousMap.const ℂ 0) :=
    { toFun := fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp }
  refine exists_homotopy_id_const H fun t g z => ?_
  change ((1 - (t : ℝ) : ℝ) : ℂ) * (g • z) = g • (((1 - (t : ℝ) : ℝ) : ℂ) * z)
  rw [Circle.smul_def, Circle.smul_def]
  simp only [smul_eq_mul]
  ring

end Examples

end MulAction.homotopyFixedGroupoid
