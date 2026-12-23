/-
The state sum map of a triangulated cobordism with corners.
-/
import Canon.SimplicialComplex.SingularManifold
import Canon.TensorCat.GlobalDimension
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.TuraevViro.Extended.Projector

/-!
# Triangulated cobordisms relative to the boundary

A triangulated oriented 3-manifold whose boundary consists of a first surface, reversed, and a
second one.  The surfaces are closed, or they are compact with common boundary circles, which
are closed by discs to carry colours; the discs are no part of the manifold.  The state sum of
such a manifold is a linear map between the state spaces of the two surfaces.

## Main definitions

* `TuraevViro.RelativeComplex S S' L Q`: the complex `L` as a cobordism from `S` to `S'`.
* `TuraevViro.RelativeComplex.labelledMap`: the contraction of the tetrahedra of one labelling.
* `TuraevViro.RelativeComplex.map`: the state sum map.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open scoped TensorProduct

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}

open Classical in
/-- A triangulated 3-cobordism from the surface `S` to the surface `S'`: the complex `L` is a
combinatorial 3-manifold with boundary, every `x : Fin m` is a vertex of it, `Q` is an
orientation, and increasing maps of vertices make the two triangulated surfaces subcomplexes
that together are the whole boundary of `L`.  As a boundary the first surface has the opposite
orientation and the second its own.  For surfaces without discs the two are disjoint, so that
the boundary is their disjoint union.  In general they are surfaces with boundary and meet
exactly in their circles: two circles with the same index are one circle of `L`, with the same
sides read from the marked point, and the discs that close them are outside `L`.  The surfaces
get their cells from `L`, so their vertices are numbered in the order of those of `L`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
See more: kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: polytope decompositions are triangulations; surfaces are numbered in the order `L` induces, as renumbering arranges; no discs is the source's case, discs are relative to the common circles; boundaries outward normal first, `(x, y, z, w)` inducing minus `(x, y, z)`, read for `x < y < z`. -/
structure RelativeComplex (S : DiscClosure K P v) (S' : DiscClosure K' P' v')
    (L : PreAbstractSimplicialComplex (Fin m)) (Q : Set (Fin 4 → Fin m)) where
  /-- The vertices of the source. -/
  source : Fin n → Fin m
  /-- The vertices of the target. -/
  target : Fin n' → Fin m
  source_strictMono : StrictMono source
  target_strictMono : StrictMono target
  singleton_mem : ∀ x : Fin m, {x} ∈ L.faces
  isManifold : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L
    ).IsCombinatorialManifoldWithBoundary 3
  isOrientation : L.IsOrientation Q
  /-- The boundary consists of the two surfaces. -/
  boundary_faces : ∀ s : Finset (Fin m),
    (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).boundary 3).faces ↔
      (∃ a ∈ K.faces, a.image source = s) ∨ ∃ a ∈ K'.faces, a.image target = s
  /-- The two surfaces have no simplex in common outside the circles. -/
  common_faces : ∀ a ∈ K.faces, ∀ a' ∈ K'.faces, a.image source = a'.image target →
    ∃ j : ι, ∃ d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j)), a ⊆ {d.1.1, d.1.2}
  source_orientation : ∀ (t : Fin 3 → Fin n) (w : Fin m), StrictMono t →
    Finset.univ.image t ∈ K.faces → w ∉ Set.range (source ∘ t) →
    Finset.univ.image ![source (t 0), source (t 1), source (t 2), w] ∈ L.faces →
      (![source (t 0), source (t 1), source (t 2), w] ∈ Q ↔ t ∈ P)
  target_orientation : ∀ (t : Fin 3 → Fin n') (w : Fin m), StrictMono t →
    Finset.univ.image t ∈ K'.faces → w ∉ Set.range (target ∘ t) →
    Finset.univ.image ![target (t 0), target (t 1), target (t 2), w] ∈ L.faces →
      (![target (t 0), target (t 1), target (t 2), w] ∈ Q ↔ t ∉ P')
  /-- The circles of one index coincide, marked points included. -/
  disc_sides : ∀ j : ι,
    (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun d => (source d.1.1, source d.1.2)) =
      (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map
        fun d => (target d.1.1, target d.1.2)

namespace RelativeComplex

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

open Classical in
/-- A set of basis vectors is a face of the standard realisation only when it comes from a
simplex. -/
theorem mem_of_image_single_mem {s : Finset (Fin m)}
    (h : (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).faces) : s ∈ L.faces := by
  obtain ⟨u, hu, he⟩ := h
  obtain rfl : u = s := Finset.image_injective (Finsupp.single_left_injective one_ne_zero)
    (by convert he)
  exact hu

include W in
/-- A simplex of the first surface is one of `L`. -/
theorem image_source_mem : ∀ s ∈ K.faces, s.image W.source ∈ L.faces :=
  fun _ hs => mem_of_image_single_mem ((W.boundary_faces _).2 (Or.inl ⟨_, hs, rfl⟩)).1

include W in
/-- A simplex of the second surface is one of `L`. -/
theorem image_target_mem : ∀ s ∈ K'.faces, s.image W.target ∈ L.faces :=
  fun _ hs => mem_of_image_single_mem ((W.boundary_faces _).2 (Or.inr ⟨_, hs, rfl⟩)).1

/-- The image of an edge under an increasing map of vertices that carries simplices to
simplices. -/
def mapEdge {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} (f : Fin p → Fin m)
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (e : A.OrdEdge) : L.OrdEdge :=
  ⟨(f e.1.1, f e.1.2), hf e.2.1, by simpa using hA _ e.2.2⟩

/-- The image of a triangle under such a map. -/
def mapTriangle {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} (f : Fin p → Fin m)
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (t : A.OrdTriangle) :
    L.OrdTriangle :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2.1, by simpa using hA _ t.2.2.2⟩

/-- An edge of the source in `L`. -/
abbrev sourceEdge : K.OrdEdge → L.OrdEdge :=
  mapEdge W.source W.source_strictMono W.image_source_mem

/-- An edge of the target in `L`. -/
abbrev targetEdge : K'.OrdEdge → L.OrdEdge :=
  mapEdge W.target W.target_strictMono W.image_target_mem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

open Classical in
/-- The signed colour of an ordered pair of vertices of `L` that spans an edge. -/
noncomputable def pairColour (X : L.OrdEdge → C) (p : Fin m × Fin m) : C :=
  if h : p.1 ≠ p.2 ∧ {p.1, p.2} ∈ L.faces then
    StringNet.signed (decide (p.2 < p.1)) (X (Dart.edge ⟨p, h⟩))
  else 𝟙_ C

/-- The signed colour of a dart of an end is that of its image. -/
theorem leg_eq_pairColour {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)}
    {R : Set (Fin 3 → Fin p)} {u : ι → Fin p} (T : DiscClosure A R u) (f : Fin p → Fin m)
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (X : L.OrdEdge → C)
    (d : A.Dart) :
    StringNet.leg T.toMap T.orientation (X ∘ mapEdge f hf hA) d =
      pairColour X (f d.1.1, f d.1.2) := by
  have hd : f d.1.1 ≠ f d.1.2 ∧ {f d.1.1, f d.1.2} ∈ L.faces :=
    ⟨fun h => d.2.1 (hf.injective h), by simpa using hA _ d.2.2⟩
  simp only [StringNet.leg, DiscClosure.toMap, DiscClosure.orientation, Function.comp_apply]
  rw [pairColour, dif_pos hd]
  congr 1
  · simp [hf.lt_iff_lt]
  · congr 1
    by_cases h : d.1.1 < d.1.2
    · simp [mapEdge, Dart.edge, h, hf.lt_iff_lt]; rfl
    · simp [mapEdge, Dart.edge, h, hf.lt_iff_lt]; rfl

omit [RightRigidCategory C] in
/-- The product over a list depends only on the list of the factors. -/
theorem listObj_map {α β : Type*} (f : β → C) (g : α → β) :
    ∀ l : List α, listObj (f ∘ g) l = listObj f (l.map g)
  | [] => rfl
  | a :: l => congrArg (f (g a) ⊗ ·) (listObj_map f g l)

/-- The two discs glued to one circle have the same word. -/
theorem boundaryWord_disc (X : L.OrdEdge → C) (j : ι) :
    StringNet.boundaryWord S.toMap S.orientation S.base.1 (X ∘ W.sourceEdge) (Sum.inr j) =
      StringNet.boundaryWord S'.toMap S'.orientation S'.base.1 (X ∘ W.targetEdge) (Sum.inr j) := by
  show listObj _ (StringNet.walk S.toMap _) = listObj _ (StringNet.walk S'.toMap _)
  rw [funext (leg_eq_pairColour S W.source W.source_strictMono W.image_source_mem X),
    funext (leg_eq_pairColour S' W.target W.target_strictMono W.image_target_mem X)]
  exact (listObj_map (pairColour X) (fun d : K.Dart => (W.source d.1.1, W.source d.1.2)) _).trans
    ((congrArg _ (W.disc_sides j)).trans
      (listObj_map (pairColour X) (fun d : K'.Dart => (W.target d.1.1, W.target d.1.2)) _).symm)

end RelativeComplex

namespace RelativeComplex

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

open Classical in
/-- The factor of a cell that lies in neither end, in exactly one, or in both. -/
noncomputable def cellFactor (inSource inTarget : Prop) (inner boundary : k) : k :=
  if inSource ∧ inTarget then 1 else if inSource ∨ inTarget then boundary else inner

open Classical in
/-- The factor of the vertices and edges in a state sum: a vertex has `(dim C)⁻¹` inside and
`D⁻¹` on the boundary, an edge the dimension of its colour inside and its square root on the
boundary; a cell of both surfaces has `1`. -/
noncomputable def cellWeight
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (ℓ : L.OrdEdge → SimpleClass C) : k :=
  (∏ᶠ x : Fin m, cellFactor k (x ∈ Set.range W.source) (x ∈ Set.range W.target)
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) *
    ∏ᶠ e : L.OrdEdge, cellFactor k (e ∈ Set.range W.sourceEdge) (e ∈ Set.range W.targetEdge)
      (PivotalCategoryB.scalarDim k (ℓ e).out) (r.1 (ℓ e))

variable [Fintype ι]

/-- The component of a labelled state: on a triangle of the source the coordinate of the state,
on a triangle of the target the vector of the state, and the identity on every disc. -/
noncomputable def stateMap (Y : ι → Center C) (ℓ : L.OrdEdge → SimpleClass C)
    (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t) :
    StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
        (fun e => (ℓ (W.sourceEdge e)).out) →ₗ[k]
      StringNet.extendedLabelledStateSpace k S'.toMap S'.orientation S'.base (S'.colours Y)
        (fun e => (ℓ (W.targetEdge e)).out) :=
  haveI : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  (PiTensorProduct.tmulEquivDep k fun f : K'.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ StringNet.discWord (S'.colours Y f) (StringNet.boundaryWord S'.toMap S'.orientation
        S'.base.1 (fun e => (ℓ (W.targetEdge e)).out) f))).toLinearMap ∘ₗ
    TensorProduct.map
      ((LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k fun t : K'.OrdTriangle =>
          S'.triangleStateVector k (ℓ ∘ W.targetEdge) t
            (s (mapTriangle W.target W.target_strictMono W.image_target_mem t)))) ∘ₗ
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
          fun t =>
            LinearMap.proj (s (mapTriangle W.source W.source_strictMono W.image_source_mem t)) ∘ₗ
            S.triangleCoordinates k (ℓ ∘ W.sourceEdge) t))
      (PiTensorProduct.map fun j : ι => Linear.rightComp k (𝟙_ C)
        ((Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j))) ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (StringNet.boundaryWord S.toMap S.orientation
        S.base.1 (fun e => (ℓ (W.sourceEdge e)).out) f))).symm.toLinearMap

open Classical in
/-- The vector of a labelled manifold, read as an operator from the summand of the labelling in
the state space of the first surface to that in the second: every tetrahedron contributes the
vector of its boundary, and the two copies of every triangle that lies in no surface are paired.
In bases of the triangles, the states, this is the sum over the states of the products of the
partition functions of the tetrahedra, each times the component of its state on the boundary.
A colour of a disc is carried along unchanged.

See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: the source's vector is the case without discs, read as an operator through `H(∂M) = H(N₁)* ⊗ H(N₂)`; polytope decompositions are triangulations; the model's positive tetrahedra are those negatively ordered in `L`, as a vector of a 3-cell pairs with the graph seen from outside it. -/
noncomputable def labelledMap (Y : ι → Center C) (ℓ : L.OrdEdge → SimpleClass C) :
    StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
        (fun e => (ℓ (W.sourceEdge e)).out) →ₗ[k]
      StringNet.extendedLabelledStateSpace k S'.toMap S'.orientation S'.base (S'.colours Y)
        (fun e => (ℓ (W.targetEdge e)).out) :=
  ∑ᶠ s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t,
    (∏ᶠ σ : L.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
      (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (ℓ e)) s σ) • W.stateMap k Y ℓ s

open Classical in
/-- The state sum of a triangulated cobordism as an operator from the state space of the first
surface to that of the second: over the simple labellings of the edges of `L`, the sum of the
contractions of the tetrahedra times the factors of the vertices and edges, that is
`D ^ (-2 v)` with `v` the number of inner vertices and half that of the boundary vertices, and
the dimension of every colour to the power `1` inside and `1 / 2` on the boundary.  With discs,
the colour of each is carried along unchanged, and the cells of the common circles, which both
surfaces contain, have the factor `1`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: positive tetrahedra are those negatively ordered in `L`, as a 3-cell's vector pairs with the graph seen from outside; the source has no discs; the roots `r` (equal on duals, `1` on the unit) and `D` are arguments; `dim C ≠ 0` in the source's characteristic zero, elsewhere `0⁻¹ = 0`. -/
noncomputable def map (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) : S.space k Y →ₗ[k] S'.space k Y :=
  ∑ᶠ ℓ : L.OrdEdge → SimpleClass C,
    W.cellWeight k ⟨r.1, r.2.1⟩ D ℓ •
      (S'.include_ k Y (ℓ ∘ W.targetEdge) ∘ₗ W.labelledMap k Y ℓ ∘ₗ
        DirectSum.component k (K.OrdEdge → SimpleClass C)
          (fun l => StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base
            (S.colours Y) fun e => (l e).out) (ℓ ∘ W.sourceEdge))

end RelativeComplex

end TuraevViro
