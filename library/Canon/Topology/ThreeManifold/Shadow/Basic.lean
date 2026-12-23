/-
Shadows of links in 3-manifolds and their state sums.
-/
import Canon.Topology.ThreeManifold.TuraevViro.Basic
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Shadows of links

A shadow of a link in a 3-manifold is a simple polyhedron, locally flat in a 4-manifold that the
3-manifold bounds: a spine of the 4-manifold that meets its boundary in the link.  Its state sum of
level `r` adds up, over the admissible colours of the regions, the weights of regions, triple lines
and vertices, at the root of unity `t = e^{πi/r}`.

## Main definitions

* `SimplePolyhedron.IsSimplePolyhedron`: simple polyhedra, by their local models.
* `LinkShadow`: a shadow of a link.
* `LinkShadow.gleamedStateSum`: the state sums.
-/

noncomputable section

open QuantumGroup TuraevViro Filter Topology Real
open scoped Manifold

namespace SimplePolyhedron

/-- The local models: a plane and a half-plane, three half-planes along a line and along a
half-line, and a vertex. -/
inductive LocalModel | plane | boundaryPlane | edge | boundaryEdge | vertex

/-- The directions of three half-planes that meet in the first axis. -/
def wing : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![0, -1, -1]]

/-- The corners of a tetrahedron around the origin. -/
def tetVertex : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The strip of direction `w` over the points of the first axis with coordinate in `T`. -/
def sheet (T : Set ℝ) (w : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ t ∈ T, ∃ s : ℝ, 0 ≤ s ∧ x = t • ![1, 0, 0] + s • w}

/-- The local models as subsets of space; that of a vertex is the cone over the edges of a
tetrahedron. -/
def LocalModel.carrier : LocalModel → Set (Fin 3 → ℝ)
  | .plane => sheet Set.univ (wing 0) ∪ sheet Set.univ (-wing 0)
  | .boundaryPlane => sheet Set.univ (wing 0)
  | .edge => ⋃ k, sheet Set.univ (wing k)
  | .boundaryEdge => ⋃ k, sheet (Set.Ici 0) (wing k)
  | .vertex => ⋃ (i) (j) (_ : i ≠ j),
      {x | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • tetVertex i + β • tetVertex j}

/-- A local model, moved by `c` along the first axis, in a hyperplane of the half-space; the boundary
of the half-space cuts it off. -/
def LocalModel.flatCarrier (m : LocalModel) (c : ℝ) : Set (EuclideanHalfSpace 4) :=
  {y | ![y.1 0 - c, y.1 1, y.1 2] ∈ m.carrier ∧ y.1 3 = 0}

variable {X : Type} [TopologicalSpace X]

/-- The chart `e` takes `x` to the centre of the model. -/
def IsChartAt {m : LocalModel} (e : OpenPartialHomeomorph X m.carrier) (x : X) : Prop :=
  x ∈ e.source ∧ (e x : Fin 3 → ℝ) = 0

/-- A simple polyhedron, perhaps with boundary: a compact Hausdorff space with a chart to a local
model at each point. -/
def IsSimplePolyhedron (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ CompactSpace X ∧
    ∀ x : X, ∃ m : LocalModel, ∃ e : OpenPartialHomeomorph X m.carrier, IsChartAt e x

/-- The points that have a chart to the model `m`. -/
def pointsOf (X : Type) [TopologicalSpace X] (m : LocalModel) : Set X :=
  {x | ∃ e : OpenPartialHomeomorph X m.carrier, IsChartAt e x}

/-- The regions: the connected components of the surface points. -/
abbrev Region (X : Type) [TopologicalSpace X] : Type := ConnectedComponents (pointsOf X .plane)

/-- Near the centre of the chart the points in the direction `v` belong to the region `R`. -/
def IsRegionNear {m : LocalModel} (e : OpenPartialHomeomorph X m.carrier) (v : Fin 3 → ℝ)
    (R : Region X) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ y ∈ e.target, (y : Fin 3 → ℝ) = s • v ∧
    ∃ h : e.symm y ∈ pointsOf X .plane, ConnectedComponents.mk ⟨e.symm y, h⟩ = R

open Classical in
/-- The colours of the regions near `x` in the given directions, read in one of its charts. -/
def localColors (m : LocalModel) {ι : Type} (x : X) (dir : ι → Fin 3 → ℝ) (c : Region X → ℕ) :
    ι → ℕ :=
  if h : ∃ f : ι → ℕ, ∃ e : OpenPartialHomeomorph X m.carrier, IsChartAt e x ∧
      ∀ i, ∃ R, IsRegionNear e (dir i) R ∧ c R = f i then h.choose else 0

/-- The Euler characteristic, by singular homology with rational coefficients. -/
def eulerChar (Y : Type) [TopologicalSpace Y] : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) fun k =>
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)

end SimplePolyhedron

open SimplePolyhedron

/-- A shadow of the link `L` in the 3-manifold `N`: a simple polyhedron `P`, locally flat in a compact
4-manifold `W` with boundary `N`, that meets `N` in `L`, its own boundary, and is a spine of `W`:
the rest of `W` is a half-open collar of `N` without `L`. -/
structure LinkShadow (N : Type) [TopologicalSpace N] (L : Set N) where
  /-- The 4-manifold. -/
  W : Type
  [top : TopologicalSpace W]
  [t2 : T2Space W]
  [compact : CompactSpace W]
  [charted : ChartedSpace (EuclideanHalfSpace 4) W]
  /-- The boundary of `W` is `N`. -/
  boundaryEquiv : N ≃ₜ (𝓡∂ 4).boundary W
  /-- The polyhedron. -/
  P : Set W
  isSimplePolyhedron : IsSimplePolyhedron P
  /-- `P` is locally flat: some chart of `W` at each of its points takes it to a local model in a
  hyperplane. -/
  exists_flat_chart : ∀ x ∈ P, ∃ (m : LocalModel) (c : ℝ)
    (e : OpenPartialHomeomorph W (EuclideanHalfSpace 4)), x ∈ e.source ∧
      ∀ y ∈ e.source, e y ∈ m.flatCarrier c ↔ y ∈ P := by simp
  isSpine : ∃ h : ↥(Pᶜ) ≃ₜ
      ↥((𝓡∂ 4).boundary W \ Subtype.val '' (boundaryEquiv '' L)) × Set.Ico (0 : ℝ) 1,
    ∀ x, (h.symm (x, ⟨0, Set.left_mem_Ico.2 zero_lt_one⟩) : W) = x
  inter_boundary : P ∩ (𝓡∂ 4).boundary W = Subtype.val '' (boundaryEquiv '' L)
  mem_boundary_iff : ∀ x : P, (x : W) ∈ (𝓡∂ 4).boundary W ↔
    x ∈ pointsOf P .boundaryPlane ∪ pointsOf P .boundaryEdge
  boundaryEdge_eq_empty : pointsOf P .boundaryEdge = ∅

attribute [instance] LinkShadow.top LinkShadow.t2 LinkShadow.compact LinkShadow.charted

namespace LinkShadow

variable {N : Type} [TopologicalSpace N] {L : Set N} (S : LinkShadow N L)

/-- An admissible state of level `r`: a colour of level `r` for each region, admissible at each
triple line, which at a boundary point is the colour `b` of the component of the link. -/
def IsAdmissibleState (b : ConnectedComponents L → ℕ) (r : ℕ) (c : Region S.P → ℕ) : Prop :=
  (∀ R, c R ∈ levelColors r) ∧
  (∀ (x : S.P) (e : OpenPartialHomeomorph S.P LocalModel.edge.carrier) (R : Fin 3 → Region S.P),
    IsChartAt e x → (∀ k, IsRegionNear e (wing k) (R k)) →
      IsAdmissibleColorTriple r (c (R 0)) (c (R 1)) (c (R 2))) ∧
  ∀ (x : S.P) (e : OpenPartialHomeomorph S.P LocalModel.boundaryPlane.carrier) (R : Region S.P)
    (n : L), IsChartAt e x → IsRegionNear e (wing 0) R → (S.boundaryEquiv n : S.W) = x →
      c R = b (ConnectedComponents.mk n)

/-- The twist of a region of colour `c` and gleam `n / 2`, at `A = u ^ 2`: the power `n / 2` of
`(-1)^c A^(c(c+2))`. -/
def regionTwist (u : ℂˣ) (c : ℕ) (n : ℤ) : ℂ := (Complex.I ^ c * (u : ℂ) ^ (c * (c + 2))) ^ n

/-- The weight of a vertex: the tetrahedral coefficient of its six colours. -/
def vertexWeight (q : ℂˣ) (f : TetrahedronEdge → ℕ) : ℂ :=
  tetrahedralCoefficient q (f (tetrahedronEdge 2 3)) (f (tetrahedronEdge 1 3))
    (f (tetrahedronEdge 0 3)) (f (tetrahedronEdge 0 1)) (f (tetrahedronEdge 0 2))
    (f (tetrahedronEdge 1 2))

/-- The weight of a state: for each region its quantum dimension to the power of the Euler
characteristic and its twist, for each triple line the trihedral coefficient to the power `-χ`, for
each vertex the tetrahedral coefficient.  Here `gl` is twice the gleam. -/
def stateWeight (gl : Region S.P → ℤ) (u : ℂˣ) (c : Region S.P → ℕ) : ℂ :=
  (∏ᶠ R, colorWeight (u ^ 4) (c R) ^ eulerChar (ConnectedComponents.mk ⁻¹' {R} :
    Set (pointsOf S.P .plane)) * regionTwist u (c R) (gl R)) *
  (∏ᶠ E : ConnectedComponents (pointsOf S.P .edge),
    let f := localColors .edge ((ConnectedComponents.surjective_coe E).choose : S.P) wing c
    trihedralCoefficient (u ^ 4) (f 0) (f 1) (f 2) ^
      (-eulerChar (ConnectedComponents.mk ⁻¹' {E} : Set (pointsOf S.P .edge)))) *
  ∏ᶠ x ∈ pointsOf S.P .vertex, vertexWeight (u ^ 4) (localColors .vertex x
    (fun e => Sym2.lift ⟨fun i j => tetVertex i + tetVertex j, fun _ _ => add_comm _ _⟩ e.1) c)

/-- The state sum of level `r` with the doubled gleams `gl` and the doubled colours `b` of the
link. -/
def gleamedStateSum (gl : Region S.P → ℤ) (b : ConnectedComponents L → ℕ) (r : ℕ) : ℂ :=
  ∑ᶠ c ∈ {c | S.IsAdmissibleState b r c},
    S.stateWeight gl (Units.mk0 (Complex.exp (π * Complex.I / (4 * r))) (Complex.exp_ne_zero _)) c

end LinkShadow
