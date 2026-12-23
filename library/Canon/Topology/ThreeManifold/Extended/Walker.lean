import Canon.Topology.ThreeManifold.Lagrangian.ThreeManifold

open Set Topology ExtendedSurface

noncomputable section

def IsotopicThroughSimplexEmbeddings {k : ℕ} {X : Type} [TopologicalSpace X]
    (c c' : C(stdSimplex ℝ (Fin (k + 1)), X)) : Prop :=
  ∃ F : C(unitInterval × stdSimplex ℝ (Fin (k + 1)), X), (∀ t, IsEmbedding fun x => F (t, x)) ∧
    (∀ y, F (0, y) = c y) ∧ ∀ y, F (1, y) = c' y

def IsotopicThroughSimplexEmbeddingsIn {k : ℕ} {X : Type} [TopologicalSpace X] (S : Set X)
    (c c' : C(stdSimplex ℝ (Fin (k + 1)), X)) : Prop :=
  ∃ F : C(unitInterval × stdSimplex ℝ (Fin (k + 1)), X), (∀ t, IsEmbedding fun x => F (t, x)) ∧
    (∀ p, F p ∈ S) ∧ (∀ y, F (0, y) = c y) ∧ ∀ y, F (1, y) = c' y

namespace PLManifold

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

def boundarySet (P : PLManifold n M) : Set M :=
  P.homeo '' {x | (x : EuclideanSpace ℝ (Fin P.N)) ∈ (P.complex.boundary n).space}

open scoped Classical in
def IsChartOfSign (P : PLManifold n M) (o : P.complex.Orientation n) (ε : ℤˣ)
    (c : C(stdSimplex ℝ (Fin (n + 1)), M)) : Prop :=
  ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin P.N), o.toFun v = (ε : ℤ) ∧
    ∀ x : stdSimplex ℝ (Fin (n + 1)), (P.homeo.symm (c x) : EuclideanSpace ℝ (Fin P.N)) =
      ∑ i, (x : Fin (n + 1) → ℝ) i • v i

open scoped Classical in
def MapsOrientation (P : PLManifold n M) (o : P.complex.Orientation n) (Q : PLManifold n N)
    (o' : Q.complex.Orientation n) (ε : ℤˣ) (f : C(M, N)) : Prop :=
  ∀ c, P.IsChartOfSign o 1 c → ∃ c', Q.IsChartOfSign o' ε c' ∧
    Relation.ReflTransGen IsotopicThroughSimplexEmbeddings (f.comp c) c'

open scoped Classical in
def IsBoundaryPiece (P : PLManifold n M) (o : P.complex.Orientation n) (Q : PLManifold (n + 1) N)
    (o' : Q.complex.Orientation (n + 1)) (ε : ℤˣ) (j : C(M, N)) : Prop :=
  IsEmbedding j ∧ P.IsPLMap Q j ∧ range j ⊆ Q.boundarySet ∧ ∀ c, P.IsChartOfSign o 1 c →
    ∃ (a : EuclideanSpace ℝ (Fin Q.N)) (v : Fin (n + 1) → EuclideanSpace ℝ (Fin Q.N)),
      o'.toFun (Fin.cons a v : Fin (n + 1 + 1) → _) = (ε : ℤ) ∧
      Finset.univ.image v ∈ (Q.complex.boundary (n + 1)).faces ∧
      ∃ c' : C(stdSimplex ℝ (Fin (n + 1)), N), (∀ x, (Q.homeo.symm (c' x) : EuclideanSpace ℝ
        (Fin Q.N)) = ∑ i, (x : Fin (n + 1) → ℝ) i • v i) ∧
        Relation.ReflTransGen (IsotopicThroughSimplexEmbeddingsIn Q.boundarySet) (j.comp c) c'

end PLManifold

open scoped Classical in
structure ClosedExtendedThreeManifold where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  pl : PLManifold 3 carrier
  orientation : pl.complex |>.Orientation 3
  boundary_faces_eq_empty : (pl.complex.boundary 3).faces = ∅
  framing : ℤ

attribute [instance] ClosedExtendedThreeManifold.topologicalSpace

open scoped Classical in
structure ProvisionalExtendedSurface where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  pl : PLManifold 2 carrier
  orientation : pl.complex.Orientation 2
  cap : Type
  [capTopologicalSpace : TopologicalSpace cap]
  capPL : PLManifold 3 cap
  capOrientation : capPL.complex.Orientation 3
  capInclusion : C(carrier, cap)
  isBoundaryPiece_capInclusion : pl.IsBoundaryPiece orientation capPL capOrientation (-1)
    capInclusion
  range_capInclusion : range capInclusion = capPL.boundarySet

attribute [instance] ProvisionalExtendedSurface.topologicalSpace
  ProvisionalExtendedSurface.capTopologicalSpace

open scoped Classical in
structure ProvisionalExtendedThreeManifold where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  pl : PLManifold 3 carrier
  orientation : pl.complex |>.Orientation 3
  boundary : ProvisionalExtendedSurface
  boundaryInclusion : ContinuousMap boundary.carrier carrier
  isBoundaryPiece_boundaryInclusion : boundary.pl.IsBoundaryPiece boundary.orientation pl
    orientation 1 boundaryInclusion
  range_boundaryInclusion : range boundaryInclusion = pl.boundarySet
  bounding : Type
  [boundingTopologicalSpace : TopologicalSpace bounding]
  boundingPL : PLManifold 4 bounding
  boundingOrientation : boundingPL.complex.Orientation 4
  inclusion : C(carrier, bounding)
  capInclusion : C(boundary.cap, bounding)
  isBoundaryPiece_inclusion : pl.IsBoundaryPiece orientation boundingPL boundingOrientation 1
    inclusion
  isBoundaryPiece_capInclusion : boundary.capPL.IsBoundaryPiece boundary.capOrientation boundingPL
    boundingOrientation 1 capInclusion
  range_union : range inclusion ∪ range capInclusion = boundingPL.boundarySet
  inclusion_eq_capInclusion_iff : ∀ x y, inclusion x = capInclusion y ↔
    ∃ z, boundaryInclusion z = x ∧ boundary.capInclusion z = y

attribute [instance] ProvisionalExtendedThreeManifold.topologicalSpace
  ProvisionalExtendedThreeManifold.boundingTopologicalSpace

open scoped Classical in
structure ProvisionalExtendedSurface.CylinderBordism (Y₁ Y₂ : ProvisionalExtendedSurface)
    (ε : ℤˣ) where
  toHomeomorph : Y₁.carrier ≃ₜ Y₂.carrier
  isPLMap : Y₁.pl.IsPLMap Y₂.pl toHomeomorph
  mapsOrientation : Y₁.pl.MapsOrientation Y₁.orientation Y₂.pl Y₂.orientation ε
    ⟨toHomeomorph, toHomeomorph.continuous⟩
  bordism : Type
  [topologicalSpace : TopologicalSpace bordism]
  pl : PLManifold 4 bordism
  orientation : pl.complex.Orientation 4
  cap₁ : C(Y₁.cap, bordism)
  cap₂ : C(Y₂.cap, bordism)
  cylinder : C(Y₁.carrier × unitInterval, bordism)
  isBoundaryPiece_cap₁ : Y₁.capPL.IsBoundaryPiece Y₁.capOrientation pl orientation (-1) cap₁
  isBoundaryPiece_cap₂ : Y₂.capPL.IsBoundaryPiece Y₂.capOrientation pl orientation ε cap₂
  isEmbedding_cylinder : IsEmbedding cylinder
  cylinder_zero : ∀ y, cylinder (y, 0) = cap₁ (Y₁.capInclusion y)
  cylinder_one : ∀ y, cylinder (y, 1) = cap₂ (Y₂.capInclusion (toHomeomorph y))
  range_union : range cap₁ ∪ range cylinder ∪ range cap₂ = pl.boundarySet
  disjoint_range_cap : Disjoint (range cap₁) (range cap₂)
  cylinder_eq_cap₁ : ∀ p x, cylinder p = cap₁ x → p.2 = 0
  cylinder_eq_cap₂ : ∀ p x, cylinder p = cap₂ x → p.2 = 1

attribute [instance] ProvisionalExtendedSurface.CylinderBordism.topologicalSpace

/-- An **extended diffeomorphism** `(Y₁, M₁†) → (Y₂, M₂†)` of extended surfaces: a piecewise linear
homeomorphism `f : Y₁ → Y₂` that preserves orientation, with a compact oriented 4-manifold `W` whose
boundary consists of the first cap `M₁†` reversed, the mapping cylinder of `f` and the second cap
`M₂†`.  So the identity, with the cylinder on the cap, is one, and two of them compose when their
4-manifolds are glued along the cap in the middle.

With the other sign, `f` reverses orientation and both caps are reversed in the boundary of `W`.
That is the datum for gluing two 3-manifolds along their boundaries
(`ProvisionalExtendedThreeManifold.IsCappedGluing`).

See more: standard textbooks
Convention: the entry prints the second cap reversed as well; the boundaries of the three pieces cancel, and identities are such maps, when it is not. -/
abbrev ProvisionalExtendedSurface.ExtendedDiffeomorphism (Y₁ Y₂ : ProvisionalExtendedSurface) :=
  Y₁.CylinderBordism Y₂ 1

open scoped Classical in
def ProvisionalExtendedThreeManifold.IsCappedGluing (M₁ M₂ : ProvisionalExtendedThreeManifold)
    (φ : M₁.boundary.CylinderBordism M₂.boundary (-1)) {X : Type} [TopologicalSpace X]
    (P : PLManifold 4 X) (o : P.complex.Orientation 4) : Prop :=
  ∃ (e₁ : C(M₁.bounding, X)) (e : C(φ.bordism, X)) (e₂ : C(M₂.bounding, X)),
    (IsEmbedding e₁ ∧ M₁.boundingPL.IsPLMap P e₁ ∧
      M₁.boundingPL.MapsOrientation M₁.boundingOrientation P o 1 e₁) ∧
    (IsEmbedding e ∧ φ.pl.IsPLMap P e ∧ φ.pl.MapsOrientation φ.orientation P o 1 e) ∧
    (IsEmbedding e₂ ∧ M₂.boundingPL.IsPLMap P e₂ ∧
      M₂.boundingPL.MapsOrientation M₂.boundingOrientation P o 1 e₂) ∧
    (∀ x, e₁ (M₁.capInclusion x) = e (φ.cap₁ x)) ∧ (∀ x, e₂ (M₂.capInclusion x) = e (φ.cap₂ x)) ∧
    range e₁ ∪ range e ∪ range e₂ = univ ∧ range e₁ ∩ range e = range (e ∘ φ.cap₁) ∧
    range e₂ ∩ range e = range (e ∘ φ.cap₂) ∧ Disjoint (range e₁) (range e₂)

def realH1Kernel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (ι : C(Y, X)) :
    Submodule ℝ (realH1 Y) := LinearMap.ker (realH1Map ι)

def ProvisionalExtendedSurface.lagrangian (Y : ProvisionalExtendedSurface) :
    Submodule ℝ (realH1 Y.carrier) := realH1Kernel Y.capInclusion

def ProvisionalExtendedThreeManifold.boundaryKernel (M : ProvisionalExtendedThreeManifold) :
    Submodule ℝ (realH1 M.boundary.carrier) := realH1Kernel M.boundaryInclusion
