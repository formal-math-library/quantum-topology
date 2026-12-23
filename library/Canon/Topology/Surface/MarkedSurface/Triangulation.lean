import Canon.Skein.Surface.Triangulation.Ideal

noncomputable section

open Set

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Type*} [TopologicalSpace X]

namespace CombinatorialTriangulation


def IdealRealization.idealTriangle {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X)
    (f : Δ.Face) : Set X :=
  range fun p => T.toFun ⟨f, p⟩

variable (Δ : CombinatorialTriangulation)

def IsSelfFolded (f : Δ.Face) : Prop := ∃ i j, i ≠ j ∧ Δ.side f i = Δ.side f j

/-- The rotation of the half-edges at the vertices of the dual fat graph. The half-edge across
the side `i` of a triangle is followed by the half-edge across the side `i + 1`, the side that
begins at the corner where side `i` ends. -/
def dualRotation : Equiv.Perm (Δ.Face × Fin 3) :=
  Equiv.prodCongrRight fun _ => Equiv.addRight 1

open Classical in
def dualPairing (p : Δ.Face × Fin 3) : Δ.Face × Fin 3 :=
  if h : ∃ q, q ≠ p ∧ Δ.side q.1 q.2 = Δ.side p.1 p.2 then h.choose else p

/-- The dual fat graph, given by its half-edges: one half-edge for each side of each triangle, the
vertex that a half-edge is attached to (its triangle), the rotation at the vertices, and the
pairing of half-edges into edges, whose fixed points are the external legs. -/
def dualFatGraph : (Δ.Face × Fin 3 → Δ.Face) × Equiv.Perm (Δ.Face × Fin 3) ×
    (Δ.Face × Fin 3 → Δ.Face × Fin 3) :=
  (Prod.fst, Δ.dualRotation, Δ.dualPairing)

/-- The half-edge `p` of the dual fat graph is an end of a loop: it belongs to an internal edge,
so the pairing moves it, and the other end of that edge is attached to the same vertex.
Equivalently another side of the same triangle lies on the same edge of the triangulation.

See more: standard textbooks
Convention: the fat graph is given by half-edges; the sides `0, 1, 2` of every triangle are listed counterclockwise, so side `i` is followed by side `i + 1` in the cyclic order at the vertex. -/
def IsDualLoop (p : Δ.Face × Fin 3) : Prop :=
  Δ.dualFatGraph.2.2 p ≠ p ∧ Δ.dualFatGraph.1 (Δ.dualFatGraph.2.2 p) = Δ.dualFatGraph.1 p

def flipSides [DecidableEq Δ.Face] (f g : Δ.Face) (i j : Fin 3) : Equiv.Perm (Δ.Face × Fin 3) :=
  (Equiv.swap (f, i + 1) (f, i + 2)).trans
    ((Equiv.swap (f, i + 1) (g, j + 1)).trans (Equiv.swap (f, i + 1) (g, j + 2)))

def flip [DecidableEq Δ.Face] (f g : Δ.Face) (i j : Fin 3) : CombinatorialTriangulation where
  Edge := Δ.Edge
  Face := Δ.Face
  side h k := Δ.side (Δ.flipSides f g i j (h, k)).1 (Δ.flipSides f g i j (h, k)).2
  card_side e := by
    have h := Nat.card_congr ((Δ.flipSides f g i j).subtypeEquiv
      (p := fun a => Δ.side (Δ.flipSides f g i j a).1 (Δ.flipSides f g i j a).2 = e)
      (q := fun b => Δ.side b.1 b.2 = e) fun _ => Iff.rfl)
    change Nat.card {a // Δ.side (Δ.flipSides f g i j a).1 (Δ.flipSides f g i j a).2 = e} ∈ _
    rw [h]
    exact Δ.card_side e

instance decidableEqFlipFace [DecidableEq Δ.Face] (f g : Δ.Face) (i j : Fin 3) :
    DecidableEq (Δ.flip f g i j).Face :=
  inferInstanceAs (DecidableEq Δ.Face)

/-- The triangulation `T'` is the flip of `T` at the common side of the triangles `f` and `g`, the
side `i` of `f` and the side `j` of `g`.  The other triangles and the other edges stay, and in place
of the common side comes the other diagonal of the square which `f` and `g` form.  It runs into the
two corners of the square that the common side does not meet, the vertex `i + 2` of `f` and the
vertex `j + 2` of `g`: it has points in `f` whose barycentric coordinate at that vertex is as close
to `1` as one wishes, and likewise in `g`. -/
def IdealRealization.IsFlip {Δ : CombinatorialTriangulation} [DecidableEq Δ.Face]
    (T : Δ.IdealRealization X) {f g : Δ.Face} {i j : Fin 3}
    (T' : (Δ.flip f g i j).IdealRealization X) : Prop :=
  f ≠ g ∧ Δ.side f i = Δ.side g j ∧
    (∀ h : Δ.Face, h ≠ f → h ≠ g → ∀ p, T'.toFun ⟨h, p⟩ = T.toFun ⟨h, p⟩) ∧
    (∀ e : Δ.Edge, e ≠ Δ.side f i → T'.edge e = T.edge e) ∧
    T'.idealTriangle f ∪ T'.idealTriangle g = T.idealTriangle f ∪ T.idealTriangle g ∧
    (∀ ε > (0 : ℝ), ∃ p, 1 - ε < p.1.1 (i + 2) ∧ T.toFun ⟨f, p⟩ ∈ T'.edge (Δ.side f i)) ∧
    ∀ ε > (0 : ℝ), ∃ p, 1 - ε < p.1.1 (j + 2) ∧ T.toFun ⟨g, p⟩ ∈ T'.edge (Δ.side f i)

def puzzlePiece (h : {h : Δ.Face // ¬Δ.IsSelfFolded h}) : Set Δ.Face :=
  insert h.1 {f | Δ.IsSelfFolded f ∧ ∃ i k, Δ.side f i = Δ.side h.1 k}

instance instDecidablePredIsSelfFolded : DecidablePred Δ.IsSelfFolded := fun _ => by
  unfold IsSelfFolded; infer_instance

def enclosingLoop (e : Δ.Edge) : Δ.Edge :=
  if h : ∃ p : Δ.Face × Fin 3 × Fin 3,
      p.2.1 ≠ p.2.2 ∧ Δ.side p.1 p.2.1 = e ∧ Δ.side p.1 p.2.2 = e then
    Δ.side h.choose.1 (-(h.choose.2.1 + h.choose.2.2))
  else e

def edgeSignedAdjacencyMatrix : Matrix Δ.Edge Δ.Edge ℤ :=
  Matrix.of fun a b => ∑ τ with ¬Δ.IsSelfFolded τ, ∑ k : Fin 3,
    ((if Δ.side τ k = Δ.enclosingLoop a ∧ Δ.side τ (k - 1) = Δ.enclosingLoop b then 1 else 0) -
      (if Δ.side τ k = Δ.enclosingLoop a ∧ Δ.side τ (k + 1) = Δ.enclosingLoop b then 1 else 0))

def signedAdjacencyMatrix : Matrix {e // Δ.IsInteriorEdge e} {e // Δ.IsInteriorEdge e} ℤ :=
  Δ.edgeSignedAdjacencyMatrix.submatrix Subtype.val Subtype.val

end CombinatorialTriangulation
