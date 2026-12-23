import Canon.Skein.Teichmuller.Shear
import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.Skein.Link.FramedSubmanifold
import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Chebyshev.Threading
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

noncomputable section
open Set unitInterval
open scoped MatrixGroups Manifold UpperHalfPlane

namespace CombinatorialTriangulation
variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

abbrev IdealRealization.CurveState (T : Δ.IdealRealization X) (K : C(Circle, X)) : Type :=
  {θ : Circle // K θ ∈ ⋃ e, T.edge e} → ℤˣ

def IdealRealization.normalCoordinates (T : Δ.IdealRealization X) (D : Set X) (e : Δ.Edge) : ℕ :=
  (D ∩ T.edge e).ncard

open Classical in
def liftedOrientation (ε : ∀ e, Δ.IsInteriorEdge e → {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e})
    (p : Δ.Face × Fin 3) : Bool :=
  if h : Δ.IsInteriorEdge (Δ.side p.1 p.2) then decide (p = (ε _ h).1) else true

open Classical in
/-- The state of the lift of a stated diagram `D` to the triangles. An end over an interior edge has
the value of `r` there; an end of `D` itself, over a boundary edge, keeps its state `s`. -/
def IdealRealization.liftedState (T : Δ.IdealRealization X) (D : Set X)
    (s : ↥(D \ T.interiorEdges) → ℤˣ) (r : ↥(D ∩ T.interiorEdges) → ℤˣ) (x : Δ.CutSurface)
    (hx : T.toFun x ∈ D) : ℤˣ :=
  if h : T.toFun x ∈ T.interiorEdges then r ⟨_, hx, h⟩ else s ⟨_, hx, h⟩

def liftedOrderLT (ε : ∀ e, Δ.IsInteriorEdge e → {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e})
    (p : Δ.Face × Fin 3) (s t : I) : Prop :=
  if liftedOrientation ε p then s < t else t < s

def SplitRealization.pieceBoundary (R : Δ.SplitRealization X) (K bK : Set (X × I)) :
    Unit ⊕ Δ.Face ⊕ Δ.Edge → Set (X × I)
  | .inl _ => bK
  | .inr (.inl f) => K ∩ Prod.fst ⁻¹'
      {z | ∃ p i t, p.1 = triangleEdge i t ∧ R.toFun (.inl ⟨f, p⟩) = z}
  | .inr (.inr e) => K ∩ Prod.fst ⁻¹'
      {z | ∃ q : Surface.idealBigon 1 (-1), ∃ k t, (q : ℂ) = bigonSideArc k t ∧
        R.toFun (.inr ⟨e, q⟩) = z}

def SplitRealization.StatesCompatible (R : Δ.SplitRealization X) (K bK : Set (X × I))
    (s : ∀ c, R.pieceBoundary K bK c → ℤˣ) : Prop :=
  ∀ c d x (hc : x ∈ R.pieceBoundary K bK c) (hd : x ∈ R.pieceBoundary K bK d),
    s c ⟨x, hc⟩ = s d ⟨x, hd⟩

def thetaDiagram (k : Fin 3 → ℕ) : Set (stdSimplex ℝ (Fin 3)) :=
  {x | x ∈ idealTriangle ∧ ∃ i, ∃ m : Fin (k i),
    x.1 (i + 2) = 1 / 2 + ((m : ℝ) + 1) / (2 * ((k i : ℝ) + 1))}

def thetaBoundary (k : Fin 3 → ℕ) : Set (stdSimplex ℝ (Fin 3)) :=
  thetaDiagram k ∩ ⋃ i, idealTriangleSide i

def thetaMonomial {A : Type*} [Monoid A] (g : Fin 3 → A) (k : Fin 3 → ℕ) : A :=
  g 0 ^ k 0 * g 1 ^ k 1 * g 2 ^ k 2

end CombinatorialTriangulation

def crossingMatrix (i j : Fin 3) (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if j = i + 2 then !![(t.negOnePow : ℤ), t.negOnePow; 0, t.negOnePow]
  else if j = i + 1 then !![(t.negOnePow : ℤ), 0; t.negOnePow, t.negOnePow]
  else !![0, (t.negOnePow : ℤ); -t.negOnePow, 0]
