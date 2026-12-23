import Canon.Skein.Torus.Presentation
import Canon.Skein.Algebra.Filtration
import Canon.Skein.Algebra.Surface
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.List.Lex


noncomputable section

open Set Topology

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

namespace FourHoledSphere

variable (v : Fin 4 ↪ ClosedSurface 0)

structure ArcDecoration where
  arc : Fin 3 → C(unitInterval, ClosedSurface 0)
  isEmbedding : ∀ i, IsEmbedding (arc i)
  arc_zero : ∀ i, arc i 0 = v i.castSucc
  arc_one : ∀ i, arc i 1 = v 3
  inter_eq : ∀ i j, i ≠ j → range (arc i) ∩ range (arc j) = {v 3}

def IsCoordinateLink (L : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) : Prop :=
  SurfaceFramedLink.IsSimpleDiagram L ∧ ∀ k (i : Fin 3), ¬∃ e : D² → ClosedSurface 0,
    IsEmbedding e ∧ e '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' range (SurfaceFramedLink.core L k) ∧
    ∀ j, v j ∈ range e ↔ j = i.castSucc

variable {v} in
def arcCoordinates (d : ArcDecoration v)
    (L : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀))
    (_hL : IsCoordinateLink v L) : Fin 3 → ℕ :=
  let n : Fin 3 → ℕ := fun i =>
    (geometricIntersection (⋃ k, range (SurfaceFramedLink.core L k))
      (Subtype.val ⁻¹' range (d.arc i))).toNat
  fun i => n i + n (i + 1) - n (i + 2)

def linearComplexity (x : Fin 3 → ℕ) : ℕ := x 0 + x 1 + x 2

def quadraticComplexity (x : Fin 3 → ℕ) : ℕ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

end FourHoledSphere

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

def monomialWidth (m : σ →₀ ℕ) : ℕ := m.support.card

def maxWidth (P : MvPolynomial σ R) : ℕ := P.support.sup monomialWidth

end MvPolynomial

namespace CoveringBouquet

abbrev Var (γ : ℕ) (β : Fin γ → ℕ) : Type := Fin γ ⊕ Σ k : Fin γ, Fin (β k)

variable {γ : ℕ} {β : Fin γ → ℕ}

def monomialKey (Q : Var γ β →₀ ℕ) : List ℕ :=
  let QN := Q.comapDomain Sum.inl Sum.inl_injective.injOn
  [∑ k, QN k, MvPolynomial.monomialWidth (QN - ∑ k, Finsupp.single k 1),
    MvPolynomial.monomialWidth (Q.comapDomain Sum.inr Sum.inr_injective.injOn)] ++
    (List.finRange γ).flatMap fun k => (List.finRange (β k)).map fun j => Q (.inr ⟨k, j⟩)

def MonomialPrec (Q Q' : Var γ β →₀ ℕ) : Prop := monomialKey Q < monomialKey Q'

end CoveringBouquet
