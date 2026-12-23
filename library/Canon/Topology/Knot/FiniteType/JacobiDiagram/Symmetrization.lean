import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Finsupp.Supported


noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X X' : TangleSkeleton} {Y Y' : Type*} (R : Type*) [CommRing R]

open Classical in
def ofPairing (E : Finset (HalfEdge X Y)) (p : HalfEdge X Y → HalfEdge X Y) :
    JacobiDiagram X Y →₀ R :=
  if h : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e then
    .single h.choose 1
  else 0

open Classical in
def transport (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) :
    JacobiDiagram X' Y' →₀ R :=
  haveI : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  ofPairing R (D.ends.image f) fun e => f (D.pair (Function.invFunOn f D.ends e))

def legIndices (D : JacobiDiagram X Y) (y : Y) : Finset ℕ :=
  D.ends.preimage (HalfEdge.leg y) fun _ _ _ _ h => (HalfEdge.leg.inj h).2

def externalCount (D : JacobiDiagram X Y) : ℕ :=
  (D.ends.filter (!·.isInner)).card

def boundedRelations (X : TangleSkeleton) (Y : Type*) (k : ℕ) :
    Submodule R (JacobiDiagram X Y →₀ R) :=
  Submodule.span R {r | ∃ D₁ D₂ D₃ : JacobiDiagram X Y, D₁.externalCount ≤ k ∧
    D₂.externalCount ≤ k ∧ D₃.externalCount ≤ k ∧
    (IsIso D₁ D₂ ∧ r = .single D₁ 1 - .single D₂ 1 ∨
      IsAS D₁ D₂ ∧ r = .single D₁ 1 + .single D₂ 1 ∨
      IsIHX D₁ D₂ D₃ ∧ r = .single D₁ 1 + .single D₂ 1 + .single D₃ 1 ∨
      IsSTU D₁ D₂ D₃ ∧ r = .single D₁ 1 - .single D₂ 1 + .single D₃ 1)}

def sewName (b : Bool) : HalfEdge (.twist 0) Unit → HalfEdge (.twist 0) Unit
  | .inner v k => .inner (2 * v + b.toNat) k
  | .leg _ n => .leg () (2 * n + b.toNat)
  | .foot c t => .foot c t

open Classical in
def IsSewing (C₁ C₂ : JacobiDiagram (.twist 0) Unit) (M : Finset (ℕ × ℕ))
    (F : JacobiDiagram (.twist 0) Unit) : Prop :=
  F.ends = ((C₁.ends.filter fun e => ∀ p ∈ M, e ≠ .leg () p.1).image (sewName false) ∪
    (C₂.ends.filter fun e => ∀ p ∈ M, e ≠ .leg () p.2).image (sewName true)) ∧
  ∀ e ∈ F.ends, Relation.ReflTransGen (fun a c =>
    (∃ x ∈ C₁.ends, a = sewName false x ∧ c = sewName false (C₁.pair x)) ∨
    (∃ x ∈ C₂.ends, a = sewName true x ∧ c = sewName true (C₂.pair x)) ∨
    ∃ p ∈ M, a = .leg () (2 * p.1) ∧ c = .leg () (2 * p.2 + 1) ∨
      a = .leg () (2 * p.2 + 1) ∧ c = .leg () (2 * p.1)) e (F.pair e)

open Classical in
def sew (j : ℕ) (C₁ C₂ : JacobiDiagram (.twist 0) Unit) :
    JacobiDiagram (.twist 0) Unit →₀ R :=
  ∑ M ∈ (C₁.legIndices () ×ˢ C₂.legIndices ()).powerset.filter
      (fun M : Finset (ℕ × ℕ) => M.card = j ∧
        Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ)) ∧
          Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))),
    if h : ∃ F, IsSewing C₁ C₂ M F then .single h.choose 1 else 0

def higherProduct (j : ℕ) : (JacobiDiagram (.twist 0) Unit →₀ R) →ₗ[R]
    (JacobiDiagram (.twist 0) Unit →₀ R) →ₗ[R] (JacobiDiagram (.twist 0) Unit →₀ R) :=
  Finsupp.linearCombination R fun C₁ => Finsupp.linearCombination R fun C₂ => sew R j C₁ C₂

end JacobiDiagram
