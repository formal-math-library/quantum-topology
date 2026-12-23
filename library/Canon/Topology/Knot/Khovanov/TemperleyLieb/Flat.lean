import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Path
import Mathlib.Logic.Relation
import Mathlib.Topology.CompactOpen

open Set Topology
open scoped ContDiff

@[ext]
structure CrossinglessMatching (n : ℕ) where
  pair : Fin (2 * n) → Fin (2 * n)
  involutive : Function.Involutive pair
  pair_ne : ∀ i, pair i ≠ i
  noncrossing : ∀ i j, i < j → j < pair i → pair i < pair j → False

def CrossinglessMatching.circles {n : ℕ} (a b : CrossinglessMatching n) : Setoid (Fin (2 * n)) :=
  Relation.EqvGen.setoid fun i j => a.pair i = j ∨ b.pair i = j

noncomputable def CrossinglessMatching.numCircles {n : ℕ} (a b : CrossinglessMatching n) : ℕ :=
  Nat.card (Quotient (a.circles b))

def FlatTangle.markedPoints (m n : ℕ) : Set (ℝ × ℝ) :=
  {x | ∃ k : ℕ,
    (k < 2 * n ∧ x = ((k : ℝ) + 1, 0)) ∨ (k < 2 * m ∧ x = ((k : ℝ) + 1, 1))}

structure FlatTangleEmbedding (m n : ℕ) where
  nA : ℕ
  nL : ℕ
  arc : Fin nA → ℝ → ℝ × ℝ
  loop : Fin nL → ℝ → ℝ × ℝ
  smooth_arc : ∀ i, ContDiff ℝ ∞ (arc i)
  smooth_loop : ∀ j, ContDiff ℝ ∞ (loop j)
  periodic : ∀ j, Function.Periodic (loop j) 1
  immersion_arc : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
    deriv (fun s => (arc i s).1) s ≠ 0 ∨ deriv (fun s => (arc i s).2) s ≠ 0
  immersion_loop : ∀ j s,
    deriv (fun s => (loop j s).1) s ≠ 0 ∨ deriv (fun s => (loop j s).2) s ≠ 0
  arc_inj : ∀ i i', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    arc i s = arc i' s' → i = i' ∧ s = s'
  loop_inj : ∀ j j' s s', loop j s = loop j' s' → j = j' ∧ ∃ k : ℤ, s' = s + k
  arc_ne_loop : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s', arc i s ≠ loop j s'
  arc_mem : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (arc i s).2 ∈ Ioo (0 : ℝ) 1
  loop_mem : ∀ j s, (loop j s).2 ∈ Ioo (0 : ℝ) 1
  ends : ∀ x, x ∈ FlatTangle.markedPoints m n ↔ ∃ i, arc i 0 = x ∨ arc i 1 = x
  vertical : ∀ i, ∃ ε > 0, ∀ s ∈ Icc 0 ε,
    (arc i s).1 = (arc i 0).1 ∧ (arc i (1 - s)).1 = (arc i 1).1

namespace FlatTangleEmbedding

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

def image : Set (ℝ × ℝ) := (⋃ i, p.arc i '' Icc 0 1) ∪ ⋃ j, range (p.loop j)

def toMaps : Σ k : ℕ × ℕ,
    (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ)) :=
  ⟨(p.nA, p.nL),
    fun i => ⟨fun s => p.arc i s, (p.smooth_arc i).continuous.comp continuous_subtype_val⟩,
    fun j => ⟨fun s => p.loop j s, (p.smooth_loop j).continuous.comp continuous_subtype_val⟩⟩

instance : TopologicalSpace (FlatTangleEmbedding m n) := .induced toMaps inferInstance

end FlatTangleEmbedding

def IsFlatTangle (m n : ℕ) (T : Set (ℝ × ℝ)) : Prop :=
  ∃ p : FlatTangleEmbedding m n, p.image = T

@[ext]
structure FlatTangle (m n : ℕ) where
  carrier : Set (ℝ × ℝ)
  isFlatTangle : IsFlatTangle m n carrier

namespace FlatTangle

instance (m n : ℕ) : TopologicalSpace (FlatTangle m n) :=
  .coinduced (fun p : FlatTangleEmbedding m n => ⟨p.image, p, rfl⟩) inferInstance

def flip (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := (fun x => (x.1, 1 - x.2)) '' T

def comp (b a : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun x => (x.1, x.2 / 2)) '' a ∪ (fun x => (x.1, (x.2 + 1) / 2)) '' b

def vert (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k : Fin (2 * n), (fun s => (((k : ℕ) : ℝ) + 1, s)) '' Icc 0 1

/-- The points of a picture whose component in it reaches one of the lines of height `0` and `1`:
for a flat tangle, what remains when its circles are dropped. -/
def discardCircles (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1}

/-- A picture that loses no point when its circles are dropped. -/
def HasNoCircles (T : Set (ℝ × ℝ)) : Prop := discardCircles T = T

def glue (a b : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := comp (flip b) a

end FlatTangle
