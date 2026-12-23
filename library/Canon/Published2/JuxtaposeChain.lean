/-
The juxtaposition of a chain of classes of Whitney disks.
-/
import Canon.FloerAnalysis.Juxtaposition

/-!
# Chains of Whitney disks

Let `x₀, x₁, …, x_{n+1}` be points of a space, and for every `i` let `φ i` be a homotopy class of
Whitney disks from `x i` to the next point.  Juxtaposing these classes one after the other gives a
class from the first point to the last, as for the limit of a sequence of holomorphic disks that
breaks into several disks.

## Main definitions

* `Published2.Floer.juxtaposeChain φ`: the class `φ₀ * φ₁ * ⋯ * φₙ`.
-/

noncomputable section

open HeegaardFloer FloerAnalysis

namespace Published2.Floer

/-- The *juxtaposition `φ₀ * φ₁ * ⋯ * φₙ` of a chain* of classes of Whitney disks: for points
`x₀, …, x_{n+1}` and a class `φ i` of Whitney disks from `x i` to `x (i + 1)` for every `i`, this is
a class of Whitney disks from `x₀` to `x_{n+1}`.  A chain of one class gives this class, and a
longer one gives the juxtaposition of its first class with that of the others.

See more: ozsvath-szabo-knot-invariants p.35
See more: ozsvath-szabo-holomorphic-disks p.12
Convention: a chain has at least one class; the brackets are set from the right, which does not matter as juxtaposition is associative; the disks lie in any space, between any two subsets. -/
def juxtaposeChain {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} :
    ∀ {n : ℕ} {x : Fin (n + 2) → X},
      (∀ i : Fin (n + 1), WhitneyClass Tα Tβ (x i.castSucc) (x i.succ)) →
        WhitneyClass Tα Tβ (x 0) (x (Fin.last (n + 1)))
  | 0, _, φ => φ 0
  | _ + 1, x, φ => juxtapose (φ 0) (juxtaposeChain (x := fun i => x i.succ) fun i => φ i.succ)

end Published2.Floer
