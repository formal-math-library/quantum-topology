import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.Fin


open scoped TensorProduct

noncomputable section

universe u

namespace Khovanov

/-- The graded dimension `qdim W = ∑ₘ dim(Wₘ) qᵐ` of a family `𝒲` of subspaces `Wₘ` of a vector
space, indexed by the integers, as a formal series in `q` with exponents in `ℤ`: the function whose
value at `m` is the coefficient `dim Wₘ` of `qᵐ`.

Convention: a formal series with exponents in `ℤ` is given by its coefficient function `ℤ → ℕ`; the subspaces need not form a direct sum decomposition; a piece of infinite dimension, outside the source's assumption, gets the coefficient `0`, the value of `Module.finrank`.

See more: bar-natan-khovanov-2002 p.4 -/
def gradedDimSeries (K : Type*) {W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (𝒲 : ℤ → Submodule K W) : ℤ → ℕ :=
  fun m => Module.finrank K (𝒲 m)

variable (R : Type u) [CommRing R]

def vBasis : Module.Basis (Fin 2) R (DualNumber R) := Module.Basis.finTwoProd R

def vPlus : DualNumber R := vBasis R 0

def vMinus : DualNumber R := vBasis R 1

variable {X : Type u}

def cubeHeight [Fintype X] (α : X → Bool) : ℕ := (Finset.univ.filter fun x => α x = true).card

structure CubeEdge (X : Type u) where
  label : X → Option Bool
  star : X
  label_eq_none_iff : ∀ x, label x = none ↔ x = star

namespace CubeEdge

def tail (ξ : CubeEdge X) : X → Bool := fun x => (ξ.label x).getD false

def head (ξ : CubeEdge X) : X → Bool := fun x => (ξ.label x).getD true

def height [Fintype X] (ξ : CubeEdge X) : ℕ := cubeHeight ξ.tail

/-- The edge of the cube through the vertex `α` in the direction `j`: its star is at `j`, and
its other labels are those of `α`. When `α j = false` this is the edge with tail `α`; its head
is `α` with the coordinate `j` raised to `true`.

See more: bar-natan-khovanov-2002 p.7
See more: bar-natan-khovanov-2002 p.4
Convention: when `α j = true`, a case outside the source (the vertex `α` is the tail of no edge in the direction `j`), the value is the edge in the direction `j` whose head is `α`. -/
def ofTail [DecidableEq X] (α : X → Bool) (j : X) : CubeEdge X where
  label := Function.update (fun x => some (α x)) j none
  star := j
  label_eq_none_iff x := by
    rcases eq_or_ne x j with rfl | h
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne h, reduceCtorEq, h]

def sign [Fintype X] [LinearOrder X] (ξ : CubeEdge X) : ℤˣ :=
  (-1) ^ (Finset.univ.filter fun i => i < ξ.star ∧ ξ.label i = some true).card

end CubeEdge

variable {ι : Type*} [LinearOrder ι]

def mergeLabel (i j k : ι) : ι := if k = max i j then min i j else k

def mulLabeled (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    (⨂[R] _ : S, DualNumber R) →ₗ[R] ⨂[R] _ : S.erase (max i j), DualNumber R :=
  mulAlong R fun k => ⟨mergeLabel i j k.1, by
    unfold mergeLabel
    split_ifs with h
    · exact Finset.mem_erase.2 ⟨(min_lt_max.2 hij).ne, by
        rcases min_choice i j with e | e <;> rw [e] <;> assumption⟩
    · exact Finset.mem_erase.2 ⟨h, k.2⟩⟩

def comulLabeled (S : Finset ι) {i j : ι} (hmin : min i j ∈ S) (hmax : max i j ∉ S) :
    (⨂[R] _ : S, DualNumber R) →ₗ[R] ⨂[R] _ : (insert (max i j) S : Finset ι), DualNumber R :=
  comulAlong R (fun k => ⟨mergeLabel i j k.1, by
      unfold mergeLabel
      split_ifs with h
      · exact hmin
      · exact (Finset.mem_insert.1 k.2).resolve_left h⟩)
    fun k => ⟨k.1, Finset.mem_insert_of_mem k.2⟩

end Khovanov
