import Canon.Other.Proofs.Manifold.SingularChain
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Cup-`i` products modulo two

Steenrod's cup-`i` product of two singular cochains modulo two, in the form that indexes its
terms by the sets of vertices left out of a simplex.
-/

noncomputable section

open Finset

namespace Canon

namespace CupI

variable {m : ℕ}

/-- The vertices `u` of `U` at which `u` plus the position of `u` in `U`, counted from one, has
parity `b`. -/
def part (U : Finset (Fin m)) (b : Bool) : Finset (Fin m) :=
  {u ∈ U | ((u : ℕ) + (Finset.card {v ∈ U | v < u})).bodd = !b}

/-- The sum over the `k`-element sets of vertices of the products of the values on the two
parts. -/
def pairSum (k : ℕ) (F G : Finset (Fin m) → ZMod 2) : ZMod 2 :=
  ∑ U ∈ powersetCard k univ, F (part U false) * G (part U true)

end CupI

namespace LinkHomology

variable {X : Type} [TopologicalSpace X] {n p q : ℕ}

/-- The value of a cochain on the face that leaves out the vertices in `A`, or `0` if this face
has the wrong dimension. -/
def valueOnFace (f : SingularSimplex X p → ZMod 2) (σ : SingularSimplex X n)
    (A : Finset (Fin (n + 1))) : ZMod 2 :=
  if h : Aᶜ.card = p + 1 then f (σ.comp ⟨stdSimplex.map (Aᶜ.orderEmbOfFin h),
    stdSimplex.continuous_map _⟩) else 0

/-- The sum over the `k`-element sets `U` of vertices of an `n`-simplex of `f` on the face that
leaves out `U⁰` times `g` on the face that leaves out `U¹`, where a vertex of `U` lies in `U⁰`
when its index plus its position in `U`, counted from one, is even. -/
def cupOmitting (k : ℕ) (f : SingularSimplex X p → ZMod 2) (g : SingularSimplex X q → ZMod 2)
    (n : ℕ) : SingularSimplex X n → ZMod 2 :=
  fun σ => CupI.pairSum k (valueOnFace f σ) (valueOnFace g σ)

/-- Steenrod's cup-`i` product `f ⌣ᵢ g` modulo two, in degree `n = p + q - i`: at a simplex the
sum over the sets `U` of `n - i` vertices of `f` on the face that leaves out `U⁰` times `g` on the
face that leaves out `U¹`, where a vertex of `U` lies in `U⁰` when its index plus its position in
`U`, counted from one, is even.


-/
def cupProductModTwo (i : ℤ) (f : SingularSimplex X p → ZMod 2) (g : SingularSimplex X q → ZMod 2)
    (n : ℕ) : SingularSimplex X n → ZMod 2 :=
  if i ≤ n then cupOmitting (n - i).toNat f g n else 0

theorem cupProductModTwo_eq_cupOmitting {i : ℤ} {k n : ℕ} (h : i + k = n)
    (f : SingularSimplex X p → ZMod 2) (g : SingularSimplex X q → ZMod 2) :
    cupProductModTwo i f g n = cupOmitting k f g n := by
  rw [cupProductModTwo, if_pos (by omega), show ((n : ℤ) - i).toNat = k by omega]

end LinkHomology

end Canon

end
