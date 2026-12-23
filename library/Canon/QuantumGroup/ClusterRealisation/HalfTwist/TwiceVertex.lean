/-
The vertices of the quiver of the twice punctured disc (Schrader and Shapiro).
-/
import Canon.QuantumGroup.ClusterRealisation.DiscVertex

/-!
# The vertices of the `Z_n`-quiver

Two punctured discs glued along a boundary arc form a twice punctured disc.  A vertex of its
quiver is a vertex of one of the two `D_n`-quivers, of a glued pair the one of the left disc.

## Main definitions

* `QuantumGroup.ClusterRealisation.IsBoundary`: the vertices on the boundary of a punctured disc.
* `QuantumGroup.ClusterRealisation.TwiceVertex n`: the vertices of the `Z_n`-quiver.
-/

namespace QuantumGroup.ClusterRealisation

variable {n : ℕ}

/-- The frozen vertices of the `D_n`-quiver: those on the boundary of the disc. -/
def IsBoundary (a : DiscVertex n) : Prop := a.point.x = 0

/-- A vertex of the two `D_n`-quivers is redundant in the amalgamation if it is in the left
column of the right quiver, which is glued to the right column of the left quiver. -/
def IsGlued : DiscVertex n ⊕ DiscVertex n → Prop
  | .inl _ => False
  | .inr a => a.side = false ∧ a.point.x = 0

/-- It is decidable whether a vertex is redundant in the amalgamation. -/
instance : ∀ a : DiscVertex n ⊕ DiscVertex n, Decidable (IsGlued a)
  | .inl _ => inferInstanceAs (Decidable False)
  | .inr a => inferInstanceAs (Decidable (a.side = false ∧ a.point.x = 0))

/-- The vertices of the `Z_n`-quiver: those of two `D_n`-quivers (`Sum.inl` the left one), except
the left column of the right one, which is identified with the right column of the left one.

See more: schrader-shapiro-cluster-realization-u p.18 -/
@[ext]
structure TwiceVertex (n : ℕ) : Type where
  /-- The vertex in the disjoint union of the two quivers. -/
  val : DiscVertex n ⊕ DiscVertex n
  /-- It is not in the left column of the right quiver. -/
  not_glued : ¬ IsGlued val
deriving DecidableEq

namespace TwiceVertex

/-- A vertex of the `Z_n`-quiver is a vertex of the disjoint union that is not redundant. -/
def equivSubtype (n : ℕ) : {a : DiscVertex n ⊕ DiscVertex n // ¬ IsGlued a} ≃ TwiceVertex n where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.val, a.not_glued⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The quiver has finitely many vertices. -/
instance {n : ℕ} : Fintype (TwiceVertex n) := Fintype.ofEquiv _ (equivSubtype n)

end TwiceVertex

end QuantumGroup.ClusterRealisation
