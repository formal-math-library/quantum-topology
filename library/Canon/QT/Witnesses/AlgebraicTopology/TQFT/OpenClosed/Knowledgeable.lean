import Canon.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable
import Canon.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable.Sanity

noncomputable section

open OpenClosedObject

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable

variable {S : Type*}

/-- The empty object `∅ = ()` of `2Cob^ext(S)` (length `0`). -/
def emptyObj (S : Type*) : OpenClosedObject S where
  length := 0
  seq := Fin.elim0
  colourPlus := Fin.elim0
  colourMinus := Fin.elim0
  isSome_colourPlus j := j.elim0
  isSome_colourMinus j := j.elim0

/-- `⊔` is strictly associative on objects: `(x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)`. -/
theorem append_assoc (x y z : OpenClosedObject S) :
    (x.append y).append z = x.append (y.append z) :=
  eq_of_cast (Nat.add_assoc _ _ _)
    (fun i => congrFun (Fin.append_assoc x.seq y.seq z.seq) i)
    (fun i => congrFun (Fin.append_assoc x.colourPlus y.colourPlus z.colourPlus) i)
    (fun i => congrFun (Fin.append_assoc x.colourMinus y.colourMinus z.colourMinus) i)

/-- `∅ ⊔ x = x`. -/
theorem empty_append (x : OpenClosedObject S) : (emptyObj S).append x = x :=
  eq_of_cast (Nat.zero_add _)
    (fun i => congrFun (Fin.elim0_append x.seq) i)
    (fun i => congrFun (Fin.elim0_append x.colourPlus) i)
    (fun i => congrFun (Fin.elim0_append x.colourMinus) i)

/-- `x ⊔ ∅ = x`. -/
theorem append_empty (x : OpenClosedObject S) : x.append (emptyObj S) = x :=
  eq_of_cast (Nat.add_zero _)
    (fun i => congrFun (Fin.append_elim0 x.seq) i)
    (fun i => congrFun (Fin.append_elim0 x.colourPlus) i)
    (fun i => congrFun (Fin.append_elim0 x.colourMinus) i)

/-- The block swap `σ_{x,y}` carries `x ⊔ y` to `y ⊔ x` (the target of `β_{x,y}`). -/
theorem permute_swap (x y : OpenClosedObject S) :
    (x.append y).permute (swapPerm x y) = y.append x :=
  permute_append_swapPerm x y

/-- A genuine mixed object: `(0) ⊔ (1, 1)` has length `3`. -/
example : ((ofSeq ![(0 : Fin 2)]).append (ofSeq ![1, 1])).length = 3 := rfl

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable
