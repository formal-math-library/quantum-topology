/-
The isomorphisms of morphisms of families given by a braided module category.
-/
import Canon.PrTensor.ModuleCells
import Canon.PrTensor.OperadTriangles
import Canon.TensorCat.BraidedModule

/-!
# Monodromies in `PrOp k`

* `PrOp.Fam.monodromyCell`: the automorphism of the action given by a braided module category.
* `PrOp.IsMonodromyCell A M E H`: a 2-simplex is the monodromy of a braided module category.
-/

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod MonoidalCategory Simplicial

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

open MonoidalRightAction

variable (A M : Pr.{w, w, w+1} k)

variable [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))

/-- The automorphism of the action `(m, a) ↦ m ⊙ᵣ a` with the components `E_{m,a}` of a
braided module category. -/
def monodromyCell [BraidedCategory A.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) :
    actionHom A M hM ⟶ actionHom A M hM :=
  Hom.homOfMultiIso rfl
    (NatIso.ofComponents (fun x => E.aut ((pairFst M A).obj x) ((pairSnd M A).obj x))
      fun {x y} f => by
        have h := E.aut_naturality ((pairFst M A).map f) ((pairSnd M A).map f)
        simp only [actionHom_def] at h
        exact h)

end PrOp.Fam

namespace PrOp

variable (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]

/-- The 2-simplex `H` of `PrOp k` is the monodromy of the braided module category `(M, E)`:
its faces are the action `(m, a) ↦ m ⊙ᵣ a` and an identity, and its homotopy is the
automorphism with the components `E_{m,a}`.

See more: standard notion (the 2-simplex of the nerve of presentable categories given by the monodromy of a braided module category, a natural automorphism of the action) -/
def IsMonodromyCell [BraidedCategory A.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) (H : (PrOp.{w} k) _⦋2⦌) : Prop :=
  ∃ hM, H = homotopy (Fam.monodromyCell A M hM E)

end PrOp

end PrTensor
