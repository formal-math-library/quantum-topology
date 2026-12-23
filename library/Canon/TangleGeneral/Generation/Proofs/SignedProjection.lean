import Canon.TangleGeneral.Generation.Proofs.SmoothParameters

/-!
# Forgetting the sign of a smooth family of signed turns

A smooth family of signed turns is a smooth family of turns and a continuous family of signs.
The signs form a Kan complex, so forgetting them is a fibration: the parameters of the maxima lie
over those of the minima by one.

## Main definitions

* `TangleGeneral.Generation.smoothSignedTurnIso`: turns and signs apart.
* `TangleGeneral.Generation.forgetSign`: the turns of signed turns.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra HigherBord HigherCat
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst)

noncomputable section

namespace TangleGeneral.Generation

variable (r k : ℕ)

/-- **Smooth families of signed turns are smooth families of turns and families of signs.** -/
def smoothSignedTurnIso : (smoothSignedTurnSet r k : SSet.{0}) ≅
    (smoothTurnSet r k : SSet.{0}) ⊗ ContinuousMap.yonedaPresheaf extSimplexTop Bool :=
  NatIso.ofComponents (fun L ↦ Equiv.toIso
    { toFun := fun x ↦
        (⟨ContinuousMap.fst.comp (show C(ExtSimplex L.unop.len, Turn r k × Bool) from x.1), x.2⟩,
          ContinuousMap.snd.comp (show C(ExtSimplex L.unop.len, Turn r k × Bool) from x.1))
      invFun := fun x ↦ ⟨(show C(ExtSimplex L.unop.len, Turn r k) from x.1.1).prodMk x.2, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    fun _ ↦ rfl

/-- **The turns of signed turns.** -/
def forgetSign : (smoothSignedTurnSet r k : SSet.{0}) ⟶ (smoothTurnSet r k : SSet.{0}) :=
  (smoothSignedTurnIso r k).hom ≫ fst _ _

instance fibration_forgetSign : Fibration (forgetSign r k) := by
  have := HigherCat.fibration_fst (smoothTurnSet r k : SSet.{0})
    (ContinuousMap.yonedaPresheaf extSimplexTop Bool : SSet.{0})
  rw [forgetSign]
  infer_instance

end TangleGeneral.Generation
