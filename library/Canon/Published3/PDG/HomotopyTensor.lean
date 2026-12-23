import Canon.Lemmas.Links3.PDG.HomotopyTensor

/-!
# The tensor product on homotopy categories of p-DG modules

The tensor product of a p-DG module and a p-complex respects homotopy, so it descends to the
homotopy categories.

## Main definitions

* `Published3.PDG.homotopyTensor`: the functor `(M, V) ↦ M ⊗ V` on homotopy categories.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The **tensor product on the homotopy categories** of a p-DG module over `A` and a p-complex, as
a functor of both factors: the classes of morphisms `f` and `g` go to the class of `f ⊗ g`.

Convention: on the p-DG modules over any p-DG algebra `B` in place of p-complexes, as for `Published3.PDG.tensor`.

See more: khovanov-qi-approach-categorification-some p.15 -/
def homotopyTensor :
    PDG.HomotopyCategory A ⥤ PDG.HomotopyCategory B ⥤ PDG.HomotopyCategory A :=
  CategoryTheory.Quotient.lift _
    { obj M := CategoryTheory.Quotient.lift _ (tensorFunctor.obj M ⋙ PDG.toHomotopy A)
        fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_tensorFunctor_obj_map M h)
      map f := CategoryTheory.Quotient.natTransLift _
        (Functor.whiskerRight (tensorFunctor.map f) (PDG.toHomotopy A))
      map_id M := by
        rw [tensorFunctor.map_id]
        exact NatTrans.ext (funext fun V => (PDG.toHomotopy A).map_id _)
      map_comp f g := by
        rw [tensorFunctor.map_comp]
        exact NatTrans.ext (funext fun V => (PDG.toHomotopy A).map_comp _ _) }
    fun _ _ _ _ h => NatTrans.ext (funext fun V =>
      CategoryTheory.Quotient.sound _ (homotopic_tensorFunctor_map_app h V.as))

end Published3.PDG
