import Canon.Lemmas.StandardForms.AnySize.AdjointEnds
import Canon.StandardForms.AnySize.Proofs.OnFamiliesSupport

/-!
# Right adjoints in the retracting pieces of a large target

The inclusion of a piece of a target onto which countable diagrams retract reflects right adjoints
with fixed ends.

## Main results

* `StandardForms.AnySize.IsRightAdjointArrow.of_incl`: for arrows.
* `StandardForms.AnySize.IsRightAdjointHom.of_incl`: for morphisms of the homotopy categories.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.AdmitsAdjoints
open CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMap)

noncomputable section

namespace StandardForms.AnySize

variable {D : Type} [SmallCategory D] {Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} 2}
  (hΦ : HasSupportedLevels Φ) {X : D ⥤ SSet.{w}} {Y : SubDiagram X} (hY : RetractsCountable Y)

include hΦ hY

/-- **Right adjoints descend to retracting pieces**, with fixed ends. -/
theorem IsRightAdjointArrow.of_incl {a b : ((truncation 1 1).obj (Φ.obj Y.diagram)).Obj}
    {f : (((truncation 1 1).obj (Φ.obj Y.diagram)).homSpace a b).Obj}
    {g : (((truncation 1 1).obj (Φ.obj Y.diagram)).homSpace b a).Obj}
    (h : IsRightAdjointArrow (Φ.obj X)
      (objMap (homSpaceMap ((truncation 1 1).map (Φ.map Y.incl)) a b) f)
      (objMap (homSpaceMap ((truncation 1 1).map (Φ.map Y.incl)) b a) g)) :
    IsRightAdjointArrow (Φ.obj Y.diagram) f g :=
  isAdjointPair_of_incl hΦ hY ⟨0⟩ _ _ _ ((isRightAdjointArrow_map_iff (Φ.map Y.incl)).1 h)

/-- **Right adjoints descend to retracting pieces**, in the homotopy categories. -/
theorem IsRightAdjointHom.of_incl (kX : ∀ M, SSet.KanComplex ((Φ.obj X).obj M))
    (sX : IsSegalSpace ((truncation 1 1).obj (Φ.obj X)).zeroSlice)
    (sY : IsSegalSpace ((truncation 1 1).obj (Φ.obj Y.diagram)).zeroSlice)
    {a b : hoCat ((truncation 1 1).obj (Φ.obj Y.diagram))} {f : a ⟶ b} {g : b ⟶ a}
    (h : IsRightAdjointHom (Φ.obj X) ((hoCat.map ((truncation 1 1).map (Φ.map Y.incl))).map f)
      ((hoCat.map ((truncation 1 1).map (Φ.map Y.incl))).map g)) :
    IsRightAdjointHom (Φ.obj Y.diagram) f g := by
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq sY (x := a.as) (y := b.as) f
  obtain ⟨v, rfl⟩ := hoCat.exists_homMk_eq sY (x := b.as) (y := a.as) g
  exact ⟨u, v, rfl, rfl, .of_incl hΦ hY ((isRightAdjointHom_map_homMk_iff _ kX sX).1 h)⟩

end StandardForms.AnySize
