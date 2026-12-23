import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict
import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Sanity

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Quasistrict

open _root_.CategoryTheory.Bicategory QuasistrictComputad₁ QuasistrictComputad₂

/-- The symmetry `β_{x,y} : x y → y x` of ΣG₀ on `G₀ = {x, y}`: position `0` of `y x` carries
the letter at position `1` of `x y` and vice versa. -/
def sw : WordPerm [true, false] [false, true] := WordPerm.braid [true] [false]

/-- The symmetry `x y → y x` is not the identity on positions. -/
theorem sw_toEquiv_zero : sw.toEquiv ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide

/-- The relations `R` of a dual pair with invertible cusps: `cusp ∘ cusp⁻¹ = id` and
`cusp⁻¹ ∘ cusp = id`, for both cusps (vertical composition diagrammatic). -/
inductive DualRel : {a b : List Bool} → {f g : dualPairComputad.Hom₁ a b} →
    dualPairComputad.Cell₂ f g → dualPairComputad.Cell₂ f g → Prop
  | cuspX_cuspXInv :
      DualRel (.vcomp (.gen [] DualGen₂.cuspX) (.gen [] DualGen₂.cuspXInv)) (.id _)
  | cuspXInv_cuspX :
      DualRel (.vcomp (.gen [] DualGen₂.cuspXInv) (.gen [] DualGen₂.cuspX)) (.id _)
  | cuspY_cuspYInv :
      DualRel (.vcomp (.gen [] DualGen₂.cuspY) (.gen [] DualGen₂.cuspYInv)) (.id _)
  | cuspYInv_cuspY :
      DualRel (.vcomp (.gen [] DualGen₂.cuspYInv) (.gen [] DualGen₂.cuspY)) (.id _)

/-- The quasistrict symmetric monoidal 3-computad of a dual pair with invertible cusps:
`G₀ = {x, y}`, `G₁ = {ev, coev}`, `G₂ = {cusps and their inverses}`, `R = DualRel`. -/
def dualPairInv : QuasistrictComputad₃ where
  toComputad₂ := dualPairComputad
  rel := DualRel

/-- The relations of `dualPairInv` are not empty: `cuspX ∘ cuspX⁻¹ = id` is one. -/
theorem dualPairInv_rel_cuspX :
    dualPairInv.rel (.vcomp (.gen [] DualGen₂.cuspX) (.gen [] DualGen₂.cuspXInv))
      (.id _) :=
  DualRel.cuspX_cuspXInv

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Quasistrict

