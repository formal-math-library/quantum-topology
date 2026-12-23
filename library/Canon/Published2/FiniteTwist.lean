import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Published2.BimoduleTwist
import Canon.TensorCat.TC.Cells

/-!
# Twists of finite bimodule categories

A right exact linear monoidal functor `F : C' ⥤ C` between finite tensor categories turns a finite
bimodule category with `C` acting on the left into one with `C'` acting on the left.

## Main definitions

* `Published2.FiniteTwist.twistLeft F hF M`: the twist `⟨F⟩M` of a finite bimodule category `M`.
* `Published2.FiniteTwist.graph F hF`: the twist `⟨F⟩C` of the identity bimodule category of `C`.
-/

noncomputable section

namespace Published2.FiniteTwist

open CategoryTheory MonoidalCategory TensorCat BimoduleCategory Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C' C D : FinTensorCat.{w, v, u} k}

private theorem triangle (F : C'.carrier ⥤ C.carrier) [F.Monoidal] (M : FinBimodCat k C D)
    (m : M.carrier) (d : D.carrier) :
    (middleAssocIso (F.obj (𝟙_ C'.carrier)) m d).hom ≫ η F ⊵ₗ (m ⊙ᵣ d) ≫ (λₗ (m ⊙ᵣ d)).hom =
      (η F ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ d := by
  have h := middleAssocIso_hom_naturality (η F) (𝟙 m) (𝟙 d)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at h
  rw [← reassoc_of% h, triangle_left, ← MonoidalRightAction.comp_actionHomLeft]

/-- The twist `⟨F⟩M` of a finite `C`-`D`-bimodule category `M` by a right exact linear monoidal
functor `F : C' ⥤ C`: the finite `C'`-`D`-bimodule category on `M` in which the left action is
precomposed with `F`, so that `c · m · d` is `F c · m · d`.

See more: dsps-dualizable-tensor-categories p.47 -/
def twistLeft (F : C'.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
    (M : FinBimodCat k C D) : FinBimodCat k C' D where
  carrier := M.carrier
  leftAction := BimoduleTwist.restrictLeft F M.carrier
  bimodule :=
    let B := BimoduleTwist.twistLeft F ⟨middleAssocIso (C := C.carrier) (D := D.carrier)
      (M := M.carrier), middleAssocIso_hom_naturality, pentagon_left, pentagon_right⟩
    letI := B.leftAction
    { middleAssocIso := B.middle
      middleAssocIso_hom_naturality := B.middle_hom_naturality
      pentagon_left := B.pentagon_left
      pentagon_right := B.pentagon_right
      triangle_left := triangle F M
      triangle_right := fun c m => triangle_right (F.obj c) m }
  isFiniteAbelian := M.isFiniteAbelian
  leftAction_bilinear := ⟨fun c => M.leftAction_bilinear.1 (F.obj c),
    fun m => hF.comp (M.leftAction_bilinear.2 m)⟩
  rightAction_bilinear := M.rightAction_bilinear

/-- The finite `C'`-`C`-bimodule category `⟨F⟩C` of a right exact linear monoidal functor
`F : C' ⥤ C`, the twist of the identity bimodule category of `C`: the objects are those of `C`, an
object `c'` of `C'` acts on the left as `F c' ⊗ -`, and `C` acts on the right by its tensor product.

See more: dsps-dualizable-tensor-categories p.47
See more: dsps-dualizable-tensor-categories p.48 -/
def graph (F : C'.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F) :
    FinBimodCat k C' C :=
  twistLeft F hF (FinBimodCat.regular C)

end Published2.FiniteTwist
