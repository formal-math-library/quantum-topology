/-
Symmetric monoidal higher categories presented by quasicategories.
-/
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.MultiplicativeZigzag
import Canon.InfinityCat.GammaClassifyingDiagram

/-!
# Symmetric monoidal higher categories presented by quasicategories

A symmetric monoidal `(∞, m + 1)`-category is a functor from Segal's category `Γ` to complete
`(m + 1)`-fold Segal spaces.  Here the first simplicial direction of its values is given by
quasicategories: at every object of `Γ` there is a diagram of quasicategories indexed by the other
`m` simplicial directions, and the classifying diagrams of the quasicategories give the complete
Segal spaces.

## Main definitions

* `Published3.MonoidalHigherCategory m`: the symmetric monoidal `(∞, m + 1)`-categories.
* `Published3.MonoidalHigherCategory.underlying C`: the underlying `(∞, 1)`-category of `C`.
* `Published3.MonoidalHigherCategory.tensor C`: the tensor product of `C`.
* `Published3.MonoidalHigherCategory.UnitPoint C`: the choices of a unit of `C`.
* `Published3.MonoidalHigherCategory.unit C e`: the units that a choice `e` gives.
-/

universe u

open CategoryTheory Opposite Simplicial Limits HigherCat InfinityCat

namespace Published3

/-- The `(m + 1)`-uple simplicial space that a diagram `E` of quasicategories, indexed by `m`
simplicial directions, presents: its level at `(k₀, k₁, …, k_m)` is the level at `k₀` of the
classifying diagram of `E(k₁, …, k_m)`. -/
noncomputable def classifyingSpaces (m : ℕ) :
    ((Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} (m + 1) :=
  (Functor.whiskeringRight _ _ _).obj classifyingSegalSpace ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      ((Functor.pi' fun j : Fin m ↦ Pi.eval (fun _ ↦ SimplexCategory) j.succ).op.prod'
        (Functor.pi' fun _ : Fin 1 ↦ Pi.eval (fun _ ↦ SimplexCategory) 0).op)

/-- A symmetric monoidal `(∞, m + 1)`-category `C`, presented by quasicategories.  At every finite
pointed set `⟨k⟩` it has an `m`-uple simplicial diagram `C⟨k⟩` of quasicategories, functorially in
`⟨k⟩`, and the classifying diagrams of these quasicategories form a symmetric monoidal complete
`(m + 1)`-fold Segal space: a complete `(m + 1)`-fold Segal space for every `⟨k⟩`, which the Segal
maps identify with the `k`-th power of the one for `⟨1⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 ; johnson-freyd-scheimbauer-oplax-transformations p.68
Convention: the first direction of every value is given by quasicategories, where the source has complete Segal spaces; their classifying diagrams are the complete Segal spaces. -/
structure MonoidalHigherCategory (m : ℕ) where
  /-- The diagrams `C⟨k⟩` of quasicategories, functorially in the finite pointed set `⟨k⟩`. -/
  diagram : SegalGamma ⥤ (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}
  quasicategory (k : SegalGamma) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    SSet.Quasicategory ((diagram.obj k).obj l)
  isSymmetricMonoidalComplete : IsSymmetricMonoidalComplete (diagram ⋙ classifyingSpaces m)

namespace MonoidalHigherCategory

variable {m : ℕ} (C : MonoidalHigherCategory.{u} m)

/-- The underlying `(∞, 1)`-category of a symmetric monoidal `(∞, m + 1)`-category `C`, as a
quasicategory: the value of `C⟨1⟩` at the multi-index `(0, …, 0)`.  It has the objects and the
`1`-morphisms of `C`.

See more: johnson-freyd-scheimbauer-oplax-transformations p.68 ; calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def underlying : SSet.{u} :=
  (C.diagram.obj (1 : ℕ)).obj (op (zeroIndex m))

/-- The tensor product of a symmetric monoidal `(∞, m + 1)`-category `C`: the span
`C⟨1⟩ × C⟨1⟩ ⟵ C⟨2⟩ ⟶ C⟨1⟩` of the Segal map and the map that the map of pointed sets with `1 ↦ 1`
and `2 ↦ 1` induces.  The first of them is an equivalence, so that the span multiplies objects up
to equivalence.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
noncomputable def tensor : WalkingSpan ⥤ (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  span (Pi.lift fun i : Fin 2 ↦ C.diagram.map (SegalGamma.segalMorphism 2 i))
    (C.diagram.map (SegalGamma.foldMorphism 2))

/-- The choices of a monoidal unit of a symmetric monoidal `(∞, m + 1)`-category `C`: the objects of
the contractible higher category `C⟨0⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.23 -/
abbrev UnitPoint : Type u :=
  ((C.diagram.obj (0 : ℕ)).obj (op (zeroIndex m))) _⦋0⦌

/-- The distinguished object of `C⟨k⟩` that a choice `e` of a monoidal unit gives: the image of `e`
under the map that the only map of pointed sets from `⟨0⟩` to `⟨k⟩` induces.  It is given at every
multi-index `l`, by the degenerate simplices.  For `k = 1` it is the unit object of `C`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.23 -/
def unit (e : C.UnitPoint) (k : SegalGamma) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    ((C.diagram.obj k).obj l) _⦋0⦌ :=
  ((C.diagram.map (SegalGamma.unitHom k)).app l).app _
    (((C.diagram.obj (0 : ℕ)).map (toZero l.unop).op).app _ e)

end MonoidalHigherCategory

end Published3
