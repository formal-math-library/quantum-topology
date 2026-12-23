import Canon.Published2.SegalHomotopy
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.HoInvertible.Sanity

/-!
# Tests of the morphisms of the homotopy category of a Segal space

* Path components.  In a Segal space the path components of the mapping space from `x` to `y` are
  the morphisms from `x` to `y`, each once; the component of the identity arrow is the identity, and
  components compose through the composition witnesses.
* Arrows.  The class of an arrow is the component of the arrow with constant paths.  Degenerate
  arrows give identities, and a triangle composes the classes of its two short edges to the class of
  its long edge.  In the nerve of a category the class of the arrow `f` is the morphism `f`.
-/

namespace Published2.SegalHomotopy.Tests

universe v u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The morphism given by the path component of an arrow is the class of that arrow. -/
theorem classHom_mk {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    classHom (x := x) (y := y) (SSet.π₀.mk a) = hoCat.homMk a :=
  rfl

/-- The path component of the identity arrow gives the identity. -/
theorem classHom_idPoint (x : X.Obj) :
    classHom (x := x) (y := x) (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) =
      𝟙 (hoCat.mk x) := by
  refine Eq.trans ?_ (hoCat.homMk_idHom x)
  rw [idHom_eq_idPoint]
  rfl

section Segal

variable {S : NUpleSimplicialSpace.{u} 1} (h : IsSegalSpace S.zeroSlice)

include h

/-- In a Segal space every morphism from `x` to `y` is given by exactly one path component of the
mapping space. -/
theorem bijective_classHom (x y : S.Obj) :
    Function.Bijective (classHom (X := S) (x := x) (y := y)) := by
  refine ⟨fun u v huv => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective v
    exact hoCat.π₀_mk_eq_of_homMk_eq h huv
  · obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq h f
    exact ⟨SSet.π₀.mk a, rfl⟩

/-- In a Segal space the composite of the morphisms given by the path components `u` and `v` is the
morphism given by `w` exactly when `w` is a composite of `u` and `v`. -/
theorem classHom_comp_eq_iff {x y z : S.Obj}
    (u : SSet.π₀ (mapSpace S.zeroSlice (S.objZero x) (S.objZero y)))
    (v : SSet.π₀ (mapSpace S.zeroSlice (S.objZero y) (S.objZero z)))
    (w : SSet.π₀ (mapSpace S.zeroSlice (S.objZero x) (S.objZero z))) :
    classHom u ≫ classHom v = classHom w ↔ IsComposite S.zeroSlice u v w := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective w
  exact HoCatSanity.hoCat.homMk_comp_eq_iff_isComposite S h (x := x) (y := y) (z := z) a b c

end Segal

variable (Z : SimplicialObject SSet.{u})

/-- The class of an arrow is the class `hoClass` of the invertibility of arrows. -/
theorem edgeHom_eq_hoClass (f : (Z _⦋1⦌) _⦋0⦌) : edgeHom Z f = hoClass Z f :=
  rfl

/-- The class of an arrow is the morphism given by the path component of the arrow with constant
paths. -/
theorem edgeHom_eq_classHom (f : (Z _⦋1⦌) _⦋0⦌) :
    edgeHom Z f = classHom (X := ofSimplicial.obj Z) (SSet.π₀.mk (mapSpace.point Z f
      (ofSimplicial_objZero Z (edgeSource Z f)).symm (ofSimplicial_objZero Z (edgeTarget Z f)).symm)) :=
  rfl

/-- The class of the degenerate arrow on a point `x` is the identity of `x`, up to the
identification of the source and of the target of the degenerate arrow with `x`. -/
theorem edgeHom_σ_zero (x : (Z _⦋0⦌) _⦋0⦌) :
    edgeHom Z ((Z.σ 0).app (op ⦋0⦌) x) = eqToHom (congrArg hoCat.mk
      ((mapSpace.edgeSource_σ Z x).trans (mapSpace.edgeTarget_σ Z x).symm)) :=
  hoClass_σ_zero Z x

/-- The classes of the two short edges of a triangle compose to the class of its long edge, up to
the identifications of the end points of the edges with the vertices of the triangle. -/
theorem edgeHom_δ_two_comp_edgeHom_δ_zero (t : (Z _⦋2⦌) _⦋0⦌) :
    edgeHom Z ((Z.δ 2).app (op ⦋0⦌) t) ≫
        eqToHom (congrArg hoCat.mk ((edgeTarget_δ Z t 2).trans (edgeSource_δ Z t 0).symm)) ≫
          edgeHom Z ((Z.δ 0).app (op ⦋0⦌) t) =
      eqToHom (congrArg hoCat.mk ((edgeSource_δ Z t 2).trans (edgeSource_δ Z t 1).symm)) ≫
        edgeHom Z ((Z.δ 1).app (op ⦋0⦌) t) ≫
          eqToHom (congrArg hoCat.mk ((edgeTarget_δ Z t 1).trans (edgeTarget_δ Z t 0).symm)) :=
  hoClass_δ_two_comp_hoClass_δ_zero Z t

/-- In the nerve of a category `C`, the class of the arrow `f` is the morphism `f`. -/
theorem ofNerve_map_edgeHom {C : Type u} [Category.{v} C] {a b : C} (f : a ⟶ b) :
    ((hoCat.ofNerve C).map (edgeHom (nerve C ⋙ SimplicialObject.const _) (ComposableArrows.mk₁ f)) :
      a ⟶ b) = f := by
  refine (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
    (fun x y => nerveClassEquiv C x y) (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C) _).trans ?_
  refine Eq.trans (congrArg nerve.homEquiv (SSet.Edge.ext ?_)) (nerve.homEquiv_edgeMk f)
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

end Published2.SegalHomotopy.Tests
