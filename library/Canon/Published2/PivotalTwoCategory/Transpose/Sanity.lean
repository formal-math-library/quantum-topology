/-
Tests for bends and transposes in a pivotal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.ActionDeloopPivotal
import Canon.Lemmas.Bicategory.Semistrict.Word.Mate
import Canon.Published2.PivotalTwoCategory.Transpose

/-!
# Tests for bends and transposes in a pivotal 2-category

* The evaluation of an object is the chosen adjoint of its fold `I ⟶ A# ⊠ A`.
* Both bends are equivalences of categories, and the front 2-spherical trace is the planar trace of
  a bend.
* The transpose of a 1-morphism `f` is isomorphic to its left mate `#f`.
* In the pivotal 2-category of a group `Q` acting on a group `A` and on a monoid `K`, whose objects
  are the elements of `Q`, whose 1-morphisms from an object to itself are the elements of `A` and
  whose 2-morphisms are those of `K`, bending to the right acts on 2-morphisms, and bending to the
  left and transposing act on 1-morphisms.
-/

namespace Published2.PivotalTwoCategory.TransposeSanity

open CategoryTheory Bicategory SemistrictMonoidal

section Evaluation

variable {B : Type} [Bicategory.{0, 0} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- Property. The evaluation `A# ⊠ A ⟶ I` is the chosen adjoint of the fold `i_A : I ⟶ A# ⊠ A`. -/
theorem dual_coev (A : B) : P.dual (V.coev A) = evaluation V A :=
  V.dual_coev A

end Evaluation

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) (A X : B)

/-- Property. Bending to the right is an equivalence of categories. -/
theorem isEquivalence_bendRight : (bendRight V A X).IsEquivalence :=
  V.isEquivalence_bendDual A X

/-- Property. Bending to the left is an equivalence of categories. -/
theorem isEquivalence_bendLeft : (bendLeft V A X).IsEquivalence :=
  V.isEquivalence_bendLeft A X

/-- Link. The front 2-spherical trace of a 2-endomorphism is the right planar trace of its bend to
the left. -/
theorem frontTrace_eq {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace α = P.rightTrace ((bendLeft V A X).map α) :=
  rfl

variable {A X}

/-- Property. The transpose of a 1-morphism bent to the right is the 1-morphism bent to the left. -/
theorem nonempty_bendRight_transpose_iso (f : A ⟶ X) :
    Nonempty ((bendRight V (V.dualObj X) A).obj ((transpose V A X).functor.obj f) ≅
      (bendLeft V A X).obj f) :=
  haveI := isEquivalence_bendRight V (V.dualObj X) A
  ⟨(bendRight V (V.dualObj X) A).asEquivalence.counitIso.app ((bendLeft V A X).obj f)⟩

open Word Pivotal

private theorem nonempty_dualSnake_iso (A : B) :
    Nonempty ((((V.coevDualWord A).tensR [A]).append ((V.evDualWord A).tensL [A])).eval ≅
      (Word.nil (M := M) [A]).eval) := by
  have key (Y : B) (h : V.dualObj (V.dualObj A) = Y)
      (i : M.tensorUnit ⟶ M.tensorObj Y (V.dualObj A))
      (e : M.tensorObj (V.dualObj A) Y ⟶ M.tensorUnit) (hi : HEq i (V.coev (V.dualObj A)))
      (he : HEq e (V.ev (V.dualObj A))) :
      Nonempty ((((letter (M := M) (a := []) (c := [Y, V.dualObj A]) i).tensR [Y]).append
        ((letter (M := M) (a := [V.dualObj A, Y]) (c := []) e).tensL [Y])).eval ≅
          (Word.nil (M := M) [Y]).eval) := by
    subst h
    obtain rfl := eq_of_heq hi
    obtain rfl := eq_of_heq he
    exact ⟨(V.cuspDCell (V.dualObj A)).symm⟩
  exact key A (V.dualObj_dualObj A) _ _ (hom_comp_eqToHom_heq _ _) (eqToHom_comp_hom_heq _ _)

private theorem nonempty_bendRight_leftMate_iso (f : A ⟶ X) :
    Nonempty ((bendRight V (V.dualObj X) A).obj
        (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj f) ≅ (bendLeft V A X).obj f) := by
  obtain ⟨c⟩ := nonempty_dualSnake_iso V A
  let b : M.Word [V.dualObj X, A] [] := ((letter₁ f).tensL [V.dualObj X]).append (V.evDualWord X)
  have h₁ : (((V.leftMateWord f).tensR [A]).append (V.evDualWord A)).eval =
      (bendRight V (V.dualObj X) A).obj
        (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj f) :=
    (eval_append _ _).trans (eq_of_heq (comp_heq_comp rfl rfl rfl
      ((eval_tensR_heq (V.leftMateWord f) [A]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (V.eval_leftMateWord f))))
      (eval_letter (a := [V.dualObj A, A]) (c := []) (V.evDual A))))
  have h₂ : b.eval = (bendLeft V A X).obj f :=
    (eval_append _ _).trans (eq_of_heq (comp_heq_comp rfl rfl rfl
      ((eval_tensL_heq [V.dualObj X] (letter₁ f)).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (eval_letter (a := [A]) (c := [X]) f)))
      (eval_letter (a := [V.dualObj X, X]) (c := []) (V.evDual X))))
  exact ⟨eqToIso h₁.symm ≪≫ Cell.preIso ((V.coevDualWord A).tens [V.dualObj X] [A])
    (slideIso b (V.evDualWord A)).symm ≪≫ Cell.postIso (Cell.tensIso [V.dualObj X] [] c) b ≪≫
      eqToIso h₂⟩

/-- Link. The transpose of a 1-morphism `f : A ⟶ X` is isomorphic to its left mate
`#f = (e_{X#} ⊠ A#) ∘ (X# ⊠ f ⊠ A#) ∘ (X# ⊠ i_{A#})`. -/
theorem nonempty_transpose_iso_leftMate (f : A ⟶ X) :
    Nonempty ((transpose V A X).functor.obj f ≅
      leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj f) := by
  have := isEquivalence_bendRight V (V.dualObj X) A
  obtain ⟨a⟩ := nonempty_bendRight_transpose_iso V f
  obtain ⟨b⟩ := nonempty_bendRight_leftMate_iso V f
  exact ⟨(bendRight V (V.dualObj X) A).preimageIso (a ≪≫ b.symm)⟩

end General

section Example

open ActionDeloop

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q] (D : TensorData Q A K)
  {x y : Obj Q A K}

private theorem evaluation_elt (x : Obj Q A K) : Hom.elt (evaluation (onePivotal D) x) = 0 :=
  (comp_elt₁ _ _).trans (by rw [eqToHom_elt₁, zero_add]; rfl)

/-- Example. In the pivotal 2-category of a group `Q` acting on `K`, bending a 2-morphism to the
right along the object `y` acts on it by `y`. -/
theorem bendRight_map_elt {f g : x ⟶ (onePivotal D).dualObj y} (α : f ⟶ g) :
    Hom₂.elt ((bendRight (onePivotal D) x y).map α) = D.twist y.as (Hom₂.elt α) := by
  simp [bendRight, postcomp]

/-- Example. In the pivotal 2-category of a group `Q` acting on `A`, bending a 1-morphism into the
object `y` to the left acts on it by the inverse of `y`. -/
theorem bendLeft_obj_elt (f : x ⟶ y) :
    Hom.elt ((bendLeft (onePivotal D) x y).obj f) = D.act y.as⁻¹ (Hom.elt f) :=
  (comp_elt₁ _ _).trans (by rw [evaluation_elt, add_zero]; rfl)

/-- Example. In the pivotal 2-category of a group `Q` acting on `A`, the transpose of a 1-morphism
into the object `y` is its image under the inverse of `y`. -/
theorem transpose_obj_elt (f : x ⟶ y) :
    Hom.elt ((transpose (onePivotal D) x y).functor.obj f) = D.act y.as⁻¹ (Hom.elt f) := by
  obtain ⟨e⟩ := nonempty_bendRight_transpose_iso (onePivotal D) f
  have h := (comp_elt₁ _ _).symm.trans (elt₁_eq_of_hom₂ e.hom)
  rwa [bendLeft_obj_elt, evaluation_elt, add_zero] at h

end Example

end Published2.PivotalTwoCategory.TransposeSanity
