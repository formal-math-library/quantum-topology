import Canon.Lemmas.CobordismProgram.HalfDualizable.Structure
import Canon.Lemmas.StandardForms.AnySize.AdjointEnds
import Canon.Lemmas.StandardForms.AnySize.HalfDualizableSmall
import Canon.StandardForms.AnySize.Proofs.DualizableFamily
import Canon.StandardForms.AnySize.Proofs.OnObjectsFamily

/-!
# Half dualizable objects along maps between targets of two universes

Natural families of maps from a 2-fold Segal space of one universe to one of another keep right
adjoints with fixed ends.  If they go between the values of symmetric monoidal complete 2-fold
Segal spaces and commute with `Γ`, they keep half dualizable objects.

## Main results

* `StandardForms.AnySize.IsRightAdjointHom.family`
* `StandardForms.AnySize.IsHalfDualizable.family`
* `StandardForms.AnySize.isHalfDualizable_liftGamma`: lifts of small targets.
-/

universe a b

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.AdmitsAdjoints
open BraidedDualizability.BrTensModel.Small BraidedDualizability.FFTEngine
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLurie (liftGamma)
open CobordismProgram (exists_related_evaluation_map isSymmetricMonoidal_truncationOne)

noncomputable section

namespace StandardForms.AnySize

section Adjoints

variable {X : NUpleSimplicialSpace.{a} 2} {Y : NUpleSimplicialSpace.{b} 2} (T : UTrans X Y)

/-- The images of the two ends of an arrow. -/
theorem obj_pairFamily (x y : ((truncation 1 1).obj X).Obj) (i : ULift.{a} (Fin 2)) :
    (truncFamily T).obj (pairFamily x y i) =
      pairFamily ((truncFamily T).obj x) ((truncFamily T).obj y) ⟨i.down⟩ := by
  obtain ⟨i⟩ := i
  revert i
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- Families keep right adjoints with fixed ends. -/
theorem IsRightAdjointArrow.family {x y : ((truncation 1 1).obj X).Obj}
    {f : (((truncation 1 1).obj X).homSpace x y).Obj}
    {g : (((truncation 1 1).obj X).homSpace y x).Obj} (h : IsRightAdjointArrow X f g) :
    IsRightAdjointArrow Y (((truncFamily T).homSpace rfl rfl).obj f)
      (((truncFamily T).homSpace rfl rfl).obj g) := by
  let z := pairFamily ((truncFamily T).obj x) ((truncFamily T).obj y)
  have h : IsAdjointPair (onObjects X fun p => ofTruncObj X (pairFamily x y p))
    (labelledArrow X (pairFamily x y) ⟨0⟩ ⟨1⟩ f) (labelledArrow X (pairFamily x y) ⟨1⟩ ⟨0⟩ g) := h
  have h' := isAdjointPair_families
    (onObjectsFamily T (fun i => ULift.up i.down) (y := fun p => ofTruncObj Y (z p)) fun i =>
      obj_ofTruncObj T (obj_pairFamily T x y i)) (commutes_onObjectsFamily T _ _) h
  have e := onObjectsFamily_labelledArrow T (fun i => ULift.up i.down) (x := pairFamily x y)
    (y := z) (obj_pairFamily T x y)
  exact (congrArg₂ (IsAdjointPair _) (e ⟨0⟩ ⟨1⟩ f) (e ⟨1⟩ ⟨0⟩ g)).mp h'

/-- **Right adjoints along families**: families keep right adjoints in the homotopy categories. -/
theorem IsRightAdjointHom.family {x y : hoCat ((truncation 1 1).obj X)} {f : x ⟶ y} {g : y ⟶ x}
    (h : IsRightAdjointHom X f g) :
    IsRightAdjointHom Y ((truncFamily T).hoFunctor.map f) ((truncFamily T).hoFunctor.map g) := by
  obtain ⟨l, r, rfl, rfl, h⟩ := h
  exact ⟨_, _, (eq_of_heq ((truncFamily T).hoFunctor_map_homMk rfl rfl l)).symm,
    (eq_of_heq ((truncFamily T).hoFunctor_map_homMk rfl rfl r)).symm, h.family T⟩

end Adjoints

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{a} 2}
  {C' : SegalGamma ⥤ NUpleSimplicialSpace.{b} 2} (T : ∀ k : SegalGamma, UTrans (C.obj k) (C'.obj k))
  (hT : ∀ {k l : SegalGamma} (f : k ⟶ l), (T k).Commutes (T l) (C.map f) (C'.map f))

include hT in
/-- **Half dualizable objects along families**: families between the values of symmetric monoidal
complete 2-fold Segal spaces which commute with `Γ` keep half dualizable objects. -/
theorem IsHalfDualizable.family {hC : IsSymmetricMonoidalComplete C}
    (hC' : IsSymmetricMonoidalComplete C') {x : (C.obj (1 : ℕ)).Obj} (hx : IsHalfDualizable hC x) :
    IsHalfDualizable hC' ((T (1 : ℕ)).obj x) := by
  obtain ⟨y, p, S, hS⟩ := hx
  have hA : IsSymmetricMonoidal (C ⋙ truncation 1 1) := isSymmetricMonoidal_truncationOne hC.1
  have hA' : IsSymmetricMonoidal (C' ⋙ truncation 1 1) := isSymmetricMonoidal_truncationOne hC'.1
  let F := (truncFamily (T (1 : ℕ))).hoFunctor
  let _ : MonoidalCategory (hoCat ((truncation 1 1).obj (C'.obj (1 : ℕ)))) := (hoSymmMonoidal hA').1
  let _ : SymmetricCategory (hoCat ((truncation 1 1).obj (C'.obj (1 : ℕ)))) :=
    (hoSymmMonoidal hA').2
  obtain ⟨b⟩ := @nonempty_braided_of_commute 0 0 (C ⋙ truncation 1 1) (C' ⋙ truncation 1 1)
    (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2 (hoSymmMonoidal_nonempty_comparisons hA)
    (fun k => hA.isEquivalence_hoSegalFunctor k) (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2
    (hoSymmMonoidal_nonempty_comparisons hA') (fun k => (truncFamily (T k)).hoFunctor)
    fun f => UTrans.Commutes.hoFunctor (S := truncFamily (T _)) (T := truncFamily (T _))
      fun K => hT f ((appendZeroFunctor 1 1).op.obj K)
  obtain ⟨y', p', h⟩ := @exists_related_evaluation_map _ _ (hoSymmMonoidal hA).1
    (hoSymmMonoidal hA).2 _ _ (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2 F b
    (fun f g => IsRightAdjointHom (C.obj (1 : ℕ)) f g)
    (fun f g => IsRightAdjointHom (C'.obj (1 : ℕ)) f g) (.family (T (1 : ℕ)))
    (isRightAdjointHom_conj_iso_of_complete hC') _ S.hom ⟨y, p, hS⟩
  have e : F.obj (hoCat.mk (toTruncObj x)) = hoCat.mk (toTruncObj ((T (1 : ℕ)).obj x)) :=
    congrArg hoCat.mk ((T (1 : ℕ)).natural _ _ x)
  exact Eq.subst (motive := fun z => ∃ (y : _) (p : ExactPairing z y) (S : z ≅ z),
    IsRightAdjointHom _ ((β_ z y).hom ≫ p.evaluation') (p.coevaluation' ≫ S.hom ▷ y)) e
      ⟨y', p', F.mapIso S, h⟩

/-- **Half dualizable objects of lifts**: the half dualizable objects of the lift of a small target
are the lifts of those of the target. -/
theorem isHalfDualizable_liftGamma {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hZ : IsSymmetricMonoidalComplete Z) (hZ' : IsSymmetricMonoidalComplete (liftGamma.{a} Z))
    (z : ((liftGamma.{a} Z).obj (1 : ℕ)).Obj) :
    IsHalfDualizable hZ' z ↔ CobordismProgram.IsHalfDualizable hZ z.down :=
  Iff.trans ⟨.family (downFamily Z) (fun _ _ _ _ => rfl) hZ,
    .family (upFamily Z) (fun _ _ _ _ => rfl) hZ'⟩ (isHalfDualizable_iff_small hZ z.down)

end StandardForms.AnySize
