import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.TangleGeneral.Assembly.Proofs.Replacement
import Canon.TangleGeneral.Pointed.Proofs.Fibrewise
import Canon.TangleGeneral.Pointed.Proofs.PairFibres
import Canon.TangleGeneral.Slices.Proofs.RegularBase
import Canon.TangleGeneral.Slices.Proofs.Slice
import Canon.TangleGeneral.Targets.Proofs.Restriction
import Canon.TangleGeneral.Values.Proofs.Pointed.EndPlane
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Strict theories on the tangles without critical points of the last time

Maps out of a diagram read in one more direction are the maps into the truncation, also those
which are constant at an object on a base.  As products with the interval of the framed point are
levelwise equivalences, the maps out of the tangles without critical points of the last time which
are constant on the empty ones are therefore, up to a weak equivalence, the maps out of the
sliced tangles of one dimension less into the truncation with the same property.

## Main definitions

* `TangleGeneral.Slices.regularTheories`: the comparison.
* `TangleGeneral.Slices.regularFibre`: the comparison on the fibre over an object of the target.

## Main results

* `TangleGeneral.Slices.constPoint_eq_const`: the constant map at an object in the replacement.
* `TangleGeneral.Slices.isWeakEquivalence_regularTheories`, `isWeakEquivalence_regularFibre`:
  they are weak equivalences.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherTangle
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Slices

/-- The constant map at an object into the replacement is the one at its image. -/
theorem constPoint_eq_const {N : ℕ} (A : Local.Diagram N) (C : Local.Diagram N)
    (x : NUpleSimplicialSpace.Obj C) :
    Pointed.constPoint A C x = SSet.const (mapSpace.ofHom
      (NUpleSimplicialSpace.constAt A (imageObj (Canon.InjectiveReplacement.unit C) x))) :=
  congrArg SSet.const ((Values.coherentNatIso_hom_ofNatTrans _).trans
    (congrArg mapSpace.ofHom (constAt_comp (Canon.InjectiveReplacement.unit C) x)))

/-- The adjunction takes the constant map at an object to the constant map at the object of the
truncation. -/
theorem adjointIso_inv_ofHom_constAt {N : ℕ} (A : Local.Diagram N) (Z : Local.Diagram (N + 1))
    (z : NUpleSimplicialSpace.Obj Z) :
    (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A Z).inv.app (op ⦋0⦌)
        (mapSpace.ofHom (NUpleSimplicialSpace.constAt ((initFunctor N).op ⋙ A) z)) =
      mapSpace.ofHom (Y := (appendZeroFunctor N 1).op ⋙ Z)
        (NUpleSimplicialSpace.constAt A (truncationBase Z z)) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have e : (toZero ((appendZeroFunctor N 1).obj K.unop)).op =
      (toZero ((appendZeroFunctor N 1).obj (zeroIndex N))).op ≫
        ((appendZeroFunctor N 1).map (toZero K.unop)).op :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  refine Eq.trans ?_ ((SSet.comp_const _ _).symm.trans rfl)
  refine Eq.trans (SSet.comp_const _ _) (congrArg SSet.const ?_)
  exact (congrArg (fun a => (Z.map a).app (op ⦋0⦌) z) e).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp _ _) (op ⦋0⦌)) z)

variable {r e n : ℕ}

/-- The maps out of a diagram constant at an object on a base. -/
abbrev basedTheories {N : ℕ} {A₀ A : Local.Diagram N} (g : A₀ ⟶ A) (Z : Local.Diagram N)
    (z : NUpleSimplicialSpace.Obj Z) : SSet.{0} :=
  pullback (mapSpace.precomp g Z)
    (SSet.const (mapSpace.ofHom (NUpleSimplicialSpace.constAt A₀ z)) : Δ[0] ⟶ _)

/-- The adjunction commutes with restriction. -/
theorem adjointIso_inv_precomp_forget {N : ℕ} {X Y : Local.Diagram N} (α : X ⟶ Y)
    (Z : Local.Diagram (N + 1)) :
    (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) Y Z).inv ≫
        mapSpace.precomp α ((appendZeroFunctor N 1).op ⋙ Z) =
      mapSpace.precomp (Functor.whiskerLeft (initFunctor N).op α) Z ≫
        (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) X Z).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    ((appendInitAdjunction N).whiskerLeft SSet.{0}).homEquiv_naturality_left_symm _ φ

/-- The empty tangles with labels have no two simplices with the same intervals. -/
instance mono_emptyLabelled {P : Type} [TopologicalSpace P]
    (a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))) :
    Mono (Labels.emptyLabelled a) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (mono_iff_injective _).2 fun _ _ h =>
      (congrArg (fun σ : Labels.LabelledSimplex a _ _ => σ.I) h :)

variable (r) in
/-- **Theories on the tangles without critical points of the last time, read on sliced tangles in
the truncation.** -/
def regularTheories (Z : Local.Diagram (e + n + 1)) (z : NUpleSimplicialSpace.Obj Z) :
    basedTheories (containsBase_regularSub (r := r) (e := e) (n := n)).lift Z z ⟶
      basedTheories (Labels.emptyLabelled (labelPlane r e n))
        ((appendZeroFunctor (e + n) 1).op ⋙ Z) (truncationBase Z z) :=
  pullback.map _ _ _ _
    (mapSpace.precomp (toRegular r e n) Z ≫
      (mapSpace.adjointIso ((appendInitAdjunction (e + n)).whiskerLeft SSet.{0}) _ Z).inv)
    (𝟙 Δ[0])
    (mapSpace.precomp (timeIntervals e n) Z ≫
      (mapSpace.adjointIso ((appendInitAdjunction (e + n)).whiskerLeft SSet.{0}) _ Z).inv)
    (by
      rw [Category.assoc, adjointIso_inv_precomp_forget, ← Category.assoc, ← Category.assoc,
        ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, emptyLabelled_toRegular])
    (by
      rw [Category.id_comp, ← Category.assoc, SSet.const_comp, SSet.const_comp,
        Canon.mapSpace.precomp_ofHom, NUpleSimplicialSpace.comp_constAt,
        adjointIso_inv_ofHom_constAt])

/-- **The reading of theories is a weak equivalence** into injectively fibrant diagrams. -/
theorem isWeakEquivalence_regularTheories {Z : Local.Diagram (e + n + 1)}
    (hZ : Canon.IsInjectivelyFibrant Z) (z : NUpleSimplicialSpace.Obj Z) :
    Canon.IsWeakEquivalence (regularTheories r Z z) := by
  have hg : Mono (containsBase_regularSub (r := r) (e := e) (n := n)).lift :=
    mono_of_mono_fac (Local.Sub.lift_ι (Tang.empty r e (n + 1)) _ containsBase_regularSub.mem)
  have hZ' : Canon.IsInjectivelyFibrant ((appendZeroFunctor (e + n) 1).op ⋙ Z) :=
    Canon.IsInjectivelyFibrant.of_adjunction
    ((appendInitAdjunction (e + n)).whiskerLeft SSet.{0}) hZ
  have := Canon.mapSpace.fibration_precomp
    (containsBase_regularSub (r := r) (e := e) (n := n)).lift hZ
  have := Canon.mapSpace.fibration_precomp (Labels.emptyLabelled (labelPlane r e n)) hZ'
  have : SSet.KanComplex (mapSpace (HigherBord.IntN (e + (n + 1))) Z) :=
    Canon.mapSpace.kanComplex hZ
  have : SSet.KanComplex (mapSpace (HigherBord.IntN (e + n))
      ((appendZeroFunctor (e + n) 1).op ⋙ Z)) := Canon.mapSpace.kanComplex hZ'
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  let adj := (appendInitAdjunction (e + n)).whiskerLeft SSet.{0}
  have he : ∀ W, Canon.IsWeakEquivalence (mapSpace.adjointIso adj W Z).inv :=
    fun W ↦ Canon.IsWeakEquivalence.of_isIso _
  unfold regularTheories
  exact Canon.IsWeakEquivalence.pullback_map _ _
    ((Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRegular_app r e n K))
        hZ).comp (he _))
    (Canon.IsWeakEquivalence.of_isIso (𝟙 Δ[0]))
    ((Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_timeIntervals (e := e) (n := n) K)) hZ).comp
        (he _))

variable (r) in
/-- The comparison on the maps into the replacement of a diagram which are constant at an object
on the empty tangles. -/
def regularFibre (C : Local.Diagram (e + n + 1)) (x : NUpleSimplicialSpace.Obj C) :
    pullback (mapSpace.precomp (containsBase_regularSub (r := r) (e := e) (n := n)).lift
        (Canon.InjectiveReplacement.obj C))
      (Pointed.constPoint (HigherBord.IntN (e + (n + 1))) C x) ⟶
      basedTheories (Labels.emptyLabelled (labelPlane r e n))
        ((appendZeroFunctor (e + n) 1).op ⋙ Canon.InjectiveReplacement.obj C)
        (truncationBase (Canon.InjectiveReplacement.obj C)
          (imageObj (Canon.InjectiveReplacement.unit C) x)) :=
  (pullback.congrHom rfl (constPoint_eq_const _ C x)).hom ≫
    regularTheories r (Canon.InjectiveReplacement.obj C)
      (imageObj (Canon.InjectiveReplacement.unit C) x)

/-- **Theories at an object are theories on sliced tangles in the truncation.** -/
theorem isWeakEquivalence_regularFibre {C : Local.Diagram (e + n + 1)}
    (hC : ∀ K, SSet.KanComplex (C.obj K)) (x : NUpleSimplicialSpace.Obj C) :
    Canon.IsWeakEquivalence (regularFibre r C x) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_regularTheories
    (Canon.InjectiveReplacement.isInjectivelyFibrant hC) _)

end TangleGeneral.Slices
