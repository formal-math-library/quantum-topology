import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.Pointed
import Canon.TangleGeneral.Targets.Proofs.Adjunction

/-!
# Pointed maps into the restriction of a target

A diagram in `N` directions read in `N + 1` by forgetting the last one has the same pointed maps
into a target as into the truncation of the target at the last index zero.

## Main definitions

* `TangleGeneral.truncationBase C x`: the object of the truncation under an object of `C`.
* `TangleGeneral.pointedTranspose j C x`: the comparison of spaces of pointed maps.

## Main results

* `TangleGeneral.isWeakEquivalence_pointedTranspose`: it is a weak equivalence.
* `TangleGeneral.pointedTranspose_map`: it commutes with restriction along squares.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral

variable {N : ℕ} {C : NUpleSimplicialSpace.{u} (N + 1)}

/-- Appending a zero index is left adjoint to forgetting the last one, on opposite indices. -/
def appendInitAdjunction (N : ℕ) :
    (appendZeroFunctor N 1).op ⊣ (initFunctor N).op :=
  (CobordismLow.Slices.initAppendAdjunction N).op

variable (C) in
/-- The object of the truncation at the last index zero under an object of `C`. -/
def truncationBase (x : C.Obj) : ((NUpleSimplicialSpace.truncation N 1).obj C).Obj :=
  (C.map (toZero ((appendZeroFunctor N 1).obj (zeroIndex N))).op).app (op ⦋0⦌) x

/-- The transpose of a constant map is the constant map at the object of the truncation. -/
theorem transpose_ofNatTrans_constAt (A : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    (transpose (appendInitAdjunction N) A C).app _
        (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt ((initFunctor N).op ⋙ A) x)) =
      coherentNat.ofNatTrans (A.constAt (truncationBase C x)) := by
  have h : (coherentNat.reindex (appendZeroFunctor N 1).op ((initFunctor N).op ⋙ A) C).app _
      (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt ((initFunctor N).op ⋙ A) x)) =
        coherentNat.ofNatTrans (Functor.whiskerLeft (appendZeroFunctor N 1).op
          (NUpleSimplicialSpace.constAt ((initFunctor N).op ⋙ A) x)) := rfl
  refine (congrArg ((coherentNat.precomp
    (Functor.whiskerRight (appendInitAdjunction N).unit A) _).app _) h).trans ?_
  refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  ext m : 2
  refine (SSet.comp_const _ _).trans (congrArg SSet.const ?_)
  have e : (toZero ((appendZeroFunctor N 1).obj m.unop)).op =
      (toZero ((appendZeroFunctor N 1).obj (zeroIndex N))).op ≫
        ((appendZeroFunctor N 1).map (toZero m.unop)).op :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  exact (congrArg (fun a => (C.map a).app (op ⦋0⦌) x) e).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp _ _) (op ⦋0⦌)) x)

variable {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)

/-- The map of sources read in one more direction. -/
abbrev extendHom : ((initFunctor N).op ⋙ A₀) ⟶ ((initFunctor N).op ⋙ A) :=
  Functor.whiskerLeft (initFunctor N).op j

variable (C) in
/-- Pointed maps out of sources read in one more direction, as pointed maps into the truncation
of the target. -/
def pointedTranspose (x : C.Obj) :
    pointedMapSpace (extendHom j) C x ⟶
      pointedMapSpace j ((NUpleSimplicialSpace.truncation N 1).obj C) (truncationBase C x) :=
  hoPullback.map (transpose (appendInitAdjunction N) A C) (𝟙 Δ[0])
    (transpose (appendInitAdjunction N) A₀ C)
    (precomp_transpose (appendInitAdjunction N) j C)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const
      (transpose_ofNatTrans_constAt A₀ x)).trans (Category.id_comp _).symm))

/-- **Pointed maps out of sources read in one more direction are the pointed maps into the
truncation**, for targets whose levels are Kan complexes. -/
theorem isWeakEquivalence_pointedTranspose (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    IsWeakEquivalence (pointedTranspose C j x) := by
  have hD : ∀ d, SSet.KanComplex (((appendZeroFunctor N 1).op ⋙ C).obj d) :=
    fun d => hC _
  have := Bridge.kanComplex_coherentNat ((initFunctor N).op ⋙ A) hC
  have := Bridge.kanComplex_coherentNat ((initFunctor N).op ⋙ A₀) hC
  have := Bridge.kanComplex_coherentNat A hD
  have := Bridge.kanComplex_coherentNat A₀ hD
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_transpose _ A C) (isWeakEquivalence_id _)
    (isWeakEquivalence_transpose _ A₀ C) _ _

/-- The comparison commutes with restriction along squares: restricting along a square read in one
more direction and transposing is transposing and restricting along the square. -/
theorem pointedTranspose_map {B₀ B : NUpleSimplicialSpace.{u} N} {i : B₀ ⟶ B}
    (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j) (x : C.Obj) :
    pointedMapSpace.map (extendHom f₀) (extendHom f)
          (by rw [← Functor.whiskerLeft_comp, w, Functor.whiskerLeft_comp]) C x ≫
        pointedTranspose C i x =
      pointedTranspose C j x ≫ pointedMapSpace.map f₀ f w _ (truncationBase C x) := by
  unfold pointedTranspose pointedMapSpace.map
  refine (hoPullback.map_comp ..).trans (Eq.trans ?_ (hoPullback.map_comp ..).symm)
  congr 1
  · exact precomp_transpose _ f C
  · exact precomp_transpose _ f₀ C

end TangleGeneral
