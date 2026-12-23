import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Pointed.Proofs.PairFibres

/-!
# Maps constant at an object on a base

For a base `g : A₀ ⟶ A` of a diagram the maps out of `A` which are constant at an object `x` on
the base form the strict fibre of restriction to the base over `x`.  Maps of diagrams under maps
of the bases restrict these fibres to each other.  Maps out of copies of a diagram indexed by a
simplicial set, constant on the copies of the base, are families of such maps.

## Main definitions

* `TangleGeneral.DimensionOne.constFibre`: the maps constant at an object on the base.
* `TangleGeneral.DimensionOne.constFibreMap`: their restrictions.
* `TangleGeneral.DimensionOne.constFamiliesIso`: such maps out of products are families of them.
* `TangleGeneral.DimensionOne.boundaryFamilies`: restriction to a family of them.

## Main results

* `TangleGeneral.DimensionOne.constPoint_precomp`: the restriction of a constant map is constant.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open Canon (mapSpace)
open HigherCat (NUpleSimplicialSpace coherentNat)
open TangleGeneral.Local (Diagram tensorFst tensorMapIso precomp_tensorMapIso
  precomp_tensorFst_tensorMapIso)
open TangleGeneral.Pointed (constPoint)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {N : ℕ} {A₀ A₁ A R Q₀ Q : Diagram N} {C : NUpleSimplicialSpace.{0} N} {S : SSet.{0}}

/-- The restriction of the constant map is constant. -/
@[reassoc]
theorem constPoint_precomp (f : A₁ ⟶ A) (x : C.Obj) :
    constPoint A C x ≫ mapSpace.precomp f (Canon.InjectiveReplacement.obj C) =
      constPoint A₁ C x := by
  change SSet.const _ ≫ _ = SSet.const _
  rw [SSet.const_comp]
  refine congrArg SSet.const ?_
  have h := congrArg ((HigherCat.Bridge.coherentNatIso A₁ C).hom.app (op ⦋0⦌))
    ((coherentNat.precomp_ofNatTrans f (NUpleSimplicialSpace.constAt A x)).trans
      (congrArg coherentNat.ofNatTrans (NUpleSimplicialSpace.comp_constAt f x)))
  rw [HigherCat.Bridge.precomp_eq] at h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (show
    (HigherCat.Bridge.coherentNatIso A C).hom ≫ mapSpace.precomp f _ =
      ((HigherCat.Bridge.coherentNatIso A C).hom ≫ mapSpace.precomp f _ ≫
        (HigherCat.Bridge.coherentNatIso A₁ C).inv) ≫
        (HigherCat.Bridge.coherentNatIso A₁ C).hom by simp) _) _).trans h

/-- The strict fibre over `x` of restriction to the base: the maps constant at `x` there. -/
abbrev constFibre (g : A₀ ⟶ A) (x : C.Obj) : SSet.{0} :=
  pullback (mapSpace.precomp g (Canon.InjectiveReplacement.obj C)) (constPoint A₀ C x)

/-- The map of a point of the strict fibre. -/
abbrev constFibreι (g : A₀ ⟶ A) (x : C.Obj) :
    constFibre g x ⟶ mapSpace A (Canon.InjectiveReplacement.obj C) :=
  pullback.fst _ _

/-- The restriction of maps constant at `x` on the base along a map under the bases. -/
def constFibreMap {g : A₀ ⟶ A} {g' : Q₀ ⟶ Q} (a : Q₀ ⟶ A₀) (f : Q ⟶ A) (w : g' ≫ f = a ≫ g)
    (x : C.Obj) : constFibre g x ⟶ constFibre g' x :=
  pullback.lift (constFibreι g x ≫ mapSpace.precomp f _) (pullback.snd _ _) (by
    rw [Category.assoc, ← Canon.mapSpace.precomp_comp, w, Canon.mapSpace.precomp_comp,
      pullback.condition_assoc, constPoint_precomp])

/-- The map of a restriction is the restricted map. -/
@[reassoc (attr := simp)]
theorem constFibreMap_ι {g : A₀ ⟶ A} {g' : Q₀ ⟶ Q} (a : Q₀ ⟶ A₀) (f : Q ⟶ A)
    (w : g' ≫ f = a ≫ g) (x : C.Obj) :
    constFibreMap a f w x ≫ constFibreι g' x = constFibreι g x ≫ mapSpace.precomp f _ :=
  pullback.lift_fst _ _ _

/-- Maps constant at `x` on the base are maps. -/
instance (g : A₀ ⟶ A) (x : C.Obj) : Mono (constFibreι g x) :=
  have : Mono (constPoint A₀ C x) :=
    ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  inferInstanceAs (Mono (pullback.fst _ _))

variable (S) in
/-- The constant map out of a product is the constant family of constant maps. -/
theorem constPoint_tensorMapIso (A : Diagram N) (x : C.Obj) :
    constPoint (A ⋙ tensorRight S) C x ≫ (tensorMapIso A _ S).hom =
      curry (snd S Δ[0]) ≫ (ihom S).map (constPoint A C x) := by
  rw [← constPoint_precomp (tensorFst A S) x, Category.assoc, precomp_tensorFst_tensorMapIso,
    Local.comp_curry_snd]

variable (S) in
/-- **Maps out of a product constant at `x` on the base are families of such maps.** -/
def constFamiliesIso (g : A₀ ⟶ A) (x : C.Obj) :
    constFibre (Functor.whiskerRight g (tensorRight S)) x ≅ (ihom S).obj (constFibre g x) :=
  IsPullback.isoIsPullback _ _
    (IsPullback.of_iso (IsPullback.of_hasPullback _ _) (Iso.refl _) (tensorMapIso A _ S)
      (Local.powerPointIso S) (tensorMapIso A₀ _ S) (Category.id_comp _).symm
      (Category.id_comp _).symm (precomp_tensorMapIso g _ S) (constPoint_tensorMapIso S A₀ x))
    ((IsPullback.of_hasPullback _ _).map (ihom S))

/-- The members of a family constant at `x` on the base. -/
@[reassoc (attr := simp)]
theorem constFamiliesIso_hom_ι (g : A₀ ⟶ A) (x : C.Obj) :
    (constFamiliesIso S g x).hom ≫ (ihom S).map (constFibreι g x) =
      constFibreι _ x ≫ (tensorMapIso A _ S).hom := by
  simp [constFamiliesIso]

variable {g : A₀ ⟶ R} {j : Q₀ ⟶ Q} (h : Q₀ ⋙ tensorRight S ⟶ A₀) (v : Q ⋙ tensorRight S ⟶ R)
  (w : Functor.whiskerRight j (tensorRight S) ≫ v = h ≫ g) (x : C.Obj)

/-- The family of boundary values of a map constant at `x` on the base. -/
def boundaryFamilies : constFibre g x ⟶ (ihom S).obj (constFibre j x) :=
  constFibreMap h v w x ≫ (constFamiliesIso S j x).hom

/-- The boundary values are restriction along the attaching map. -/
@[reassoc (attr := simp)]
theorem boundaryFamilies_ι :
    boundaryFamilies h v w x ≫ (ihom S).map (constFibreι j x) =
      constFibreι g x ≫ mapSpace.precomp v _ ≫ (tensorMapIso Q _ S).hom := by
  simp [boundaryFamilies]

end TangleGeneral.DimensionOne
