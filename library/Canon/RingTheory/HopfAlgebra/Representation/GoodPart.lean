import Canon.RingTheory.HopfAlgebra.Representation
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Good representations, bad parts and trace components

A pivotal element `g` of a Hopf algebra `U` gives a quantum trace `f ↦ tr (ρ(g) ∘ f)` on
finite-dimensional representations.

## Main definitions

* `HopfAlgebra.FDRep.IsGood g X`: `X` is irreducible of nonzero quantum dimension.
* `HopfAlgebra.RepresentationSemiring.badPart g R`: the classes in `R` all of whose endomorphisms
  have quantum trace zero.
* `HopfAlgebra.FDRep.traceComponent`, `HopfAlgebra.FDRep.traceGoodPart`: the sum of the images of
  all maps into `X` from a given representation, or from the good representations with class in
  `R`, with the maps they induce.
-/

universe u v

open CategoryTheory

namespace HopfAlgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

namespace FDRep

/-- `X` is good: it is irreducible and its quantum dimension at `g` is not zero. -/
def IsGood (g : PivotalElement k U) (X : FDRep k U) : Prop :=
  (letI := Module.compHom X X.ρ.toRingHom; IsSimpleModule U X) ∧ quantumTrace g (𝟙 X) ≠ 0

end FDRep

namespace RepresentationSemiring

/-- The bad part `R_B` of a set `R` of classes of finite-dimensional representations of `U`: the
classes in `R` on whose representatives every endomorphism has quantum trace zero at `g`, that is,
`tr (ρ(g) ∘ f) = 0` for each `U`-linear `f : X ⟶ X`.

See more: standard textbooks
Convention: a ribbon Hopf algebra enters only through its quantum trace, whose `g` is `u v⁻¹` (`PivotalElement.ofRibbon`); any pivotal `g` is allowed, a generalisation that at that `g` is the ribbon notion. `R` may be any set of classes. -/
def badPart (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U)) :
    Set (Hopf.RepSemiring.Carrier k U) :=
  {x | x ∈ R ∧ ∀ X : FDRep k U, (FDRep.classOf X) = x →
    ∀ f : X ⟶ X, FDRep.quantumTrace g f = 0}

end RepresentationSemiring

namespace FDRep

/-- The sum of the images of all maps to `X` from members of the family `Z`. -/
def rangeSup {ι : Type*} (Z : ι → FDRep k U) (X : FDRep k U) : Submodule k X :=
  ⨆ p : Σ i, Z i ⟶ X, LinearMap.range p.2.toLinearMap

/-- `rangeSup Z X` as a representation. -/
def ofRangeSup {ι : Type*} (Z : ι → FDRep k U) (X : FDRep k U) : FDRep k U where
  carrier := rangeSup Z X
  ρ :=
    have h (a : U) : ∀ v ∈ rangeSup Z X, X.ρ a v ∈ rangeSup Z X := fun v hv =>
      Submodule.iSup_induction _ (motive := fun v => X.ρ a v ∈ rangeSup Z X) hv
        (fun p v hv => by
          obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
          exact Submodule.mem_iSup_of_mem p
            (LinearMap.mem_range.2 ⟨(Z p.1).ρ a w, LinearMap.congr_fun (p.2.comm a) w⟩))
        (by rw [map_zero]; exact zero_mem _) fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂
    { toFun a := (X.ρ a).restrict (h a)
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        simp only [map_one, LinearMap.coe_restrict_apply, Module.End.one_apply])
      map_mul' a b := LinearMap.ext fun v => Subtype.ext (by
        simp only [map_mul, LinearMap.coe_restrict_apply, Module.End.mul_apply])
      map_zero' := LinearMap.ext fun v => Subtype.ext (by
        simp only [map_zero, LinearMap.coe_restrict_apply, LinearMap.zero_apply,
          ZeroMemClass.coe_zero])
      map_add' a b := LinearMap.ext fun v => Subtype.ext (by
        simp only [map_add, LinearMap.coe_restrict_apply, LinearMap.add_apply, Submodule.coe_add])
      commutes' c := LinearMap.ext fun v => Subtype.ext (by
        simp only [AlgHom.commutes, LinearMap.coe_restrict_apply, Module.algebraMap_end_apply,
          SetLike.val_smul]) }

/-- The inclusion of `rangeSup Z X` in `X`. -/
def rangeSupι {ι : Type*} (Z : ι → FDRep k U) (X : FDRep k U) : ofRangeSup Z X ⟶ X :=
  Hom.mk (rangeSup Z X).subtype fun _ => rfl

/-- The restriction of `f : X ⟶ Y` to the sums of images. -/
def rangeSupMap {ι : Type*} (Z : ι → FDRep k U) {X Y : FDRep k U} (f : X ⟶ Y) :
    ofRangeSup Z X ⟶ ofRangeSup Z Y :=
  Hom.mk (f.toLinearMap.restrict fun v hv =>
      Submodule.iSup_induction _ (motive := fun v => f.toLinearMap v ∈ rangeSup Z Y) hv
        (fun p v hv => by
          obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
          exact Submodule.mem_iSup_of_mem ⟨p.1, p.2 ≫ f⟩ (LinearMap.mem_range.2 ⟨w, rfl⟩))
        (by rw [map_zero]; exact zero_mem _) fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
    fun a => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (f.comm a) v.1)

/-- The sum of the images of all maps `a ⟶ X`. -/
def traceComponent (a X : FDRep k U) : FDRep k U := ofRangeSup (fun _ : Unit => a) X

/-- The map of trace components induced by `f : X ⟶ Y`. -/
def traceComponentMap (a : FDRep k U) {X Y : FDRep k U} (f : X ⟶ Y) :
    traceComponent a X ⟶ traceComponent a Y :=
  rangeSupMap _ f

/-- The sum of the images in `X` of all good representations with class in `R`. -/
def traceGoodPart (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U))
    (X : FDRep k U) : FDRep k U :=
  ofRangeSup (fun Z : {Z : FDRep k U // Z.IsGood g ∧
    (FDRep.classOf Z) ∈ R} => Z.1) X

/-- The map of good parts induced by `f : X ⟶ Y`. -/
def traceGoodPartMap (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U))
    {X Y : FDRep k U} (f : X ⟶ Y) : traceGoodPart g R X ⟶ traceGoodPart g R Y :=
  rangeSupMap _ f

end FDRep

end HopfAlgebra
