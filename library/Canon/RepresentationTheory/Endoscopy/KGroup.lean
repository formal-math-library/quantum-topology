import Canon.AlgebraicGeometry.Group.Reductive.Simple
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover
import Canon.AlgebraicGeometry.Variety.Descent
import Canon.NumberTheory.Automorphic.LGroup.Pinning
import Canon.NumberTheory.Automorphic.LGroup
import Canon.NumberTheory.LocalField.Classification
import Canon.RepresentationTheory.Smooth.ParabolicLevi.Basic
import Mathlib.Algebra.DirectSum.Basic


noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Pointwise

namespace AlgebraicGroup

variable {F : Type u} [Field F] (Ω : Type u) [Field Ω] [Algebra F Ω]

def galoisEnd (τ : Ω ≃ₐ[F] Ω) :
    (CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω) ⟶
      (CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω) :=
  ConcreteCategory.ofHom (C := CommAlgCat.{u} F)
    (X := (CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))
    (Y := (CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))
    { (τ : Ω →+* Ω) with commutes' := τ.commutes }

def galoisAction (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    (Ω ≃ₐ[F] Ω) →* MulAut (G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) where
  toFun τ :=
    { toFun := (G.map (galoisEnd Ω τ)).hom
      invFun := (G.map (galoisEnd Ω τ.symm)).hom
      left_inv x := by
        rw [← GrpCat.comp_apply, ← G.map_comp,
          show galoisEnd Ω τ ≫ galoisEnd Ω τ.symm = 𝟙 _ by ext; exact τ.symm_apply_apply _,
          G.map_id, GrpCat.id_apply]
      right_inv x := by
        rw [← GrpCat.comp_apply, ← G.map_comp,
          show galoisEnd Ω τ.symm ≫ galoisEnd Ω τ = 𝟙 _ by ext; exact τ.apply_symm_apply _,
          G.map_id, GrpCat.id_apply]
      map_mul' := map_mul _ }
  map_one' := by
    ext x
    change (G.map (galoisEnd Ω 1)).hom x = x
    rw [show galoisEnd Ω (1 : Ω ≃ₐ[F] Ω) = 𝟙 _ by ext; rfl, G.map_id, GrpCat.id_apply]
  map_mul' σ τ := by
    ext x
    change (G.map (galoisEnd Ω (σ * τ))).hom x = (G.map (galoisEnd Ω σ)).hom
      ((G.map (galoisEnd Ω τ)).hom x)
    rw [show galoisEnd Ω (σ * τ) = galoisEnd Ω τ ≫ galoisEnd Ω σ by ext; rfl, G.map_comp,
      GrpCat.comp_apply]

instance galoisMulDistribMulAction (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    MulDistribMulAction (Ω ≃ₐ[F] Ω)
      (G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) :=
  .compHom _ (galoisAction Ω G)

variable {Ω} in
def IsInnerTwist [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (ψ : AffineGroupScheme.restrictBase Ω H ≅ AffineGroupScheme.restrictBase Ω G) : Prop :=
  ∀ τ : Ω ≃ₐ[F] Ω, ∃ g : G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω)), ∀ y,
    (ψ.hom.app (.of Ω Ω)).hom ((H.map (galoisEnd Ω τ)).hom ((ψ.inv.app (.of Ω Ω)).hom
      ((G.map (galoisEnd Ω τ.symm)).hom y))) = g * y * g⁻¹

def cocycleMap {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} (f : G ⟶ H)
    (a : ContinuousCrossedHom (Ω ≃ₐ[F] Ω)
      (G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω)))) :
    ContinuousCrossedHom (Ω ≃ₐ[F] Ω)
      (H.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) where
  toFun τ := (f.app _).hom (a.toFun τ)
  map_mul' σ τ := by
    rw [a.map_mul', map_mul]
    exact congrArg _ (congrArg (fun φ => φ.hom (a.toFun τ)) (f.naturality (galoisEnd Ω σ)))
  isLocallyConstant' := a.isLocallyConstant'.comp _

def h1Map {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} (f : G ⟶ H) :
    NonAbelianH1 (Ω ≃ₐ[F] Ω) (G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) →
      NonAbelianH1 (Ω ≃ₐ[F] Ω)
        (H.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) :=
  Quotient.map (cocycleMap Ω f) fun _ b ⟨g, h⟩ => ⟨(f.app _).hom g, fun σ => by
    change (f.app _).hom (b.toFun σ) = _
    rw [h σ, map_mul, map_mul, map_inv]
    exact congrArg _ (congrArg (fun φ => φ.hom g) (f.naturality (galoisEnd Ω σ)))⟩

variable {Ω} in
def pointMap (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) (R : CommAlgCat.{u} Ω) :
    G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω)) →*
      G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj R) :=
  (G.map ((CommAlgCat.restrictScalarsAlgebraMap F Ω).map
    (CommAlgCat.ofHom (Algebra.ofId Ω R)))).hom

variable (F) [PerfectField F]

structure QuasiSplitDatum where
  Hopf : Type u
  [commRing : CommRing Hopf]
  [hopfAlgebra : HopfAlgebra F Hopf]
  κ : Type
  X : Type
  Y : Type
  [finite : Finite κ]
  [addCommGroupX : AddCommGroup X]
  [addCommGroupY : AddCommGroup Y]
  [finiteX : Module.Finite ℤ X]
  [finiteY : Module.Finite ℤ Y]
  split : HopfAlgebra.SplitReductiveGroup F Hopf κ X Y
  pinning : split.Pinning
  E : Type u
  [field : Field E]
  [algebra : Algebra F E]
  [finiteDimensional : FiniteDimensional F E]
  [isGalois : IsGalois F E]
  ρ : (E ≃ₐ[F] E) →* pinning.pinnedAut

attribute [instance] QuasiSplitDatum.commRing QuasiSplitDatum.hopfAlgebra QuasiSplitDatum.finite
  QuasiSplitDatum.addCommGroupX QuasiSplitDatum.addCommGroupY QuasiSplitDatum.finiteX
  QuasiSplitDatum.finiteY QuasiSplitDatum.field QuasiSplitDatum.algebra
  QuasiSplitDatum.finiteDimensional QuasiSplitDatum.isGalois

variable {F}

def IsQuasiSplit (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) : Prop :=
  ∃ D : QuasiSplitDatum F, Nonempty (G ≅ quasiSplitForm D.E D.pinning D.ρ (MonoidHom.id _))

end AlgebraicGroup
