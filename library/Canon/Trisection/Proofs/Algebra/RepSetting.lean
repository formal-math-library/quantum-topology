/-
The representations of a semisimple Hopf algebra as a category for pair values.
-/
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Hopf.FDRep.LeftDual
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRibbon
import Canon.Lemmas.Hopf.FDRepGroupAlgebra

/-!
# The setting of pair values in representations

Values of three-manifolds with coloured loops are taken in an abelian rigid category whose simple
objects have scalar endomorphisms. The representations of a semisimple Hopf algebra over an
algebraically closed field are one, their additive structure being the given one.

## Main definitions and results

* `HandleCalculus.abelianFDRep`: the abelian structure, rigid by `Hopf.FDRep.rigidCategory`.
* `HandleCalculus.hasScalarEnd_fdRep_simple`, `HandleCalculus.finite_simpleClass_fdRep`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HandleCalculus

universe u

/-- The properties of an abelian category follow from an abelian structure with the given additive
one. -/
theorem isNormal_of_exists_abelian {C : Type*} [Category C] [P : Preadditive C]
    (h : ∃ a : Abelian C, a.toPreadditive = P) :
    IsNormalMonoCategory C ∧ IsNormalEpiCategory C ∧ HasFiniteProducts C ∧ HasKernels C ∧
      HasCokernels C := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

variable {k A : Type u} [Field k] [IsAlgClosed k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [IsSemisimpleRing A]

/-- The representations of a semisimple Hopf algebra as an abelian category, with the additive
structure that they have. -/
@[instance_reducible]
def abelianFDRep : Abelian (Hopf.FDRep k A) :=
  have h := isNormal_of_exists_abelian (isFusion_fdRep (k := k) (H := A)).abelian
  { (inferInstance : Preadditive (Hopf.FDRep k A)) with
    normalMonoOfMono := h.1.normalMonoOfMono
    normalEpiOfEpi := h.2.1.normalEpiOfEpi
    has_finite_products := h.2.2.1
    has_kernels := h.2.2.2.1
    has_cokernels := h.2.2.2.2 }

/-- The unit representation has only scalar endomorphisms. -/
theorem hasScalarEnd_fdRep_tensorUnit :
    Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A)) :=
  TensorCat.hasScalarEnd_other k (isFusion_fdRep (k := k) (H := A)).unit_end

omit [FiniteDimensional k A] [IsSemisimpleRing A] in
/-- A simple representation has only scalar endomorphisms. -/
theorem hasScalarEnd_fdRep_simple (s : Canon.SimpleClass (Hopf.FDRep k A)) :
    Canon.HasScalarEnd_o k s.rep :=
  TensorCat.hasScalarEnd_other k (Hopf.FDRep.isSimpleObject_of_simple s.rep)

/-- There are finitely many classes of simple representations. -/
theorem finite_simpleClass_fdRep : Finite (Canon.SimpleClass (Hopf.FDRep k A)) :=
  have := isFusion_fdRep (k := k) (H := A)
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k (Hopf.FDRep k A)
  Finite.of_equiv _ (TensorCat.otherSimpleClassEquiv).symm

/-- With these structures the representations form a fusion category of the kind used for values
of diagrams. -/
theorem isFusionCategory_fdRep :
    letI := abelianFDRep (k := k) (A := A)
    letI : RigidCategory (Hopf.FDRep k A) := Hopf.FDRep.rigidCategory
    Canon.IsFusionCategory k (Hopf.FDRep k A) :=
  letI := abelianFDRep (k := k) (A := A)
  letI : RigidCategory (Hopf.FDRep k A) := Hopf.FDRep.rigidCategory
  have := isFusion_fdRep (k := k) (H := A)
  TensorCat.IsFusion.toOtherFusionCategory k (Hopf.FDRep k A)

end HandleCalculus

end
