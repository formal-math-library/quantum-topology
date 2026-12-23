import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous


noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

universe u

namespace Khovanov

abbrev GroundRing : Type := MvPolynomial Unit ℤ

namespace GroundRing

def c : GroundRing := MvPolynomial.X ()

def grading : ℤ → Submodule ℤ GroundRing :=
  MvPolynomial.weightedHomogeneousSubmodule ℤ fun _ : Unit => (2 : ℤ)

instance gradedAlgebra : GradedAlgebra grading :=
  MvPolynomial.weightedGradedAlgebra ℤ _

def bigrading (p : ℤ × ℤ) : Submodule ℤ GroundRing :=
  if p.1 = 0 then grading p.2 else ⊥

end GroundRing

structure GradedModule : Type (u + 1) where
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module GroundRing carrier]
  grading : ℤ → Submodule ℤ carrier
  isInternal : DirectSum.IsInternal grading
  [gradedSMul : SetLike.GradedSMul GroundRing.grading grading]

attribute [instance] GradedModule.isAddCommGroup GradedModule.isModule GradedModule.gradedSMul

namespace GradedModule

@[ext] structure HomOfDegree (M N : GradedModule.{u}) (i : ℤ) where
  toLinearMap : M.carrier →ₗ[GroundRing] N.carrier
  map_mem : ∀ ⦃j : ℤ⦄ ⦃x : M.carrier⦄, x ∈ M.grading j → toLinearMap x ∈ N.grading (i + j)

instance HomOfDegree.addCommGroup (M N : GradedModule.{u}) (i : ℤ) :
    AddCommGroup (HomOfDegree M N i) where
  zero := ⟨0, fun _ _ _ => zero_mem _⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap, fun _ _ hx => add_mem (f.map_mem hx) (g.map_mem hx)⟩
  neg f := ⟨-f.toLinearMap, fun _ _ hx => neg_mem (f.map_mem hx)⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap, fun _ _ hx => sub_mem (f.map_mem hx) (g.map_mem hx)⟩
  nsmul n f := ⟨n • f.toLinearMap, fun _ _ hx => nsmul_mem (f.map_mem hx) n⟩
  zsmul n f := ⟨n • f.toLinearMap, fun _ _ hx => zsmul_mem (f.map_mem hx) n⟩
  add_assoc f g h := HomOfDegree.ext (add_assoc f.toLinearMap g.toLinearMap h.toLinearMap)
  zero_add f := HomOfDegree.ext (zero_add f.toLinearMap)
  add_zero f := HomOfDegree.ext (add_zero f.toLinearMap)
  add_comm f g := HomOfDegree.ext (add_comm f.toLinearMap g.toLinearMap)
  neg_add_cancel f := HomOfDegree.ext (neg_add_cancel f.toLinearMap)
  sub_eq_add_neg f g := HomOfDegree.ext (sub_eq_add_neg f.toLinearMap g.toLinearMap)
  nsmul_zero f := HomOfDegree.ext (zero_smul ℕ f.toLinearMap)
  nsmul_succ n f := HomOfDegree.ext (succ_nsmul f.toLinearMap n)
  zsmul_zero' f := HomOfDegree.ext (zero_smul ℤ f.toLinearMap)
  zsmul_succ' n f := HomOfDegree.ext (SubNegMonoid.zsmul_succ' n f.toLinearMap)
  zsmul_neg' n f := HomOfDegree.ext (SubNegMonoid.zsmul_neg' n f.toLinearMap)

instance category : Category GradedModule.{u} where
  Hom M N := HomOfDegree M N 0
  id M := ⟨LinearMap.id, fun j x hx => by rw [zero_add]; exact hx⟩
  comp f g := ⟨(HomOfDegree.toLinearMap g).comp (HomOfDegree.toLinearMap f), fun j x hx => by
    have h := HomOfDegree.map_mem g (HomOfDegree.map_mem f hx)
    rw [zero_add, zero_add] at h
    rw [zero_add]
    exact h⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance preadditive : Preadditive GradedModule.{u} where
  homGroup M N := HomOfDegree.addCommGroup M N 0
  add_comp _ _ _ f f' g := HomOfDegree.ext (LinearMap.comp_add (HomOfDegree.toLinearMap f)
    (HomOfDegree.toLinearMap f') (HomOfDegree.toLinearMap g))
  comp_add _ _ _ f g g' := HomOfDegree.ext (LinearMap.add_comp (HomOfDegree.toLinearMap f)
    (HomOfDegree.toLinearMap g') (HomOfDegree.toLinearMap g))

def shift (M : GradedModule.{u}) (n : ℤ) : GradedModule.{u} where
  carrier := M.carrier
  grading := fun j => M.grading (j + n)
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 <| by
    obtain ⟨a, b⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    exact ⟨a.comp (add_left_injective n), ((Equiv.addRight n).iSup_comp (g := M.grading)).trans b⟩
  gradedSMul := ⟨fun i j _ _ ha hx => by
    have h := M.gradedSMul.smul_mem ha (show _ ∈ M.grading (j + n) from hx)
    rw [vadd_eq_add, ← add_assoc] at h
    exact h⟩

def shiftFunctor (n : ℤ) : GradedModule.{u} ⥤ GradedModule.{u} where
  obj M := M.shift n
  map {M N} f :=
    let g : HomOfDegree M N 0 := f
    (⟨g.toLinearMap, fun j x hx => by
      have h : g.toLinearMap x ∈ N.grading (0 + (j + n)) := g.map_mem hx
      rw [zero_add] at h
      rw [zero_add]
      exact h⟩ : HomOfDegree (M.shift n) (N.shift n) 0)
  map_id _ := rfl
  map_comp _ _ := rfl

instance shiftFunctor_preservesZeroMorphisms (n : ℤ) : (shiftFunctor n).PreservesZeroMorphisms where
  map_zero _ _ := rfl

structure AllDegrees : Type (u + 1) where
  toGradedModule : GradedModule.{u}

@[ext] structure AllDegrees.Hom (M N : AllDegrees.{u}) where
  toLinearMap : M.toGradedModule.carrier →ₗ[GroundRing] N.toGradedModule.carrier
  exists_degree : ∃ i : ℤ, ∀ ⦃j : ℤ⦄ ⦃x : M.toGradedModule.carrier⦄,
    x ∈ M.toGradedModule.grading j → toLinearMap x ∈ N.toGradedModule.grading (i + j)

instance AllDegrees.category : Category AllDegrees.{u} where
  Hom := AllDegrees.Hom
  id M := ⟨LinearMap.id, 0, fun j x hx => by rw [zero_add]; exact hx⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, f.exists_degree.elim fun a ha =>
    g.exists_degree.elim fun b hb => ⟨b + a, fun j x hx => by rw [add_assoc]; exact hb (ha hx)⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def AllDegrees.ofHomOfDegree {M N : GradedModule.{u}} {i : ℤ} (f : HomOfDegree M N i) :
    AllDegrees.mk M ⟶ AllDegrees.mk N :=
  AllDegrees.Hom.mk f.toLinearMap ⟨i, f.map_mem⟩

def complexShiftFunctor (n : ℤ) :
    CochainComplex GradedModule.{u} ℤ ⥤ CochainComplex GradedModule.{u} ℤ :=
  (shiftFunctor n).mapHomologicalComplex _

variable (K : CochainComplex GradedModule.{u} ℤ)

def totalBigrading (p : ℤ × ℤ) : Submodule ℤ (⨁ i, (K.X i).carrier) :=
  ((K.X p.1).grading p.2).map (DirectSum.lof ℤ ℤ (fun i => (K.X i).carrier) p.1)

def totalDifferential : (⨁ i, (K.X i).carrier) →ₗ[GroundRing] ⨁ i, (K.X i).carrier :=
  DirectSum.toModule GroundRing ℤ _ fun i => (DirectSum.lof GroundRing ℤ (fun i => (K.X i).carrier)
    (i + 1)).comp (HomOfDegree.toLinearMap (K.d i (i + 1)))

end GradedModule

end Khovanov
