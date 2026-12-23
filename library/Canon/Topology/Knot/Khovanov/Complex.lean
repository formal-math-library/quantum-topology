import Canon.Topology.Knot.Khovanov.Cube
import Canon.Topology.Knot.Khovanov.Frobenius
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Shift


noncomputable section

open CategoryTheory Limits Set
open scoped TensorProduct

namespace Khovanov

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def splitAlong (f : κ → ι) (σ : ι → κ) : (⨂[GroundRing] _ : ι, DualNumber GroundRing) →ₗ[GroundRing]
    ⨂[GroundRing] _ : κ, DualNumber GroundRing :=
  PiTensorProduct.mul (∑ k with σ (f k) ≠ k,
      TensorProduct.lift ((PiTensorProduct.mul (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing)).compl₁₂
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          (σ (f k))).toLinearMap
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          k).toLinearMap) (deformedComul GroundRing GroundRing.c 1)) ∘ₗ mulAlong GroundRing σ

def IsDeformedSaddleAlong (r : ι → κ → Prop)
    (g : (⨂[GroundRing] _ : ι, DualNumber GroundRing) →ₗ[GroundRing]
      ⨂[GroundRing] _ : κ, DualNumber GroundRing) : Prop :=
  (∃ f : ι → κ, (∀ i, r i (f i)) ∧ Function.Surjective f ∧ Fintype.card ι = Fintype.card κ + 1 ∧
    g = mulAlong GroundRing f) ∨
  ∃ (p : κ → ι) (s : ι → κ), (∀ k, r (p k) k) ∧ Function.LeftInverse p s ∧
    Fintype.card κ = Fintype.card ι + 1 ∧ g = splitAlong p s

def GradedModule.toModuleCat : GradedModule.{0} ⥤ ModuleCat.{0} GroundRing where
  obj M := ModuleCat.of GroundRing M.carrier
  map f := ModuleCat.ofHom (GradedModule.HomOfDegree.toLinearMap f)
  map_id _ := rfl
  map_comp _ _ := rfl

def signTwistCube {I : Type*} [DecidableEq I] {B : Type*} [Category B] [Preadditive B] (V : CommCube I B)
    (s : Finset I → I → ℤ) (hs : ∀ L a b, a ∉ L → b ∉ L → a ≠ b →
      s L a * s (insert a L) b + s L b * s (insert b L) a = 0) : SkewCube I B where
  obj := V.obj
  map L a _ := s L a • V.structureMap L a
  anticomm L a b ha hb hab hba := by
    have key : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂) (f : L ⟶ L₁) (g : L ⟶ L₂),
        V.map f ≫ eqToHom (congrArg V.obj h) = V.map g := by
      intro _ _ h f g; subst h; rw [Subsingleton.elim f g, eqToHom_refl, Category.comp_id]
    have hV : V.structureMap L b ≫ V.structureMap _ a ≫ eqToHom (congrArg V.obj
        (Finset.insert_comm a b L)) = V.structureMap L a ≫ V.structureMap _ b := by
      simp only [CommCube.structureMap, ← Functor.map_comp, ← Category.assoc]
      exact key _ _ (Finset.insert_comm a b L) _ _
    have hne : a ≠ b := fun h => hab (h ▸ Finset.mem_insert_self a L)
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    rw [hV, ← add_smul, mul_comm (s (insert a L) b), mul_comm (s (insert b L) a),
      hs L a b ha hb hne, zero_smul]

namespace PlaneDiagram

variable (D : PlaneDiagram)

def crossingOrderSign (L : Finset D.crossingFinset) (a : D.crossingFinset) : ℤ :=
  (-1) ^ (L.filter fun b => toLex a.1 < toLex b.1).card

structure CubeOfResolutions where
  resolutions : D.ResolutionCube
  toCommCube : CommCube D.crossingFinset GradedModule.{0}
  vertexEquiv : ∀ L : Finset D.crossingFinset, (toCommCube.obj L).carrier ≃ₗ[GroundRing]
    ⨂[GroundRing] _ : ConnectedComponents (resolutions.res fun x => decide (x ∈ L)),
      DualNumber GroundRing
  mem_grading : ∀ L (w : ConnectedComponents (resolutions.res fun x => decide (x ∈ L)) →
      DualNumber GroundRing) (d : _ → ℤ), (∀ k, w k ∈ frobeniusGrading (d k)) →
    (vertexEquiv L).symm (⨂ₜ[GroundRing] k, w k) ∈ (toCommCube.obj L).grading (∑ k, d k + L.card)
  isSaddle : ∀ L a, a ∉ L → open scoped Classical in
    IsDeformedSaddleAlong (ComponentsMeetOff (resolutions.disc a.1))
      ((vertexEquiv (insert a L)).toLinearMap ∘ₗ
        GradedModule.HomOfDegree.toLinearMap (toCommCube.structureMap L a) ∘ₗ
          (vertexEquiv L).symm.toLinearMap)

namespace CubeOfResolutions

variable {D} (Q : D.CubeOfResolutions)

def signedCube : SkewCube D.crossingFinset (ModuleCat.{0} GroundRing) :=
  signTwistCube (Q.toCommCube ⋙ GradedModule.toModuleCat) D.crossingOrderSign fun L a b ha hb hab => by
    simp only [crossingOrderSign, Finset.filter_insert]
    rcases lt_trichotomy (toLex a.1) (toLex b.1) with h | h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h, Finset.card_insert_of_notMem
      (fun h' => hb (Finset.mem_filter.1 h').1)]; ring
    · exact absurd (Subtype.ext (toLex.injective h)) hab
    · rw [if_pos h, if_neg (not_lt.2 h.le), Finset.card_insert_of_notMem
      (fun h' => ha (Finset.mem_filter.1 h').1)]; ring

def signedCubeComplex : CochainComplex (ModuleCat.{0} GroundRing) ℤ := Q.signedCube.complex

def chainGrading (n j : ℤ) : Submodule ℤ (Q.signedCubeComplex.X n) :=
  ⨆ L : {L : Finset D.crossingFinset // (L.card : ℤ) = n}, ((Q.toCommCube.obj L.1).grading j).map
    (biproduct.ι (fun L : {L : Finset D.crossingFinset // (L.card : ℤ) = n} => Q.signedCube.obj L.1)
      L).hom.toAddMonoidHom.toIntLinearMap

def shiftedCubeComplex : CochainComplex (ModuleCat.{0} GroundRing) ℤ :=
  (CochainComplex.shiftFunctor (ModuleCat.{0} GroundRing) D.numNeg).obj Q.signedCubeComplex

def shiftedGrading (i j : ℤ) : Submodule ℤ (Q.shiftedCubeComplex.X i) :=
  Q.chainGrading (i + D.numNeg) (j + 2 * D.numNeg - D.numPos)

abbrev cohomology (i : ℤ) : Type :=
  LinearMap.ker (Q.shiftedCubeComplex.d i (i + 1)).hom ⧸
    (LinearMap.range (Q.shiftedCubeComplex.d (i - 1) i).hom).comap
      (LinearMap.ker (Q.shiftedCubeComplex.d i (i + 1)).hom).subtype

def cohomologyGrading (i j : ℤ) : Submodule ℤ (Q.cohomology i) :=
  ((Q.shiftedGrading i j).comap
      (LinearMap.ker (Q.shiftedCubeComplex.d i (i + 1)).hom).subtype.toAddMonoidHom.toIntLinearMap
    ).map (Submodule.mkQ _).toAddMonoidHom.toIntLinearMap

end CubeOfResolutions

end PlaneDiagram

end Khovanov
