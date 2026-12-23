/-
The units of the adjunctions of points are valid pointings.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Transport
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.UnitPointing
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.VectPoint

/-!
# Valid copoints

In a frame a point is left adjoint to the opposite of the labelled point followed back along the
equivalence of the frame, with a unit which is a valid pointing: the free unit after the class of
the point of the vector spaces. Carried along an invertible 1-morphism out of the unit it is a
valid unit pointing of the copoint.

* `BraidedDualizability.RigidField.copointHom`: the right adjoint in a frame.
* `BraidedDualizability.RigidField.exists_isValid_copoint`: its valid unit pointing.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x z : B}
  {p : labelObj P C₀ (vectObj P C₀) ⟶ x} {w : labelObj P C₀ (vectObj P C₀) ⟶ z}

/-- The copoint of a frame: back along its equivalence, then the opposite of the point. -/
abbrev copointHom (b : PointFrame P C₀ R p) : x ⟶ labelObj P C₀ (vectObj P C₀) :=
  b.equiv.inv ≫ labelHom P C₀ (mopLabel P C₀ (pointLabel P C₀ b.obj))

/-- In a frame the point has its copoint as right adjoint, with valid unit. -/
theorem exists_isValid_unit (hA : FreeAdjoints P C₀) (hR : CarrierClosed P C₀ R)
    (b : PointFrame P C₀ R p) : ∃ adj : p ⊣ copointHom b, IsValid P C₀ R adj.unit := by
  let T := (oneLabels P).transportData C₀
  obtain ⟨adjP, hγ⟩ := hA.out (pointLabel P C₀ b.obj)
  obtain ⟨φ, hφ⟩ := exists_pointLabel_vect_iso P C₀
  have hγ' : HasRightGenerator P adjP.unit := hasRightGenerator_forgetMap_iff.1
    (hasRightGenerator_forget_unit (isEquivalence_right_point b.obj.val.1) hγ)
  let eAdj : b.equiv.hom ⊣ b.equiv.inv :=
    ⟨b.equiv.unit.hom, b.equiv.counit.hom, b.equiv.left_triangle_hom, b.equiv.right_triangle_hom⟩
  let adj : p ⊣ copointHom b :=
    ((T.mapAdjunction (a := vectObj P C₀) (b := b.obj) adjP).comp eAdj).ofIsoLeft b.iso
  let b₀ : PointFrame P C₀ R (𝟙 (labelObj P C₀ (vectObj P C₀))) :=
    { obj := vectObj P C₀
      mem := R.obj_vect
      equiv := Bicategory.Equivalence.id _
      iso := (ρ_ _) ≪≫ (T.map _ _).mapIso φ ≪≫ T.mapId (vectObj P C₀) }
  refine ⟨adj, b₀, ⟨{
    one := pointLabel P C₀ b.obj ≫ mopLabel P C₀ (pointLabel P C₀ b.obj)
    mem := (hR.point _ b.mem).comp (hR.opposite R.obj_vect (hR.point _ b.mem) rfl)
    gen := φ.hom ≫ adjP.unit
    hasRightGenerator := hφ.comp hγ'
    iso := ρ_ _ ≪≫ T.mapComp _ _ ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫
        whiskerRightIso b.equiv.unit _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso b.iso _
    eq := ?_ }⟩⟩
  simp [b₀, adj, eAdj, T, labelCell, Adjunction.ofIsoLeft, bicategoricalComp, Equivalence.id,
    TransportData.mapAdjunction]

/-- **Valid copoints.** In a frame of a point `p`, an invertible point `w` has a valid unit
pointing of the copoint followed by `w`. -/
theorem exists_isValid_copoint (hA : FreeAdjoints P C₀) (hR : CarrierClosed P C₀ R)
    (b : PointFrame P C₀ R p) (hw : IsInvertible w) :
    ∃ π : w ⟶ p ≫ copointHom b ≫ w, IsValid P C₀ R π ∧ IsUnitPointing π := by
  obtain ⟨adj, hv⟩ := exists_isValid_unit hA hR b
  obtain ⟨e, rfl⟩ := isInvertible_iff_exists_equivalence.1 hw
  refine ⟨(λ_ _).inv ≫ adj.unit ▷ e.hom ≫ (α_ p (copointHom b) e.hom).hom, ?_, ?_⟩
  · simpa using (hv.postcompose e (λ_ e.hom)).comp_iso (α_ p (copointHom b) e.hom)
  · have hu : IsUnitPointing adj.unit := by
      refine ⟨p, adj, ?_⟩
      have h : adj.homEquiv₂.symm adj.unit = (λ_ p).hom := by
        simp only [Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk]
        calc _ = leftZigzag adj.unit adj.counit ≫ (ρ_ p).hom := by
              simp only [leftZigzag]; bicategory
          _ = _ := by rw [adj.left_triangle]; simp
      rw [h]
      infer_instance
    exact hu.comp (IsUnitPointing.of_isInvertible (q := 𝟙 _) (π := (λ_ e.hom).inv)
      (isInvertible_iff_exists_equivalence.2 ⟨e, rfl⟩))

end BraidedDualizability.RigidField

end
