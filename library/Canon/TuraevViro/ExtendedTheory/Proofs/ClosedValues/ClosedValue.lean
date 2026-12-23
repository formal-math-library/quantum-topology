/-
The closed values of an extended Turaev–Viro theory.
-/
import Canon.Lemmas.FurtherNotions.TuraevViro.RelativeTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.Lemmas.TuraevViro.EmptySurface
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.EmptySpace
import Canon.ReshetikhinTuraev.ExtendedTheory
import Canon.StateSum.ManifoldInvariant.Proofs.DrinfeldCenter
import Canon.TensorCat.PivotalTwist
import Canon.TuraevViro.ExtendedTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.ClosedValues.StateSumValue
import Canon.Lemmas.TuraevViro.SphereTriangulation

/-!
# The closed values of an extended Turaev–Viro theory

The value of the theory on a closed connected 3-manifold is the state sum invariant of the
manifold with the opposite orientation, by the theorem of Turaev and Virelizier the invariant of
Reshetikhin and Turaev of the Drinfeld centre.  This is the clause on closed manifolds of the
theory of Reshetikhin and Turaev.

## Main results

* `ShortProofs.TVClosedValues.value_eq_smul_of_isInvariant`: the scalar of a triangulated closed
  cobordism is the invariant of the centre.
* `ShortProofs.TVClosedValues.isClosedValue_of_isInvariant`: the closed values of the theory.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat TuraevViro BordismB
open Supplements (circleProduct)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace ShortProofs.TVClosedValues

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The scalar of a triangulated connected closed cobordism is the invariant of the Drinfeld
centre at the cobordism with the opposite orientation. -/
theorem value_eq_smul_of_isInvariant {N : ClosedOrientedManifold 1} [IsEmpty N.carrier]
    {E : BordismB (ClosedOrientedManifold.empty 1) N} [IsEmpty E.carrier] {p : Fin 0 → N.carrier}
    {T : SurfaceTriangulation false E p} {W : TwoBordism E E} [ConnectedSpace W.carrier]
    (K : CobordismTriangulation W T T) (Y : Fin 0 → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    {D : k} (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) {z : k}
    (hz : ReshetikhinTuraev.IsInvariant k (pivotalTwist (C := DrinfeldCenter C)
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) (D ^ 2) W.carrier
      (-W.orientation) z) :
    K.value k Y r ⟨D, hD⟩ = z • T.closure.projector k Y ⟨r.1, r.2.1⟩ := by
  obtain ⟨X, Φ, hb, U, oU, z', hΦ, hfund, hinv, hval⟩ :=
    exists_isSingularManifoldInvariant_value k K Y r ⟨D, hD⟩ hD₀
  have hsph : IsSphericalFusion k C := { ‹IsFusion k C›, ‹IsSpherical C› with }
  have hdim : IsAdditiveSpherical.categoryDim k C = D ^ 2 :=
    (IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass k).trans hD.symm
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X.carrier
  obtain ⟨z₀, hRT, hTV⟩ :=
    (StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant_proved k C
      (hdim ▸ pow_ne_zero 2 hD₀) X.carrier (-X.orientation)).2 (DrinfeldCenter.isInherited k C)
  have h := hz.map_diffeomorph Φ (Manifold.Orientation.preserves_neg_neg_iff.2 hΦ)
    (by simp [Module.finrank_prod])
  rw [← hdim] at h
  obtain rfl := (hRT z).1 h
  obtain rfl : z' = z := ((hTV z).2 rfl z').1 ⟨U, oU, hfund, hinv⟩
  exact hval

/-- The identity of the empty manifold has a triangulation without vertices. -/
theorem nonempty_surfaceTriangulation_cylinder_empty
    (p : Fin 0 → (ClosedOrientedManifold.empty 1).carrier) :
    Nonempty (SurfaceTriangulation false (cylinder (ClosedOrientedManifold.empty 1)) p) :=
  haveI := isEmpty_cylinder_carrier (ClosedOrientedManifold.empty 1)
  ⟨{ triangulation := SphereTriangulation.emptyTriangulation _
     smooth := fun _ hs => hs.elim
     marked := Fin.elim0
     simplex_marked := fun j => j.elim0
     closure := SphereTriangulation.emptyClosure _ _ _ }⟩

/-- **The closed values of an extended Turaev–Viro theory.**  On the class of a connected closed
cobordism that has a triangulation, the value of an extended Turaev–Viro theory of `C` is the
invariant of the Drinfeld centre at the opposite orientation. -/
theorem isClosedValue_of_isInvariant
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    {D : {D : k // IsGlobalDimension k C D}} (hZ : IsExtendedTheory Z C r D) (hD₀ : D.1 ≠ 0)
    (η : 𝟙 (BordismBicat 1).monoidal.tensorUnit.unit ⟶
      𝟙 (BordismBicat 1).monoidal.tensorUnit.unit)
    (W : TwoBordism (cylinder (ClosedOrientedManifold.empty 1))
      (cylinder (ClosedOrientedManifold.empty 1)))
    (hη : TwoBordism.Class.mk W = η) [ConnectedSpace W.carrier]
    (T : SurfaceTriangulation false (cylinder (ClosedOrientedManifold.empty 1))
      (markedPoint 0)) (K : CobordismTriangulation W T T) {z : k}
    (hz : ReshetikhinTuraev.IsInvariant k (pivotalTwist (C := DrinfeldCenter C)
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) (D.1 ^ 2) W.carrier
      (-W.orientation) z) :
    FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z := by
  obtain ⟨-, e, _, _, Φ, -, hval⟩ := hZ
  have := isEmpty_cylinder_carrier (ClosedOrientedManifold.empty 1)
  let Y : Fin 0 → DrinfeldCenter C := fun j => j.elim0
  have hK := value_eq_smul_of_isInvariant K (fun j => (Y j : Center C)) r D.2 hD₀ hz
  refine ReshetikhinTuraev.ExtendedTheory.isClosedValue_of_map_eq Z η z ?_
  let x : (circleProduct Z 0).obj (fun j => e.obj ((Y j)ᘁ)) ⟶
      surfaceObject Z (𝟙 (BordismBicat 1).monoidal.tensorUnit.unit) :=
    ReshetikhinTuraev.ExtendedTheory.emptyVec Z
  have hv := FurtherNotions.TuraevViro.CobordismTriangulation.value_toRelativeTriangulation K k
    (fun j => (Y j : Center C)) r D
  have h := (LinearMap.congr_fun hv.symm _).trans (hval 0 (𝟙 _) (𝟙 _) η W hη T T _ _ _ _ Y x)
  refine (Φ 0 (𝟙 _) T Y).injective (Subtype.ext (h.symm.trans ?_))
  refine (LinearMap.congr_fun hK _).trans ?_
  refine (LinearMap.smul_apply _ _ _).trans ((congrArg (z • ·)
    ((ShortProofs.TuraevViroExtended.mem_range_projector_iff k _ _
      (ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀) _ _).1
      (Φ 0 (𝟙 _) T Y x).2)).trans ?_)
  exact (congrArg Subtype.val ((Φ 0 (𝟙 _) T Y).map_smul z x)).symm

end ShortProofs.TVClosedValues

end
