/-
The dichromatic invariant of a full inclusion in a modular category is that of Crane and Yetter.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Assembly
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.CraneYetterValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.IdentityClause
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Setting
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Word
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariant

/-!
# Full inclusions give the Crane–Yetter invariant

Let a premodular category be fully included in a modular one by a functor keeping braidings and
twists.  The chain mail of a triangulation evaluates to its state sum, so every value of the
dichromatic invariant of the functor is the Crane–Yetter invariant.

## Main results

* `HandleCalculus.Inclusion.isCraneYetterInvariant_of_isInvariant`: a value is the invariant.
* `HandleCalculus.Inclusion.exists_craneYetter_identity_and_inclusion`: the one number.
-/

noncomputable section
universe w v v' u u'
namespace HandleCalculus.Inclusion
open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

/-- A value of the dichromatic invariant of a full inclusion in a modular category is the
Crane–Yetter invariant of the included category. -/
theorem isCraneYetterInvariant_of_isInvariant {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ)
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D} (hD : IsModular k θD)
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (hF : IsRibbonFunctor F θ θD)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) {z : k}
    (hz : letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      Dichromatic.IsInvariant k θD F W o z) :
    IsCraneYetterInvariant k θ W o z := by
  classical
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  have : IsSphericalFusion k C := { hC.1, isSpherical_twistPivotal hC.2 with }
  have := hD.1.1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨b, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨R, rfl⟩ := CraneYetter.Bridge.exists_rigidCategory
    (IsMultitensor.rigid (k := k) (C := C))
  obtain ⟨R', rfl⟩ := CraneYetter.Bridge.exists_rigidCategory
    (IsMultitensor.rigid (k := k) (C := D))
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := toOtherRibbonCategory θ hC.2
  let _ := toOtherRibbonCategory θD hD.1.2
  have : Canon.IsModularCategory k D := hD.toOtherModular k
  have : Finite (Canon.SimpleClass D) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := D)
  have : ∀ s : Canon.SimpleClass D, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  let _ := Fintype.ofFinite (Canon.SimpleClass D)
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  obtain ⟨T, hT⟩ := (TriangulationB.exists_isOfClass_one :
    ∃ T : TriangulationB W, T.IsOfClass (𝓡 4) 1)
  have hM := hT.isCombinatorialFourManifold hdim
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hdim
  have hoT' := oT.isFundamentalCycle_singularChain_iff.2 hoT
  have hval := isCraneYetterInvariant_combinatorial (o := o) hC hT hM oT hoT'
  have hk := kirbyDim_eq_sphericalDim (k := k) hC
  have hθ : ∀ Y : D, Simple Y → mugerCenter D Y → θD.hom.app Y = 𝟙 Y :=
    fun Y _ hY => twist_app_eq_id_of_isModular hD hY
  let X : Manifold.OrientedManifold.{0} (𝓡 4) := { carrier := W, orientation := o }
  have : CompactSpace X.carrier := ‹_›
  have : ConnectedSpace X.carrier := ‹_›
  have key := invariant_eq_of_pairSum (F := F) hD.1 hθ
    (by rw [transparentDim_eq_one hC hD, mul_one, otherSphericalDim_eq k hD.1.2 hD.1])
    (hk.trans_ne (NeZero.ne _)) Canon.sphericalDim_ne_zero (X := X) hT hM hoT'
    (fun {G K} hap eK eR hd => (pairSum_word F (isRibbonFunctor_toOther hF) _
      (fun a => (imageKirbyColour_eq_sum k F a).trans (Finset.sum_congr rfl fun s _ => by
        rw [hC.2.scalarDim_twistPivotal k, qdim_eq_ribbonScalarDim k hC.2])) hap eK eR hd).trans
      (by rw [hk]))
    hz
  rw [key, hk]
  exact hval

/-- The Crane–Yetter invariant is one number, the only dichromatic invariant of every full
inclusion in a modular category and, for trivial Müger centre, of the identity functor. -/
theorem exists_craneYetter_identity_and_inclusion {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    ∃ z : k, (∀ z' : k, IsCraneYetterInvariant k θ W o z' ↔ z' = z) ∧
      (HasTrivialMugerCenter C →
        ∀ z' : k, Dichromatic.IsInvariant k θ (𝟭 C) W o z' ↔ z' = z) ∧
      ∀ (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
        [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
        IsModular k θD →
          ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful],
            IsRibbonFunctor F θ θD →
              ∀ z' : k, Dichromatic.IsInvariant k θD F W o z' ↔ z' = z := by
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  obtain ⟨z, hz, hid⟩ := exists_craneYetter_and_identity θ hC W o
  refine ⟨z, hz, hid, fun D _ _ _ _ _ _ θD hD F _ _ _ _ _ hF z' => ?_⟩
  have : IsSphericalFusion k C := { hC.1, isSpherical_twistPivotal hC.2 with }
  have := hD.1.1
  obtain ⟨-, -, -, h⟩ := Dichromatic.existsUnique_isInvariant_proved θD hD.1
    (fun Y _ hY => twist_app_eq_id_of_isModular hD hY) F
    (isPivotalFunctor_of_isRibbonFunctor hF)
  obtain ⟨z₀, hz₀, huniq⟩ := (h W o).1
  obtain rfl : z₀ = z := (hz z₀).1 (isCraneYetterInvariant_of_isInvariant hC hD F hF W o hz₀)
  exact ⟨huniq z', fun e => e ▸ hz₀⟩

end HandleCalculus.Inclusion

end
