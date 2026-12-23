/-
The dichromatic invariant and the Crane–Yetter invariant: proof.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Value
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.QuantumInvariant.Dichromatic.Statements

/-!
# The dichromatic invariant and the Crane–Yetter invariant: proof

The Crane–Yetter invariant of a premodular category is one number, the only dichromatic invariant
of every full inclusion in a modular category.

## Main results

* `Dichromatic.isInvariant_id_iff_stateSum_proved`
-/

noncomputable section

universe w v v' u u'

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- **Full inclusions give the Crane–Yetter invariant**, proved.

Route: that of Section 6 of Bärenz and Barrett.  As the target is modular, their direct definition
holds with `n = 1` (`HandleCalculus.Inclusion.transparentDim_eq_one`).  A triangulation gives a
handle decomposition whose link is the chain mail of Roberts: a meridian ring for each tetrahedron
and a strand for each triangle (`HandleCalculus.ChainMail.exists_levelModel`).  By their encircling
and insertion lemmas (`Canon.CraneYetter.sum_qdim_mul_eval_word`) the rings in the Kirby colour of
`D` cut the strands into a network for each 4-simplex, and a full inclusion keeps these networks
(`HandleCalculus.Inclusion.pairSum_word`), so the value is the scaled state sum of Crane, Kauffman
and Yetter (`HandleCalculus.Inclusion.invariant_eq_of_pairSum`).  The identity of a modular category
is read from Broda's number (`isInvariant_id_iff_stateSum_of_hasTrivialMugerCenter`).  The inclusion
in the Drinfeld centre is the case of the centre with the twist of the induced pivotal structure,
which is modular (`TensorCat.DrinfeldCenter.isModular_pivotalTwist`); a full functor to a modular
category is faithful (`TensorCat.faithful_of_isFusion`). -/
theorem isInvariant_id_iff_stateSum_proved {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    ∃ z : k, (∀ z' : k, HandleCalculus.IsCraneYetterInvariant k θ W o z' ↔ z' = z) ∧
      (HasTrivialMugerCenter C → ∀ z' : k, IsInvariant k θ (𝟭 C) W o z' ↔ z' = z) ∧
      (∀ (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
        [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
        IsModular k θD →
          ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full],
            IsRibbonFunctor F θ θD → ∀ z' : k, IsInvariant k θD F W o z' ↔ z' = z) ∧
      ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C))
        (_ : RightRigidCategory (DrinfeldCenter C))
        (θZ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C ∧ IsModular k θZ ∧
          (DrinfeldCenter.ofBraided C).Additive ∧ (DrinfeldCenter.ofBraided C).Linear k ∧
          (DrinfeldCenter.ofBraided C).Full ∧ (DrinfeldCenter.ofBraided C).Faithful ∧
          IsRibbonFunctor (DrinfeldCenter.ofBraided C) θ θZ ∧
          ∀ z' : k, IsInvariant k θZ (DrinfeldCenter.ofBraided C) W o z' ↔ z' = z := by
  obtain ⟨hF, hR⟩ := id hC
  have hF' : IsFusion k C := hF
  let _ : PivotalCategoryB C := twistPivotal θ hR.1
  obtain ⟨z, hz, hid, hincl⟩ :=
    HandleCalculus.Inclusion.exists_craneYetter_identity_and_inclusion.{w, v, v', u, u'} θ hC W o
  refine ⟨z, hz, hid, fun D _ _ _ _ _ _ θD hD F _ _ _ _ hRF => ?_, ?_⟩
  · have hDF : IsFusion k D := hD.1.1
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
    have := IsFusion.simple_unit k D
    have := faithful_of_isFusion k F (id_nonzero (𝟙_ D))
    exact hincl D θD hD F hRF
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hsph : IsSpherical C := hR.isSpherical_twistPivotal
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hF hdim
  have hθ : pivotalTwist C pivotalIso pivotalIso_naturality = θ :=
    hR.1.pivotalTwist_twistPivotal
  have hp := DrinfeldCenter.map_pivotalTwist_ofBraided (C := C)
  rw [hθ] at hp
  have hadd := DrinfeldCenter.additive_ofBraided (C := C)
  have hlin := DrinfeldCenter.linear_ofBraided (C := C) k
  have hfull := DrinfeldCenter.full_ofBraided (C := C)
  have hfaith := DrinfeldCenter.faithful_ofBraided (C := C)
  have hrib : IsRibbonFunctor (DrinfeldCenter.ofBraided C) θ
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    ⟨hR, hmod.1.2, hp⟩
  obtain ⟨z₁, hz₁, -, hincl₁⟩ :=
    HandleCalculus.Inclusion.exists_craneYetter_identity_and_inclusion.{w, v, v, u, max u v}
      θ hC W o
  obtain rfl : z₁ = z := (hz z₁).1 ((hz₁ z₁).2 rfl)
  exact ⟨inferInstance, inferInstance, inferInstance, _, DrinfeldCenter.isInherited k C, hmod,
    hadd, hlin, hfull, hfaith, hrib,
    hincl₁ (DrinfeldCenter C) _ hmod (DrinfeldCenter.ofBraided C) hrib⟩

end Dichromatic

end
