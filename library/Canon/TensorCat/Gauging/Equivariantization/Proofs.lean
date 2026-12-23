/-
The equivariantization of a braided G-crossed fusion category is braided and contains Rep(G).
-/
import Canon.TensorCat.Gauging.Equivariantization.Statements
import Canon.Lemmas.TensorCat.Gauging.RepFunctor

/-!
# The equivariantization is braided and contains `Rep(G)`

The proof of `TensorCat.equivariantization_isBraidedFusion_and_containsRep`: the braiding is the
sum over the homogeneous parts of the crossed braidings followed by the structure isomorphisms,
and the functor `V ↦ V ⊗ 𝟙` is braided because the exchange behind a morphism from the unit
object is given by the unitors.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v u

/-- **Equivariantization of a braided G-crossed fusion category.** Over an algebraically closed
field of characteristic zero, the equivariantization of a braided `G`-crossed fusion category is
a braided fusion category, and the representations of `G` embed in it as a Tannakian fusion
subcategory.

Route: The page takes the theorem from Kirillov and Müger and sketches a proof, which is followed
here: the braiding is built on all pairs from the homogeneous parts (`BraidedGCrossed.flipIso`) and
the two hexagons and the equivariance follow from the crossed hexagons and the compatibility with
the action (`BraidedGCrossed.equivariantBraidedCategory`). That the equivariantization is fusion is
`Equivariant.isFusion`; the embedding is `Gauging.repFunctor`, on which the braiding is the standard
one (`repFunctorBraided`), and whose exactness is that of additive functors out of the semisimple
category `FDRep k G` (`isTensorFunctor_repFunctor`). -/
theorem equivariantization_isBraidedFusion_and_containsRep_proved (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (G : Type w) [Group G] [Finite G] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (S : BraidedGCrossed k G C) :
    ∃ (_ : IsFusion k (Equivariant S.action)) (b : BraidedCategory (Equivariant S.action)),
      S.IsEquivariantBraiding b ∧
        ∃ (F : Rep.FinDim k G ⥤ Equivariant S.action) (_ : F.Braided),
          Equivariant.IsRepEmbedding F ∧ IsTensorFunctor k F ∧ F.Full ∧ F.Faithful ∧
            ∃ _ : IsFusionSubcategory k F.essImage,
              IsBraidedEquivalent k (Rep.FinDim k G) F.essImage.FullSubcategory := by
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hfus : IsFusion k (Equivariant S.action) := Equivariant.isFusion k S.action
  let b := S.equivariantBraidedCategory
  let F := Gauging.repFunctor (k := k) S.action
  obtain ⟨hfull, hfaith⟩ :=
    Gauging.repFunctor_fullyFaithful (k := k) S.action IsFusion.unit_end
  have hFfull : F.Full := hfull
  have hFfaith : F.Faithful := hfaith
  let hF : F.Braided := repFunctorBraided S
  have hT : IsTensorFunctor k F := isTensorFunctor_repFunctor S
  have : F.Additive := hT.additive
  have : F.Linear k := hT.linear
  -- the image is a fusion subcategory
  have hmon : F.essImage.IsMonoidal :=
    { prop_unit := ⟨_, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
      prop_tensor := by
        rintro X Y ⟨V, ⟨eV⟩⟩ ⟨W, ⟨eW⟩⟩
        exact ⟨V ⊗ W, ⟨(Functor.Monoidal.μIso F V W).symm ≪≫ (eV ⊗ᵢ eW)⟩⟩ }
  have hretr : F.essImage.IsStableUnderRetracts := ⟨fun {Y X} r hX => by
    obtain ⟨V, ⟨eV⟩⟩ := hX
    let q : V ⟶ V := F.preimage (eV.hom ≫ r.r ≫ r.i ≫ eV.inv)
    have hq : q ≫ q = q := F.map_injective (by simp [q])
    obtain ⟨W, i, π, hiπ, hπi⟩ := IsIdempotentComplete.idempotents_split V q hq
    refine ⟨W, ⟨{ hom := F.map i ≫ eV.hom ≫ r.r
                  inv := r.i ≫ eV.inv ≫ F.map π
                  hom_inv_id := ?_
                  inv_hom_id := ?_ }⟩⟩
    · calc (F.map i ≫ eV.hom ≫ r.r) ≫ r.i ≫ eV.inv ≫ F.map π
          = F.map i ≫ F.map q ≫ F.map π := by simp [q]
        _ = 𝟙 _ := by
          rw [← hπi, ← F.map_comp, ← F.map_comp, Category.assoc, reassoc_of% hiπ, hiπ, F.map_id]
    · calc (r.i ≫ eV.inv ≫ F.map π) ≫ F.map i ≫ eV.hom ≫ r.r
          = r.i ≫ eV.inv ≫ F.map (π ≫ i) ≫ eV.hom ≫ r.r := by simp
        _ = 𝟙 _ := by
          rw [hπi]
          simp [q]⟩
  have hsub : IsFusionSubcategory k F.essImage :=
    { prop_biprod := fun {X Y} c hc hX hY => by
        obtain ⟨V, ⟨eV⟩⟩ := hX
        obtain ⟨W, ⟨eW⟩⟩ := hY
        let J := Rep.FinDim.ofFDRep k G
        have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
        have hfd : IsFusion k (FDRep k G) := fdRep_isFusion k G
        have : J.IsEquivalence := { }
        have : J.Additive := { }
        have : HasBinaryBiproducts (FDRep k G) := HasBinaryBiproducts.of_hasBinaryProducts
        have : (J ⋙ F).Additive := inferInstance
        obtain ⟨V', ⟨eV'⟩⟩ := Functor.EssSurj.mem_essImage (F := J) V
        obtain ⟨W', ⟨eW'⟩⟩ := Functor.EssSurj.mem_essImage (F := J) W
        have : PreservesBinaryBiproduct V' W' (J ⋙ F) :=
          preservesBinaryBiproduct_of_preservesBinaryProduct (J ⋙ F)
        have : HasBinaryBiproduct ((J ⋙ F).obj V') ((J ⋙ F).obj W') :=
          HasBinaryBiproduct.mk
            { bicone := (J ⋙ F).mapBinaryBicone (BinaryBiproduct.bicone V' W')
              isBilimit := isBinaryBilimitOfPreserves (J ⋙ F)
                (BinaryBiproduct.isBilimit V' W') }
        have : HasBinaryBiproduct X Y := HasBinaryBiproduct.mk ⟨c, hc⟩
        exact ⟨J.obj (V' ⊞ W'), ⟨(J ⋙ F).mapBiprod V' W' ≪≫
          biprod.mapIso (F.mapIso eV' ≪≫ eV) (F.mapIso eW' ≪≫ eW) ≪≫
            (biprod.uniqueUpToIso X Y hc).symm⟩⟩ }
  -- the equivalence onto the image
  let _ := SubcategoryLift.monoidal F.essImage F F.obj_mem_essImage
  let _ : (F.essImage.lift F F.obj_mem_essImage).Braided :=
    { braided := fun V W => F.essImage.ι.map_injective (Functor.Braided.braided V W : _) }
  have := SubcategoryLift.additive F.essImage F F.obj_mem_essImage
  have := SubcategoryLift.linear (k := k) F.essImage F F.obj_mem_essImage
  have : (F.essImage.lift F F.obj_mem_essImage).EssSurj :=
    ⟨fun Y => by
      obtain ⟨V, ⟨eV⟩⟩ := Y.property
      exact ⟨V, ⟨F.essImage.isoMk eV⟩⟩⟩
  have : (F.essImage.lift F F.obj_mem_essImage).IsEquivalence := { }
  exact ⟨hfus, b, fun X Y g W hW j => S.whiskerRight_comp_equivariantBraiding X Y hW j,
    F, hF, ⟨_, isRepEmbeddingVia_repFunctor S⟩, hT, hFfull, hFfaith, hsub,
    F.essImage.lift F F.obj_mem_essImage, inferInstance, IsTensorFunctor.of_isEquivalence _,
    inferInstance⟩

end TensorCat
