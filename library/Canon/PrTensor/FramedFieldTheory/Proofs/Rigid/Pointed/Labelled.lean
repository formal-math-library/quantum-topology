/-
Valid pointings are labelled in all frames.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsReach
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Label
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Reframe
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Values

/-!
# Valid pointings are labelled in all frames

Let a 1-morphism `g` from an object with point `q` to one with point `r` be validly pointed. In
frames of the two points it is the image of a 1-morphism `G`, and composed with the point `G` is
identified with a 1-morphism of the sub-4-category. So `G` can be chosen there, with the pointing
free of rank one on the right. For the identity of a point this compares any two of its frames, so
the frame of `r` is arbitrary as well.

* `BraidedDualizability.RigidField.nonempty_labelledPointing`: the labelled form.
* `BraidedDualizability.RigidField.nonempty_labelledPointing_of_isRigidBrTens`: over `RigidBrTens`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}
  (hC₀ : ∀ x y, (C₀.hom x y).EssSurj)
  (hone : ∀ {i j : (oneLabels P).Bicat C₀}, R.obj i.val.1 → R.obj j.val.1 →
    ∀ {C : i ⟶ j} {D : vectObj P C₀ ⟶ j},
      ((oneLabels P).label C₀ C).1.toTensCat = ((oneLabels P).label C₀ D).1.toTensCat →
        IsOneIn P C₀ R D → IsOneIn P C₀ R C)
  {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x} {r : labelObj P C₀ (vectObj P C₀) ⟶ y}
  {g : x ⟶ y} {σ : r ⟶ q ≫ g}

include hC₀ hone

/-- A pointing is labelled in every frame of the source. -/
theorem nonempty_labelledPointing_of_pointing (b : PointFrame P C₀ R q)
    {b' : PointFrame P C₀ R r} (a : Pointing b' σ) : Nonempty (LabelledPointing b b' σ) := by
  obtain ⟨F, ⟨e₁⟩⟩ := (oneLabels P).exists_iso_map C₀ hC₀ (exists_iso_oneLabel P)
    (i := b.obj.val) (j := b'.obj.val) (b.equiv.hom ≫ g ≫ b'.equiv.inv)
  let e₀ : labelHom P C₀ F ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g :=
    whiskerRightIso e₁ b'.equiv.hom ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso b.equiv.hom
      (α_ _ _ _ ≪≫ whiskerLeftIso g b'.equiv.counit ≪≫ ρ_ g)
  let ι := a.iso ≪≫ (composeIso b.iso e₀).symm
  let ε₀ := (b'.equiv.postcompEquivalence _).fullyFaithfulFunctor.preimageIso ι
  have hε₀ : ε₀.hom ▷ b'.equiv.hom = ι.hom :=
    (b'.equiv.postcompEquivalence _).fullyFaithfulFunctor.map_preimage ι.hom
  let ε : a.one ≅ pointLabel P C₀ b.obj ≫ F :=
    (((oneLabels P).transportData C₀).map _ _).preimageIso ε₀
  have hε : labelCell P C₀ ε.hom = ε₀.hom := by simp [labelCell, ε]
  obtain ⟨G, θ, hG, hgen⟩ := exists_label P (hone b.mem b'.mem) a.mem ε
  let e : labelHom P C₀ G ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g :=
    whiskerRightIso ((((oneLabels P).transportData C₀).map _ _).mapIso θ) b'.equiv.hom ≪≫ e₀
  refine ⟨{ one := G, mem := hG, gen := a.gen ≫ ε.hom ≫ pointLabel P C₀ b.obj ◁ θ.inv,
            hasRightGenerator := a.hasRightGenerator.comp hgen, iso := e, eq := ?_ }⟩
  have h := composeIso_naturality_right b.iso e₀ e θ.inv (𝟙 g) (by simp [e, labelCell])
  simp only [whiskerLeft_id, Category.comp_id] at h
  simp only [labelCell, CategoryTheory.Functor.map_comp, comp_whiskerRight,
    Category.assoc] at h hε ⊢
  rw [← h, hε, hε₀]
  simp [ι, ← a.eq, labelCell]

/-- A valid pointing is labelled in all frames, when moreover the points of the objects of `R`
are 1-morphisms of `R`. -/
theorem nonempty_labelledPointing
    (hpoint : ∀ i : (oneLabels P).Bicat C₀, R.obj i.val.1 → IsOneIn P C₀ R (pointLabel P C₀ i))
    (hσ : IsValid P C₀ R σ) (b : PointFrame P C₀ R q) (b' : PointFrame P C₀ R r) :
    Nonempty (LabelledPointing b b' σ) := by
  obtain ⟨b₀, ⟨a⟩⟩ := hσ
  let a' : Pointing b' (ρ_ r).inv :=
    { one := pointLabel P C₀ b'.obj
      mem := hpoint b'.obj b'.mem
      gen := 𝟙 _
      hasRightGenerator := hasRightGenerator_id P _
      iso := b'.iso ≪≫ (ρ_ r).symm
      eq := by simp }
  obtain ⟨c⟩ := nonempty_labelledPointing_of_pointing hC₀ hone b₀ a'
  exact nonempty_labelledPointing_of_pointing hC₀ hone b (a.reframe c)

omit hone

/-- Over `RigidBrTens` a valid pointing is labelled in all frames. -/
theorem nonempty_labelledPointing_of_isRigidBrTens (hR : R.IsRigidBrTens)
    (hσ : IsValid P C₀ R σ) (b : PointFrame P C₀ R q) (b' : PointFrame P C₀ R r) :
    Nonempty (LabelledPointing b b' σ) :=
  nonempty_labelledPointing hC₀ (fun hi hj => isOneIn_of_toTensCat_eq P hR hi hj)
    (point_isOneIn hR) hσ b b'

end BraidedDualizability.RigidField

end
