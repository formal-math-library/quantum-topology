import Canon.TangleGeneral.Generation.Proofs.BirthPath.EdgeTime
import Canon.TangleGeneral.Higher.Proofs.Pairs.Cells
import Canon.TangleGeneral.Higher.Proofs.Pairs.LongBox
import Canon.TangleGeneral.Higher.Proofs.Pairs.Shear
import Canon.TangleGeneral.Values.Proofs.Exports.Boxes

/-!
# The models of births and the configurations of pairs over the parameters

For parameters of planes onto the rows the sheared planes carry natural families of births: their
height is that of a birth for the standard cubic of a chirality at any natural time.  At time zero
these are placed over the configuration of a pair and over the mirrored one, and at every time
over the long box, so they give the configurations and the moving long box with parameters.  On
the long box the moving family begins at the configuration.

## Main definitions

* `TangleGeneral.Higher.birthFamily`: the natural families of births.
* `TangleGeneral.Higher.pairConfigurationTang`, `mirrorConfigurationTang`: **the configurations.**
* `TangleGeneral.Higher.movingBoxTang`: the moving long box.

## Main results

* `TangleGeneral.Higher.isFlatBirth_birthFamily`: the members are flat births.
* `TangleGeneral.Higher.birthFamily_sameOn`: members with equal planes and times are equal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle HigherCat
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Generation (pairIntervals faceIntervals mirrorGrid edgeTime edgeTime_comp
  contDiff_edgeTime)
open TangleGeneral.Values (shape corepToRepresentable)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0})) (c : Bool)
  (T : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hT : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (T z))
  (hTmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len),
    T (S.map φ z) s.1 = T z (ExtSimplex.map φ.unop.toOrderHom s).1)

/-- **The natural family of births**: over the sheared planes of the parameters, of the standard
cubic of a chirality at a natural time. -/
def birthFamily : MemberFamily k (n + 1) S :=
  MemberFamily.ofFrames (ι ≫ shearedFrames p)
    (fun z q ↦ flatHeight p (pairAxisProfile c (T z))
      (frameDir ((ι ≫ shearedFrames p).app _ z).1 q.2 q.1, q.2))
    (fun z ↦ (contDiff_flatHeight (contDiff_pairAxisProfile c (hT z))).comp
      ((((contDiff_frameDir ((ι ≫ shearedFrames p).app _ z)).comp contDiff_snd).clm_apply
        contDiff_fst).prodMk contDiff_snd))
    fun {L L'} φ z τ s ↦ by
      have hd : frameDir ((ι ≫ shearedFrames p).app L' (S.map φ z)).1 s.1 =
          frameDir ((ι ≫ shearedFrames p).app L z).1
            (ExtSimplex.map φ.unop.toOrderHom s).1 := by
        rw [NatTrans.naturality_apply (ι ≫ shearedFrames p) φ z]
        exact frameDir_map _ φ.unop.toOrderHom s
      simp only [flatHeight, pairAxisProfile, hd, hTmap φ z s]

/-- **Its members are flat births.** -/
theorem isFlatBirth_birthFamily {L : SimplexCategoryᵒᵖ} (z : S.obj L) :
    ((birthFamily ι c T hT hTmap).member z).IsFlatBirth p (pairAxisProfile c (T z)) where
  hasRowAxes s := hasRowAxes_shearedFrames (ι.app L z) s
  height_eq _ _ := rfl

/-- **Members of two such families with the same parameters and times are the same.** -/
theorem birthFamily_sameOn {S' : SSet.{0}} (σ : S' ⟶ S)
    (T' : ∀ {L : SimplexCategoryᵒᵖ}, S'.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hT' : ∀ {L : SimplexCategoryᵒᵖ} (z : S'.obj L), ContDiff ℝ ∞ (T' z))
    (hTmap' : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S'.obj L)
      (s : ExtSimplex L'.unop.len),
      T' (S'.map φ z) s.1 = T' z (ExtSimplex.map φ.unop.toOrderHom s).1)
    {L : SimplexCategoryᵒᵖ} (z : S'.obj L)
    (h : ∀ s : ExtSimplex L.unop.len, T (σ.app L z) s.1 = T' z s.1) :
    ((birthFamily ι c T hT hTmap).member (σ.app L z)).SameOn
      ((birthFamily (σ ≫ ι) c T' hT' hTmap').member z) where
  dir _ := rfl
  along _ := rfl
  height τ s := by
    show flatHeight p (pairAxisProfile c (T (σ.app L z))) _ =
      flatHeight p (pairAxisProfile c (T' z)) _
    simp only [flatHeight, pairAxisProfile, h s]
    rfl
  turn := rfl

/-- The family at time zero. -/
abbrev pairFamily : MemberFamily k (n + 1) S :=
  birthFamily ι c (fun _ _ ↦ 0) (fun _ ↦ contDiff_const) fun _ _ _ ↦ rfl

/-- The family along an edge of parameters. -/
abbrev movingFamily : MemberFamily k (n + 1) (S ⊗ Δ[1] : SSet.{0}) :=
  birthFamily (CartesianMonoidalCategory.fst S Δ[1] ≫ ι) c
    (fun {L} z ↦ edgeTime L.unop (SSet.stdSimplex.objEquiv z.2))
    (fun _ ↦ contDiff_edgeTime _ _) fun φ _ s ↦ edgeTime_comp φ.unop _ s

/-- Its members are flat births of the standard cubic. -/
theorem isFlatBirth_pairFamily {L : SimplexCategoryᵒᵖ} (z : S.obj L) :
    ((pairFamily ι c).member z).IsFlatBirth p (pairAxisProfile c fun _ ↦ 0) :=
  isFlatBirth_birthFamily ι c (fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) z

/-- Its members are flat births of the cubic at the time of the edge. -/
theorem isFlatBirth_movingFamily {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) :
    ((movingFamily ι c).member z).IsFlatBirth p
      (pairAxisProfile c (edgeTime L.unop (SSet.stdSimplex.objEquiv z.2))) :=
  isFlatBirth_birthFamily (CartesianMonoidalCategory.fst S Δ[1] ≫ ι) c
    (fun {L} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦
      edgeTime L.unop (SSet.stdSimplex.objEquiv z.2))
    (fun _ ↦ contDiff_edgeTime _ _) (fun φ _ s ↦ edgeTime_comp φ.unop _ s) z

/-- The intervals of the configuration of a pair do not see the parameters. -/
theorem pairIntervals_spatial {j l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (j + 2)) :
    (pairIntervals (𝟙 (cubePairIndex j)) l i).spatial f =
      pairIntervals (𝟙 (cubePairIndex j)) m i :=
  rfl

/-- Neither do those of the mirrored one. -/
theorem mirrorIntervals_spatial {j l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (j + 2)) :
    (faceIntervals (mirrorGrid j) (𝟙 (cubePairIndex j)) l i).spatial f =
      faceIntervals (mirrorGrid j) (𝟙 (cubePairIndex j)) m i :=
  rfl

/-- **The configuration is placed.** -/
theorem isPlacedOver_pairFamily :
    (pairFamily ι true).IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
      ((shape (cubeRegion (k + n))).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (isFlatBirth_pairFamily ι true z).isPlaced_sheet
    (contDiff_pairAxisProfile true contDiff_const) (isPairPlaced_pairIntervals x.1.unop x.2)

/-- **The mirrored configuration is placed.** -/
theorem isPlacedOver_mirrorFamily :
    (pairFamily ι false).IsPlacedOver (faceIntervals (mirrorGrid (k + n)) (𝟙 _))
      ((shape (cubeFaces (k + n) mirrorRegion)).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (isFlatBirth_pairFamily ι false z).isPlaced_sheet
    (contDiff_pairAxisProfile false contDiff_const) (isPairPlaced_mirrorGrid x.1.unop x.2)

/-- **The moving long box is placed.** -/
theorem isPlacedOver_movingFamily :
    (movingFamily ι c).IsPlacedOver (longIntervals (k + n)) (𝟙 _) :=
  fun x z ↦ (isFlatBirth_movingFamily ι c z).isPlaced_sheet
    (contDiff_pairAxisProfile c (contDiff_edgeTime _ _))
    (isPairPlaced_longIntervals x.down c fun _ ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-- **The configuration of a pair with parameters.** -/
def pairConfigurationTang :
    (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ Tang 0 k (n + 2) :=
  (pairFamily ι true).toTang pairIntervals_spatial (isPlacedOver_pairFamily ι)

/-- **The mirrored configuration with parameters.** -/
def mirrorConfigurationTang :
    (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ Tang 0 k (n + 2) :=
  (pairFamily ι false).toTang mirrorIntervals_spatial (isPlacedOver_mirrorFamily ι)

/-- **The moving long box with parameters.** -/
def movingBoxTang :
    representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ Tang 0 k (n + 2) :=
  (movingFamily ι c).toTang longIntervals_spatial (isPlacedOver_movingFamily ι c)

end TangleGeneral.Higher
