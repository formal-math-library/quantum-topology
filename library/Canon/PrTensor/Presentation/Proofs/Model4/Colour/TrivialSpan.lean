import Canon.PrTensor.Presentation.Proofs.Model4.Colour.Span
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TrivialPlane

/-!
# The span of planes at an empty colour

At an empty colour the trivial plane is a span: every pure cell is the unit, and its rows and
columns are the trivial spans of collages.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneSpan.trivial`: the span.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- The left unitor of the unit commutes with the exchange of middle factors. -/
theorem tensorμ_one_leftUnitor :
    tensorμ (𝟙_ (code k).Obj) (𝟙_ _) (𝟙_ _) (𝟙_ _) ≫
        bimap (curriedTensor (code k).Obj) (λ_ (𝟙_ _)).hom (λ_ (𝟙_ _)).hom ≫ (λ_ (𝟙_ _)).hom =
      bimap (curriedTensor (code k).Obj) (λ_ (𝟙_ _)).hom (λ_ (𝟙_ _)).hom ≫ (λ_ (𝟙_ _)).hom := by
  refine tensor_hom_ext₄ fun a b c d ↦ ?_
  obtain ⟨r, rfl⟩ := bijective_smul_id.2 a
  obtain ⟨s, rfl⟩ := bijective_smul_id.2 b
  obtain ⟨t, rfl⟩ := bijective_smul_id.2 c
  obtain ⟨v, rfl⟩ := bijective_smul_id.2 d
  simp [mul_comm, mul_left_comm, smul_smul]

/-- The trivial plane as a span at an empty colour. -/
def PlaneSpan.trivial (B : Fin m → Plane k P Q) {S : Fin m → Bool} (hS : IsColourEmpty S) :
    PlaneSpan B S where
  plane := trivialPlane k P Q
  isMorita := isMorita_trivialPlane
  pure i j h p q g := (CollageSpan.trivial (fun a ↦ (B a).row p q g) hS).pure i j h
  isBase i j h p q g :=
    (CollageSpan.trivial (fun a ↦ (B a).row p q g) hS).isTransformationBase i j h
  isSpanning i j h p q g :=
    (CollageSpan.trivial (fun a ↦ (B a).row p q g) hS).isSpanningBase i j h
  rowStr p q g := SpanStructure.ofSpan (CollageSpan.trivial (fun a ↦ (B a).row p q g) hS)
  colStr i j h := SpanStructure.ofSpan (CollageSpan.trivial (fun a ↦ (B a).col i j h) hS)
  interchange_pure {p q r} g g' {i j l} h h' x y x' y' := by
    change (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h'
        (𝟙_ (code k).Obj) (𝟙_ (code k).Obj) (𝟙_ (code k).Obj) (𝟙_ (code k).Obj)).hom ≫
        bimap (curriedTensor (code k).Obj) (λ_ (𝟙_ (code k).Obj)).hom
          (λ_ (𝟙_ (code k).Obj)).hom ≫ (λ_ (𝟙_ (code k).Obj)).hom =
      bimap (curriedTensor (code k).Obj) (λ_ (𝟙_ (code k).Obj)).hom (λ_ (𝟙_ (code k).Obj)).hom ≫
        (λ_ (𝟙_ (code k).Obj)).hom ≫ 𝟙 (𝟙_ (code k).Obj)
    rw [copowerInterchange_trivial, Category.comp_id]
    exact tensorμ_one_leftUnitor
  unitIso_pure g g' i := by
    change tensorCopower.ι (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _) ≫
        bimap (curriedTensor (code k).Obj) (𝟙 (𝟙_ _)) (𝟙 (𝟙_ _)) ≫ (λ_ (𝟙_ (code k).Obj)).hom =
      𝟙 (𝟙_ (code k).Obj) ≫ 𝟙 (𝟙_ (code k).Obj)
    rw [unitors_equal]
    exact (one_rightUnitor k).trans (Category.id_comp _).symm
  compIso_pure p {i j l} h h' := by
    change (λ_ (𝟙_ (code k).Obj)).hom ≫ 𝟙 (𝟙_ (code k).Obj) =
      bimap (curriedTensor (code k).Obj) (𝟙 (𝟙_ _)) (𝟙 (𝟙_ _)) ≫
        (λ_ (𝟙_ (code k).Obj)).hom ≫ 𝟙 (𝟙_ (code k).Obj)
    rw [bimap_id, Category.id_comp]
  pointUnit_pure p i := rfl

end BraidedDualizability.BrTensModel

end
