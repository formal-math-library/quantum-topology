import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Bending the legs of a trivalent vertex

In a pivotal category a morphism `b ⟶ c ⊗ a` becomes a morphism with one leg reversed by bending
`a` to the right or `c` to the left, the reversed label being any object isomorphic to the dual.
In a spherical category the bendings preserve the trace pairing, and the two ways of reversing all
three legs agree. These are the maps behind the symmetries of the state spaces of Barrett and
Westbury.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.StateSum

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

section Strands

variable {a a' : C} (φ : a' ≅ aᘁ)

/-- The cup on an object and its reversal, the object on the left. -/
def cupR : 𝟙_ C ⟶ a ⊗ a' :=
  η_ a aᘁ ≫ a ◁ φ.inv

/-- The cap on an object and its reversal, the object on the left. -/
def capR : a ⊗ a' ⟶ 𝟙_ C :=
  a ◁ φ.hom ≫ pivotalEvaluation a

/-- The cup on an object and its reversal, the object on the right. -/
def cupL : 𝟙_ C ⟶ a' ⊗ a :=
  pivotalCoevaluation a ≫ φ.inv ▷ a

/-- The cap on an object and its reversal, the object on the right. -/
def capL : a' ⊗ a ⟶ 𝟙_ C :=
  φ.hom ▷ a ≫ ε_ a aᘁ

/-- The strand with its cup on the right and its cap on the left. -/
@[instance_reducible]
def strandRight : ExactPairing a a' :=
  exactPairingCongrRight φ

/-- The strand with its cup on the left and its cap on the right. -/
@[instance_reducible]
def strandLeft : ExactPairing a' a :=
  letI := exactPairingDualSelf a
  exactPairingCongrLeft φ

omit [PivotalCategory C] in
/-- The zigzag through the right cup and the left cap. -/
theorem cupR_capL : cupR φ ▷ a ⊗≫ a ◁ capL φ = ⊗𝟙.hom :=
  @evaluation_coevaluation'' C _ _ a a' (strandRight φ)

omit [PivotalCategory C] in
/-- The zigzag through the right cup and the left cap, on the reversed object. -/
theorem cupR_capL' : a' ◁ cupR φ ⊗≫ capL φ ▷ a' = ⊗𝟙.hom :=
  @coevaluation_evaluation'' C _ _ a a' (strandRight φ)

/-- The zigzag through the left cup and the right cap. -/
theorem cupL_capR : a ◁ cupL φ ⊗≫ capR φ ▷ a = ⊗𝟙.hom :=
  @coevaluation_evaluation'' C _ _ a' a (strandLeft φ)

/-- The zigzag through the left cup and the right cap, on the reversed object. -/
theorem cupL_capR' : cupL φ ▷ a' ⊗≫ a' ◁ capR φ = ⊗𝟙.hom :=
  @evaluation_coevaluation'' C _ _ a' a (strandLeft φ)

/-- Closing up with a right cup and a right cap is the right partial trace. -/
theorem rightPartialTrace_cupR_capR {X Y : C} (f : X ⊗ a ⟶ Y ⊗ a) :
    rightPartialTrace a f =
      𝟙 _ ⊗≫ X ◁ cupR φ ⊗≫ f ▷ a' ⊗≫ Y ◁ capR φ ⊗≫ 𝟙 _ := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ a aᘁ ⊗≫ (X ⊗ a) ◁ φ.inv ⊗≫ (f ▷ a' ≫ (Y ⊗ a) ◁ φ.hom) ⊗≫
        Y ◁ pivotalEvaluation a ⊗≫ 𝟙 _ := by
      rw [cupR, capR]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ a aᘁ ⊗≫ ((X ⊗ a) ◁ φ.inv ≫ (X ⊗ a) ◁ φ.hom) ⊗≫ f ▷ aᘁ ⊗≫
        Y ◁ pivotalEvaluation a ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        rightPartialTrace_eq]
      monoidal

/-- Closing up with a left cup and a left cap is the left partial trace. -/
theorem leftPartialTrace_cupL_capL {X Y : C} (f : a ⊗ X ⟶ a ⊗ Y) :
    leftPartialTrace a f =
      𝟙 _ ⊗≫ cupL φ ▷ X ⊗≫ a' ◁ f ⊗≫ capL φ ▷ Y ⊗≫ 𝟙 _ := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation a ▷ X ⊗≫ φ.inv ▷ (a ⊗ X) ⊗≫
        (a' ◁ f ≫ φ.hom ▷ (a ⊗ Y)) ⊗≫ ε_ a aᘁ ▷ Y ⊗≫ 𝟙 _ := by
      rw [cupL, capL]; monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation a ▷ X ⊗≫ (φ.inv ▷ (a ⊗ X) ≫ φ.hom ▷ (a ⊗ X)) ⊗≫
        aᘁ ◁ f ⊗≫ ε_ a aᘁ ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, leftPartialTrace_eq]
      monoidal

/-- The right cap absorbs a morphism as its transpose. -/
theorem pivotalEvaluation_snake {r : C} {W W' : C} (f : r ⟶ W) (ψ : W' ⟶ Wᘁ) :
    r ◁ ψ ≫ f ▷ Wᘁ ≫ pivotalEvaluation W = r ◁ (ψ ≫ fᘁ) ≫ pivotalEvaluation r := by
  rw [pivotalEvaluation_naturality, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Strands

section Bend

variable {a a' b c c' : C}

/-- A state with its right leg bent down. -/
def bendR (φ : a' ≅ aᘁ) (δ : b ⟶ c ⊗ a) : b ⊗ a' ⟶ c :=
  δ ▷ a' ≫ (α_ c a a').hom ≫ c ◁ capR φ ≫ (ρ_ c).hom

/-- A dual state with its right leg bent up. -/
def bendR' (φ : a' ≅ aᘁ) (γ : c ⊗ a ⟶ b) : c ⟶ b ⊗ a' :=
  (ρ_ c).inv ≫ c ◁ cupR φ ≫ (α_ c a a').inv ≫ γ ▷ a'

/-- A state with its left leg bent down. -/
def bendL (φ : c' ≅ cᘁ) (δ : b ⟶ c ⊗ a) : c' ⊗ b ⟶ a :=
  c' ◁ δ ≫ (α_ c' c a).inv ≫ capL φ ▷ a ≫ (λ_ a).hom

/-- A dual state with its left leg bent up. -/
def bendL' (φ : c' ≅ cᘁ) (γ : c ⊗ a ⟶ b) : a ⟶ c' ⊗ b :=
  (λ_ a).inv ≫ cupL φ ▷ a ≫ (α_ c' c a).hom ≫ c' ◁ γ

omit [PivotalCategory C] in
/-- Bending up on the right is undone by bending down. -/
theorem bendR'_leftInverse (φ : a' ≅ aᘁ) (γ : c ⊗ a ⟶ b) :
    bendR' φ γ ▷ a ≫ (α_ b a' a).hom ≫ b ◁ capL φ ≫ (ρ_ b).hom = γ := by
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (cupR φ ▷ a) ⊗≫ (γ ▷ (a' ⊗ a) ≫ b ◁ capL φ) ⊗≫ 𝟙 _ := by
      rw [bendR']; monoidal
    _ = 𝟙 _ ⊗≫ c ◁ (cupR φ ▷ a ⊗≫ a ◁ capL φ) ⊗≫ γ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [cupR_capL]; monoidal

omit [PivotalCategory C] in
/-- Bending down on the right is undone by bending up. -/
theorem bendR'_rightInverse (φ : a' ≅ aᘁ) (g : c ⟶ b ⊗ a') :
    bendR' φ (g ▷ a ≫ (α_ b a' a).hom ≫ b ◁ capL φ ≫ (ρ_ b).hom) = g := by
  calc
    _ = 𝟙 _ ⊗≫ (c ◁ cupR φ ≫ g ▷ (a ⊗ a')) ⊗≫ b ◁ capL φ ▷ a' ⊗≫ 𝟙 _ := by
      rw [bendR']; monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ b ◁ (a' ◁ cupR φ ⊗≫ capL φ ▷ a') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [cupR_capL']; monoidal

/-- Bending up on the left is undone by bending down. -/
theorem bendL'_leftInverse (φ : c' ≅ cᘁ) (γ : c ⊗ a ⟶ b) :
    c ◁ bendL' φ γ ≫ (α_ c c' b).inv ≫ capR φ ▷ b ≫ (λ_ b).hom = γ := by
  calc
    _ = 𝟙 _ ⊗≫ c ◁ cupL φ ▷ a ⊗≫ ((c ⊗ c') ◁ γ ≫ capR φ ▷ b) ⊗≫ 𝟙 _ := by
      rw [bendL']; monoidal
    _ = 𝟙 _ ⊗≫ (c ◁ cupL φ ⊗≫ capR φ ▷ c) ▷ a ⊗≫ γ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [cupL_capR]; monoidal

/-- Bending down on the left is undone by bending up. -/
theorem bendL'_rightInverse (φ : c' ≅ cᘁ) (g : a ⟶ c' ⊗ b) :
    bendL' φ (c ◁ g ≫ (α_ c c' b).inv ≫ capR φ ▷ b ≫ (λ_ b).hom) = g := by
  calc
    _ = 𝟙 _ ⊗≫ (cupL φ ▷ a ≫ (c' ⊗ c) ◁ g) ⊗≫ c' ◁ capR φ ▷ b ⊗≫ 𝟙 _ := by
      rw [bendL']; monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (cupL φ ▷ c' ⊗≫ c' ◁ capR φ) ▷ b ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [cupL_capR']; monoidal

/-- Bending down on the right is undone by bending up: every dual state arises by bending. -/
theorem bendR_rightInverse (φ : a' ≅ aᘁ) (g : b ⊗ a' ⟶ c) :
    bendR φ ((ρ_ b).inv ≫ b ◁ cupL φ ≫ (α_ b a' a).inv ≫ g ▷ a) = g := by
  calc
    _ = 𝟙 _ ⊗≫ b ◁ cupL φ ▷ a' ⊗≫ (g ▷ (a ⊗ a') ≫ c ◁ capR φ) ⊗≫ 𝟙 _ := by
      rw [bendR]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (cupL φ ▷ a' ⊗≫ a' ◁ capR φ) ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [cupL_capR']; monoidal

/-- Bending on the right preserves the trace pairing, which passes to the other slot. -/
theorem catTrace_bendR'_comp_bendR (φ : a' ≅ aᘁ) (γ : c ⊗ a ⟶ b) (δ : b ⟶ c ⊗ a) :
    catTrace (bendR' φ γ ≫ bendR φ δ) = catTrace (δ ≫ γ) := by
  rw [catTrace_comp_comm δ γ, catTrace_tensor_eq (γ ≫ δ), rightPartialTrace_cupR_capR φ]
  congr 1
  rw [bendR', bendR]
  monoidal

/-- Bending on the left preserves the trace pairing, which passes to the other slot. -/
theorem catTrace_bendL'_comp_bendL [IsSpherical C] (φ : c' ≅ cᘁ) (γ : c ⊗ a ⟶ b)
    (δ : b ⟶ c ⊗ a) :
    catTrace (bendL' φ γ ≫ bendL φ δ) = catTrace (δ ≫ γ) := by
  rw [catTrace_comp_comm δ γ, IsSpherical.trace_eq, IsSpherical.trace_eq (γ ≫ δ),
    rightCatTrace_tensor_eq (γ ≫ δ), leftPartialTrace_cupL_capL φ]
  congr 1
  rw [bendL', bendL]
  monoidal

/-- Bending on the right is natural in the object that stays. -/
theorem bendR_comp {f X Y : C} (φ : a' ≅ aᘁ) (u : f ⟶ X ⊗ a) (g : X ⟶ Y) :
    bendR φ (u ≫ g ▷ a) = bendR φ u ≫ g := by
  calc
    _ = 𝟙 _ ⊗≫ u ▷ a' ⊗≫ (g ▷ (a ⊗ a') ≫ Y ◁ capR φ) ⊗≫ 𝟙 _ := by
      rw [bendR]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ a' ⊗≫ (X ◁ capR φ ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by rw [bendR]; monoidal

/-- A bending of a composite with the identity on the left leg. -/
theorem bendR_whiskerLeft {d f : C} (φ : a' ≅ aᘁ) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) :
    bendR φ (β ≫ d ◁ δ ≫ (α_ d c a).inv) = β ▷ a' ≫ (α_ d b a').hom ≫ d ◁ bendR φ δ := by
  rw [bendR, bendR]
  monoidal

/-- The transpose of a state, read through the reversals of its three legs. -/
def reversedState {p q r p' q' r' : C} (φp : p' ≅ pᘁ) (φq : q' ≅ qᘁ) (φr : r' ≅ rᘁ)
    (f : r ⟶ q ⊗ p) : p' ⊗ q' ⟶ r' :=
  (φp.hom ⊗ₘ φq.hom) ≫ (rightDualTensorIso q p).inv ≫ fᘁ ≫ φr.inv

variable {p q r p' q' r' : C} (φp : p' ≅ pᘁ) (φq : q' ≅ qᘁ) (φr : r' ≅ rᘁ) (f : r ⟶ q ⊗ p)

/-- Reversing the three legs right, left, right gives the transpose. -/
theorem bendR_bendL'_bendR :
    bendR φq (bendL' φr (bendR φp f)) = reversedState φp φq φr f := by
  have hW : pivotalEvaluation (q ⊗ p) = (q ⊗ p) ◁ (rightDualTensorIso q p).hom ≫
      (𝟙 ((q ⊗ p) ⊗ pᘁ ⊗ qᘁ) ⊗≫ q ◁ pivotalEvaluation p ▷ qᘁ ⊗≫ pivotalEvaluation q) :=
    pivotalEvaluation_tensor q p
  set ψ := (φp.hom ⊗ₘ φq.hom) ≫ (rightDualTensorIso q p).inv with hψ
  calc
    bendR φq (bendL' φr (bendR φp f))
      = 𝟙 _ ⊗≫ (cupL φr ▷ (p' ⊗ q')) ⊗≫ r' ◁ ((f ▷ (p' ⊗ q')) ≫ (q ⊗ p) ◁ ψ ≫
          pivotalEvaluation (q ⊗ p)) ⊗≫ 𝟙 _ := by
      rw [hW, hψ, MonoidalCategory.whiskerLeft_comp (q ⊗ p) (φp.hom ⊗ₘ φq.hom),
        Category.assoc ((q ⊗ p) ◁ (φp.hom ⊗ₘ φq.hom)),
        ← whiskerLeft_comp_assoc (q ⊗ p) (rightDualTensorIso q p).inv, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, bendR, bendR, bendL', capR, capR,
        tensorHom_def]
      calc
        _ = 𝟙 _ ⊗≫ cupL φr ▷ (p' ⊗ q') ⊗≫ r' ◁ f ▷ (p' ⊗ q') ⊗≫
            (r' ⊗ q) ◁ (p ◁ φp.hom) ▷ q' ⊗≫
            (r' ⊗ q) ◁ (pivotalEvaluation p ▷ q' ≫ 𝟙_ C ◁ φq.hom) ⊗≫
            r' ◁ pivotalEvaluation q ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (cupL φr ▷ (p' ⊗ q') ≫ (r' ⊗ r) ◁ (ψ ≫ fᘁ)) ⊗≫
          r' ◁ pivotalEvaluation r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange_assoc, pivotalEvaluation_snake]
      monoidal
    _ = 𝟙 _ ⊗≫ (ψ ≫ fᘁ ≫ φr.inv) ⊗≫ (cupL φr ▷ r' ⊗≫ r' ◁ capR φr) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, capR, ← Category.assoc ψ]
      simp only [MonoidalCategory.whiskerLeft_comp]
      calc
        _ = 𝟙 _ ⊗≫ (ψ ≫ fᘁ) ⊗≫ cupL φr ▷ rᘁ ⊗≫ r' ◁ (r ◁ (φr.inv ≫ φr.hom) ≫
            pivotalEvaluation r) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; monoidal
        _ = 𝟙 _ ⊗≫ (ψ ≫ fᘁ) ⊗≫ (cupL φr ▷ rᘁ ≫ (r' ⊗ r) ◁ φr.inv) ⊗≫
            r' ◁ (r ◁ φr.hom ≫ pivotalEvaluation r) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [cupL_capR', hψ, reversedState]; monoidal

omit [PivotalCategory C] in
/-- Reversing the three legs left, right, left gives the transpose. -/
theorem bendL_bendR'_bendL :
    bendL φp (bendR' φr (bendL φq f)) = reversedState φp φq φr f := by
  let : ExactPairing (q ⊗ p) (pᘁ ⊗ qᘁ) := ExactPairing.tensor
  have hW : (rightDualTensorIso q p).inv ▷ (q ⊗ p) ≫ ε_ (q ⊗ p) (q ⊗ p)ᘁ =
      ε_ (q ⊗ p) (pᘁ ⊗ qᘁ) :=
    rightDualTensorIso_inv_comp_evaluation q p
  set ψ := (φp.hom ⊗ₘ φq.hom) ≫ (rightDualTensorIso q p).inv with hψ
  calc
    bendL φp (bendR' φr (bendL φq f))
      = 𝟙 _ ⊗≫ (p' ⊗ q') ◁ cupR φr ⊗≫ (((p' ⊗ q') ◁ f) ≫ ψ ▷ (q ⊗ p) ≫
          ε_ (q ⊗ p) (q ⊗ p)ᘁ) ▷ r' ⊗≫ 𝟙 _ := by
      rw [hψ, comp_whiskerRight (φp.hom ⊗ₘ φq.hom), Category.assoc, hW,
        tensor_evaluation q p, tensorHom_def]
      calc
        _ = 𝟙 _ ⊗≫ (p' ⊗ q') ◁ cupR φr ⊗≫ (p' ⊗ q') ◁ f ▷ r' ⊗≫
            (p' ◁ (φq.hom ▷ (q ⊗ p ⊗ r') ⊗≫ ε_ q qᘁ ▷ (p ⊗ r')) ≫
              φp.hom ▷ (𝟙_ C ⊗ p ⊗ r')) ⊗≫
            ε_ p pᘁ ▷ r' ⊗≫ 𝟙 _ := by
          rw [bendL, bendL, bendR', capL, capL]; monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (p' ⊗ q') ◁ cupR φr ⊗≫ ((ψ ▷ r ≫ (q ⊗ p)ᘁ ◁ f) ≫
          ε_ (q ⊗ p) (q ⊗ p)ᘁ) ▷ r' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Category.assoc]
    _ = 𝟙 _ ⊗≫ ((p' ⊗ q') ◁ cupR φr ≫ (ψ ≫ fᘁ) ▷ (r ⊗ r')) ⊗≫
          ε_ r rᘁ ▷ r' ⊗≫ 𝟙 _ := by
      rw [Category.assoc, ← rightAdjointMate_comp_evaluation f]; monoidal
    _ = 𝟙 _ ⊗≫ (ψ ≫ fᘁ ≫ φr.inv) ⊗≫ (r' ◁ cupR φr ⊗≫ capL φr ▷ r') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ (ψ ≫ fᘁ) ⊗≫ rᘁ ◁ cupR φr ⊗≫ (((φr.inv ≫ φr.hom) ▷ r) ≫ ε_ r rᘁ) ▷ r'
            ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; monoidal
        _ = 𝟙 _ ⊗≫ (ψ ≫ fᘁ) ⊗≫ (rᘁ ◁ cupR φr ≫ φr.inv ▷ (r ⊗ r')) ⊗≫
            capL φr ▷ r' ⊗≫ 𝟙 _ := by
          rw [capL]; monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [cupR_capL', hψ, reversedState]; monoidal

end Bend

end Canon.StateSum
