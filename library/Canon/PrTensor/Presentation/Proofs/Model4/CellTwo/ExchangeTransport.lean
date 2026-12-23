import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralUnit

/-!
# Exchanges of central systems along maps of the acting objects

A commuting square over an exchange of a central system gives one at every pair of objects that
maps to its own, by naturality of the exchange.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_square_map`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_square_map`: the squares.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace CentralSystem

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q} {A : Type (u + 1)}
  [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (S : CentralSystem B A br) {p q r : Q} {g : p ≤ q}
  {g' : q ≤ r}

/-- A square over the exchange on the left moves along maps of the acting objects. -/
theorem leftExchange_square_map {a a' b b' c : A} (σa : a ⟶ a') (σb : b ⟶ b') (w : a' ⊗ b' ⟶ c)
    (σc : a ⊗ b ⟶ c) (hσ : σc = (σa ▷ b ≫ a' ◁ σb) ≫ w) {X : B.Cell p q g}
    {Y : B.Cell q r g'} {Z₁ : B.Cell p q g} {Z₂ : B.Cell q r g'}
    (la : B.mul le_rfl g ((S.obj p).obj a') X ⟶ Z₁)
    (lb : B.mul le_rfl g' ((S.obj q).obj b') Y ⟶ Z₂) {W T : B.Cell p r (g.trans g')}
    (ν : B.mul g g' Z₁ Z₂ ⟶ T) (m : B.mul g g' X Y ⟶ W)
    (t : B.mul le_rfl (g.trans g') ((S.obj p).obj c) W ⟶ T)
    (h : (S.leftExchange g g' a' b' X Y).hom ≫ B.mulHom g g' la lb ≫ ν =
      B.mulHom le_rfl (g.trans g') ((S.obj p).map w) m ≫ t) :
    (S.leftExchange g g' a b X Y).hom ≫
        B.mulHom g g' (B.mulRight le_rfl g ((S.obj p).map σa) X ≫ la)
          (B.mulRight le_rfl g' ((S.obj q).map σb) Y ≫ lb) ≫ ν =
      B.mulLeft le_rfl (g.trans g') ((S.obj p).obj (a ⊗ b)) m ≫
        B.mulRight le_rfl (g.trans g') ((S.obj p).map σc) W ≫ t := by
  have hn := S.leftExchange_naturality g g' σa σb (𝟙 X) (𝟙 Y)
  have e₀ : B.mulHom g g' (𝟙 X) (𝟙 Y) = 𝟙 _ := by
    simp [Collage.mulHom, Collage.mulLeft, Collage.mulRight]
  rw [e₀] at hn
  simp only [Collage.mulHom_id_right] at hn
  rw [← B.mulHom_comp_assoc, ← reassoc_of% hn, h, hσ,
    (S.obj p).map_comp (σa ▷ b ≫ a' ◁ σb) w, B.mulRight_comp]
  have e : B.mulHom le_rfl (g.trans g') ((S.obj p).map w) m =
      B.mulRight le_rfl (g.trans g') ((S.obj p).map w) (B.mul g g' X Y) ≫
        B.mulLeft le_rfl (g.trans g') ((S.obj p).obj c) m := rfl
  rw [e]
  simp only [Category.assoc]
  rw [← reassoc_of% (B.exchange le_rfl (g.trans g') ((S.obj p).map w) m),
    ← reassoc_of% (B.exchange le_rfl (g.trans g') ((S.obj p).map (σa ▷ b ≫ a' ◁ σb)) m)]

/-- A square over the exchange on the right moves along maps of the acting objects. -/
theorem rightExchange_square_map {a a' b b' c : A} (σa : a ⟶ a') (σb : b ⟶ b') (w : a' ⊗ b' ⟶ c)
    (σc : a ⊗ b ⟶ c) (hσ : σc = (σa ▷ b ≫ a' ◁ σb) ≫ w) {X : B.Cell p q g}
    {Y : B.Cell q r g'} {Z₁ : B.Cell p q g} {Z₂ : B.Cell q r g'}
    (la : B.mul g le_rfl X ((S.obj q).obj a') ⟶ Z₁)
    (lb : B.mul g' le_rfl Y ((S.obj r).obj b') ⟶ Z₂) {W T : B.Cell p r (g.trans g')}
    (ν : B.mul g g' Z₁ Z₂ ⟶ T) (m : B.mul g g' X Y ⟶ W)
    (t : B.mul (g.trans g') le_rfl W ((S.obj r).obj c) ⟶ T)
    (h : (S.rightExchange g g' X Y a' b').hom ≫ B.mulHom g g' la lb ≫ ν =
      B.mulHom (g.trans g') le_rfl m ((S.obj r).map w) ≫ t) :
    (S.rightExchange g g' X Y a b).hom ≫
        B.mulHom g g' (B.mulLeft g le_rfl X ((S.obj q).map σa) ≫ la)
          (B.mulLeft g' le_rfl Y ((S.obj r).map σb) ≫ lb) ≫ ν =
      B.mulRight (g.trans g') le_rfl m ((S.obj r).obj (a ⊗ b)) ≫
        B.mulLeft (g.trans g') le_rfl W ((S.obj r).map σc) ≫ t := by
  have hn := S.rightExchange_naturality g g' (𝟙 X) (𝟙 Y) σa σb
  have e₀ : B.mulHom g g' (𝟙 X) (𝟙 Y) = 𝟙 _ := by
    simp [Collage.mulHom, Collage.mulLeft, Collage.mulRight]
  rw [e₀] at hn
  simp only [Collage.mulHom_id_left] at hn
  rw [← B.mulHom_comp_assoc, ← reassoc_of% hn, h, hσ,
    (S.obj r).map_comp (σa ▷ b ≫ a' ◁ σb) w, B.mulLeft_comp]
  have e : B.mulHom (g.trans g') le_rfl m ((S.obj r).map w) =
      B.mulRight (g.trans g') le_rfl m ((S.obj r).obj (a' ⊗ b')) ≫
        B.mulLeft (g.trans g') le_rfl W ((S.obj r).map w) := rfl
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% (B.exchange (g.trans g') le_rfl m ((S.obj r).map (σa ▷ b ≫ a' ◁ σb)))]

end CentralSystem

end BraidedDualizability.BrTensModel

end
