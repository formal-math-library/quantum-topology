/-
Associativity of the gluing of chosen pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedAssoc
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamAssociator

/-!
# Associativity of gluing in the state-sum system

The value of the associator carries a vector glued in one bracketing from three chosen pieces to
the vector glued in the other: past the two seams it is the regrouping of the three pieces and
their two cylinders.

## Main results

* `PieceChoice.value_associator_glue`: the value of the associator.
* `PieceChoice.assocComp`: **the law of associativity.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.PieceChoice

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- Two chains of isomorphisms with one composite class have one value. -/
theorem value_chain {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f₀ f₁ f₂ f₃ f₄ g₁ : BordismB M N} (P₀ : Piece A B f₀)
    (P₁ : Piece A B f₁) (P₂ : Piece A B f₂) (P₃ : Piece A B f₃) (P₄ : Piece A B f₄)
    (Q₁ : Piece A B g₁) (p₁ : CollarDiffeo f₀ f₁) (p₂ : CollarDiffeo f₁ f₂)
    (p₃ : CollarDiffeo f₂ f₃) {c : Class f₃ f₄} {p₄ : CollarDiffeo f₃ f₄}
    (hc : c = Class.ofDiffeo p₄) (q₁ : CollarDiffeo f₀ g₁) (q₂ : CollarDiffeo g₁ f₄)
    (h : Class.vcomp (Class.ofDiffeo p₁) (Class.vcomp (Class.ofDiffeo p₂)
        (Class.vcomp (Class.ofDiffeo p₃) c)) =
      Class.vcomp (Class.ofDiffeo q₁) (Class.ofDiffeo q₂))
    (Y : B.Letter → Center C) (X : A.Letter → Center C) {x : P₀.space k ⟨r.1, r.2.1⟩ Y X}
    {x₁ : P₁.space k ⟨r.1, r.2.1⟩ Y X} {x₂ : P₂.space k ⟨r.1, r.2.1⟩ Y X}
    {y : Q₁.space k ⟨r.1, r.2.1⟩ Y X} (h₁ : P₀.value k r D P₁ Y X (Class.ofDiffeo p₁) x = x₁)
    (h₂ : P₁.value k r D P₂ Y X (Class.ofDiffeo p₂) x₁ = x₂)
    (hy : P₀.value k r D Q₁ Y X (Class.ofDiffeo q₁) x = y) :
    P₃.value k r D P₄ Y X c (P₂.valueEquiv k r D P₃ Y X hD₀ p₃ x₂) =
      Q₁.valueEquiv k r D P₄ Y X hD₀ q₂ y := by
  subst hc h₁ h₂ hy
  rw [Piece.coe_valueEquiv, Piece.coe_valueEquiv]
  rw [Piece.value_comp k r D P₀ P₁ P₂ Y X hD₀, Piece.value_comp k r D P₀ P₂ P₃ Y X hD₀,
    Piece.value_comp k r D P₀ P₃ P₄ Y X hD₀, Piece.value_comp k r D P₀ Q₁ P₄ Y X hD₀]
  refine LinearMap.congr_fun (congrArg (P₀.value k r D P₄ Y X) ?_) x
  simpa only [← Class.vcomp_ofDiffeo, Class.vcomp_assoc] using h

include hD₀ in
open Classical in
/-- Regrouping carries vectors glued from three pieces in one bracketing to the other. -/
theorem value_glue_assoc_seams {a b c d : FreeMonoidalCategory PUnit.{1}}
    {A : MarkedCurve (circles a)} {B : MarkedCurve (circles b)} {E : MarkedCurve (circles c)}
    {F : MarkedCurve (circles d)} {S₁ : BordismB (circles a) (circles b)}
    {S₂ : BordismB (circles b) (circles c)} {S₃ : BordismB (circles c) (circles d)}
    {P₁ : Piece A B S₁} {P₂ : Piece B E S₂} {P₃ : Piece E F S₃}
    {R₁₂ : Piece A E (BordismB.glue (BordismB.glue S₁ (cylinder (circles b))) S₂)}
    {R₂₃ : Piece B F (BordismB.glue (BordismB.glue S₂ (cylinder (circles c))) S₃)}
    {RA : Piece A F (BordismB.glue (BordismB.glue
      (BordismB.glue (BordismB.glue S₁ (cylinder (circles b))) S₂)
      (cylinder (circles c))) S₃)}
    {RB : Piece A F (BordismB.glue (BordismB.glue S₁ (cylinder (circles b)))
      (BordismB.glue (BordismB.glue S₂ (cylinder (circles c))) S₃))}
    {g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈}
    (h₁₂ : Piece.IsPrismPiece R₁₂ P₁ P₂ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles b))) g₁ g₂)
    (h₂₃ : Piece.IsPrismPiece R₂₃ P₂ P₃ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles c))) g₃ g₄)
    (hA : Piece.IsPrismPiece RA R₁₂ P₃ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles c))) g₅ g₆)
    (hB : Piece.IsPrismPiece RB P₁ R₂₃ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles b))) g₇ g₈)
    {G₁₂ : Glued.{0} k ⟨r.1, r.2.1⟩ P₁ P₂ R₁₂}
    (e₁₂ : G₁₂ = h₁₂.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
      ⟨r.1, r.2.1⟩ r.2.2.1)
    {G₂₃ : Glued.{0} k ⟨r.1, r.2.1⟩ P₂ P₃ R₂₃}
    (e₂₃ : G₂₃ = h₂₃.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
      ⟨r.1, r.2.1⟩ r.2.2.1)
    (Y : F.Letter → Center C) (z' z : E.Letter → Center C)
    (y' y : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ j, z' j ⊗ z j ⟶ 𝟙_ (Center C)) (ψ : ∀ j, y' j ⊗ y j ⟶ 𝟙_ (Center C))
    (u : P₁.space k ⟨r.1, r.2.1⟩ y X) (v : P₂.space k ⟨r.1, r.2.1⟩ z y')
    (w : P₃.space k ⟨r.1, r.2.1⟩ Y z') :
    RA.value k r D RB Y X (Class.ofDiffeo (seamAssocDiffeo S₁ S₂ S₃))
        ((hA.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
            r.2.2.1).glue Y z' z X π
          (G₁₂.glue z y' y X ψ u v) w) =
      (hB.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y y' y X ψ u
        (G₂₃.glue Y z' z y' π v w) := by
  subst e₁₂ e₂₃
  exact Piece.IsPrismPiece.value_glue_assoc.{0} h₁₂ h₂₃ hA hB
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k r D Y z' z y' y X π ψ hD₀
    (seamAssocDiffeo S₁ S₂ S₃) (fun _ => seamAssocDiffeo_first _ _ _ _)
    (fun _ => seamAssocDiffeo_second _ _ _ _) (fun _ => seamAssocDiffeo_third _ _ _ _)
    (fun _ => seamAssocDiffeo_first _ _ _ _) (fun _ => seamAssocDiffeo_cylinder _ _ _ _) u v w

section Whiskered

variable {L₀ L₁ L₂ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L₀} {B : MarkedCurve L₁}
  {E : MarkedCurve L₂} {f f' : BordismB L₀ L₁} {g g' : BordismB L₁ L₂} {P₁ : Piece A B f}
  {P₁' : Piece A B f'} {Q : Piece B E g} {Q' : Piece B E g'}

include hD₀ in
open Classical in
/-- An isomorphism of the second bordism alone carries glued vectors factor by factor. -/
theorem value_glue_refl_left {R : Piece A E (BordismB.glue (BordismB.glue f (cylinder L₁)) g)}
    {R' : Piece A E (BordismB.glue (BordismB.glue f (cylinder L₁)) g')} {gA gR gA' gR'}
    (hR : Piece.IsPrismPiece R P₁ Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder L₁)) gA gR)
    (hR' : Piece.IsPrismPiece R' P₁ Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder L₁)) gA' gR')
    {G' : Glued.{0} k ⟨r.1, r.2.1⟩ P₁ Q' R'}
    (e : G' = hR'.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
      r.2.2.1)
    (q : CollarDiffeo g g') (Y : E.Letter → Center C) (z' z : B.Letter → Center C)
    (X : A.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (a : P₁.space k ⟨r.1, r.2.1⟩ z X) (b : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y X
        (Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl f) (CollarDiffeo.refl _)) q))
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y z' z X π a b) =
      G'.glue Y z' z X π a (Q.valueEquiv k r D Q' Y z' hD₀ q b) := by
  subst e
  rw [Piece.coe_valueEquiv]
  refine (Piece.IsPrismPiece.value_glue.{0} k r D hR (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl
    rfl
    (CollarDiffeo.refl f) q _
    (fun _ => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (fun _ => glueDiffeo_glueR _ _ _)
    (fun _ => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    Y z' z X π a b).trans ?_
  exact congrArg (fun x => (hR'.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
      rfl k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π x (Q.value k r D Q' Y z' (Class.ofDiffeo q) b))
    ((LinearMap.congr_fun (congrArg _ (Class.ofDiffeo_refl f)) a).trans
      (LinearMap.congr_fun (Piece.value_refl k r D P₁ _ _ hD₀) a))

include hD₀ in
open Classical in
/-- An isomorphism of the first bordism alone carries glued vectors factor by factor. -/
theorem value_glue_refl_right {R : Piece A E (BordismB.glue (BordismB.glue f (cylinder L₁)) g)}
    {R' : Piece A E (BordismB.glue (BordismB.glue f' (cylinder L₁)) g)} {gA gR gA' gR'}
    (hR : Piece.IsPrismPiece R P₁ Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder L₁)) gA gR)
    (hR' : Piece.IsPrismPiece R' P₁' Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder L₁)) gA' gR')
    {G' : Glued.{0} k ⟨r.1, r.2.1⟩ P₁' Q R'}
    (e : G' = hR'.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
      r.2.2.1)
    (q : CollarDiffeo f f') (Y : E.Letter → Center C) (z' z : B.Letter → Center C)
    (X : A.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (a : P₁.space k ⟨r.1, r.2.1⟩ z X) (b : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y X
        (Class.ofDiffeo (glueDiffeo (glueDiffeo q (CollarDiffeo.refl _)) (CollarDiffeo.refl g)))
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y z' z X π a b) =
      G'.glue Y z' z X π (P₁.valueEquiv k r D P₁' z X hD₀ q a) b := by
  subst e
  rw [Piece.coe_valueEquiv]
  refine (Piece.IsPrismPiece.value_glue.{0} k r D hR (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl
    rfl
    q (CollarDiffeo.refl g) _
    (fun _ => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (fun _ => glueDiffeo_glueR _ _ _)
    (fun _ => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    Y z' z X π a b).trans ?_
  exact congrArg (fun x => (hR'.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
      rfl k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π (P₁.value k r D P₁' z X (Class.ofDiffeo q) a) x)
    ((LinearMap.congr_fun (congrArg _ (Class.ofDiffeo_refl g)) b).trans
      (LinearMap.congr_fun (Piece.value_refl k r D Q _ _ hD₀) b))

end Whiskered

include hD₀ in
open Classical in
/-- Vectors glued from three pieces in two bracketings, read through isomorphisms of the composites
with one composite class, correspond. -/
theorem value_glue_reassociate {a b c d : FreeMonoidalCategory PUnit.{1}}
    {A : MarkedCurve (circles a)} {B : MarkedCurve (circles b)} {E : MarkedCurve (circles c)}
    {F : MarkedCurve (circles d)} {S₁ : BordismB (circles a) (circles b)}
    {S₂ : BordismB (circles b) (circles c)} {S₃ : BordismB (circles c) (circles d)}
    {S₁₂ : BordismB (circles a) (circles c)} {S₂₃ : BordismB (circles b) (circles d)}
    {SL SR : BordismB (circles a) (circles d)}
    {P₁ : Piece A B S₁} {P₂ : Piece B E S₂} {P₃ : Piece E F S₃}
    {J₁₂ : Piece A E (BordismB.glue (BordismB.glue S₁ (cylinder (circles b))) S₂)}
    {J₂₃ : Piece B F (BordismB.glue (BordismB.glue S₂ (cylinder (circles c))) S₃)}
    {Q₁₂ : Piece A E S₁₂} {Q₂₃ : Piece B F S₂₃}
    {JL : Piece A F (BordismB.glue (BordismB.glue S₁ (cylinder (circles b))) S₂₃)}
    {JR : Piece A F (BordismB.glue (BordismB.glue S₁₂ (cylinder (circles c))) S₃)}
    (QL : Piece A F SL) (QR : Piece A F SR)
    {g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈}
    (h₁₂ : Piece.IsPrismPiece J₁₂ P₁ P₂ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles b))) g₁ g₂)
    (h₂₃ : Piece.IsPrismPiece J₂₃ P₂ P₃ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles c))) g₃ g₄)
    (hL : Piece.IsPrismPiece JL P₁ Q₂₃ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles b))) g₅ g₆)
    (hR : Piece.IsPrismPiece JR Q₁₂ P₃ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (cylinder (circles c))) g₇ g₈)
    {G₁₂ : Glued.{0} k ⟨r.1, r.2.1⟩ P₁ P₂ J₁₂}
    (e₁₂ : G₁₂ = h₁₂.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
      ⟨r.1, r.2.1⟩ r.2.2.1)
    {G₂₃ : Glued.{0} k ⟨r.1, r.2.1⟩ P₂ P₃ J₂₃}
    (e₂₃ : G₂₃ = h₂₃.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
      ⟨r.1, r.2.1⟩ r.2.2.1)
    {HL : Glued.{0} k ⟨r.1, r.2.1⟩ P₁ Q₂₃ JL}
    (eL : HL = hL.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
      ⟨r.1, r.2.1⟩ r.2.2.1)
    {HR : Glued.{0} k ⟨r.1, r.2.1⟩ Q₁₂ P₃ JR}
    (eR : HR = hR.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
      ⟨r.1, r.2.1⟩ r.2.2.1)
    (s₁₂ : CollarDiffeo (BordismB.glue (BordismB.glue S₁ (cylinder (circles b))) S₂) S₁₂)
    (s₂₃ : CollarDiffeo (BordismB.glue (BordismB.glue S₂ (cylinder (circles c))) S₃) S₂₃)
    (sL : CollarDiffeo (BordismB.glue (BordismB.glue S₁ (cylinder (circles b))) S₂₃) SL)
    (sR : CollarDiffeo (BordismB.glue (BordismB.glue S₁₂ (cylinder (circles c))) S₃) SR)
    (c₀ : Class SL SR) {q : CollarDiffeo SL SR} (hq : c₀ = Class.ofDiffeo q)
    (hclass : Class.vcomp (Class.ofDiffeo (seamAssocDiffeo S₁ S₂ S₃))
        (Class.vcomp
          (Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl S₁) (CollarDiffeo.refl _))
            s₂₃))
          (Class.vcomp (Class.ofDiffeo sL) c₀)) =
      Class.vcomp
        (Class.ofDiffeo (glueDiffeo (glueDiffeo s₁₂ (CollarDiffeo.refl _))
          (CollarDiffeo.refl S₃)))
        (Class.ofDiffeo sR))
    (Y : F.Letter → Center C) (z' z : E.Letter → Center C)
    (y' y : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ j, z' j ⊗ z j ⟶ 𝟙_ (Center C)) (ψ : ∀ j, y' j ⊗ y j ⟶ 𝟙_ (Center C))
    (u : P₁.space k ⟨r.1, r.2.1⟩ y X) (v : P₂.space k ⟨r.1, r.2.1⟩ z y')
    (w : P₃.space k ⟨r.1, r.2.1⟩ Y z') :
    QL.value k r D QR Y X c₀ (JL.valueEquiv k r D QL Y X hD₀ sL
        (HL.glue Y y' y X ψ u
          (J₂₃.valueEquiv k r D Q₂₃ Y y' hD₀ s₂₃ (G₂₃.glue Y z' z y' π v w)))) =
      JR.valueEquiv k r D QR Y X hD₀ sR
        (HR.glue Y z' z X π
          (J₁₂.valueEquiv k r D Q₁₂ z X hD₀ s₁₂ (G₁₂.glue z y' y X ψ u v)) w) := by
  refine (Piece.exists_isPrismPiece (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) J₁₂ P₃).elim fun RA h => h.elim fun g₉ h => h.elim fun g₁₀ hA => ?_
  refine (Piece.exists_isPrismPiece (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) P₁ J₂₃).elim fun RB h => h.elim fun g₁₁ h => h.elim fun g₁₂ hB => ?_
  exact value_chain D hD₀ RA RB JL QL QR JR _ _ sL hq _ sR hclass Y X
    (value_glue_assoc_seams D hD₀ h₁₂ h₂₃ hA hB e₁₂ e₂₃ Y z' z y' y X π ψ u v w)
    (value_glue_refl_left D hD₀ hB hL eL s₂₃ Y y' y X ψ u _)
    (value_glue_refl_right D hD₀ hA hR eR s₁₂ Y z' z X π _ w)

open Classical in
/-- **The value of the associator** carries a vector glued from three pieces in one bracketing to
the one glued in the other. -/
theorem value_associator_glue {a b c d : FreeMonoidalCategory PUnit.{1}}
    (f : BinarySentence G₁ c d) (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b)
    (X : WordColour κ.Colour a) (y : WordColour κ.Colour b) (z : WordColour κ.Colour c)
    (Y : WordColour κ.Colour d) (u : colourSpace r κ (P.piece f'') X y)
    (v : colourSpace r κ (P.piece f') y z) (w : colourSpace r κ (P.piece f) z Y) :
    (P.piece ((f.comp f').comp f'')).value k r D (P.piece (f.comp (f'.comp f'')))
        (κ.obj ∘ letterColour d Y) (κ.dual ∘ letterColour a X)
        (Bicategory.associator ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f'')
          ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f')
          ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f)).inv
        (P.glue D hD₀ (f.comp f') f'' X y Y u (P.glue D hD₀ f f' y z Y v w)) =
      P.glue D hD₀ f (f'.comp f'') X z Y (P.glue D hD₀ f' f'' X y z u v) w := by
  refine (IsDiffeoClass.iso_inv _ (isDiffeoClass_associator
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f'')
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f')
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f))).elim fun q hq => ?_
  refine (P.exists_glued_eq f' f'').elim fun g₁ h => h.elim fun g₂ h => h.elim fun h₁₂ e₁₂ => ?_
  refine (P.exists_glued_eq f f').elim fun g₃ h => h.elim fun g₄ h => h.elim fun h₂₃ e₂₃ => ?_
  refine (P.exists_glued_eq (f.comp f') f'').elim fun g₉ h =>
    h.elim fun g₁₀ h => h.elim fun hL eL => ?_
  refine (P.exists_glued_eq f (f'.comp f'')).elim fun g₁₁ h =>
    h.elim fun g₁₂ h => h.elim fun hT eT => ?_
  simp only [glue, joinedGlue, seamEquiv, LinearMap.compr₂_apply, LinearEquiv.coe_toLinearMap]
  have t := value_glue_reassociate D hD₀ (P.piece ((f.comp f').comp f''))
    (P.piece (f.comp (f'.comp f''))) h₁₂ h₂₃ hL hT e₁₂ e₂₃ eL eT
    (seamDiffeo _ _) (seamDiffeo _ _) (seamDiffeo _ _) (seamDiffeo _ _) _ hq
    (ofDiffeo_seamAssocDiffeo _ _ _) (κ.obj ∘ letterColour d Y) (κ.dual ∘ letterColour c z)
    (κ.obj ∘ letterColour c z) (κ.dual ∘ letterColour b y) (κ.obj ∘ letterColour b y)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour c z j))
    (fun j => κ.pairing (letterColour b y j)) u v w
  convert t using 2

/-- **Gluing is associative** up to the value of the associator. -/
theorem assocComp [Unique A₀.Letter] {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}},
      BinarySentence G₁ a b → BinarySentence G₁ a b → Type}
    (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
      ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
        (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
    {a b c d : FreeMonoidalCategory PUnit.{1}}
    (f : BinarySentence G₁ c d) (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b)
    (X : WordColour κ.Colour a) (y : WordColour κ.Colour b) (z : WordColour κ.Colour c)
    (Y : WordColour κ.Colour d) (u : (P.system D hD₀ t₂).space f'' X y)
    (v : (P.system D hD₀ t₂).space f' y z) (w : (P.system D hD₀ t₂).space f z Y) :
    (P.system D hD₀ t₂).act (.ofSym (.assocComp f f' f'')) X Y
        ((P.system D hD₀ t₂).glue (f.comp f') f'' X y Y u
          ((P.system D hD₀ t₂).glue f f' y z Y v w)) =
      (P.system D hD₀ t₂).glue f (f'.comp f'') X z Y
        ((P.system D hD₀ t₂).glue f' f'' X y z u v) w :=
  P.value_associator_glue D hD₀ f f' f'' X y z Y u v w

end ShortProofs.TuraevViroExtended.Pieces.PieceChoice

end
