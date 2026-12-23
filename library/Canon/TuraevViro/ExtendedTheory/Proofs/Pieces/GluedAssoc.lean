/-
The two groupings of three glued pieces have one state.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPullback
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedReplaceRight
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PrismAssoc
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueRelabel
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedAssoc

/-!
# Associativity of glued states

Three pieces glued along two curves in the two groupings have one triangulation, banded along
both curves.  The bands of the two curves commute, so an isomorphism of the composites that
respects the pieces and the prisms carries the glued state of one grouping to that of the other.

## Main results

* `Piece.IsPrismPiece.value_glue_assoc`: **the glued states of the two groupings.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open ShortProofs.TuraevViro (IsPart IsDisjointUnion)
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

namespace Piece.IsPrismPiece

open TwoBordism (Class)

variable {L₀ L₁ L₂ L₃ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L₀}
  {B : MarkedCurve L₁} {E : MarkedCurve L₂} {F : MarkedCurve L₃}
  {f : BordismB L₀ L₁} {g : BordismB L₁ L₂} {h : BordismB L₂ L₃} {fg : BordismB L₀ L₂}
  {gh : BordismB L₁ L₃} {k₁ k₂ : BordismB L₀ L₃}
  {P : Piece A B f} {Q : Piece B E g} {S : Piece E F h} {R₁₂ : Piece A E fg}
  {R₂₃ : Piece B F gh} {R₁ : Piece A F k₁} {R₂ : Piece A F k₂}
  {jP : f.carrier → fg.carrier} {jQ : g.carrier → fg.carrier}
  {jT : PrismSpace 1 L₁.carrier → fg.carrier}
  {gA : Fin P.T.numVertices → Fin R₁₂.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R₁₂.T.numVertices}
  {lQ : g.carrier → gh.carrier} {lS : h.carrier → gh.carrier}
  {lT : PrismSpace 1 L₂.carrier → gh.carrier}
  {hA : Fin Q.T.numVertices → Fin R₂₃.T.numVertices}
  {hR : Fin S.T.numVertices → Fin R₂₃.T.numVertices}
  {JP : fg.carrier → k₁.carrier} {JS : h.carrier → k₁.carrier}
  {JT : PrismSpace 1 L₂.carrier → k₁.carrier}
  {GA : Fin R₁₂.T.numVertices → Fin R₁.T.numVertices}
  {GR : Fin S.T.numVertices → Fin R₁.T.numVertices}
  {KP : f.carrier → k₂.carrier} {KQ : gh.carrier → k₂.carrier}
  {KT : PrismSpace 1 L₁.carrier → k₂.carrier}
  {HA : Fin P.T.numVertices → Fin R₂.T.numVertices}
  {HR : Fin R₂₃.T.numVertices → Fin R₂.T.numVertices}
  (h₁₂ : IsPrismPiece R₁₂ P Q jP jQ jT gA gR) (h₂₃ : IsPrismPiece R₂₃ Q S lQ lS lT hA hR)
  (h₁ : IsPrismPiece R₁ R₁₂ S JP JS JT GA GR) (h₂ : IsPrismPiece R₂ P R₂₃ KP KQ KT HA HR)
  {y₁₂ : BordismB L₀ L₁} {a₁₂ : f.carrier → y₁₂.carrier}
  {c₁₂ : (BordismB.cylinder L₁).carrier → y₁₂.carrier} {b₁₂ : y₁₂.carrier → fg.carrier}
  (hG₁₂ : BordismB.IsGluing f (BordismB.cylinder L₁) y₁₂ a₁₂ c₁₂)
  (hG₁₂' : BordismB.IsGluing y₁₂ g fg b₁₂ jQ) (hjP : jP = b₁₂ ∘ a₁₂)
  {y₂₃ : BordismB L₁ L₂} {a₂₃ : g.carrier → y₂₃.carrier}
  {c₂₃ : (BordismB.cylinder L₂).carrier → y₂₃.carrier} {b₂₃ : y₂₃.carrier → gh.carrier}
  (hG₂₃ : BordismB.IsGluing g (BordismB.cylinder L₂) y₂₃ a₂₃ c₂₃)
  (hG₂₃' : BordismB.IsGluing y₂₃ h gh b₂₃ lS) (hlQ : lQ = b₂₃ ∘ a₂₃)
  {y₁ : BordismB L₀ L₂} {a₁ : fg.carrier → y₁.carrier}
  {c₁ : (BordismB.cylinder L₂).carrier → y₁.carrier} {b₁ : y₁.carrier → k₁.carrier}
  (hG₁ : BordismB.IsGluing fg (BordismB.cylinder L₂) y₁ a₁ c₁)
  (hG₁' : BordismB.IsGluing y₁ h k₁ b₁ JS) (hJP : JP = b₁ ∘ a₁)
  {y₂ : BordismB L₀ L₁} {a₂ : f.carrier → y₂.carrier}
  {c₂ : (BordismB.cylinder L₁).carrier → y₂.carrier} {b₂ : y₂.carrier → k₂.carrier}
  (hG₂ : BordismB.IsGluing f (BordismB.cylinder L₁) y₂ a₂ c₂)
  (hG₂' : BordismB.IsGluing y₂ gh k₂ b₂ KQ) (hKP : KP = b₂ ∘ a₂)
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  (Y : F.Letter → Center C) (zE' zE : E.Letter → Center C) (zB' zB : B.Letter → Center C)
  (X : A.Letter → Center C) (πE : ∀ e, zE' e ⊗ zE e ⟶ 𝟙_ (Center C))
  (πB : ∀ b, zB' b ⊗ zB b ⟶ 𝟙_ (Center C))

section Nested

variable
  {τ : Fin R₁.surface.triangulation.numVertices ≃ Fin R₂.surface.triangulation.numVertices}
  {b : Fin R₂₃.surface.triangulation.numVertices → Fin R₁.surface.triangulation.numVertices}
  (eA : ∀ x, τ (R₁₂.surfaceMap R₁ GA (P.surfaceMap R₁₂ gA x)) = P.surfaceMap R₂ HA x)
  (hτb : ∀ x, τ (b x) = R₂₃.surfaceMap R₂ HR x)
  (hiS : b ∘ S.surfaceMap R₂₃ hR = S.surfaceMap R₁ GR)
  (hiQ : b ∘ Q.surfaceMap R₂₃ hA = R₁₂.surfaceMap R₁ GA ∘ Q.surfaceMap R₁₂ gR)

open Classical in
include h₁₂ h₂₃ h₂ eA hτb hiS hiQ in
/-- **The parts of the two groupings meet in the three surfaces**, read in either grouping. -/
theorem mem_nested_iff :
    (∀ s, s ∈ (bandComplex
        (imageUnion P.complex R₂₃.complex (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) b)
        (imageUnion R₁₂.complex S.complex (R₁₂.surfaceMap R₁ GA) (S.surfaceMap R₁ GR))
        (R₁₂.surfaceMap R₁ GA ∘ R₁₂.outVertex) (S.surfaceMap R₁ GR ∘ S.inVertex) E.letter
        (∅ : Set E.Letter)).faces ↔
      (∃ t ∈ S.complex.faces, t.image (S.surfaceMap R₁ GR) = s) ∨
        ∃ t ∈ (imageUnion P.complex Q.complex (P.surfaceMap R₁₂ gA)
          (Q.surfaceMap R₁₂ gR)).faces, t.image (R₁₂.surfaceMap R₁ GA) = s) ∧
    ∀ s, s ∈ (bandComplex
        (imageUnion R₁₂.complex S.complex (R₁₂.surfaceMap R₁ GA) (S.surfaceMap R₁ GR))
        (imageUnion P.complex R₂₃.complex (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) b)
        ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex) (b ∘ R₂₃.inVertex) B.letter
        (∅ : Set B.Letter)).faces ↔
      (∃ t ∈ P.complex.faces, t.image (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) = s) ∨
        ∃ t ∈ (imageUnion Q.complex S.complex (Q.surfaceMap R₂₃ hA)
          (S.surfaceMap R₂₃ hR)).faces, t.image b = s := by
  have hp₁₂ := h₁₂.isPrismGlued
  have hp₂₃ := h₂₃.isPrismGlued
  have hinter := fun s => imageUnion_inter_iff (KP := P.complex) (KQ := Q.complex)
    (KS := S.complex) (K₁ := R₁₂.complex) (K₂ := R₂₃.complex) (a := R₁₂.surfaceMap R₁ GA) (b := b)
    (p := P.surfaceMap R₁₂ gA) (q₁ := Q.surfaceMap R₁₂ gR) (q₂ := Q.surfaceMap R₂₃ hA)
    (s₂ := S.surfaceMap R₂₃ hR) (fun t ht => (hp₁₂.faces_iff _).2 (Or.inl ⟨t, ht, rfl⟩))
    (fun t ht => (hp₁₂.faces_iff _).2 (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
    (fun t ht => (hp₂₃.faces_iff _).2 (Or.inl ⟨t, ht, rfl⟩))
    (fun t ht => (hp₂₃.faces_iff _).2 (Or.inr (Or.inl ⟨t, ht, rfl⟩))) hiQ hp₁₂.cover
    (fun y z e => (h₂.isPrismGlued.lt y z).ne
      (((eA y).symm.trans ((congrArg τ e).trans (hτb z)))).symm)
    h₁₂.full_right s
  rw [hiS] at hinter
  refine ⟨fun s => ?_, fun s => ?_⟩
  · refine Iff.trans ⟨fun hs => ⟨hs.1, hs.2.resolve_right fun ⟨j, hj, _⟩ => hj⟩,
      fun hs => ⟨hs.1, Or.inl hs.2⟩⟩ ((hinter s).trans ?_)
    constructor
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩ | hs)
      · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, Finset.image_image.trans he⟩
      · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, Finset.image_image.trans he⟩
      · exact Or.inl hs
    · rintro (hs | ⟨_, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, he⟩)
      · exact Or.inr (Or.inr hs)
      · exact Or.inl ⟨t, ht, Finset.image_image.symm.trans he⟩
      · exact Or.inr (Or.inl ⟨t, ht, Finset.image_image.symm.trans he⟩)
  · refine Iff.trans ⟨fun hs => ⟨hs.2.resolve_right fun ⟨j, hj, _⟩ => hj, hs.1⟩,
      fun hs => ⟨hs.2, Or.inl hs.1⟩⟩ ((hinter s).trans ?_)
    rw [← hiQ, ← hiS]
    constructor
    · rintro (hs | ⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, Finset.image_image.trans he⟩
      · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, Finset.image_image.trans he⟩
    · rintro (hs | ⟨_, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, he⟩)
      · exact Or.inl hs
      · exact Or.inr (Or.inl ⟨t, ht, Finset.image_image.symm.trans he⟩)
      · exact Or.inr (Or.inr ⟨t, ht, Finset.image_image.symm.trans he⟩)

open Classical in
include h₁₂ h₂₃ h₁ hiQ in
/-- The rims of the two curves are apart. -/
theorem nested_apart (u : Fin E.triangulation.numVertices) (w : Fin B.triangulation.numVertices) :
    (R₁₂.surfaceMap R₁ GA ∘ R₁₂.outVertex) u ≠
        ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex) w ∧
      (R₁₂.surfaceMap R₁ GA ∘ R₁₂.outVertex) u ≠ (b ∘ R₂₃.inVertex) w ∧
      (S.surfaceMap R₁ GR ∘ S.inVertex) u ≠
        ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex) w ∧
      (S.surfaceMap R₁ GR ∘ S.inVertex) u ≠ (b ∘ R₂₃.inVertex) w := by
  have hp₁₂ := h₁₂.isPrismGlued
  have hp₁ := h₁.isPrismGlued
  simp only [Function.comp_apply]
  rw [h₂₃.inVertex_eq, ← Function.comp_apply (f := b), hiQ, Function.comp_apply]
  refine ⟨fun e => ?_, fun e => ?_, fun e => (hp₁.lt _ _).ne e, fun e => (hp₁.lt _ _).ne e⟩
  · rw [h₁₂.outVertex_eq] at e
    exact (hp₁₂.lt _ _).ne (hp₁.strictMono_left.injective e)
  · rw [h₁₂.outVertex_eq] at e
    exact Q.inVertex_ne_outVertex w u
      (hp₁₂.strictMono_right.injective (hp₁.strictMono_left.injective e)).symm

end Nested

include h₁₂ h₂₃ h₁ h₂ hG₁₂ hG₁₂' hjP hG₂₃ hG₂₃' hlQ hG₁ hG₁' hJP in
open Classical in
set_option maxHeartbeats 800000 in
-- the insertions and unions of the two groupings are long terms
/-- **The glued state of the first grouping** is that of the second, banded on the first piece. -/
theorem coe_glue_assoc
    {τ : Fin R₁.surface.triangulation.numVertices ≃ Fin R₂.surface.triangulation.numVertices}
    {b : Fin R₂₃.surface.triangulation.numVertices → Fin R₁.surface.triangulation.numVertices}
    (eA : ∀ x, τ (R₁₂.surfaceMap R₁ GA (P.surfaceMap R₁₂ gA x)) = P.surfaceMap R₂ HA x)
    (hτb : ∀ x, τ (b x) = R₂₃.surfaceMap R₂ HR x)
    (hiS : b ∘ S.surfaceMap R₂₃ hR = S.surfaceMap R₁ GR)
    (hiQ : b ∘ Q.surfaceMap R₂₃ hA = R₁₂.surfaceMap R₁ GA ∘ Q.surfaceMap R₁₂ gR)
    (hB' : IsBanded R₁.complex R₁.orderings
      (imageUnion P.complex R₂₃.complex (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) b)
      (partOrientation R₁.orderings
        (imageUnion P.complex R₂₃.complex (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) b))
      ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex) (b ∘ R₂₃.inVertex) B.letter
      Q.inSuccessor)
    {U₂ : DiscClosure (bandComplex R₁.complex
        (imageUnion P.complex R₂₃.complex (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) b)
        ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex) (b ∘ R₂₃.inVertex) B.letter
        (∅ : Set B.Letter))
      (bandOrientation R₁.complex R₁.orderings
        (imageUnion P.complex R₂₃.complex (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) b)
        ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex) (b ∘ R₂₃.inVertex) B.letter
        (∅ : Set B.Letter))
      (bandMarked R₁.surface.marked ((R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) ∘ P.outVertex)
        (b ∘ R₂₃.inVertex) B.mark (∅ : Set B.Letter))}
    (hu₂ : IsDisjointUnion U₂ R₂₃.surface.closure P.surface.closure b
      (R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) (rightDisc (A := A) (B := B) (E := F))
      (leftDisc (A := A) (B := B) (E := F)))
    (x : P.space k ⟨r.1, r.2.1⟩ zB X) (y : Q.space k ⟨r.1, r.2.1⟩ zE zB')
    (z : S.space k ⟨r.1, r.2.1⟩ Y zE') :
    ((h₁.glued.{s} hG₁ hG₁' hJP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y zE' zE X πE
        ((h₁₂.glued.{s} hG₁₂ hG₁₂' hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue zE zB' zB X πB x y) z :
      R₁.surface.closure.space k (Sum.elim Y X)) =
      hB'.insertion k ⟨r.1, r.2.1⟩ B.letter_mark R₁.surface.closure U₂
        (fun j => bandShape Q.inSuccessor (B.mark j)) (fun j => bandOrder Q.inSuccessor (B.mark j))
        (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j)) (Glued.joinColours Y zB' zB X) πB
        (hu₂.spaceUnion k (Glued.joinColours Y zB' zB X)
          (spaceCast k R₂₃.surface.closure (Glued.joinColours_right Y zB' zB X)
              ((h₂₃.glued.{s} hG₂₃ hG₂₃' hlQ k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y zE' zE zB' πE y z).1 ⊗ₜ
            spaceCast k P.surface.closure (Glued.joinColours_left Y zB' zB X) x.1)) := by
  have hb₁₂ := h₁₂.banded_inSuccessor hG₁₂ hG₁₂' hjP
  have hb₂₃ := h₂₃.banded_inSuccessor hG₂₃ hG₂₃' hlQ
  have hE := h₁.banded_inSuccessor hG₁ hG₁' hJP
  have hu₁ : IsDisjointUnion (h₁.partClosure hG₁ hG₁' hJP) _ _ _ _ _ _ :=
    (h₁.exists_partClosure (h₁.orderings_of_isGluing hG₁ hG₁' hJP).1
    (h₁.orderings_of_isGluing hG₁ hG₁' hJP).2 hE).choose_spec
  have hu₁₂ : IsDisjointUnion (h₁₂.partClosure hG₁₂ hG₁₂' hjP) _ _ _ _ _ _ :=
    (h₁₂.exists_partClosure (h₁₂.orderings_of_isGluing hG₁₂ hG₁₂' hjP).1
    (h₁₂.orderings_of_isGluing hG₁₂ hG₁₂' hjP).2 hb₁₂).choose_spec
  have hu₂₃ : IsDisjointUnion (h₂₃.partClosure hG₂₃ hG₂₃' hlQ) _ _ _ _ _ _ :=
    (h₂₃.exists_partClosure (h₂₃.orderings_of_isGluing hG₂₃ hG₂₃' hlQ).1
    (h₂₃.orderings_of_isGluing hG₂₃ hG₂₃' hlQ).2 hb₂₃).choose_spec
  -- where the surfaces lie
  let a := R₁₂.surfaceMap R₁ GA
  obtain ⟨hK₁, hK₂⟩ := mem_nested_iff h₁₂ h₂₃ h₂ eA hτb hiS hiQ
  have hdisj := nested_apart h₁₂ h₂₃ h₁ hiQ
  -- the colours of all discs
  let W : (F.Letter ⊕ A.Letter) ⊕ {x : E.Letter ⊕ B.Letter // x ∉ (∅ : Set _)} × Bool →
      Center C := Sum.elim (Sum.elim Y X) fun x =>
    cond x.2 (Sum.elim zE zB x.1.1) (Sum.elim zE' zB' x.1.1)
  let πW : ∀ x : E.Letter ⊕ B.Letter, W (rimDisc x false) ⊗ W (rimDisc x true) ⟶ 𝟙_ (Center C) :=
    fun x => Sum.rec (motive := fun x => W (rimDisc x false) ⊗ W (rimDisc x true) ⟶ 𝟙_ (Center C))
      πE πB x
  have cS : Sum.elim Y zE' = W ∘ rightBase ∘ Sum.inl ∘ rightDisc (A := A) (B := E) (E := F) :=
    funext fun c => by rcases c with c | c <;> rfl
  have cQ : Sum.elim zE zB' = W ∘ rightBase ∘ Sum.map (leftDisc (A := A) (B := E) (E := F)) id ∘
      rightDisc (A := A) (B := B) (E := E) :=
    funext fun c => by rcases c with c | c <;> rfl
  have cP : Sum.elim zB X = W ∘ rightBase ∘ Sum.map (leftDisc (A := A) (B := E) (E := F)) id ∘
      leftDisc (A := A) (B := B) (E := E) :=
    funext fun c => by rcases c with c | c <;> rfl
  have gS : IsBanded.leftBase ∘ Sum.map (rightDisc (A := A) (B := B) (E := F)) id ∘
      rightDisc (A := B) (B := E) (E := F) =
      rightBase (ι := F.Letter ⊕ A.Letter) ∘ Sum.inl ∘ rightDisc (A := A) (B := E) (E := F) :=
    funext fun c => by rcases c with c | c <;> rfl
  have gQ : IsBanded.leftBase ∘ Sum.map (rightDisc (A := A) (B := B) (E := F)) id ∘
      leftDisc (A := B) (B := E) (E := F) =
      rightBase (ι := F.Letter ⊕ A.Letter) ∘ Sum.map (leftDisc (A := A) (B := E) (E := F)) id ∘
        rightDisc (A := A) (B := B) (E := E) :=
    funext fun c => by rcases c with c | c <;> rfl
  have gP : IsBanded.leftBase ∘ Sum.inl ∘ leftDisc (A := A) (B := B) (E := F) =
      rightBase (ι := F.Letter ⊕ A.Letter) ∘ Sum.map (leftDisc (A := A) (B := E) (E := F)) id ∘
        leftDisc (A := A) (B := B) (E := E) :=
    funext fun c => by rcases c with c | c <;> rfl
  have key := IsBanded.insertion_assoc k ⟨r.1, r.2.1⟩ hE hB' hdisj E.letter_mark B.letter_mark
    R₁.surface.closure (fun j => isShapeOf_bandShape S.inSuccessor (E.mark j))
    (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j)) (h₁.partClosure hG₁ hG₁' hJP) U₂
    (h₁₂ := hb₁₂) (U₁₂ := h₁₂.partClosure hG₁₂ hG₁₂' hjP) (h₂₃ := hb₂₃)
    (U₂₃ := h₂₃.partClosure hG₂₃ hG₂₃' hlQ) r.2.2.1 S.isCoherent_surface P.isCoherent_surface
    hu₁ hu₂ hu₁₂ hu₂₃ hK₁ hK₂ (fun u => rfl)
    (fun u => (congrArg b (h₂₃.inVertex_eq u)).trans (congrFun hiQ _))
    (fun u => (congrArg a (h₁₂.outVertex_eq u)).trans (congrFun hiQ _).symm)
    (fun u => (congrFun hiS _).symm) (marked_of_isPart hu₁.left) (marked_of_isPart hu₁.right)
    (marked_of_isPart hu₂.right) (marked_of_isPart hu₂.left) hiS hiQ rfl
    gS gQ gP W πW
    (spaceCast k S.surface.closure cS z.1) (spaceCast k Q.surface.closure cQ y.1)
    (spaceCast k P.surface.closure cP x.1)
  rw [Glued.coe_glue, Glued.coe_glue, Glued.coe_glue]
  have hY₁ : (W ∘ rightBase) ∘ Sum.inl = Glued.joinColours Y zE' zE X := funext fun c => by
    rcases c with (c | c) | ⟨⟨c, hc⟩, _ | _⟩ <;> rfl
  have hY₁₂ : (W ∘ rightBase) ∘ Sum.map (leftDisc (A := A) (B := E) (E := F)) id =
      Glued.joinColours zE zB' zB X := funext fun c => by
    rcases c with (c | c) | ⟨⟨c, hc⟩, _ | _⟩ <;> rfl
  have hY₂ : (W ∘ IsBanded.leftBase) ∘ Sum.inl = Glued.joinColours Y zB' zB X := funext fun c => by
    rcases c with (c | c) | ⟨⟨c, hc⟩, _ | _⟩ <;> rfl
  have hY₂₃ : (W ∘ IsBanded.leftBase) ∘ Sum.map (rightDisc (A := A) (B := B) (E := F)) id =
      Glued.joinColours Y zE' zE zB' := funext fun c => by
    rcases c with (c | c) | ⟨⟨c, hc⟩, _ | _⟩ <;> rfl
  have e₁ := insertion_spaceUnion_heq k ⟨r.1, r.2.1⟩ hE (hmk := E.letter_mark)
    (T := R₁.surface.closure) (hsh := fun j => isShapeOf_bandShape S.inSuccessor (E.mark j)) hu₁ hY₁
    (π := fun j => πW (Sum.inl j)) (π' := πE) (fun j => HEq.rfl)
    ((spaceCast_heq k S.surface.closure cS z.1).trans (spaceCast_heq k S.surface.closure
      (Glued.joinColours_right Y zE' zE X) z.1).symm)
    ((insertion_spaceUnion_heq k ⟨r.1, r.2.1⟩ hb₁₂ (hmk := B.letter_mark)
      (T := R₁₂.surface.closure) (hsh := fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j))
      hu₁₂ hY₁₂ (π := fun j => πW (Sum.inr j)) (π' := πB) (fun j => HEq.rfl)
      ((spaceCast_heq k Q.surface.closure cQ y.1).trans (spaceCast_heq k Q.surface.closure
        (Glued.joinColours_right zE zB' zB X) y.1).symm)
      ((spaceCast_heq k P.surface.closure cP x.1).trans (spaceCast_heq k P.surface.closure
        (Glued.joinColours_left zE zB' zB X) x.1).symm)).trans
      (spaceCast_heq k R₁₂.surface.closure (Glued.joinColours_left Y zE' zE X) _).symm)
  have e₂ := insertion_spaceUnion_heq k ⟨r.1, r.2.1⟩ hB' (hmk := B.letter_mark)
    (T := R₁.surface.closure) (hsh := fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j)) hu₂ hY₂
    (π := fun j => πW (Sum.inr j)) (π' := πB) (fun j => HEq.rfl)
    ((insertion_spaceUnion_heq k ⟨r.1, r.2.1⟩ hb₂₃ (hmk := E.letter_mark)
      (T := R₂₃.surface.closure) (hsh := fun j => isShapeOf_bandShape S.inSuccessor (E.mark j))
      hu₂₃ hY₂₃ (π := fun j => πW (Sum.inl j)) (π' := πE) (fun j => HEq.rfl)
      (((spaceCast_heq k S.surface.closure (congrArg (W ∘ ·) gS).symm _).trans
        (spaceCast_heq k S.surface.closure cS z.1)).trans (spaceCast_heq k S.surface.closure
          (Glued.joinColours_right Y zE' zE zB') z.1).symm)
      (((spaceCast_heq k Q.surface.closure (congrArg (W ∘ ·) gQ).symm _).trans
        (spaceCast_heq k Q.surface.closure cQ y.1)).trans (spaceCast_heq k Q.surface.closure
          (Glued.joinColours_left Y zE' zE zB') y.1).symm)).trans
      (spaceCast_heq k R₂₃.surface.closure (Glued.joinColours_right Y zB' zB X) _).symm)
    (((spaceCast_heq k P.surface.closure (congrArg (W ∘ ·) gP).symm _).trans
      (spaceCast_heq k P.surface.closure cP x.1)).trans (spaceCast_heq k P.surface.closure
        (Glued.joinColours_left Y zB' zB X) x.1).symm)
  dsimp only [glued]
  -- insertions, unions and changes of colours are compared as they stand
  generalize @IsBanded.insertion.{w, v, u} = ins at key e₁ e₂ ⊢
  generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at key e₁ e₂ ⊢
  generalize @spaceCast.{w, v, u} = sc at key e₁ e₂ ⊢
  exact eq_of_heq (e₁.symm.trans ((heq_of_eq key).trans e₂))

include h₁₂ h₂₃ h₁ h₂ hG₁₂ hG₁₂' hjP hG₂₃ hG₂₃' hlQ hG₁ hG₁' hJP hG₂ hG₂' hKP in
open Classical in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
-- insertions of long terms are compared
/-- **Glued states do not depend on the grouping.** -/
theorem value_glue_assoc (hD₀ : D.1 ≠ 0) (Φ : CollarDiffeo k₁ k₂)
    (hP : ∀ x, Φ (JP (jP x)) = KP x) (hQ : ∀ x, Φ (JP (jQ x)) = KQ (lQ x))
    (hS : ∀ x, Φ (JS x) = KQ (lS x)) (hT : ∀ x, Φ (JP (jT x)) = KT x)
    (hT' : ∀ x, Φ (JT x) = KQ (lT x)) (x : P.space k ⟨r.1, r.2.1⟩ zB X)
    (y : Q.space k ⟨r.1, r.2.1⟩ zE zB') (z : S.space k ⟨r.1, r.2.1⟩ Y zE') :
    R₁.value k r D R₂ Y X (Class.ofDiffeo Φ)
        ((h₁.glued.{s} hG₁ hG₁' hJP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y zE' zE X πE
          ((h₁₂.glued.{s} hG₁₂ hG₁₂' hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue zE zB' zB X πB x y) z) =
      (h₂.glued.{s} hG₂ hG₂' hKP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y zB' zB X πB x
        ((h₂₃.glued.{s} hG₂₃ hG₂₃' hlQ k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y zE' zE zB' πE y z) := by
  obtain ⟨τ, hmono, eA, eQ, eS, RT, hfaces, hpt⟩ :=
    exists_assoc h₁₂ h₂₃ h₁ h₂ Φ hP hQ hS hT hT'
  refine Subtype.ext ((Piece.coe_value_ofDiffeo_eq_relabel k r D R₁ R₂ Y X hD₀ Φ RT
    hfaces hpt _).trans ?_)
  -- the maps of the first grouping
  let b := τ.symm ∘ R₂₃.surfaceMap R₂ HR
  have hiS : b ∘ S.surfaceMap R₂₃ hR = S.surfaceMap R₁ GR :=
    funext fun x => τ.symm_apply_eq.2 (eS x).symm
  have hiQ : b ∘ Q.surfaceMap R₂₃ hA = R₁₂.surfaceMap R₁ GA ∘ Q.surfaceMap R₁₂ gR :=
    funext fun x => τ.symm_apply_eq.2 (eQ x).symm
  have hτb : ∀ x, τ (b x) = R₂₃.surfaceMap R₂ HR x := fun x => τ.apply_symm_apply _
  obtain ⟨hB, U₂, hu₂, RU⟩ := h₂.exists_banded_moved hG₂ hG₂' hKP hmono RT hfaces
    (a := R₁₂.surfaceMap R₁ GA ∘ P.surfaceMap R₁₂ gA) (b := b) eA hτb
  have hsucc := h₂₃.inSuccessor_eq_left hG₂₃ hG₂₃' hlQ
  rw [hsucc] at hB
  have hmid := coe_glue_assoc h₁₂ h₂₃ h₁ h₂ hG₁₂ hG₁₂' hjP hG₂₃ hG₂₃' hlQ hG₁ hG₁' hJP k r Y zE'
    zE zB' zB X πE πB eA hτb hiS hiQ hB hu₂ x y z
  refine ((congrArg (fun t => RT.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩ t) hmid).trans ?_).trans
    (Glued.coe_glue _ _ _ _ _ _ _ _).symm
  have key := h₂.relabel_glued_moved hG₂ hG₂' hKP RT hfaces eA hτb k ⟨r.1, r.2.1⟩ r.2.2.1
    hsucc.symm hB hu₂ RU (Glued.joinColours Y zB' zB X) πB
    (spaceCast k R₂₃.surface.closure (Glued.joinColours_right Y zB' zB X)
      ((h₂₃.glued.{s} hG₂₃ hG₂₃' hlQ k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y zE' zE zB' πE y z).1)
    (spaceCast k P.surface.closure (Glued.joinColours_left Y zB' zB X) x.1)
  -- relabellings, insertions and unions are compared as they stand
  generalize @IsBanded.insertion.{w, v, u} = ins at key ⊢
  generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at key ⊢
  generalize @IsRelabelling.relabel.{w, v, u} = rel at key ⊢
  exact key

end Piece.IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces

end
