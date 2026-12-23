/-
The value of a piece glued from a cylinder and pants to pants, the right tree.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamedTreeBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TreeRows
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueColours

/-!
# The value of the right tree of pieces

A cylinder and pants side by side are glued to pants.  A row of the four outer discs of the glued
piece, read along the twice joined spine, is on the glued vector the value of the outer pants
followed by the bent value of the inner pants, up to a scalar: the product of the state of the
cylinder with the two factors of the seams.

## Main results

* `Piece.IsPrismPiece.rightTree_row`: **the right tree of pieces in the row of its discs.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open Set Function BordismB DefectTQFT TuraevViro PreAbstractSimplicialComplex TuraevViro.Surfaces
open TuraevViro.Excision (leftDualColours)
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w₀ : k}
  {M₁ M₂ N₁ N₂ L : BordismB.ClosedOrientedManifold 1} {A₁ : MarkedCurve M₁}
  {A₂ : MarkedCurve M₂} {B₁ : MarkedCurve N₁} {B₂ : MarkedCurve N₂} {E : MarkedCurve L}
  {f₁ : BordismB M₁ N₁} {f₂ : BordismB M₂ N₂} {g : BordismB (N₁.sum N₂) L}
  {V : BordismB (M₁.sum M₂) L} {W : BordismB (M₁.sum M₂) (N₁.sum N₂)}
  {R : Piece (A₁.sum A₂) E V} {P : Piece (A₁.sum A₂) (B₁.sum B₂) (f₁.sum f₂)}
  {Q : Piece (B₁.sum B₂) E g} {jP : (f₁.sum f₂).carrier → V.carrier} {jQ : g.carrier → V.carrier}
  {jT : PrismSpace 1 (N₁.sum N₂).carrier → V.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} {P₁ : Piece A₁ B₁ f₁} {P₂ : Piece A₂ B₂ f₂}
  {i₁ : Fin P₁.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  (hR : Piece.IsPrismPiece R P Q jP jQ jT gA gR) {k₁ : (f₁.sum f₂).carrier → W.carrier}
  {k₂ : (BordismB.cylinder (N₁.sum N₂)).carrier → W.carrier} {j₁ : W.carrier → V.carrier}
  (hG₁ : BordismB.IsGluing (f₁.sum f₂) (BordismB.cylinder (N₁.sum N₂)) W k₁ k₂)
  (hG₂ : BordismB.IsGluing W g V j₁ jQ) (hjP : jP = j₁ ∘ k₁)
  (hU : Piece.IsUnion P P₁ P₂ i₁ i₂)
  {Γ₁ : Set P₁.complex.OrdEdge} {Γ₂ : Set P₂.complex.OrdEdge} {Γ₃ : Set Q.complex.OrdEdge}
  {b₁ : B₁.Letter} {b₂ : B₂.Letter} (hb₁ : ∀ b, b = b₁) (hb₂ : ∀ b, b = b₂)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
  (H₁ : IsHangingSpine P₁.surface.closure Γ₁) (H₂ : IsHangingSpine P₂.surface.closure Γ₂)
  (H₃ : IsHangingSpine Q.surface.closure Γ₃)

include hb₁ hb₂ hdim H₁ H₂ H₃ in
open Classical in
/-- **The right tree of pieces in the row of its discs.** -/
theorem Piece.IsPrismPiece.rightTree_row (hw : w₀ ≠ 0) {e : E.Letter} {a₁ : A₁.Letter}
    {a₂ a₃ : A₂.Letter} {Γ : Set R.complex.OrdEdge}
    (hΓ : IsTwiceJoined R.surface.closure Γ
      P₂.surface.closure Γ₂ (Sum.inl b₂) (P.surfaceMap R gA ∘ i₂)
      P₁.surface.closure Γ₁ (Sum.inl b₁) (P.surfaceMap R gA ∘ i₁)
      Q.surface.closure Γ₃ (Sum.inr (Sum.inr b₂)) (Sum.inr (Sum.inl b₁)) (Q.surfaceMap R gR))
    -- the colours
    {Y : E.Letter → Center C} {Y₁ : B₁.Letter → Center C} {Y₂ : B₂.Letter → Center C}
    {X₁ : A₁.Letter → Center C} {X₂ : A₂.Letter → Center C} {z' z : (B₁.sum B₂).Letter → Center C}
    {X : (A₁.sum A₂).Letter → Center C}
    (hZ : Sum.elim (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂) = Sum.elim z X)
    {π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)} {y x x₀ L₁ L₂ : DrinfeldCenter C}
    -- the values of the parts
    {c₁ : (Y e : DrinfeldCenter C) ≅ y}
    {c₂ : (z' (Sum.inl b₁) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {c₃ : (z' (Sum.inr b₂) : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {n₃ : ℕ} (hn₃ : n₃ ≠ 0) {Q₃ : Fin 5 → Fin (n₃ + 1) → Q.complex.Dart}
    {Φ₃ : LinearMap.range (Q.surface.closure.projector k (Sum.elim Y z') r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((x₀ᘁ : DrinfeldCenter C) ⊗ (xᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue r w₀ Q.surface.closure (Sum.elim Y z') Γ₃ Q₃ (Sum.inl e)
      (Sum.inr (Sum.inl b₁)) (Sum.inr (Sum.inr b₂)) c₁ c₂ c₃ Φ₃)
    {d₁ : (Y₂ b₂ : DrinfeldCenter C) ≅ x} {d₂ : (X₂ a₂ : DrinfeldCenter C) ≅ L₁}
    {d₃ : (X₂ a₃ : DrinfeldCenter C) ≅ L₂} {n₂ : ℕ} {Q₂ : Fin 5 → Fin (n₂ + 1) → P₂.complex.Dart}
    {Φ₂ : LinearMap.range (P₂.surface.closure.projector k (Sum.elim Y₂ X₂) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L₁ ⊗ L₂))}
    (hΦ₂ : IsPantsValue r w₀ P₂.surface.closure (Sum.elim Y₂ X₂) Γ₂ Q₂ (Sum.inl b₂)
      (Sum.inr a₂) (Sum.inr a₃) d₁ d₂ d₃ Φ₂)
    {g₁ : (Y₁ b₁ : DrinfeldCenter C) ≅ x₀}
    {g₂ : (X₁ a₁ : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Q₁ : Fin 3 → List P₁.complex.Dart} {v₁ : P₁.space k r Y₁ X₁} {c₀ : k}
    (hv₁ : IsAnnulusValue r w₀ P₁.surface.closure (Sum.elim Y₁ X₁) Γ₁ (Sum.inl b₁)
      (Sum.inr a₁) g₁ g₂ Q₁ v₁ c₀)
    (hπ₂ : π (Sum.inr b₂) = (show z' (Sum.inr b₂) ⊗ z (Sum.inr b₂) ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ (eqToHom (congrFun hZ (Sum.inl (Sum.inr b₂))).symm ≫ d₁.hom)) ≫
          ε_ x (xᘁ : DrinfeldCenter C)))
    (hπ₁ : π (Sum.inl b₁) = (show z' (Sum.inl b₁) ⊗ z (Sum.inl b₁) ⟶ 𝟙_ (Center C) from
        (c₂.hom ⊗ₘ (eqToHom (congrFun hZ (Sum.inl (Sum.inl b₁))).symm ≫ g₁.hom)) ≫
          ε_ x₀ (x₀ᘁ : DrinfeldCenter C)))
    -- the band
    {Rm κ : Type} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ}
    {j : Rm → R.complex.Dart} {disc : κ → E.Letter ⊕ (A₁.Letter ⊕ A₂.Letter)}
    (h : IsBandIn S R.surface.closure.toMap R.surface.closure.orientation R.surface.closure.base
      (R.surface.closure.colours (Sum.elim Y X)) Γ j fun i => Sum.inr (disc i))
    (hs : h.cutRim.IsCutSphere k C R.surface.closure.orientation R.surface.closure.base)
    {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape} {arcs segs : List (List Rm)} {l₀ l₁ l₂ l₃ : κ}
    (hrim : IsSubdividedRim S pair b₀ T arcs [l₀, l₁, l₂, l₃] segs)
    (hdisc : [l₀, l₁, l₂, l₃].map disc =
      [Sum.inl e, Sum.inr (Sum.inl a₁), Sum.inr (Sum.inr a₂), Sum.inr (Sum.inr a₃)])
    (hp : ∀ x, pair x ≠ x → R.surface.closure.toMap.flip (j x) = j (pair x))
    (hb₀ : (j b₀).1 = Prod.map (Q.surfaceMap R gR) (Q.surfaceMap R gR) (Q₃ 4 0).1)
    (e₀ : S.colour l₀ = Y e) (e₁ : S.colour l₁ = X₁ a₁) (e₂ : S.colour l₂ = X₂ a₂)
    (e₃ : S.colour l₃ = X₂ a₃)
    (v₂ : P₂.space k r Y₂ X₂) (v₃ : Q.space k r Y z') {u : R.space k r Y X}
    (hu : u = (hR.glued.{0} hG₁ hG₂ hjP k r hr).glue Y z' z X π
      (Piece.rangeCast k P.surface.closure r hZ
        (hU.unionEquiv k r Y₁ Y₂ X₁ X₂ (v₁ ⊗ₜ v₂))) v₃) :
    let z : κ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let cs : List κ := [l₀, l₁, l₂, l₃]
    ∀ (ψ : 𝟙_ (DrinfeldCenter C) ⟶ listObj id (cs.map z)),
      (∀ (T₁ : TreeShape) (s t : Rm → Rm) (d : Rm → κ) (q : List Rm),
        (∀ b ∈ q, pair (S.next b) ≠ S.next b) →
        IsTreePathShape { S with sign := rimSign pair arcs } pair
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q)
          b₀ T₁ s t d →
        ∀ (f : 𝟙_ C ⟶ (T₁.block s (fun b => z (d b)) b₀).1)
          (e : (T₁.leaves s b₀).map (fun b => z (d b)) = cs.map z),
        IsBandTreeValue k r w₀ S pair b₀ (rimSign pair arcs)
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q) T₁
          (fun g θ => h.bandFunctional hs g θ r.1 w₀ u.1)
          (T₁.block s (fun b => z (d b)) b₀) f →
        (DrinfeldCenter.forget C).map ψ =
          f ≫ ((TreeShape.flatIso s (fun b => z (d b)) T₁ b₀).hom ≫
            eqToHom (congrArg (listObj id) e)).f) →
      ψ ≫ rowLegs (eqToHom e₀ ≫ c₁.hom) (eqToHom e₁ ≫ g₂.hom) (eqToHom e₂ ≫ d₂.hom)
          (eqToHom e₃ ≫ d₃.hom) =
      ((w₀ ^ (n₃ + n₂) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
        (w₀ ^ (n₃ + ((Q₁ 1).length - 1)) *
          PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
        (Φ₃ v₃ ≫ y ◁ ((x₀ᘁ : DrinfeldCenter C) ◁ bendEquiv k x (L₁ ⊗ L₂) (Φ₂ v₂))) := by
  obtain rfl : Sum.elim Y₁ Y₂ = z := funext fun b => congrFun hZ (Sum.inl b)
  obtain rfl : Sum.elim X₁ X₂ = X := funext fun b => congrFun hZ (Sum.inr b)
  have hl₁ : Sum.elim Y₁ X₁ = Glued.joinColours Y z' (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂) ∘
      leftDisc (A := A₁.sum A₂) (B := B₁.sum B₂) (E := E) ∘ leftLetter :=
    funext fun b => by rcases b with b | b <;> rfl
  have hl₂ : Sum.elim Y₂ X₂ = Glued.joinColours Y z' (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂) ∘
      leftDisc (A := A₁.sum A₂) (B := B₁.sum B₂) (E := E) ∘ rightLetter :=
    funext fun b => by rcases b with b | b <;> rfl
  have hvec := hR.coe_glued_glue_union hU hG₁ hG₂ hjP hr Y z' _ _ π hZ hl₁ hl₂ v₁ v₂ v₃
  rw [← hu] at hvec
  have hright := Glued.joinColours_right (A := A₁.sum A₂) (B := B₁.sum B₂) (E := E) Y z'
    (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂)
  obtain ⟨⟨f₃, fb, fa⟩, -⟩ := hR.exists_seamParts hG₁ hG₂ hjP hU
  intro zc cs ψ hψ
  have key := fun hV => TuraevViroExtended.rightTree_row (r := r) (w := w₀)
      (hR.banded_inSuccessor hG₁ hG₂ hjP)
      (B₁.sum B₂).letter_mark R.surface.closure
      (hR.partClosure hG₁ hG₂ hjP) (fun j => bandShape Q.inSuccessor ((B₁.sum B₂).mark j))
      (fun j => bandOrder Q.inSuccessor ((B₁.sum B₂).mark j))
      (fun j => isShapeOf_bandShape Q.inSuccessor ((B₁.sum B₂).mark j))
      (Y := Glued.joinColours (A := A₁.sum A₂) (B := B₁.sum B₂) (E := E) Y z' (Sum.elim Y₁ Y₂)
        (Sum.elim X₁ X₂)) (π := π) hdim hr hw
      (hR.isUnion_partClosure hG₁ hG₂ hjP) hU.isSumSurface.closure.symm
      (jA := Sum.inr b₂) (jB := Sum.inl b₁) Sum.inr_ne_inl
      (by
        rintro (b | b)
        exacts [Or.inr (congrArg _ (hb₁ b)), Or.inl (congrArg _ (hb₂ b))])
      (cU₃ := Sum.inl e) (cL₃ := Sum.inr (Sum.inl b₁)) (cR₃ := Sum.inr (Sum.inr b₂))
      (cUa := Sum.inl b₂) (cLa := Sum.inr a₂) (cRa := Sum.inr a₃)
      (cUb := Sum.inl b₁) (cLb := Sum.inr a₁) rfl rfl rfl rfl
      (fun u hu => by
        obtain ⟨x, hx⟩ := hU.outVertex_mem_right hu
        exact ⟨⟨x, congrArg _ hx⟩, ⟨_, rfl⟩⟩)
      (H₂.isHangingCircle _) (H₁.isHangingCircle _) (H₃.isHangingCircle _) (H₃.isHangingCircle _)
      H₂.isFullSpine H₁.isFullSpine H₃.isFullSpine H₂.isSphereSpine H₁.isSphereSpine
      H₃.isSphereSpine (uU := Sum.inl e) (uI := Sum.inr (Sum.inl a₁))
      (uL := Sum.inr (Sum.inr a₂)) (uR := Sum.inr (Sum.inr a₃)) rfl rfl rfl rfl hn₃
      (hΦ₃.comp_rangeCast (a' := c₁) (b' := c₂) (c' := c₃) hright.symm HEq.rfl HEq.rfl HEq.rfl)
      (hΦ₂.comp_rangeCast (a' := d₁) (b' := d₂) (c' := d₃) hl₂.symm HEq.rfl HEq.rfl HEq.rfl)
      (hv₁.rangeCast (a' := g₁) (q' := g₂) hl₁ HEq.rfl HEq.rfl)
      ((Category.id_comp (π (Sum.inr b₂))).trans (hπ₂.trans (congrArg (fun f : Y₂ b₂ ⟶ x =>
        (c₃.hom ⊗ₘ f) ≫ ε_ x (xᘁ : DrinfeldCenter C)) (Category.id_comp d₁.hom))))
      ((Category.id_comp (π (Sum.inl b₁))).trans (hπ₁.trans (congrArg (fun f : Y₁ b₁ ⟶ x₀ =>
        (c₂.hom ⊗ₘ f) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C)) (Category.id_comp g₁.hom))))
      f₃ fa fb hΓ h hs hrim hdisc hp hb₀ e₀ e₁ e₂ e₃
      (Piece.rangeCast k Q.surface.closure r hright v₃)
      (Piece.rangeCast k P₂.surface.closure r hl₂ v₂) (V := u.1) hV ψ hψ
  have hc₃ := Piece.rangeCast_rangeCast Q.surface.closure hright hright.symm v₃
  have hc₂ := Piece.rangeCast_rangeCast P₂.surface.closure hl₂ hl₂.symm v₂
  refine (key (hvec.trans ?_)).trans ?_
  · exact congrArg (DFunLike.coe _) (congrArg (DFunLike.coe _) (congrArg (· ⊗ₜ _)
      (congrArg (DFunLike.coe _) rfl)))
  exact (congrArg₂ (fun s t => ((w₀ ^ (n₃ + n₂) *
      PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
        (w₀ ^ (n₃ + ((Q₁ 1).length - 1)) *
          PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
        (Φ₃ s ≫ y ◁ ((x₀ᘁ : DrinfeldCenter C) ◁ bendEquiv k x (L₁ ⊗ L₂) (Φ₂ t)))) hc₃ hc₂)

end ShortProofs.TuraevViroExtended.Pieces

end
