/-
The value of the right tree of pieces read on a moved piece.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.RightTreeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TreeReadings

/-!
# The right tree of pieces on a moved piece

A cylinder and pants side by side are glued to pants, and the glued piece is moved, such as to
regrouped legs.  A reading of the moved piece in the row of its four discs is on the moved glued
vector the value of the outer pants followed by the bent value of the inner pants, up to a scalar.

## Main results

* `Piece.IsPrismPiece.rightTree_reading`: **the right tree of pieces read on a moved piece.**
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
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}} {w₀ : k}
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
  (H₁ : IsHangingSpine P₁.surface.closure Γ₁) (H₂ : IsHangingSpine P₂.surface.closure Γ₂)
  (H₃ : IsHangingSpine Q.surface.closure Γ₃)

include hb₁ hb₂ hdim H₁ H₂ H₃ in
open Classical in
/-- **The right tree of pieces read on a moved piece.** -/
theorem Piece.IsPrismPiece.rightTree_reading (hw : w₀ ≠ 0) {e : E.Letter} {a₁ : A₁.Letter}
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
    {Φ₃ : LinearMap.range (Q.surface.closure.projector k (Sum.elim Y z') ⟨r.1, r.2.1⟩) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((x₀ᘁ : DrinfeldCenter C) ⊗ (xᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue ⟨r.1, r.2.1⟩ w₀ Q.surface.closure (Sum.elim Y z') Γ₃ Q₃ (Sum.inl e)
      (Sum.inr (Sum.inl b₁)) (Sum.inr (Sum.inr b₂)) c₁ c₂ c₃ Φ₃)
    {d₁ : (Y₂ b₂ : DrinfeldCenter C) ≅ x} {d₂ : (X₂ a₂ : DrinfeldCenter C) ≅ L₁}
    {d₃ : (X₂ a₃ : DrinfeldCenter C) ≅ L₂} {n₂ : ℕ} {Q₂ : Fin 5 → Fin (n₂ + 1) → P₂.complex.Dart}
    {Φ₂ : LinearMap.range (P₂.surface.closure.projector k (Sum.elim Y₂ X₂) ⟨r.1, r.2.1⟩) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L₁ ⊗ L₂))}
    (hΦ₂ : IsPantsValue ⟨r.1, r.2.1⟩ w₀ P₂.surface.closure (Sum.elim Y₂ X₂) Γ₂ Q₂ (Sum.inl b₂)
      (Sum.inr a₂) (Sum.inr a₃) d₁ d₂ d₃ Φ₂)
    {g₁ : (Y₁ b₁ : DrinfeldCenter C) ≅ x₀}
    {g₂ : (X₁ a₁ : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Q₁ : Fin 3 → List P₁.complex.Dart} {v₁ : P₁.space k ⟨r.1, r.2.1⟩ Y₁ X₁} {c₀ : k}
    (hv₁ : IsAnnulusValue ⟨r.1, r.2.1⟩ w₀ P₁.surface.closure (Sum.elim Y₁ X₁) Γ₁ (Sum.inl b₁)
      (Sum.inr a₁) g₁ g₂ Q₁ v₁ c₀)
    (hπ₂ : π (Sum.inr b₂) = (show z' (Sum.inr b₂) ⊗ z (Sum.inr b₂) ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ (eqToHom (congrFun hZ (Sum.inl (Sum.inr b₂))).symm ≫ d₁.hom)) ≫
          ε_ x (xᘁ : DrinfeldCenter C)))
    (hπ₁ : π (Sum.inl b₁) = (show z' (Sum.inl b₁) ⊗ z (Sum.inl b₁) ⟶ 𝟙_ (Center C) from
        (c₂.hom ⊗ₘ (eqToHom (congrFun hZ (Sum.inl (Sum.inl b₁))).symm ≫ g₁.hom)) ≫
          ε_ x₀ (x₀ᘁ : DrinfeldCenter C)))
    -- the reading
    {M' N' : BordismB.ClosedOrientedManifold 1} {A' : MarkedCurve M'} {E' : MarkedCurve N'}
    {V' : BordismB M' N'} {R' : Piece A' E' V'}
    {τ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices}
    {ea : (A₁.sum A₂).Letter ≃ A'.Letter} {eb : E.Letter ≃ E'.Letter}
    (hτ : IsRelabelling R.surface.closure R'.surface.closure τ (eb.sumCongr ea))
    (hτm : StrictMono τ) {Y' : E'.Letter → Center C} {X' : A'.Letter → Center C}
    (hY : Y = Y' ∘ eb) (hX : X = X' ∘ ea)
    {Ψ : R'.space k ⟨r.1, r.2.1⟩ Y' X' →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ discRow (Sum.elim Y' X')
      [Sum.inl (eb e), Sum.inr (ea (Sum.inl a₁)), Sum.inr (ea (Sum.inr a₂)),
        Sum.inr (ea (Sum.inr a₃))])}
    (hΨ : IsRowReading ⟨r.1, r.2.1⟩ w₀ R'.surface.closure (Sum.elim Y' X') (hτ.cells.edge '' Γ)
      (Prod.map (τ ∘ Q.surfaceMap R gR) (τ ∘ Q.surfaceMap R gR) (Q₃ 4 0).1) _ Ψ)
    (e₀ : Y' (eb e) = Y e) (e₁ : X' (ea (Sum.inl a₁)) = X₁ a₁)
    (e₂ : X' (ea (Sum.inr a₂)) = X₂ a₂) (e₃ : X' (ea (Sum.inr a₃)) = X₂ a₃)
    (v₂ : P₂.space k ⟨r.1, r.2.1⟩ Y₂ X₂) (v₃ : Q.space k ⟨r.1, r.2.1⟩ Y z')
    {u : R.space k ⟨r.1, r.2.1⟩ Y X}
    (hu : u = (hR.glued.{0} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π
      (Piece.rangeCast k P.surface.closure ⟨r.1, r.2.1⟩ hZ
        (hU.unionEquiv k ⟨r.1, r.2.1⟩ Y₁ Y₂ X₁ X₂ (v₁ ⊗ₜ v₂))) v₃) :
    Ψ (Piece.moveVector k ⟨r.1, r.2.1⟩ hτ hY hX u) ≫
        rowLegs (eqToHom e₀ ≫ c₁.hom) (eqToHom e₁ ≫ g₂.hom) (eqToHom e₂ ≫ d₂.hom)
          (eqToHom e₃ ≫ d₃.hom) =
      ((w₀ ^ (n₃ + n₂) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
        (w₀ ^ (n₃ + ((Q₁ 1).length - 1)) *
          PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
        (Φ₃ v₃ ≫ y ◁ ((x₀ᘁ : DrinfeldCenter C) ◁ bendEquiv k x (L₁ ⊗ L₂) (Φ₂ v₂))) := by
  obtain ⟨Rm, _, next, sign, side, j, h, hs, pair, b₀, T, arcs, segs, hrim, hp, hb₀, hval⟩ := hΨ
  have hpb := Piece.exists_pullback_band (r := r) hτ hτm hY hX h hs b₀
  rw [preimage_image_eq _ hτ.cells.edge.injective] at hpb
  obtain ⟨j₀, h₀, hs₀, hj, hread⟩ := hpb
  have hpr : ∀ b, Prod.map τ τ (j₀ b).1 = (j b).1 := fun b => (hj b).symm
  have hτ2 : Function.Injective (Prod.map τ τ) := τ.injective.prodMap τ.injective
  refine hR.rightTree_row hG₁ hG₂ hjP hU hb₁ hb₂ hdim r.2.2.1 H₁ H₂ H₃ hw hΓ hZ hn₃ hΦ₃ hΦ₂ hv₁ hπ₂
    hπ₁ (disc := (eb.sumCongr ea).symm) h₀ hs₀ hrim ?_ (fun x hx => Subtype.ext (hτ2 ?_))
    (hτ2 ((hpr b₀).trans hb₀)) e₀ e₁ e₂ e₃ v₂ v₃ hu (Ψ (Piece.moveVector k ⟨r.1, r.2.1⟩ hτ hY hX u))
    fun T₁ s t d q hq ht f e he => hval _ T₁ s t d q hq ht f e ?_
  · have hinr : ∀ a, (eb.sumCongr ea).symm (Sum.inr (ea a)) = Sum.inr a := fun a =>
      congrArg Sum.inr (ea.symm_apply_apply a)
    exact congrArg₂ List.cons (congrArg Sum.inl (eb.symm_apply_apply e)) (congrArg₂ List.cons
      (hinr _) (congrArg₂ List.cons (hinr _) (congrArg₂ List.cons (hinr _) rfl)))
  · exact (congrArg Prod.swap (hpr x)).trans ((congrArg Subtype.val (hp x hx)).trans
      (hpr (pair x)).symm)
  · have e : (fun g θ => h.bandFunctional hs g θ r.1 w₀
        (Piece.moveVector k ⟨r.1, r.2.1⟩ hτ hY hX u).1) = _ :=
      funext fun g => funext fun θ => hread g θ w₀ u
    exact e ▸ he

end ShortProofs.TuraevViroExtended.Pieces

end
