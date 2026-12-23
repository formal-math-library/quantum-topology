/-
The values of the identity pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SimpleColours
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TwistPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.AnnulusBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MonotoneArcs
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ReversedArcs

/-!
# The values of the identity pieces

A piece of a product of the stepped circle with the segment has the space of an annulus cut
through its circles and the straight arc, by a triangulated identity class, and its nonzero states
with colours a simple object and its dual are nonzero multiples of the coevaluation there.  So are
the vectors of the identity symbol in a choice of pieces: gluing with them multiplies values of
pants by scalars depending on the colour alone.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_annulusPieceValue`: **the values.**
* `exists_symVec_annulusValue`: **the values of the vectors of the identity symbol.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet
open Function Set BordismB DefectTQFT TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- The outgoing and the incoming letter of a piece between circles as the loops `0`, `1`. -/
def annulusLetters : PUnit.{1} ⊕ PUnit.{1} ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) fun _ => 1
  invFun := ![Sum.inl ⟨⟩, Sum.inr ⟨⟩]
  left_inv := by rintro (_ | _) <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The values of the pieces of products.**  For all large `N` every piece between circles in `N`
steps has an annulus of class `C¹` cut through the circles and the straight arc, numbered
increasingly backwards along the arcs, and a triangulated identity class to it identifying the
spaces, on which nonzero states are nonzero multiples of the
coevaluation. -/
theorem exists_annulusPieceValue {S : BordismB circle circle}
    {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}
    (h : IsProduct S id c) (hD₀ : D.1 ≠ 0) :
    ∃ γ : Fin 2 → ℝ → S.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t)) ∧
      (∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
        γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) ∧
      ∃ N₀, ∀ n, N₀ ≤ n → ∀ (hN : 3 ≤ n + 1)
        (P : Piece (steppedCircle (n + 1) hN) (steppedCircle (n + 1) hN) S),
        ∃ (hN' : 2 < n + 1) (U : SurfaceTriangulation false S.bendIn
            ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN).reverse).point)
          (φ : Fin (2 * (n + 1)) → Fin U.triangulation.numVertices)
          (v : Fin 2 → ℕ → Fin U.triangulation.numVertices)
          (z : Fin U.triangulation.numVertices → ℂ) (E : TwoBordism S.bendIn S.bendIn)
          (K : CobordismTriangulation E P.surface U),
          (U.IsChordFree ∧ IsCutThrough U annulusLoops γ (n + 1) φ v ∧
            IsStraight U.triangulation z ∧
            (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔
                0 < area z a b c)) ∧
            IsTwistOrdered z hN' φ v ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
            ∀ i a, a < n + 1 → (v i (n + 1 - a) < v i (n + 1 - (a + 1)) ↔ a + 1 ≠ n + 1)) ∧
          TwoBordism.Class.mk E = TwoBordism.Class.id S.bendIn ∧
          (∀ Y, Bijective (ShortProofs.TuraevViro.rangeValue k r D K Y)) ∧
          ∀ (Y : (steppedCircle (n + 1) hN).Letter ⊕ (steppedCircle (n + 1) hN).Letter → Center C)
            {x₀ : DrinfeldCenter C} (a : (Y (annulusLetters.symm 0) : DrinfeldCenter C) ≅ x₀)
            (b : (Y (annulusLetters.symm 1) : DrinfeldCenter C) ≅
              (HasRightDual.rightDual x₀ : DrinfeldCenter C)),
            (∀ g : (HasRightDual.rightDual x₀ : DrinfeldCenter C) ⟶ HasRightDual.rightDual x₀,
              ∃ t : k, g = t • 𝟙 _) →
            ∀ x, x ≠ 0 →
              ∃ (Q : Fin 3 → List U.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
                (c₀ : k),
                (Q 0).map (·.1) =
                  (List.ofFn fun a : Fin (n + 1) => (v 0 (a + 1), v 0 a)).reverse ∧
                (Q 1).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
                  (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a)))) ∧
                (Q 2).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
                  (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev)))) ∧
                c₀ ≠ 0 ∧
                IsAnnulusValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure Y (spineEdges U φ v {0})
                  (annulusLetters.symm 0) (annulusLetters.symm 1) a b Q
                  (ShortProofs.TuraevViro.rangeValue k r D K Y x) c₀ := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  let q : PUnit.{1} ⊕ PUnit.{1} → (circle.sum circle.reverse).carrier :=
    Sum.map (fun _ => (1 : Circle)) fun _ => (1 : Circle)
  have hq : ∀ x, q x = annulusLoops (annulusLetters x) 0 := by
    have h0 : Circle.exp (2 * Real.pi * 0) = 1 := by rw [mul_zero, Circle.exp_zero]
    rintro (_ | _)
    exacts [(congrArg Sum.inl h0).symm, (congrArg Sum.inr h0).symm]
  obtain ⟨γ, hγ, hends, N₀, hN₀⟩ := exists_twistSurface h (fun _ => rfl) annulusLetters hq
  refine ⟨γ, hγ, hends, N₀, fun n hn hN P => ?_⟩
  obtain ⟨hN', U₀, hU₀, hclass₀, φ₀, v₀, hcut₀, z₀, hstr₀, hP₀, hord₀⟩ := hN₀ (n + 1) (by omega)
  obtain ⟨U, τ, -, hfaces, hpt, hpos, hcut, -, hstep⟩ :=
    hcut₀.exists_numberedBackwards (isApart_twist hγ hends (by omega) hcut₀) (by omega)
  have hU := isChordFree_of_equiv τ hfaces hpt hU₀
  have hclass := isOfClass_of_equiv τ hfaces hpt hclass₀
  have hstr : IsStraight U.triangulation (z₀ ∘ τ.symm) := hstr₀.of_equiv τ hfaces hpt
  have hord : IsTwistOrdered (z₀ ∘ τ.symm) hN' (τ ∘ φ₀) fun i a => τ (v₀ i a) := by
    simpa [IsTwistOrdered] using hord₀
  have hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔
        0 < area (z₀ ∘ τ.symm) a b c) :=
    fun a b c hab hac hbc hf => by
      obtain ⟨a, rfl⟩ := τ.surjective a
      obtain ⟨b, rfl⟩ := τ.surjective b
      obtain ⟨c, rfl⟩ := τ.surjective c
      rw [hpos, hP₀ a b c (fun e => hab (congrArg τ e)) (fun e => hac (congrArg τ e))
        (fun e => hbc (congrArg τ e)) ((hfaces _).1 (by simpa using hf))]
      simp [area]
  obtain ⟨E, hE⟩ := TwoBordism.Class.exists_rep (TwoBordism.Class.id S.bendIn)
  obtain ⟨K⟩ := (P.nonempty_triangulation_cutThrough isCircleLoops_annulusLoops n.succ_pos
    (isSteppedAlong_annulus hN) hcut E hU).1
  have hbij := P.bijective_rangeValue_cutThrough k r D hU hD₀ hE K
  refine ⟨hN', U, τ ∘ φ₀, fun i a => τ (v₀ i a), z₀ ∘ τ.symm, E, K,
    ⟨hU, hcut, hstr, hP, hord, hclass, hstep⟩, hE, hbij,
    fun Y {x₀} a b hx x hx0 => ?_⟩
  exact hord.exists_isAnnulusValue annulusLetters hq hγ hends hcut hstr hP hdim ⟨r.1, r.2.1⟩
    (inv_ne_zero hD₀) Y a b hx _ fun e => hx0 ((hbij Y).injective (e.trans (map_zero _).symm))

section System

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {κ : CircleColours k C}
  {I : BordismPresentation.Model.BuildInput}

open BordismPresentation BordismPresentation.Model Bicategory in
set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The values of the vectors of the identity symbol.**  For all large `N`, in any choice of
pieces on the circle in `N` steps coloured by simple objects of the centre and their duals, one
annulus of class `C¹` cut through the straight arc of the standard product structure of the
cylinder reads the vector of every colour as a nonzero multiple of the coevaluation. -/
theorem exists_symVec_annulusValue (hD₀ : D.1 ≠ 0) :
    ∃ N₀, ∀ n, N₀ ≤ n → ∀ (hN : 3 ≤ n + 1)
      (P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
      (σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C))
      (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
      (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)),
      (∀ i, P.symVec (.id RibbonGen₁.A) i ≠ 0) →
      let f := Generation.valueBordism (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) (BinarySentence.id RibbonGen₁.A)
      let c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ f.carrier :=
        (BordismB.cylinderDiffeomorph circle).symm
      ∃ (γ : Fin 2 → ℝ → f.bendIn.carrier) (hN' : 2 < n + 1)
        (U : SurfaceTriangulation false f.bendIn
          ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN).reverse).point)
        (φ : Fin (2 * (n + 1)) → Fin U.triangulation.numVertices)
        (v : Fin 2 → ℕ → Fin U.triangulation.numVertices)
        (z : Fin U.triangulation.numVertices → ℂ) (E : TwoBordism f.bendIn f.bendIn)
        (K : CobordismTriangulation E (Piece.surface (A := steppedCircle (n + 1) hN)
          (B := steppedCircle (n + 1) hN) (f := f) (P.piece (BinarySentence.id RibbonGen₁.A))) U),
        (IsProduct f id c ∧
          (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t)) ∧
          ∀ i, γ i 0 = f.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
            γ i 1 = f.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) ∧
        (U.IsChordFree ∧ IsCutThrough U annulusLoops γ (n + 1) φ v ∧
          IsStraight U.triangulation z ∧
          (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
            (U.triangulation.IsPositiveOrdering f.bendIn.orientation ![a, b, c] ↔
              0 < area z a b c)) ∧
          IsTwistOrdered z hN' φ v ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
          ∀ i a, a < n + 1 → (v i (n + 1 - a) < v i (n + 1 - (a + 1)) ↔ a + 1 ≠ n + 1)) ∧
        TwoBordism.Class.mk E = TwoBordism.Class.id f.bendIn ∧
        (∀ Y, Function.Bijective (ShortProofs.TuraevViro.rangeValue k r D K Y)) ∧
        ∀ i, ∃ (Q : Fin 3 → List U.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
            (c₀ : k),
          (Q 0).map (·.1) = (List.ofFn fun a : Fin (n + 1) => (v 0 (a + 1), v 0 a)).reverse ∧
          (Q 1).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
            (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a)))) ∧
          (Q 2).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
            (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev)))) ∧
          c₀ ≠ 0 ∧
          IsAnnulusValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure
            (Sum.elim (κ.obj ∘ letterColour (A₀ := steppedCircle (n + 1) hN) RibbonGen₁.A i)
              (κ.dual ∘ letterColour (A₀ := steppedCircle (n + 1) hN) RibbonGen₁.A i))
            (spineEdges U φ v {0}) (annulusLetters.symm 0) (annulusLetters.symm 1)
            (eqToIso (hobj i)) (eqToIso (hdual i)) Q
            (ShortProofs.TuraevViro.rangeValue k r D K _ (P.symVec (.id RibbonGen₁.A) i)) c₀ := by
  have hc := BordismB.isProduct_cylinder (m := 1) circle
  obtain ⟨γ, hγ, hends, N₀, h⟩ := exists_annulusPieceValue r D hc hD₀
  refine ⟨N₀, fun n hn hN P σ₀ hobj hdual hsym => ?_⟩
  obtain ⟨hN', U, φ, v, z, E, K, hU, hE, hbij, hval⟩ :=
    h n hn hN (P.piece (BinarySentence.id RibbonGen₁.A))
  refine ⟨γ, hN', U, φ, v, z, E, K, ⟨hc, hγ, hends⟩, hU, hE, hbij, fun i => ?_⟩
  have hdim := categoryDim_ne_zero k D.2 hD₀
  have hfus : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k inferInstance
    hdim
  have hsimple := isSimpleFamily_rightDual (TensorCat.isSplitSemisimple_out k hfus)
    TensorCat.SimpleClass.id_out_ne_zero
  exact hval _ (eqToIso (hobj i)) (eqToIso (hdual i))
    (fun g => IsSimpleFamily.exists_eq_smul hsimple g) _ (hsym i)

end System

end ShortProofs.TuraevViroExtended.Pieces

end
