/-
The law of a square on pieces.
-/
import Canon.Lemmas.Bordism.Oriented.LineMarks
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedDirections
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AbsorbedUnit

/-!
# The law of a square

The 2-morphism of a diffeomorphism of bordisms over two diffeomorphisms of their ends carries a
vector glued with a moved unit at the outgoing end to the moved vector glued with a moved unit at
the incoming end, when the units are absorbed on the bordisms that do not move.

## Main results

* `Piece.value_squareCell`: **the law of a square.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented Oriented.CobBicat
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)

variable {X X' Y Y' : CobBicat 1} {A : MarkedCurve X.as} {A' : MarkedCurve X'.as}
  {B : MarkedCurve Y.as} {B' : MarkedCurve Y'.as} {φ : Tight X X'} {ψ : Tight Y Y'}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {e : CoreDiffeo f g}
  {PF : Piece A B f} {PG : Piece A' B' g}
  {σF : Fin PF.surface.triangulation.numVertices ≃ Fin PG.surface.triangulation.numVertices}
  {cA : MarkedCurve.Correspondence A A' φ.1} {cB : MarkedCurve.Correspondence B B' ψ.1}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {UA : Piece A A (BordismB.cylinder X.as)} {MA : Piece A A' (BordismB.ofDiffeo φ.1 φ.2)}
  {σA : Fin UA.surface.triangulation.numVertices ≃ Fin MA.surface.triangulation.numVertices}
  {UB : Piece B B (BordismB.cylinder Y.as)} {MB : Piece B B' (BordismB.ofDiffeo ψ.1 ψ.2)}
  {σB : Fin UB.surface.triangulation.numVertices ≃ Fin MB.surface.triangulation.numVertices}
  {J : Piece A B (BordismB.glue (BordismB.glue (BordismB.cylinder X.as)
    (BordismB.cylinder X.as)) f)}
  {gA : Fin UA.T.numVertices → Fin J.T.numVertices}
  {gR : Fin PF.T.numVertices → Fin J.T.numVertices}
  {J' : Piece A B (BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as))
    (BordismB.cylinder Y.as))}
  {gA' : Fin PF.T.numVertices → Fin J'.T.numVertices}
  {gR' : Fin UB.T.numVertices → Fin J'.T.numVertices}
  {J₁ : Piece A B' (BordismB.glue (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2)
    (BordismB.cylinder X'.as)) g)}
  {gA₁ : Fin MA.T.numVertices → Fin J₁.T.numVertices}
  {gR₁ : Fin PG.T.numVertices → Fin J₁.T.numVertices}
  {J₂ : Piece A B' (BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as))
    (BordismB.ofDiffeo ψ.1 ψ.2))}
  {gA₂ : Fin PF.T.numVertices → Fin J₂.T.numVertices}
  {gR₂ : Fin MB.T.numVertices → Fin J₂.T.numVertices}
  {Zl : Piece A B' (BordismB.glue f (BordismB.ofDiffeo ψ.1 ψ.2))}
  {Zr : Piece A B' (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) g)}

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- the values are compared through the pieces of the two readings
/-- **The law of a square.** -/
theorem value_squareCell (hD₀ : D.1 ≠ 0) (he : BordismB.IsOver φ.1 ψ.1 e)
    (hin : ∀ t x, e (BordismB.inCollar f (t, x)) = BordismB.inCollar g (t, φ.1 x))
    (hmA : ∀ u w, A.letter u = A.letter w → u < w → cA.ends.e u < cA.ends.e w)
    (hmB : ∀ u w, B.letter u = B.letter w → u < w → cB.ends.e u < cB.ends.e w)
    (RF : IsRelabelling PF.surface.closure PG.surface.closure σF
      (cB.letters.sumCongr cA.letters))
    (hFfaces : ∀ s, s.image σF ∈ PG.surface.triangulation.faces ↔
      s ∈ PF.surface.triangulation.faces)
    (hFpt : ∀ (x : PF.surface.triangulation.complex.stdRealization)
      (x' : PG.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin PG.surface.triangulation.numVertices → ℝ) (σF u) =
        (x : Fin PF.surface.triangulation.numVertices → ℝ) u) →
      PG.surface.triangulation.toHomeomorph x' = e (PF.surface.triangulation.toHomeomorph x))
    (RA : IsRelabelling UA.surface.closure MA.surface.closure σA
      (cA.letters.sumCongr (Equiv.refl _)))
    (hAfaces : ∀ s, s.image σA ∈ MA.surface.triangulation.faces ↔
      s ∈ UA.surface.triangulation.faces)
    (hApt : ∀ (x : UA.surface.triangulation.complex.stdRealization)
      (x' : MA.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin MA.surface.triangulation.numVertices → ℝ) (σA u) =
        (x : Fin UA.surface.triangulation.numVertices → ℝ) u) →
      MA.surface.triangulation.toHomeomorph x' = UA.surface.triangulation.toHomeomorph x)
    (RB : IsRelabelling UB.surface.closure MB.surface.closure σB
      (cB.letters.sumCongr (Equiv.refl _)))
    (hBfaces : ∀ s, s.image σB ∈ MB.surface.triangulation.faces ↔
      s ∈ UB.surface.triangulation.faces)
    (hBpt : ∀ (x : UB.surface.triangulation.complex.stdRealization)
      (x' : MB.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin MB.surface.triangulation.numVertices → ℝ) (σB u) =
        (x : Fin UB.surface.triangulation.numVertices → ℝ) u) →
      MB.surface.triangulation.toHomeomorph x' = UB.surface.triangulation.toHomeomorph x)
    (hJ : IsPrismPiece J UA PF (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder X.as)) gA gR)
    (hJ' : IsPrismPiece J' PF UB (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder Y.as)) gA' gR')
    (hJ₁ : IsPrismPiece J₁ MA PG (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder X'.as)) gA₁ gR₁)
    (hJ₂ : IsPrismPiece J₂ PF MB (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder Y.as)) gA₂ gR₂)
    {Yc : B.Letter → Center C} {z' z : A.Letter → Center C} {Y₁ : B'.Letter → Center C}
    {w' w : A'.Letter → Center C} {y' : B.Letter → Center C} (hY : Yc = Y₁ ∘ cB.letters)
    (hz' : z' = w' ∘ cA.letters) (hz : z = w ∘ cA.letters)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hπ : ∀ b, π b = castPairing (congrFun hz b) (congrFun hz' b) (π₁ (cA.letters b)))
    (π' : ∀ b, y' b ⊗ Yc b ⟶ 𝟙_ (Center C))
    (uA : UA.space k ⟨r.1, r.2.1⟩ z z') (uB : UB.space k ⟨r.1, r.2.1⟩ Yc y')
    (x : PF.space k ⟨r.1, r.2.1⟩ Yc z')
    (hunitIn : J.value k r D PF Yc z'
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder X.as) f).trans
          (leftUnitDiffeo f 1 one_pos)))
        ((hJ.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Yc z' z z' π uA x) = x)
    (hunitOut : J'.value k r D PF Yc z'
        (Class.ofDiffeo ((seamedDiffeo f (BordismB.cylinder Y.as)).trans
          (rightUnitDiffeo f 1 one_pos)))
        ((hJ'.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Yc y' Yc z' π' x uB) = x) :
    Zl.value k r D Zr Y₁ z' (squareCell e he).hom
        (J₂.value k r D Zl Y₁ z'
          (Class.ofDiffeo (seamedDiffeo f (BordismB.ofDiffeo ψ.1 ψ.2)))
          ((hJ₂.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
            r.2.2.1).glue Y₁ y' Yc z' π' x (moveVector k ⟨r.1, r.2.1⟩ RB hY rfl uB))) =
      J₁.value k r D Zr Y₁ z'
        (Class.ofDiffeo (seamedDiffeo (BordismB.ofDiffeo φ.1 φ.2) g))
        ((hJ₁.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y₁ w' w z' π₁
          (moveVector k ⟨r.1, r.2.1⟩ RA hz rfl uA) (moveVector k ⟨r.1, r.2.1⟩ RF hY hz' x)) := by
  -- pieces of the two readings
  let idf : (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (BordismB.readOut f ψ).carrier :=
    Diffeomorph.refl _ _ _
  let hcB : MarkedCurve.Correspondence B' B ψ.1.toEquiv.symm := cB.symm (φ := ψ.1.toEquiv)
  have hidp : (f : BordismB X.as Y.as).orientation.Preserves (BordismB.readOut f ψ).orientation
      idf := (CollarDiffeo.refl (f : BordismB X.as Y.as)).preserves
  have hZ₀ := Piece.exists_transport (M' := X.as) (N' := Y'.as)
    (A' := A) (B' := B') (f' := BordismB.readOut f ψ) PF idf hidp (φ₀ := id)
    (φ₁ := ψ.1.toEquiv.symm) (MarkedCurve.Correspondence.refl A) hcB (fun _ => rfl) (fun _ => rfl)
  obtain ⟨Z₀, σ₀, R₀', h₀faces, h₀pt⟩ := hZ₀
  have R₀ : IsRelabelling PF.surface.closure Z₀.surface.closure σ₀
      (cB.letters.sumCongr (Equiv.refl A.Letter)) := R₀'
  have hout₁ : ∀ y, e (BordismB.outEnd f (ψ.1.toEquiv.symm y)) =
      BordismB.outEnd (BordismB.readIn g φ) y := fun y =>
    (BordismB.IsOver.map_outEnd he (ψ.1.symm y)).trans
      (congrArg (fun z => BordismB.outCollar g (Manifold.halfLineMk 0, z))
        (ψ.1.apply_symm_apply y))
  have hZ₁ := Piece.exists_transport (M' := X.as) (N' := Y'.as)
    (A' := A) (B' := B') (f' := BordismB.readIn g φ) PF e he.1 (φ₀ := id)
    (φ₁ := ψ.1.toEquiv.symm) (MarkedCurve.Correspondence.refl A) hcB (fun x => hin _ x) hout₁
  obtain ⟨Z₁, σ₁, R₁', h₁faces, h₁pt⟩ := hZ₁
  have R₁ : IsRelabelling PF.surface.closure Z₁.surface.closure σ₁
      (cB.letters.sumCongr (Equiv.refl A.Letter)) := R₁'
  -- the class of the square
  let sq : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ) :=
    squareDiffeo (isCellMap_of_isOver he)
  have hcell : (squareCell e he).hom = Class.ofDiffeo (((rightUnitDiffeo f 1 one_pos).relabelOut
      ψ).trans (sq.trans (absorbDiffeo φ g).symm)) :=
    (congrArg₂ Class.vcomp rfl ((congrArg (Class.vcomp (Class.ofDiffeo sq))
      (inv_eq_ofDiffeo (inUnit φ g) (absorbDiffeo φ g)
        (congrArg Iso.hom (inUnit_eq_mapCyl φ g)))).trans (Class.vcomp_ofDiffeo _ _))).trans
      (Class.vcomp_ofDiffeo _ _)
  have hIn := value_absorbIn.{s} cA cB k r D he hmA hmB RF hFfaces hFpt hD₀ hin RA hAfaces hApt
    (Z := Z₁) R₁ h₁faces h₁pt hJ hJ₁ hY hz' hz π π₁ hπ uA x hunitIn
  have hOut := value_absorbOut.{s} cB k r D hmB hD₀ RB hBfaces hBpt (Z := Z₀) R₀ h₀faces h₀pt
    hJ' hJ₂ hY π' x uB rfl hunitOut
  -- the square between the two readings
  have hpf : BordismB.IsOver (S := f) (T := BordismB.readOut f ψ) (Tight.refl X).1 ψ.1
      (Diffeomorph.refl _ _ _) :=
    ⟨(CollarDiffeo.refl f).preserves, 1, one_pos, fun _ _ => rfl, fun q _ =>
      congrArg (fun y => BordismB.outCollar f (q.1, y)) (ψ.1.symm_apply_apply q.2).symm⟩
  have hpg : BordismB.IsOver (S := f) (T := BordismB.readIn g φ) (Tight.refl X).1 ψ.1 e :=
    ⟨he.1, he.2.imp fun ε h => ⟨h.1, fun q _ => hin q.1 q.2, h.2.2⟩⟩
  have hsq : Z₀.value k r D Z₁ Y₁ z' (Class.ofDiffeo sq)
      (moveVector k ⟨r.1, r.2.1⟩ R₀ hY rfl x) = moveVector k ⟨r.1, r.2.1⟩ R₁ hY rfl x :=
    (value_moveVector k r D hpf hpg R₀ h₀faces h₀pt R₁ h₁faces h₁pt
      (fun j d hd => lt_iff_of_monotone h₀pt (MarkedCurve.Correspondence.refl A) cB
        hpf.map_inEnd hpf.map_outEnd (fun _ _ _ h => h) hmB j d hd) hD₀ (CollarDiffeo.refl f) sq
      (fun y => squareDiffeo_apply (isCellMap_of_isOver he) y) hY rfl x).trans
      (congrArg _ (LinearMap.congr_fun ((congrArg (PF.value k r D PF Yc z')
        (Class.ofDiffeo_refl f)).trans (value_refl k r D PF Yc z' hD₀)) x))
  refine (congrArg (fun c => Zl.value k r D Zr Y₁ z' c _) hcell).trans ?_
  refine (value_comp k r D J₂ Zl Zr Y₁ z' hD₀ (seamedDiffeo f (BordismB.ofDiffeo ψ.1 ψ.2))
    (((rightUnitDiffeo f 1 one_pos).relabelOut ψ).trans (sq.trans (absorbDiffeo φ g).symm)) _).trans
      ?_
  let sL := seamedDiffeo f (BordismB.ofDiffeo ψ.1 ψ.2)
  let sR := seamedDiffeo (BordismB.ofDiffeo φ.1 φ.2) g
  let R := (rightUnitDiffeo f 1 one_pos).relabelOut ψ
  let Ab := absorbDiffeo φ g
  have hassoc : sL.trans (R.trans (sq.trans Ab.symm)) = ((sL.trans R).trans sq).trans Ab.symm :=
    CollarDiffeo.ext fun _ => rfl
  have hback : (sR.trans Ab).trans Ab.symm = sR :=
    CollarDiffeo.ext fun y => Ab.toDiffeomorph.symm_apply_apply _
  refine (congrArg (fun p => J₂.value k r D Zr Y₁ z' (Class.ofDiffeo p) _) hassoc).trans ?_
  refine (value_comp k r D J₂ Z₁ Zr Y₁ z' hD₀ ((sL.trans R).trans sq) Ab.symm _).symm.trans ?_
  have h₁ : J₂.value k r D Z₁ Y₁ z' (Class.ofDiffeo ((sL.trans R).trans sq))
        ((hJ₂.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y₁ y' Yc z' π' x (moveVector k ⟨r.1, r.2.1⟩ RB hY rfl uB)) =
      moveVector k ⟨r.1, r.2.1⟩ R₁ hY rfl x := by
    refine (value_comp k r D J₂ Z₀ Z₁ Y₁ z' hD₀ (sL.trans R) sq _).symm.trans ?_
    refine Eq.trans (congrArg (Z₀.value k r D Z₁ Y₁ z' (Class.ofDiffeo sq)) ?_) hsq
    exact hOut
  refine (congrArg (Z₁.value k r D Zr Y₁ z' (Class.ofDiffeo Ab.symm)) (h₁.trans hIn.symm)).trans ?_
  refine (value_comp k r D J₁ Z₁ Zr Y₁ z' hD₀ (sR.trans Ab) Ab.symm _).trans ?_
  exact congrArg (fun p => J₁.value k r D Zr Y₁ z' (Class.ofDiffeo p) _) hback

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
