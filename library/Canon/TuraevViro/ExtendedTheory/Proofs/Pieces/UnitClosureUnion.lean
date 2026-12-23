/-
The moved units are closed under union.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionMovedParts
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitClosure
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitUnion

/-!
# Unions of moved units

A union of two vectors carried to chosen pieces is the carried union.  The union of the units of
two words, moved along two diffeomorphisms, is the unit of their union moved along the union of the
diffeomorphisms.  So the vectors of moved units on two sentences of structure symbols unite to the
vector of their tensor product.

## Main results

* `Piece.IsUnion.value_unionEquiv_moveVector`: values on unions of moved vectors.
* `PieceChoice.unionEquiv_value`: unions of carried vectors.
* `UnitVectors.IsUnit.value_unionEquiv_moved`: unions of moved units.
* `PieceChoice.unionEquiv_structuralVec`: **moved units are closed under union.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)
open MarkedCurve.Correspondence (KeepsOrder)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

namespace Piece.IsUnion

variable {M N M' N' M₁ N₁ M₁' N₁' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'} {A₁ : MarkedCurve M₁}
  {B₁ : MarkedCurve N₁} {A₁' : MarkedCurve M₁'} {B₁' : MarkedCurve N₁'}
  {f : BordismB M N} {f' : BordismB M' N'} {f₁ : BordismB M₁ N₁} {f₁' : BordismB M₁' N₁'}
  {g : BordismB (M.sum M') (N.sum N')} {g₁ : BordismB (M₁.sum M₁') (N₁.sum N₁')}
  {P : Piece A B f} {Q : Piece A' B' f'} {P₁ : Piece A₁ B₁ f₁} {Q₁ : Piece A₁' B₁' f₁'}
  {V : Piece (A.sum A') (B.sum B') (f.sum f')} {W : Piece (A₁.sum A₁') (B₁.sum B₁') (f₁.sum f₁')}
  {T : Piece (A.sum A') (B.sum B') g} {T₁ : Piece (A₁.sum A₁') (B₁.sum B₁') g₁}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {j₁ : Fin P₁.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {j₂ : Fin Q₁.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {σ' : Fin Q.surface.triangulation.numVertices ≃ Fin Q₁.surface.triangulation.numVertices}
  {τ : Fin T.surface.triangulation.numVertices ≃ Fin T₁.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter} {ea' : A'.Letter ≃ A₁'.Letter}
  {eb' : B'.Letter ≃ B₁'.Letter} {ec : (A.sum A').Letter ≃ (A₁.sum A₁').Letter}
  {ed : (B.sum B').Letter ≃ (B₁.sum B₁').Letter}
  {φ : BordismB.ClosedOrientedManifold.OrientedDiffeo (M.sum M') (M₁.sum M₁')}
  {ψ : BordismB.ClosedOrientedManifold.OrientedDiffeo (N.sum N') (N₁.sum N₁')}

include hD₀ in
/-- **The value of an isomorphism on a union of moved vectors** is its moved value on the union. -/
theorem value_unionEquiv_moveVector (hV : IsUnion V P Q i₁ i₂) (hW : IsUnion W P₁ Q₁ j₁ j₂)
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    (hf : ∀ s, s.image σ ∈ P₁.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces)
    {p : f.carrier → f₁.carrier}
    (hp : ∀ (x : P.surface.triangulation.complex.stdRealization)
      (x' : P₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) =
        (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P₁.surface.triangulation.toHomeomorph x' = p (P.surface.triangulation.toHomeomorph x))
    (R' : IsRelabelling Q.surface.closure Q₁.surface.closure σ' (eb'.sumCongr ea'))
    (hf' : ∀ s, s.image σ' ∈ Q₁.surface.triangulation.faces ↔ s ∈ Q.surface.triangulation.faces)
    {p' : f'.carrier → f₁'.carrier}
    (hp' : ∀ (x : Q.surface.triangulation.complex.stdRealization)
      (x' : Q₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Q₁.surface.triangulation.numVertices → ℝ) (σ' u) =
        (x : Fin Q.surface.triangulation.numVertices → ℝ) u) →
      Q₁.surface.triangulation.toHomeomorph x' = p' (Q.surface.triangulation.toHomeomorph x))
    {pf : (f.sum f').carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (f₁.sum f₁').carrier}
    {pg : g.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ g₁.carrier}
    (hpf : BordismB.IsOver φ.1 ψ.1 pf) (hpg : BordismB.IsOver φ.1 ψ.1 pg)
    (RT : IsRelabelling T.surface.closure T₁.surface.closure τ (ed.sumCongr ec))
    (hfT : ∀ s, s.image τ ∈ T₁.surface.triangulation.faces ↔ s ∈ T.surface.triangulation.faces)
    (hpT : ∀ (x : T.surface.triangulation.complex.stdRealization)
      (x' : T₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin T₁.surface.triangulation.numVertices → ℝ) (τ u) =
        (x : Fin T.surface.triangulation.numVertices → ℝ) u) →
      T₁.surface.triangulation.toHomeomorph x' = pg (T.surface.triangulation.toHomeomorph x))
    (hsum : ∀ x, pf x = Sum.map p p' x)
    {cA : MarkedCurve.Correspondence (A.sum A') (A₁.sum A₁') φ.1} (kA : KeepsOrder cA)
    {cB : MarkedCurve.Correspondence (B.sum B') (B₁.sum B₁') ψ.1} (kB : KeepsOrder cB)
    (hb : eb.sumCongr eb' = ed) (ha : ea.sumCongr ea' = ec) (q : CollarDiffeo (f.sum f') g)
    (q₁ : CollarDiffeo (f₁.sum f₁') g₁) (hq : ∀ x, q₁ (pf x) = pg (q x))
    {Y₀ : B.Letter → Center C} {Y₀' : B'.Letter → Center C} {X₀ : A.Letter → Center C}
    {X₀' : A'.Letter → Center C} {Y : B₁.Letter → Center C} {Y' : B₁'.Letter → Center C}
    {X : A₁.Letter → Center C} {X' : A₁'.Letter → Center C} (hY : Y₀ = Y ∘ eb)
    (hY' : Y₀' = Y' ∘ eb') (hX : X₀ = X ∘ ea) (hX' : X₀' = X' ∘ ea')
    {Z₀ : (B.sum B').Letter → Center C} {S₀ : (A.sum A').Letter → Center C}
    {Z : (B₁.sum B₁').Letter → Center C} {S : (A₁.sum A₁').Letter → Center C}
    (hZ₀ : Sum.elim Y₀ Y₀' = Z₀) (hS₀ : Sum.elim X₀ X₀' = S₀) (hZ : Sum.elim Y Y' = Z)
    (hS : Sum.elim X X' = S) (hZZ : Z₀ = Z ∘ ed) (hSS : S₀ = S ∘ ec)
    (a : P.space k ⟨r.1, r.2.1⟩ Y₀ X₀) (b : Q.space k ⟨r.1, r.2.1⟩ Y₀' X₀') :
    W.value k r D T₁ Z S (Class.ofDiffeo q₁)
        (rangeCast k W.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hZ hS)
          (hW.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
            (moveVector k ⟨r.1, r.2.1⟩ R hY hX a ⊗ₜ moveVector k ⟨r.1, r.2.1⟩ R' hY' hX' b))) =
      moveVector k ⟨r.1, r.2.1⟩ RT hZZ hSS (V.value k r D T Z₀ S₀ (Class.ofDiffeo q)
        (rangeCast k V.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hZ₀ hS₀)
          (hV.unionEquiv k ⟨r.1, r.2.1⟩ Y₀ Y₀' X₀ X₀' (a ⊗ₜ b)))) := by
  subst hb ha hZ₀ hS₀ hZ hS
  obtain ⟨ρ, U, hfU, hpU, hmove⟩ := hV.exists_moved k ⟨r.1, r.2.1⟩ r.2.2.1 hW R hf hp R' hf' hp'
  replace hpU := fun z z' e => (hpU z z' e).trans (hsum _).symm
  refine Eq.trans (congrArg (W.value k r D T₁ _ _ (Class.ofDiffeo q₁)) (Eq.trans ?_
    (hmove hY hY' hX hX' hZZ hSS a b).symm)) ((value_moveVector k r D hpf hpg U hfU hpU RT hfT hpT
      (lt_iff_of_monotone hpU cA cB hpf.map_inEnd hpf.map_outEnd kA kB) hD₀ q q₁ hq hZZ hSS
      _).trans (congrArg (fun v => moveVector k ⟨r.1, r.2.1⟩ RT hZZ hSS
        (V.value k r D T _ _ (Class.ofDiffeo q) v)) ?_))
  · exact Subtype.ext rfl
  · exact Subtype.ext rfl

end Piece.IsUnion

variable {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}

namespace PieceChoice

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  (P : PieceChoice A₀ m r κ) {a b a' b' : FreeMonoidalCategory PUnit.{1}}

omit [Unique A₀.Letter] in
/-- **The union of two carried vectors** is the carried union. -/
theorem unionEquiv_value (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b')
    {f₀ : BordismB (circles a) (circles b)} {g₀ : BordismB (circles a') (circles b')}
    {P₀ : Piece (wordCurve A₀ a) (wordCurve A₀ b) f₀}
    {Q₀ : Piece (wordCurve A₀ a') (wordCurve A₀ b') g₀}
    {W : Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) ((wordCurve A₀ b).sum (wordCurve A₀ b'))
      (f₀.sum g₀)}
    {i₁ : Fin P₀.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {i₂ : Fin Q₀.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    (h : Piece.IsUnion W P₀ Q₀ i₁ i₂)
    (p : CollarDiffeo f₀ (valueBordism (fun _ : PUnit.{1} => circle) m f))
    (q : CollarDiffeo g₀ (valueBordism (fun _ : PUnit.{1} => circle) m g))
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (X' : WordColour κ.Colour a')
    (Y' : WordColour κ.Colour b') (v : colourSpace r κ P₀ X Y) (w : colourSpace r κ Q₀ X' Y') :
    P.unionEquiv D hD₀ f g X Y X' Y'
        (P₀.value k r D (P.piece f) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
            (Class.ofDiffeo p) v ⊗ₜ
          Q₀.value k r D (P.piece g) (κ.obj ∘ letterColour b' Y') (κ.dual ∘ letterColour a' X')
            (Class.ofDiffeo q) w) =
      W.value k r D (P.piece (f.tensor g)) (κ.obj ∘ letterColour (b.tensor b') (Y, Y'))
        (κ.dual ∘ letterColour (a.tensor a') (X, X')) (Class.ofDiffeo (p.sum q))
        (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩
          (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
            (comp_letterColour_tensor κ.dual X X'))
          (h.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (v ⊗ₜ w))) := by
  refine (Piece.coe_valueEquiv k r D _ _ _ _ hD₀ _ _).trans ?_
  refine (congrArg ((P.united f g).value k r D (P.piece (f.tensor g)) _ _ _)
    (Piece.IsUnion.value_sum_rangeCast D hD₀ h (P.isUnion f g) p q
      (comp_letterColour_tensor κ.obj Y Y') (comp_letterColour_tensor κ.dual X X') v w).symm).trans
    ?_
  exact Piece.value_comp k r D W (P.united f g) (P.piece (f.tensor g)) _ _ hD₀ (p.sum q)
    (CollarDiffeo.refl _) _

end PieceChoice

namespace UnitVectors

variable
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
  {U : UnitVectors A₀ r κ} {a b a' b' : FreeMonoidalCategory PUnit.{1}}
  {φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {ψ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a')
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b')}

include hdim hobj hdual in
set_option maxHeartbeats 800000 in
-- the pieces of the union word are pieces of the union of two cylinders only by unfolding
/-- **The union of two moved units is a moved unit.** -/
theorem IsUnit.value_unionEquiv_moved (hU : U.IsUnit D hD₀)
    {hφ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1)}
    {hψ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a') (wordCurve A₀ b') ψ.1)}
    {χ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (a.tensor a'))
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (b.tensor b'))}
    (hφψ : χ = φ.sum ψ)
    (hχ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ (a.tensor a'))
      (wordCurve A₀ (b.tensor b')) χ.1))
    (kχ : KeepsOrder hχ.some) {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b}
    {X' : WordColour κ.Colour a'} {Y' : WordColour κ.Colour b'}
    (hY : letterColour b Y ∘ hφ.some.letters = letterColour (A₀ := A₀) a X)
    (hY' : letterColour b' Y' ∘ hψ.some.letters = letterColour (A₀ := A₀) a' X')
    (hZ : letterColour (b.tensor b') (Y, Y') ∘ hχ.some.letters =
      letterColour (A₀ := A₀) (a.tensor a') (X, X'))
    {W : Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) ((wordCurve A₀ b).sum (wordCurve A₀ b'))
      ((BordismB.ofDiffeo φ.1 φ.2).sum (BordismB.ofDiffeo ψ.1 ψ.2))}
    {i₁ : Fin (U.movedPiece φ hφ).surface.triangulation.numVertices →
      Fin W.surface.triangulation.numVertices}
    {i₂ : Fin (U.movedPiece ψ hψ).surface.triangulation.numVertices →
      Fin W.surface.triangulation.numVertices}
    (hW : Piece.IsUnion W (U.movedPiece φ hφ) (U.movedPiece ψ hψ) i₁ i₂)
    (q : CollarDiffeo ((BordismB.ofDiffeo φ.1 φ.2).sum (BordismB.ofDiffeo ψ.1 ψ.2))
      (BordismB.ofDiffeo χ.1 χ.2))
    (hq : ∀ x, q x = cylinderSumIso (circles a) (circles a') x) :
    W.value k r D (U.movedPiece χ hχ) (κ.obj ∘ letterColour (b.tensor b') (Y, Y'))
        (κ.dual ∘ letterColour (a.tensor a') (X, X')) (Class.ofDiffeo q)
        (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩
          (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
            (comp_letterColour_tensor κ.dual X X'))
          (hW.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (U.moved φ hφ hY ⊗ₜ U.moved ψ hψ hY'))) =
      U.moved χ hχ hZ := by
  refine (Piece.exists_isUnion (U.piece a) (U.piece a')).elim fun V h => h.elim fun j₁ h =>
    h.elim fun j₂ hV => ?_
  have hb : hφ.some.letters.sumCongr hψ.some.letters = hχ.some.letters :=
    (MarkedCurve.Correspondence.letters_eq hχ.some (hφ.some.sum hψ.some) (by rw [hφψ]; rfl)
      (MarkedCurve.injective_point _)).symm
  have ha : (Equiv.refl (wordCurve A₀ a).reverse.Letter).sumCongr
      (Equiv.refl (wordCurve A₀ a').reverse.Letter) =
      Equiv.refl (wordCurve A₀ (a.tensor a')).reverse.Letter := Equiv.sumCongr_refl
  have hpf : BordismB.IsOver
      (S := (BordismB.cylinder (circles a)).sum (BordismB.cylinder (circles a')))
      (T := (BordismB.ofDiffeo φ.1 φ.2).sum (BordismB.ofDiffeo ψ.1 ψ.2))
      (Tight.refl ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (a.tensor a'))).1
      χ.1 (Diffeomorph.refl _ _ _) := by
    rw [hφψ]
    exact ⟨(CollarDiffeo.refl ((BordismB.cylinder (circles a)).sum
      (BordismB.cylinder (circles a')))).preserves, 1, one_pos,
      fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl, fun ⟨t, y⟩ _ => by
        rcases y with y | y
        · exact congrArg (fun y => Sum.inl ((BordismB.cylinder (circles a)).outCollar (t, y)))
            (φ.1.symm_apply_apply y).symm
        · exact congrArg (fun y => Sum.inr ((BordismB.cylinder (circles a')).outCollar (t, y)))
            (ψ.1.symm_apply_apply y).symm⟩
  have hpg : BordismB.IsOver
      (S := BordismB.cylinder (circles (a.tensor a'))) (T := BordismB.ofDiffeo χ.1 χ.2)
      (Tight.refl ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (a.tensor a'))).1
      χ.1 (Diffeomorph.refl _ _ _) :=
    ⟨(CollarDiffeo.refl (BordismB.cylinder (circles (a.tensor a')))).preserves, 1, one_pos,
      fun _ _ => rfl, fun q _ =>
        congrArg (fun y => (BordismB.cylinder (circles (a.tensor a'))).outCollar (q.1, y))
          (χ.1.symm_apply_apply q.2).symm⟩
  have e := hV.value_unionEquiv_moveVector D hD₀ hW
    (T := U.piece (a.tensor a')) (T₁ := U.movedPiece χ hχ)
    (p := (id : (BordismB.ofDiffeo φ.1 φ.2).carrier → (BordismB.ofDiffeo φ.1 φ.2).carrier))
    (p' := (id : (BordismB.ofDiffeo ψ.1 ψ.2).carrier → (BordismB.ofDiffeo ψ.1 ψ.2).carrier))
    (U.isRelabelling_movedPiece φ hφ) (U.mem_faces_movedPiece φ hφ) (U.point_movedPiece φ hφ)
    (U.isRelabelling_movedPiece ψ hψ) (U.mem_faces_movedPiece ψ hψ) (U.point_movedPiece ψ hψ)
    hpf hpg (U.isRelabelling_movedPiece χ hχ) (U.mem_faces_movedPiece χ hχ)
    (U.point_movedPiece χ hχ) (fun x => (congrFun Sum.map_id_id x).symm)
    (MarkedCurve.Correspondence.keepsOrder_refl _) kχ hb ha
    (cylinderSumIso (circles a) (circles a')) q hq
    (congrArg (κ.obj ∘ ·) hY).symm (congrArg (κ.obj ∘ ·) hY').symm rfl rfl
    (comp_letterColour_tensor κ.obj X X') (comp_letterColour_tensor κ.dual X X')
    (comp_letterColour_tensor κ.obj Y Y') (comp_letterColour_tensor κ.dual X X')
    (congrArg (κ.obj ∘ ·) hZ).symm rfl (U.vec a X) (U.vec a' X')
  delta UnitVectors.moved
  refine Eq.trans ?_ (e.trans ?_)
  · exact DFunLike.congr rfl (DFunLike.congr rfl (DFunLike.congr rfl
      (congrArg₂ (TensorProduct.tmul k) (by rfl) (by rfl))))
  · exact DFunLike.congr rfl (Eq.trans (DFunLike.congr rfl (by rfl))
      (hU.value_unionEquiv D hD₀ hdim σ₀ hobj hdual hV X X'))

end UnitVectors

/-- The union of the inverses of two marks is the union of the two cylinders followed by the
inverse of the union of the marks. -/
theorem ofDiffeo_sum_markSum {X Y X' Y' : Oriented.CobBicat 1} {φ : Tight X Y} {ψ : Tight X' Y'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {i : f ≅ companion φ} {j : g ≅ companion ψ}
    {p : CollarDiffeo (M := X.as) (N := Y.as) f (BordismB.ofDiffeo φ.1 φ.2)}
    {q : CollarDiffeo (M := X'.as) (N := Y'.as) g (BordismB.ofDiffeo ψ.1 ψ.2)}
    (hp : i.hom = Class.ofDiffeo p) (hq : j.hom = Class.ofDiffeo q)
    (d : CollarDiffeo (M := (X.sum X').as) (N := (Y.sum Y').as) (BordismB.sum f g)
      (BordismB.ofDiffeo (φ.sum ψ).1 (φ.sum ψ).2))
    (hd : (markSum i j).hom = Class.ofDiffeo d) :
    Class.ofDiffeo (p.symm.sum q.symm) =
      Class.ofDiffeo ((companionSumDiffeo φ ψ).trans d.symm) := by
  have hr : (markSum i j).hom = Class.ofDiffeo ((p.sum q).trans (companionSumDiffeo φ ψ)) :=
    (congrArg (Class.vcomp _) (companionSum_hom φ ψ)).trans (sum_comp_ofDiffeo p q hp hq _)
  refine Eq.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun z => ?_))
    ((Class.vcomp_ofDiffeo _ _).symm.trans ((congrArg (Class.vcomp _)
      ((inv_eq_ofDiffeo _ _ hr).symm.trans (inv_eq_ofDiffeo _ _ hd))).trans
        (Class.vcomp_ofDiffeo (companionSumDiffeo φ ψ) d.symm)))
  have h : companionSumDiffeo φ ψ z = ((p.sum q).trans (companionSumDiffeo φ ψ))
      ((p.symm.sum q.symm) z) := congrArg (companionSumDiffeo φ ψ) (by
    rcases z with z | z
    · exact congrArg Sum.inl (p.apply_symm_apply z).symm
    · exact congrArg Sum.inr (q.apply_symm_apply z).symm)
  exact ((congrArg (((p.sum q).trans (companionSumDiffeo φ ψ)).symm) h).trans
    (CollarDiffeo.symm_apply_apply _ _)).symm

namespace PieceChoice

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  (P : PieceChoice A₀ m r κ) {U : UnitVectors A₀ r κ}
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))

include hdim hobj hdual in
/-- **Moved units are closed under union.** -/
theorem unionEquiv_structuralVec (hU : U.IsUnit D hD₀) {a b a' b' : FreeMonoidalCategory PUnit.{1}}
    (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b') (hf : IsStructural f)
    (hg : IsStructural g) (X : WordColour κ.Colour a) (X' : WordColour κ.Colour a') :
    P.unionEquiv D hD₀ f g X _ X' _
        (P.structuralVec U D f hf X ⊗ₜ P.structuralVec U D g hg X') =
      P.structuralVec U D (f.tensor g) ⟨hf, hg⟩ (X, X') := by
  have hclass := ofDiffeo_sum_markSum (i := structuralMark _ m f hf) (j := structuralMark _ m g hg)
    (structuralMark_hom _ m f hf) (structuralMark_hom _ m g hg)
    (structuralDiffeo _ m (f.tensor g) ⟨hf, hg⟩) (structuralMark_hom _ m (f.tensor g) ⟨hf, hg⟩)
  refine (Piece.exists_isUnion
    (U.movedPiece (structuralTight (fun _ : PUnit.{1} => circle) f hf)
      ⟨structuralCorrespondence f hf⟩)
    (U.movedPiece (structuralTight (fun _ : PUnit.{1} => circle) g hg)
      ⟨structuralCorrespondence g hg⟩)).elim fun W h => h.elim fun i₁ h => h.elim fun i₂ hW => ?_
  have e := P.unionEquiv_value D hD₀ f g hW
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m f hf).symm
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m g hg).symm X (structuralPerm f hf X) X'
    (structuralPerm g hg X') (U.moved _ _ (letterColour_some f hf X))
    (U.moved _ _ (letterColour_some g hg X'))
  refine e.trans ?_
  clear e
  have e := hU.value_unionEquiv_moved D hD₀ hdim σ₀ hobj hdual
    (χ := structuralTight (fun _ : PUnit.{1} => circle) (f.tensor g) ⟨hf, hg⟩) rfl
    ⟨structuralCorrespondence (f.tensor g) ⟨hf, hg⟩⟩
    (keepsOrder_of_structuralTight (f.tensor g) ⟨hf, hg⟩ _)
    (letterColour_some f hf X) (letterColour_some g hg X')
    (letterColour_some (f.tensor g) ⟨hf, hg⟩ (X, X')) hW
    (companionSumDiffeo (structuralTight _ f hf) (structuralTight _ g hg)) (fun _ => rfl)
  refine (LinearMap.congr_fun (congrArg (W.value k r D (P.piece (f.tensor g)) _ _) hclass) _).trans
    ?_
  refine (Piece.value_comp k r D W (U.movedPiece (structuralTight _ (f.tensor g) ⟨hf, hg⟩)
    ⟨structuralCorrespondence (f.tensor g) ⟨hf, hg⟩⟩) (P.piece (f.tensor g)) _ _ hD₀
    (companionSumDiffeo (structuralTight _ f hf) (structuralTight _ g hg))
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m (f.tensor g) ⟨hf, hg⟩).symm _).symm.trans ?_
  delta PieceChoice.structuralVec
  refine DFunLike.congr rfl (Eq.trans ?_ e)
  exact DFunLike.congr rfl (DFunLike.congr rfl (DFunLike.congr rfl rfl))

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
