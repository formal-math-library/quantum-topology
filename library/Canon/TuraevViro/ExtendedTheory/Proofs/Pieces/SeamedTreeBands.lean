/-
Bands and rims on the pieces of the two seamed trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineMoved
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamPaths
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedRows
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamedRims
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamPieceParts
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamedTreePieces

/-!
# Bands and rims on the pieces of the seamed trees

A piece of a seamed tree is glued from two copies of a piece of pants and a piece of the
cylinder.  Along a spine joined twice from spines of the parts there is a band, whose rim runs
along the glued paths and the circles of the four ends when bands of the parts do.

## Main results

* `IsTurnPart.of_relabelling`: a relabelled surface as a part.
* `Piece.IsUnion.outVertex_mem_left`, `Piece.IsUnion.outVertex_mem_right`: the outgoing
  curve of a union at a letter of a piece is on that piece.
* `Piece.exists_leftSeamedBand`, `Piece.exists_rightSeamedBand`: **the bands and their rims.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet
open Set Function BordismB DefectTQFT TuraevViro PreAbstractSimplicialComplex TuraevViro.Surfaces
open BordismPresentation.Model Oriented Oriented.CobBicat
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves TreeShape

/-- A relabelling that increases and matches the simplices is a part for the turns. -/
theorem IsTurnPart.of_relabelling {n n' : ℕ} {ι ι' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
    {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
    {S : _root_.TuraevViro.DiscClosure K P v} {S' : _root_.TuraevViro.DiscClosure K' P' v'}
    {τ : Fin n ≃ Fin n'} {e : ι ≃ ι'} (h : Pieces.IsRelabelling S S' τ e) (hτ : StrictMono τ)
    (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P')
    (hfaces : ∀ s, s.image τ ∈ K'.faces ↔ s ∈ K.faces) : IsTurnPart S' S τ := by
  have key : ∀ a b c, ![a, b, c] ∈ P → ![τ a, τ b, τ c] ∈ P' := fun a b c habc => by
    obtain ⟨hab, -, -, hf⟩ := hP.triangle _ _ _ habc
    let d : K.Dart := ⟨(a, b), hab, (K.isRelLowerSet_faces hf).2
      (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
    obtain ⟨⟨t, ht, -⟩, hnext⟩ := side_of_mem hP S (d := d) habc
    obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
    have hface : S'.face (h.mapDart d) = Sum.inl t' :=
      (h.mapFaceFun_face d).symm.trans ((congrArg h.mapFaceFun ht).trans ht')
    by_cases hfree : IsFree P' (h.mapDart d)
    · obtain ⟨i, hi⟩ := (isFree_iff hP' S' _).1 hfree
      exact absurd (hface.symm.trans hi) Sum.inl_ne_inr
    obtain ⟨c', hc'⟩ := Classical.not_forall_not.1 hfree
    have e := congrArg Prod.snd ((congrArg Subtype.val (h.mapDart_next d)).trans
      (side_of_mem hP' S' hc').2)
    have : τ c = c' := (congrArg τ (congrArg Prod.snd hnext).symm).trans e
    exact this ▸ hc'
  refine ⟨hτ, fun s hs => (hfaces s).2 hs, fun t => ⟨fun hp => ?_, key _ _ _⟩,
    fun s hs => (hfaces s).1 hs⟩
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
  refine (hP.positive x y z hxy.ne (hxy.trans hyz).ne hyz.ne hf).elim id fun hq => ?_
  exact absurd (key _ _ _ hq) (hP'.asymm _ _ _ hp)

/-- Two paths from one vertex have one first vertex. -/
theorem head_val_of_map {Rm U : Type} {g : Rm → U × U} {L : ℕ} {w : Fin (L + 1 + 1) → U}
    {A : List Rm} (hA : A ≠ []) (h : A.map g = pairs (List.ofFn w)) : (g (A.head hA)).1 = w 0 := by
  have e := congrArg (fun l => (l.map Prod.fst).head?) h
  simp only [List.map_map, List.head?_map, List.head?_eq_some_head hA] at e
  rw [List.ofFn_succ, List.ofFn_succ, pairs_cons_cons] at e
  simpa using e

namespace Pieces

/-- A vertex of the outgoing curve of a union at a letter of the first piece is on it. -/
theorem Piece.IsUnion.outVertex_mem_left {M N M' N' : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve M} {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'}
    {f : BordismB M N} {f' : BordismB M' N'} {U : Piece (A.sum A') (B.sum B') (f.sum f')}
    {P : Piece A B f} {Q : Piece A' B' f'}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : Piece.IsUnion U P Q i₁ i₂) {u : Fin (B.sum B').triangulation.numVertices} {b : B.Letter}
    (hu : (B.sum B').letter u = Sum.inl b) : U.outVertex u ∈ range i₁ := by
  classical
  have hm : U.outVertex ((B.sum B').mark (Sum.inl b)) ∈ range i₁ :=
    ⟨_, ((TuraevViro.Excision.marked_of_part hU.isSumSurface.closure.left (Sum.inl b)).symm.trans
      (U.marked_out (Sum.inl b)))⟩
  have hc := (B.sum B').connected ((B.sum B').mark (Sum.inl b)) u
    (((B.sum B').letter_mark _).trans hu.symm)
  clear hu
  induction hc with
  | refl => exact hm
  | @tail x y _ hxy ih =>
    have hf := (U.isRim_outVertex.mem_iff _).2 hxy
    obtain ⟨p, hp⟩ := ih
    rcases (hU.isSumSurface.triangulation.faces_iff _).1 hf with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · have : U.outVertex y ∈ t.image i₁ := ht.symm ▸ Finset.mem_image_of_mem _ (by simp)
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 this
      exact ⟨z, hz⟩
    · have : U.outVertex x ∈ t.image i₂ := ht.symm ▸ Finset.mem_image_of_mem _ (by simp)
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 this
      exact absurd (hp.trans hz.symm) (hU.isSumSurface.triangulation.ne _ _)

/-- A vertex of the outgoing curve of a union at a letter of the second piece is on it. -/
theorem Piece.IsUnion.outVertex_mem_right {M N M' N' : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve M} {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'}
    {f : BordismB M N} {f' : BordismB M' N'} {U : Piece (A.sum A') (B.sum B') (f.sum f')}
    {P : Piece A B f} {Q : Piece A' B' f'}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : Piece.IsUnion U P Q i₁ i₂) {u : Fin (B.sum B').triangulation.numVertices} {b : B'.Letter}
    (hu : (B.sum B').letter u = Sum.inr b) : U.outVertex u ∈ range i₂ := by
  classical
  have hm : U.outVertex ((B.sum B').mark (Sum.inr b)) ∈ range i₂ :=
    ⟨_, ((TuraevViro.Excision.marked_of_part hU.isSumSurface.closure.right (Sum.inl b)).symm.trans
      (U.marked_out (Sum.inr b)))⟩
  have hc := (B.sum B').connected ((B.sum B').mark (Sum.inr b)) u
    (((B.sum B').letter_mark _).trans hu.symm)
  clear hu
  induction hc with
  | refl => exact hm
  | @tail x y _ hxy ih =>
    have hf := (U.isRim_outVertex.mem_iff _).2 hxy
    obtain ⟨p, hp⟩ := ih
    rcases (hU.isSumSurface.triangulation.faces_iff _).1 hf with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · have : U.outVertex x ∈ t.image i₁ := ht.symm ▸ Finset.mem_image_of_mem _ (by simp)
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 this
      exact absurd (hz.trans hp.symm) (hU.isSumSurface.triangulation.ne _ _)
    · have : U.outVertex y ∈ t.image i₂ := ht.symm ▸ Finset.mem_image_of_mem _ (by simp)
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 this
      exact ⟨z, hz⟩

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle} {n : ℕ}
  {hN : 3 ≤ n + 1}
  {P₀ : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
    (steppedCircle (n + 1) hN) m}
  {P₂ : Piece (steppedCircle (n + 1) hN) (steppedCircle (n + 1) hN) (BordismB.cylinder circle)}
  {Γ₀ : Set P₀.complex.OrdEdge} {Γ₂ : Set P₂.complex.OrdEdge}
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  -- the rims of the parts
  {Rm₀ Rm₁ Rm₂ : Type} [Finite Rm₀] [Finite Rm₁] [Finite Rm₂]
  {Sh₀ : BandShape C Rm₀ (PUnit.{1} ⊕ (PUnit.{1} ⊕ PUnit.{1}))}
  {Sh₁ : BandShape C Rm₁ (PUnit.{1} ⊕ (PUnit.{1} ⊕ PUnit.{1}))}
  {Sh₂ : BandShape C Rm₂ (PUnit.{1} ⊕ PUnit.{1})}
  {Y₀ Y₁ : PUnit.{1} ⊕ (PUnit.{1} ⊕ PUnit.{1}) → Center C}
  {Y₂ : PUnit.{1} ⊕ PUnit.{1} → Center C}
  {j₀ : Rm₀ → P₀.complex.Dart} {j₁ : Rm₁ → P₀.complex.Dart} {j₂ : Rm₂ → P₂.complex.Dart}
  (h₀ : IsBandIn Sh₀ P₀.surface.closure.toMap P₀.surface.closure.orientation
    P₀.surface.closure.base (P₀.surface.closure.colours Y₀) Γ₀ j₀ fun i => Sum.inr i)
  {pair₀ : Rm₀ → Rm₀} {b₀ : Rm₀} {F G CF CG CU : List Rm₀}
  (hr₀ : IsPantsRim Sh₀ pair₀ b₀ F G CF CG CU (pantsLetters.symm 1) (pantsLetters.symm 2)
    (pantsLetters.symm 0))
  (hp₀ : ∀ b, pair₀ b ≠ b → P₀.surface.closure.toMap.flip (j₀ b) = j₀ (pair₀ b))
  (h₁ : IsBandIn Sh₁ P₀.surface.closure.toMap P₀.surface.closure.orientation
    P₀.surface.closure.base (P₀.surface.closure.colours Y₁) Γ₀ j₁ fun i => Sum.inr i)
  {pair₁ : Rm₁ → Rm₁} {b₁ : Rm₁} {A₁ A₂ CL CR CU₁ : List Rm₁}
  (hr₁ : IsPantsRim Sh₁ pair₁ b₁ A₁ A₂ CL CR CU₁ (pantsLetters.symm 1) (pantsLetters.symm 2)
    (pantsLetters.symm 0))
  (hp₁ : ∀ b, pair₁ b ≠ b → P₀.surface.closure.toMap.flip (j₁ b) = j₁ (pair₁ b))
  (h₂ : IsBandIn Sh₂ P₂.surface.closure.toMap P₂.surface.closure.orientation
    P₂.surface.closure.base (P₂.surface.closure.colours Y₂) Γ₂ j₂ fun i => Sum.inr i)
  {pair₂ : Rm₂ → Rm₂} {b₂ : Rm₂} {A C₀ C₁ : List Rm₂}
  (hr₂ : IsSubdividedRim Sh₂ pair₂ b₂ (leaf (spike (leaf nil) nil)) [A]
    [annulusLetters.symm 0, annulusLetters.symm 1] [C₀, A, C₁, (A.map pair₂).reverse])
  (hp₂ : ∀ b, pair₂ b ≠ b → P₂.surface.closure.toMap.flip (j₂ b) = j₂ (pair₂ b))
  -- the steps of the paths of the parts
  {vP : Fin 2 → Fin (n + 1 + 1) → Fin P₀.surface.triangulation.numVertices}
  {vI : Fin (n + 1 + 1) → Fin P₂.surface.triangulation.numVertices}
  (hstart : vP 1 0 = vP 0 0)
  (hF : F.map (fun b => (j₀ b).1) = pairs (List.ofFn (vP 1)))
  (hG : G.map (fun b => (j₀ b).1) = pairs (List.ofFn (vP 0)))
  (hA₁ : A₁.map (fun b => (j₁ b).1) = pairs (List.ofFn (vP 1)))
  (hA₂ : A₂.map (fun b => (j₁ b).1) = pairs (List.ofFn (vP 0)))
  (hA : A.map (fun b => (j₂ b).1) = pairs (List.ofFn vI))

include hdim h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂ hstart hF hG hA₁ hA₂ hA

open Classical in
/-- **The band of the seamed left tree** along a spine joined twice from those of its parts, with
its rim along the glued paths. -/
theorem Piece.exists_leftSeamedBand
    {L : Piece (((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).sum
      (steppedCircle (n + 1) hN)) (steppedCircle (n + 1) hN) (seamedLeft m)}
    {P : Piece (((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).sum
        (steppedCircle (n + 1) hN)) ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
      (homSum m (𝟙 (CobBicat.of circle)))}
    {i₁ : Fin P₀.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
    {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
    {gA : Fin P.T.numVertices → Fin L.T.numVertices}
    {gR : Fin P₀.T.numVertices → Fin L.T.numVertices}
    (hU : Piece.IsUnion (f := m) (f' := BordismB.cylinder circle) P P₀ P₂ i₁ i₂)
    (hL : Piece.IsPrismPiece L P P₀
      (glueL _ m ∘ glueL (homSum m (𝟙 (CobBicat.of circle)))
        (BordismB.cylinder (circle.sum circle))) (glueR _ m)
      (glueL _ m ∘ glueR (homSum m (𝟙 (CobBicat.of circle)))
        (BordismB.cylinder (circle.sum circle))) gA gR)
    {V : Fin 3 → Fin (n + 1 + (n + 1) + 1 + 1) → Fin L.surface.triangulation.numVertices}
    (hV : V = ![gluedPath (P.surfaceMap L gA) (P₀.surfaceMap L gR) (i₁ ∘ vP 1) (vP 1),
      gluedPath (P.surfaceMap L gA) (P₀.surfaceMap L gR) (i₁ ∘ vP 0) (vP 1),
      gluedPath (P.surfaceMap L gA) (P₀.surfaceMap L gR) (i₂ ∘ vI) (vP 0)])
    (Y : PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1}) → Center C)
    -- the spine
    {n₁ : ℕ} {ι₁ : Type} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
    {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {T₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
    {i : Fin n₁ → Fin L.surface.triangulation.numVertices} {c : ι₁} {Γ₁ : Set K₁.OrdEdge}
    {Γ : Set L.complex.OrdEdge}
    (hJ₁ : IsJoinedSpine T₁ Γ₁ i P₂.surface.closure Γ₂ (annulusLetters.symm 0)
      (P.surfaceMap L gA ∘ i₂) P₀.surface.closure Γ₀ (pantsLetters.symm 2) (P₀.surfaceMap L gR))
    (hJ : IsJoinedSpine L.surface.closure Γ id P₀.surface.closure Γ₀ (pantsLetters.symm 0)
      (P.surfaceMap L gA ∘ i₁) T₁ Γ₁ c i)
    (hm : i (v₁ c) = P₀.surfaceMap L gR (P₀.surface.marked (pantsLetters.symm 1)))
    (hside : ∀ x, T₁.toMap.face x = Sum.inr c →
      ∃ z, P₀.surface.closure.toMap.face z = Sum.inr (pantsLetters.symm 1) ∧
        Prod.map i i x.1 = Prod.map (P₀.surfaceMap L gR) (P₀.surfaceMap L gR) z.1)
    (hface : ∀ x z, P₀.surface.closure.toMap.face z = Sum.inr (pantsLetters.symm 1) →
      Prod.map i i x.1 = Prod.map (P₀.surfaceMap L gR) (P₀.surfaceMap L gR) z.1 →
      T₁.toMap.face x = Sum.inr c) :
    let j' := P₀.surfaceMap L gR
    let e₁ := P.surfaceMap L gA ∘ i₁
    let e₂ := P.surfaceMap L gA ∘ i₂;
      IsFullSpine L.surface.closure.toMap (range Sum.inl) Γ ∧
      IsSphereSpine L.surface.closure.toMap (range Sum.inl) Γ ∧
      (∀ l (a : Fin (n + 1 + (n + 1) + 1)),
        ∃ d : L.complex.Dart, d.edge ∈ Γ ∧ d.1 = (V l a.castSucc, V l a.succ)) ∧
      (∀ d : L.complex.Dart, d.edge ∈ Γ →
        (∃ l, ∃ a : Fin (n + 1 + (n + 1) + 1),
          ({d.1.1, d.1.2} : Finset _) = {V l a.castSucc, V l a.succ}) ∨
        L.surface.OnCircles {d.1.1, d.1.2}) ∧
      ∃ (Rm : Type) (_ : Finite Rm)
        (Sh : BandShape C Rm (PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1})))
        (j : Rm → L.complex.Dart)
        (h : IsBandIn Sh L.surface.closure.toMap L.surface.closure.orientation
          L.surface.closure.base (L.surface.closure.colours Y) Γ j fun i => Sum.inr i)
        (_ : h.cutRim.IsCutSphere k C L.surface.closure.orientation L.surface.closure.base)
        (pair : Rm → Rm) (b : Rm) (CU' AP AQ CL' AR CR' ST CI' : List Rm)
        (cs : List (PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1}))),
        IsSubdividedRim Sh pair b
          ((leaf nil).append
            (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
          [AP, AQ, AR, ST] cs
          [CU', AP, AQ, CL', (AQ.map pair).reverse, AR, CR', (AR.map pair).reverse,
            (AP.map pair).reverse, ST, CI', (ST.map pair).reverse] ∧
        [CU', CL', CR', CI'] = (cs.map fun i => (Sh.side i).reverse) ∧
        cs = [Sum.inl ⟨⟩, Sum.inr (Sum.inl (Sum.inl ⟨⟩)), Sum.inr (Sum.inl (Sum.inr ⟨⟩)),
          Sum.inr (Sum.inr ⟨⟩)] ∧
        (j b).1 = (j₀ (CU.head hr₀.ne_nil.2.2.2)).1.map j' j' ∧
        (∀ x, pair x ≠ x → L.surface.closure.toMap.flip (j x) = j (pair x)) ∧
        (∀ x, pair x = x → L.surface.closure.colours Y
          (L.surface.closure.toMap.face (L.surface.closure.toMap.flip (j x))) ≠ none) ∧
        (AP ++ AQ).map (fun b => (j b).1) = pairs (List.ofFn (V 0)) ∧
        (AP ++ AR).map (fun b => (j b).1) = pairs (List.ofFn (V 1)) ∧
        ST.map (fun b => (j b).1) = pairs (List.ofFn (V 2)) ∧
        AP.tail ≠ [] ∧ AQ.length = n + 1 ∧
        [CU', CL', CR', CI'].map (List.map fun b => (j b).1) =
          [CU.map (fun b => (j₀ b).1.map j' j'), CL.map (fun b => (j₁ b).1.map e₁ e₁),
            CR.map (fun b => (j₁ b).1.map e₁ e₁), C₁.map (fun b => (j₂ b).1.map e₂ e₂)] := by
  intro j' e₁ e₂
  have hG₁ := isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle)))
    (BordismB.cylinder (circle.sum circle))
  have hG₂ := isGluing_glueL_glueR (glue (homSum m (𝟙 (CobBicat.of circle)))
    (BordismB.cylinder (circle.sum circle))) m
  obtain ⟨⟨fQ, fP₁, fP₂⟩, ⟨ownQ, own₁, own₂⟩, hmQ, hm₁, hm₂⟩ :=
    hL.exists_seamParts hG₁ hG₂ rfl hU
  let aU : PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1}) := Sum.inl ⟨⟩
  -- the band and its rim
  obtain ⟨Rm, hRm, Sh, j, h, hcut⟩ := exists_isBandIn_of_spine L.surface.closure k hdim
    hJ.isSphereSpine Y
  have hFne : F ≠ [] := fun e => by simp [e, List.ofFn_succ, pairs_cons_cons] at hF
  have hA₁ne : A₁ ≠ [] := fun e => by simp [e, List.ofFn_succ, pairs_cons_cons] at hA₁
  have hAne : A ≠ [] := fun e => by simp [e, List.ofFn_succ, pairs_cons_cons] at hA
  have hGne := hr₀.ne_nil.1
  have hA₂ne := hr₁.ne_nil.1
  obtain ⟨u₁, u₂, pair, b, CU', AP, AQ, CL', AR, CR', ST, CI', cs, ⟨hu₁, hu₂⟩, hrim,
      ⟨hCU, hAP, hAQ, hCL, hAR, hCR, hST, hCI⟩, hcs, hcirc, hfirst, hp, hp'⟩ :=
    h.exists_leftJoinedRim fQ fP₁ fP₂ h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂
      (fun z hz => ownQ _ z hz) (fun z hz => own₁ _ z hz) (fun z hz => own₁ _ z hz)
      (fun z hz => own₂ _ z hz) (aU := aU) (aL := Sum.inr (Sum.inl (Sum.inl ⟨⟩)))
      (aR := Sum.inr (Sum.inl (Sum.inr ⟨⟩))) (aI := Sum.inr (Sum.inr ⟨⟩))
      (hmQ _) (hm₁ _) (hm₁ _) (hm₂ _)
      (fun a => by rcases a with _ | (_ | _) | _ <;> simp [aU])
      hFne hGne hA₁ne hAne hJ₁ hJ hside hface hm
  replace hcs := (List.map_id' cs).symm.trans hcs
  have hu₁' : u₁.1 = (j' (j₀ (F.getLast hFne)).1.2, e₁ (j₁ (A₂.head hA₂ne)).1.1) := by
    rw [head_val_of_map hA₂ne hA₂, ← hstart, ← head_val_of_map hA₁ne hA₁]
    exact hu₁
  have hv₀ : (AP ++ AQ).map (fun b => (j b).1) = pairs (List.ofFn (V 0)) := by
    subst hV
    exact map_val_seamArc fQ fP₁ hA₁ne hFne
      (by rw [List.map_append, hAP, hAQ, List.append_assoc]; rfl) hu₁ hF hA₁
  have hv₁ : (AP ++ AR).map (fun b => (j b).1) = pairs (List.ofFn (V 1)) := by
    subst hV
    exact map_val_seamArc fQ fP₁ hA₂ne hFne
      (by rw [List.map_append, hAP, hAR, List.append_assoc]; rfl) hu₁' hF hA₂
  have hv₂ : ST.map (fun b => (j b).1) = pairs (List.ofFn (V 2)) := by
    subst hV
    exact map_val_seamArc fQ fP₂ hAne hGne hST hu₂ hG hA
  have hlen : ∀ {R : Type} {B : List R} {g : R → _} {w : Fin (n + 1 + 1) →
      Fin P₀.surface.triangulation.numVertices}, B.map g = pairs (List.ofFn w) →
      B.length = n + 1 := fun {R B g w} e => by
    rw [← List.length_map g, e, pairs_ofFn, List.length_ofFn]
  refine ⟨hJ.isFullSpine, hJ.isSphereSpine,
    fun l a => ?_,
    fun d hd => h.step_or_onCircles hJ.isFullSpine hrim hp (fun B hB x hx => ?_) d hd,
    Rm, hRm, Sh, j, h, hcut, pair, b, CU', AP, AQ, CL', AR, CR', ST, CI', cs, hrim, hcirc.symm,
    hcs, hfirst, hp, hp', hv₀, hv₁, hv₂, ?_, ?_, ?_⟩
  · fin_cases l
    exacts [IsSubdividedRim.exists_step_dart h hv₀ a, IsSubdividedRim.exists_step_dart h hv₁ a,
      IsSubdividedRim.exists_step_dart h hv₂ a]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact ⟨0, hv₀ ▸ List.mem_map_of_mem (List.mem_append_left _ hx)⟩
    · exact ⟨0, hv₀ ▸ List.mem_map_of_mem (List.mem_append_right _ hx)⟩
    · exact ⟨1, hv₁ ▸ List.mem_map_of_mem (List.mem_append_right _ hx)⟩
    · exact ⟨2, hv₂ ▸ List.mem_map_of_mem hx⟩
  · intro e
    have h₁ := congrArg List.length hAP
    rw [List.length_map, List.length_append, List.length_map, hlen hF, List.length_singleton] at h₁
    have h₂ := congrArg List.length e
    rw [List.length_tail, List.length_nil] at h₂
    omega
  · have h₁ := congrArg List.length hAQ
    rwa [List.length_map, List.length_map, hlen hA₁] at h₁
  · have hval : ∀ (B : List Rm), B.map (fun b => (j b).1) = (B.map j).map Subtype.val :=
      fun B => by rw [List.map_map]; rfl
    simp only [List.map_cons, List.map_nil, hval, hCU, hCL, hCR, hCI, List.map_map]
    rfl

open Classical in
/-- **The band of the seamed right tree with regrouped legs** along a spine joined twice from
those of its parts, with its rim along the glued paths. -/
theorem Piece.exists_rightSeamedBand
    {R : Piece ((steppedCircle (n + 1) hN).sum ((steppedCircle (n + 1) hN).sum
        (steppedCircle (n + 1) hN))) (steppedCircle (n + 1) hN)
      (glue (glue (homSum (𝟙 (CobBicat.of circle)) m)
        (BordismB.cylinder (circle.sum circle))) m)}
    {P : Piece ((steppedCircle (n + 1) hN).sum ((steppedCircle (n + 1) hN).sum
        (steppedCircle (n + 1) hN))) ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
      (homSum (𝟙 (CobBicat.of circle)) m)}
    {i₁ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
    {i₂ : Fin P₀.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
    {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin P₀.T.numVertices → Fin R.T.numVertices}
    {R' : Piece (((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).sum
      (steppedCircle (n + 1) hN)) (steppedCircle (n + 1) hN) (seamedRight m)}
    {τ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices}
    (hU : Piece.IsUnion (f := BordismB.cylinder circle) (f' := m) P P₂ P₀ i₁ i₂)
    (hR : Piece.IsPrismPiece R P P₀
      (glueL _ m ∘ glueL (homSum (𝟙 (CobBicat.of circle)) m)
        (BordismB.cylinder (circle.sum circle))) (glueR _ m)
      (glueL _ m ∘ glueR (homSum (𝟙 (CobBicat.of circle)) m)
        (BordismB.cylinder (circle.sum circle))) gA gR)
    (hτm : StrictMono τ)
    (hτ : IsRelabelling R.surface.closure R'.surface.closure τ
      ((Equiv.refl (steppedCircle (n + 1) hN).Letter).sumCongr (Equiv.sumAssoc
        (steppedCircle (n + 1) hN).Letter (steppedCircle (n + 1) hN).Letter
        (steppedCircle (n + 1) hN).Letter).symm))
    (hfaces : ∀ s, s.image τ ∈ R'.surface.triangulation.faces ↔
      s ∈ R.surface.triangulation.faces)
    {W : Fin 3 → Fin (n + 1 + (n + 1) + 1 + 1) → Fin R.surface.triangulation.numVertices}
    (hW : W = ![gluedPath (P.surfaceMap R gA) (P₀.surfaceMap R gR) (i₁ ∘ vI) (vP 1),
      gluedPath (P.surfaceMap R gA) (P₀.surfaceMap R gR) (i₂ ∘ vP 1) (vP 0),
      gluedPath (P.surfaceMap R gA) (P₀.surfaceMap R gR) (i₂ ∘ vP 0) (vP 0)])
    (Y : PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1}) → Center C)
    -- the spine
    {n₁ : ℕ} {ι₁ : Type} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
    {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {T₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
    {i₀ : Fin n₁ → Fin R.surface.triangulation.numVertices} {c : ι₁} {Γ₁ : Set K₁.OrdEdge}
    {Δ : Set R.complex.OrdEdge}
    (hJ₁₀ : IsJoinedSpine T₁ Γ₁ i₀ P₀.surface.closure Γ₀ (pantsLetters.symm 0)
      (P.surfaceMap R gA ∘ i₂) P₀.surface.closure Γ₀ (pantsLetters.symm 2) (P₀.surfaceMap R gR))
    (hJ₀ : IsJoinedSpine R.surface.closure Δ id P₂.surface.closure Γ₂ (annulusLetters.symm 0)
      (P.surfaceMap R gA ∘ i₁) T₁ Γ₁ c i₀)
    (hm₀ : i₀ (v₁ c) = P₀.surfaceMap R gR (P₀.surface.marked (pantsLetters.symm 1)))
    (hside₀ : ∀ x, T₁.toMap.face x = Sum.inr c →
      ∃ z, P₀.surface.closure.toMap.face z = Sum.inr (pantsLetters.symm 1) ∧
        Prod.map i₀ i₀ x.1 = Prod.map (P₀.surfaceMap R gR) (P₀.surfaceMap R gR) z.1)
    (hface₀ : ∀ x z, P₀.surface.closure.toMap.face z = Sum.inr (pantsLetters.symm 1) →
      Prod.map i₀ i₀ x.1 = Prod.map (P₀.surfaceMap R gR) (P₀.surfaceMap R gR) z.1 →
      T₁.toMap.face x = Sum.inr c) :
    let j' := τ ∘ P₀.surfaceMap R gR
    let e₁ := τ ∘ P.surfaceMap R gA ∘ i₂
    let e₂ := τ ∘ P.surfaceMap R gA ∘ i₁
    let Γ := hτ.cells.edge '' Δ;
      IsFullSpine R'.surface.closure.toMap (range Sum.inl) Γ ∧
      IsSphereSpine R'.surface.closure.toMap (range Sum.inl) Γ ∧
      (∀ l (a : Fin (n + 1 + (n + 1) + 1)),
        ∃ d : R'.complex.Dart, d.edge ∈ Γ ∧ d.1 = (τ (W l a.castSucc), τ (W l a.succ))) ∧
      (∀ d : R'.complex.Dart, d.edge ∈ Γ →
        (∃ l, ∃ a : Fin (n + 1 + (n + 1) + 1),
          ({d.1.1, d.1.2} : Finset _) = {τ (W l a.castSucc), τ (W l a.succ)}) ∨
        R'.surface.OnCircles {d.1.1, d.1.2}) ∧
      ∃ (Rm : Type) (_ : Finite Rm)
        (Sh : BandShape C Rm (PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1})))
        (j : Rm → R'.complex.Dart)
        (h : IsBandIn Sh R'.surface.closure.toMap R'.surface.closure.orientation
          R'.surface.closure.base (R'.surface.closure.colours Y) Γ j fun i => Sum.inr i)
        (_ : h.cutRim.IsCutSphere k C R'.surface.closure.orientation R'.surface.closure.base)
        (pair : Rm → Rm) (b : Rm) (CU' ST CI' AP AQ CL' AR CR' : List Rm)
        (cs : List (PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1}))),
        IsSubdividedRim Sh pair b
          ((leaf (spike (leaf nil) nil)).append
            (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
          [ST, AP, AQ, AR] cs
          [CU', ST, CI', (ST.map pair).reverse, AP, AQ, CL', (AQ.map pair).reverse, AR, CR',
            (AR.map pair).reverse, (AP.map pair).reverse] ∧
        [CU', CI', CL', CR'] = (cs.map fun i => (Sh.side i).reverse) ∧
        cs = [Sum.inl ⟨⟩, Sum.inr (Sum.inl (Sum.inl ⟨⟩)), Sum.inr (Sum.inl (Sum.inr ⟨⟩)),
          Sum.inr (Sum.inr ⟨⟩)] ∧
        (j b).1 = (j₀ (CU.head hr₀.ne_nil.2.2.2)).1.map j' j' ∧
        (∀ x, pair x ≠ x → R'.surface.closure.toMap.flip (j x) = j (pair x)) ∧
        (∀ x, pair x = x → R'.surface.closure.colours Y
          (R'.surface.closure.toMap.face (R'.surface.closure.toMap.flip (j x))) ≠ none) ∧
        ST.map (fun b => (j b).1) = pairs (List.ofFn (τ ∘ W 0)) ∧
        (AP ++ AQ).map (fun b => (j b).1) = pairs (List.ofFn (τ ∘ W 1)) ∧
        (AP ++ AR).map (fun b => (j b).1) = pairs (List.ofFn (τ ∘ W 2)) ∧
        AP.tail ≠ [] ∧ AQ.length = n + 1 ∧
        [CU', CI', CL', CR'].map (List.map fun b => (j b).1) =
          [CU.map (fun b => (j₀ b).1.map j' j'), C₁.map (fun b => (j₂ b).1.map e₂ e₂),
            CL.map (fun b => (j₁ b).1.map e₁ e₁), CR.map (fun b => (j₁ b).1.map e₁ e₁)] := by
  intro j' e₁ e₂ Γ
  have hG₁ := isGluing_glueL_glueR (homSum (𝟙 (CobBicat.of circle)) m)
    (BordismB.cylinder (circle.sum circle))
  have hG₂ := isGluing_glueL_glueR (glue (homSum (𝟙 (CobBicat.of circle)) m)
    (BordismB.cylinder (circle.sum circle))) m
  obtain ⟨⟨fQ₀, fP₂₀, fP₁₀⟩, ⟨ownQ, own₂, own₁⟩, hmQ, hm₂, hm₁⟩ :=
    hR.exists_seamParts hG₁ hG₂ rfl hU
  have hτ2 : Function.Injective (Prod.map τ τ) := τ.injective.prodMap τ.injective
  have hid : (τ ∘ id ∘ τ.symm) = id := funext τ.apply_symm_apply
  let i := τ ∘ i₀
  have hJ₁ := hJ₁₀.comp τ.injective
  have hJ : IsJoinedSpine R'.surface.closure Γ id P₂.surface.closure Γ₂ (annulusLetters.symm 0) e₂
      T₁ Γ₁ c i := hid ▸ (hJ₀.map_relabelling hτ).comp τ.injective
  have hside : ∀ x, T₁.toMap.face x = Sum.inr c →
      ∃ z, P₀.surface.closure.toMap.face z = Sum.inr (pantsLetters.symm 1) ∧
        Prod.map i i x.1 = Prod.map j' j' z.1 := fun x hx => by
    obtain ⟨z, hz, e⟩ := hside₀ x hx
    exact ⟨z, hz, congrArg (Prod.map τ τ) e⟩
  have hface : ∀ x z, P₀.surface.closure.toMap.face z = Sum.inr (pantsLetters.symm 1) →
      Prod.map i i x.1 = Prod.map j' j' z.1 → T₁.toMap.face x = Sum.inr c :=
    fun x z hz e => hface₀ x z hz (hτ2 e)
  -- the parts, moved
  have fτ := IsTurnPart.of_relabelling hτ hτm R.isTriangleOrder R'.isTriangleOrder hfaces
  have fQ := fτ.trans fQ₀
  have fP₁ := fτ.trans fP₁₀
  have fP₂ := fτ.trans fP₂₀
  have hown : ∀ {q : ℕ} {g : Fin q → Fin R.surface.triangulation.numVertices} {a b : Fin q},
      (∀ w, ({g a, g b, w} : Finset _) ∈ R.complex.faces → w ∈ range g) →
      ∀ w, ({τ (g a), τ (g b), w} : Finset _) ∈ R'.complex.faces → w ∈ range (τ ∘ g) :=
    fun {q g a b} hg w hw => by
      obtain ⟨w, rfl⟩ := τ.surjective w
      obtain ⟨y, hy⟩ := hg w ((hfaces _).1 (by simpa [Finset.image_insert] using hw))
      exact ⟨y, congrArg τ hy⟩
  have hmark : ∀ a, R'.surface.marked ((Equiv.refl (steppedCircle (n + 1) hN).Letter).sumCongr
      (Equiv.sumAssoc (steppedCircle (n + 1) hN).Letter (steppedCircle (n + 1) hN).Letter
        (steppedCircle (n + 1) hN).Letter).symm a) = τ (R.surface.marked a) := fun a =>
    ((R'.surface.closure.vert_discBase _).symm.trans (congrArg Prod.fst (hτ.discBase a))).trans
      (congrArg τ (R.surface.closure.vert_discBase a))
  -- the band and its rim
  obtain ⟨Rm, hRm, Sh, j, h, hcut⟩ :=
    exists_isBandIn_of_spine R'.surface.closure k hdim hJ.isSphereSpine Y
  have hFne : F ≠ [] := fun e => by simp [e, List.ofFn_succ, pairs_cons_cons] at hF
  have hA₁ne : A₁ ≠ [] := fun e => by simp [e, List.ofFn_succ, pairs_cons_cons] at hA₁
  have hAne : A ≠ [] := fun e => by simp [e, List.ofFn_succ, pairs_cons_cons] at hA
  have hGne := hr₀.ne_nil.1
  have hA₂ne := hr₁.ne_nil.1
  obtain ⟨u₁, u₂, pair, b, CU', ST, CI', AP, AQ, CL', AR, CR', cs, ⟨hu₁, hu₂⟩, hrim,
      ⟨hCU, hAP, hAQ, hCL, hAR, hCR, hST, hCI⟩, hcs, hcirc, hfirst, hp, hp'⟩ :=
    h.exists_rightJoinedRim fQ fP₁ fP₂ h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂
      (fun z hz => hown (ownQ _ z hz)) (fun z hz => hown (own₁ _ z hz))
      (fun z hz => hown (own₁ _ z hz)) (fun z hz => hown (own₂ _ z hz))
      (aU := Sum.inl PUnit.unit) (aL := Sum.inr (Sum.inl (Sum.inr PUnit.unit)))
      (aR := Sum.inr (Sum.inr PUnit.unit)) (aI := Sum.inr (Sum.inl (Sum.inl PUnit.unit)))
      ((hmark (Sum.inl ⟨⟩)).trans (congrArg τ (hmQ _)))
      ((hmark (Sum.inr (Sum.inr (Sum.inl ⟨⟩)))).trans (congrArg τ (hm₁ _)))
      ((hmark (Sum.inr (Sum.inr (Sum.inr ⟨⟩)))).trans (congrArg τ (hm₁ _)))
      ((hmark (Sum.inr (Sum.inl ⟨⟩))).trans (congrArg τ (hm₂ _)))
      (fun a => by rcases a with ⟨⟩ | (⟨⟩ | ⟨⟩) | ⟨⟩ <;> simp)
      hFne hGne hA₁ne hAne hJ₁ hJ hside hface (congrArg τ hm₀)
  replace hcs := (List.map_id' cs).symm.trans hcs
  have hu₁' : u₁.1 = (j' (j₀ (G.getLast hGne)).1.2, e₁ (j₁ (A₂.head hA₂ne)).1.1) := by
    rw [head_val_of_map hA₂ne hA₂, ← hstart, ← head_val_of_map hA₁ne hA₁]
    exact hu₁
  have hglue : ∀ {q q' : ℕ} (a : Fin q → Fin R.surface.triangulation.numVertices)
      (b : Fin q' → Fin R.surface.triangulation.numVertices) (x : Fin (n + 1 + 1) → Fin q)
      (y : Fin (n + 1 + 1) → Fin q'),
      τ ∘ gluedPath a b x y = gluedPath (τ ∘ a) (τ ∘ b) x y :=
    fun a b x y => funext fun c => by simp only [gluedPath, Function.comp_apply]; split_ifs <;> rfl
  have hw₀ : ST.map (fun b => (j b).1) = pairs (List.ofFn (τ ∘ W 0)) := by
    subst hW
    exact (map_val_seamArc fQ fP₂ hAne hFne hST hu₂ hF hA).trans
      (congrArg (fun f => pairs (List.ofFn f)) (hglue _ _ (i₁ ∘ vI) (vP 1)).symm)
  have hw₁ : (AP ++ AQ).map (fun b => (j b).1) = pairs (List.ofFn (τ ∘ W 1)) := by
    subst hW
    exact (map_val_seamArc fQ fP₁ hA₁ne hGne
      (by rw [List.map_append, hAP, hAQ, List.append_assoc]; rfl) hu₁ hG hA₁).trans
      (congrArg (fun f => pairs (List.ofFn f)) (hglue _ _ (i₂ ∘ vP 1) (vP 0)).symm)
  have hw₂ : (AP ++ AR).map (fun b => (j b).1) = pairs (List.ofFn (τ ∘ W 2)) := by
    subst hW
    exact (map_val_seamArc fQ fP₁ hA₂ne hGne
      (by rw [List.map_append, hAP, hAR, List.append_assoc]; rfl) hu₁' hG hA₂).trans
      (congrArg (fun f => pairs (List.ofFn f)) (hglue _ _ (i₂ ∘ vP 0) (vP 0)).symm)
  have hlen : ∀ {R : Type} {B : List R} {g : R → _} {w : Fin (n + 1 + 1) →
      Fin P₀.surface.triangulation.numVertices}, B.map g = pairs (List.ofFn w) →
      B.length = n + 1 := fun {R B g w} e => by
    rw [← List.length_map g, e, pairs_ofFn, List.length_ofFn]
  refine ⟨hJ.isFullSpine, hJ.isSphereSpine,
    fun l a => ?_,
    fun d hd => h.step_or_onCircles hJ.isFullSpine hrim hp (w := fun l => τ ∘ W l)
      (fun B hB x hx => ?_) d hd,
    Rm, hRm, Sh, j, h, hcut, pair, b, CU', ST, CI', AP, AQ, CL', AR, CR', cs, hrim, hcirc.symm,
    hcs, hfirst, hp, hp', hw₀, hw₁, hw₂, ?_, ?_, ?_⟩
  · fin_cases l
    exacts [IsSubdividedRim.exists_step_dart h hw₀ a, IsSubdividedRim.exists_step_dart h hw₁ a,
      IsSubdividedRim.exists_step_dart h hw₂ a]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact ⟨0, hw₀ ▸ List.mem_map_of_mem hx⟩
    · exact ⟨1, hw₁ ▸ List.mem_map_of_mem (List.mem_append_left _ hx)⟩
    · exact ⟨1, hw₁ ▸ List.mem_map_of_mem (List.mem_append_right _ hx)⟩
    · exact ⟨2, hw₂ ▸ List.mem_map_of_mem (List.mem_append_right _ hx)⟩
  · intro e
    have h₁ := congrArg List.length hAP
    rw [List.length_map, List.length_append, List.length_map, hlen hG, List.length_singleton] at h₁
    have h₂ := congrArg List.length e
    rw [List.length_tail, List.length_nil] at h₂
    omega
  · have h₁ := congrArg List.length hAQ
    rwa [List.length_map, List.length_map, hlen hA₁] at h₁
  · have hval : ∀ (B : List Rm), B.map (fun b => (j b).1) = (B.map j).map Subtype.val :=
      fun B => by rw [List.map_map]; rfl
    simp only [List.map_cons, List.map_nil, hval, hCU, hCL, hCR, hCI, List.map_map]
    rfl

end Pieces

end ShortProofs.TuraevViroExtended
