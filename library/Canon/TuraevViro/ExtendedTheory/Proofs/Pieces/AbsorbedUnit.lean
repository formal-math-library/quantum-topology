/-
A moved unit glued at an end is absorbed.
-/
import Canon.Lemmas.Bordism.CircleBalance
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.UnitSqueeze
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamedModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedValueMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedEnds

/-!
# Absorption of moved units

A unit is absorbed by the squeeze into a collar.  When it and its neighbour move along
diffeomorphisms of the ends, the moved unit is absorbed by the squeeze of the cylinder of the
diffeomorphism, which leaves the moved neighbour.

## Main results

* `Piece.value_absorbIn`: **a moved unit at the incoming end is absorbed.**
* `Piece.value_absorbOut`: **a moved unit at the outgoing end is absorbed.**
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
  (cA : MarkedCurve.Correspondence A A' φ.1) (cB : MarkedCurve.Correspondence B B' ψ.1)
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  (he : BordismB.IsOver φ.1 ψ.1 e)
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

section In

variable {UA : Piece A A (BordismB.cylinder X.as)} {MA : Piece A A' (BordismB.ofDiffeo φ.1 φ.2)}
  {σA : Fin UA.surface.triangulation.numVertices ≃ Fin MA.surface.triangulation.numVertices}
  {Z : Piece A B' (BordismB.readIn g φ)}
  {σZ : Fin PF.surface.triangulation.numVertices ≃ Fin Z.surface.triangulation.numVertices}
  {J : Piece A B (BordismB.glue (BordismB.glue (BordismB.cylinder X.as)
    (BordismB.cylinder X.as)) f)}
  {gA : Fin UA.T.numVertices → Fin J.T.numVertices}
  {gR : Fin PF.T.numVertices → Fin J.T.numVertices}
  {J₁ : Piece A B' (BordismB.glue (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2)
    (BordismB.cylinder X'.as)) g)}
  {gA₁ : Fin MA.T.numVertices → Fin J₁.T.numVertices}
  {gR₁ : Fin PG.T.numVertices → Fin J₁.T.numVertices}

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- the glued pieces are compared through their carriers
include he hmA hmB hFfaces hFpt in
/-- **A moved unit at the incoming end is absorbed**: if `u` is absorbed by the squeeze into the
incoming collar, then the moved `u` glued with a moved vector is absorbed by that of the cylinder
of `φ`. -/
theorem value_absorbIn (hD₀ : D.1 ≠ 0)
    (hin : ∀ t x, e (BordismB.inCollar f (t, x)) = BordismB.inCollar g (t, φ.1 x))
    (RA : IsRelabelling UA.surface.closure MA.surface.closure σA
      (cA.letters.sumCongr (Equiv.refl _)))
    (hAfaces : ∀ s, s.image σA ∈ MA.surface.triangulation.faces ↔
      s ∈ UA.surface.triangulation.faces)
    (hApt : ∀ (x : UA.surface.triangulation.complex.stdRealization)
      (x' : MA.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin MA.surface.triangulation.numVertices → ℝ) (σA u) =
        (x : Fin UA.surface.triangulation.numVertices → ℝ) u) →
      MA.surface.triangulation.toHomeomorph x' = UA.surface.triangulation.toHomeomorph x)
    (RZ : IsRelabelling PF.surface.closure Z.surface.closure σZ
      (cB.letters.sumCongr (Equiv.refl _)))
    (hZfaces : ∀ s, s.image σZ ∈ Z.surface.triangulation.faces ↔
      s ∈ PF.surface.triangulation.faces)
    (hZpt : ∀ (x : PF.surface.triangulation.complex.stdRealization)
      (x' : Z.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Z.surface.triangulation.numVertices → ℝ) (σZ u) =
        (x : Fin PF.surface.triangulation.numVertices → ℝ) u) →
      Z.surface.triangulation.toHomeomorph x' = e (PF.surface.triangulation.toHomeomorph x))
    (hJ : IsPrismPiece J UA PF (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder X.as)) gA gR)
    (hJ₁ : IsPrismPiece J₁ MA PG (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder X'.as)) gA₁ gR₁)
    {Yc : B.Letter → Center C} {z' z : A.Letter → Center C} {Y₁ : B'.Letter → Center C}
    {w' w : A'.Letter → Center C} (hY : Yc = Y₁ ∘ cB.letters) (hz' : z' = w' ∘ cA.letters)
    (hz : z = w ∘ cA.letters) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hπ : ∀ b, π b = castPairing (congrFun hz b) (congrFun hz' b) (π₁ (cA.letters b)))
    (u : UA.space k ⟨r.1, r.2.1⟩ z z') (x : PF.space k ⟨r.1, r.2.1⟩ Yc z')
    (hunit : J.value k r D PF Yc z'
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder X.as) f).trans
          (leftUnitDiffeo f 1 one_pos)))
        ((hJ.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Yc z' z z' π u x) = x) :
    J₁.value k r D Z Y₁ z'
        (Class.ofDiffeo ((seamedDiffeo (BordismB.ofDiffeo φ.1 φ.2) g).trans (absorbDiffeo φ g)))
        ((hJ₁.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y₁ w' w z' π₁
          (moveVector k ⟨r.1, r.2.1⟩ RA hz rfl u) (moveVector k ⟨r.1, r.2.1⟩ RF hY hz' x)) =
      moveVector k ⟨r.1, r.2.1⟩ RZ hY rfl x := by
  have hcomp : IsCellMap (f := BordismB.cylinder X.as) (g := BordismB.ofDiffeo φ.1 φ.2)
      (Tight.refl X) φ id :=
    ⟨Diffeomorph.refl _ _ _, fun _ => rfl, (CollarDiffeo.refl (BordismB.cylinder X.as)).preserves,
      1, one_pos, fun _ _ => rfl, fun q _ => congrArg (fun y => BordismB.outCollar
        (BordismB.cylinder X.as) (q.1, y)) (φ.1.symm_apply_apply q.2).symm⟩
  have hef : IsCellMap φ ψ e := isCellMap_of_isOver he
  have hseam : IsCellMap (f := BordismB.cylinder X.as) (g := BordismB.cylinder X'.as) φ φ
      (cylinderCongrDiffeomorph φ.1) := isCellMap_cylinderCongr φ
  have hglued : IsCellMap
      (f := BordismB.glue (BordismB.cylinder X.as) (BordismB.cylinder X.as))
      (g := BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as)) (Tight.refl X) φ
      (mapGlue id (cylinderCongrDiffeomorph φ.1)) :=
    isCellMap_mapGlue (f := BordismB.cylinder X.as) (f' := BordismB.ofDiffeo φ.1 φ.2)
      (g := BordismB.cylinder X.as) (g' := BordismB.cylinder X'.as) hcomp hseam
  have hall : IsCellMap
      (f := BordismB.glue (BordismB.glue (BordismB.cylinder X.as) (BordismB.cylinder X.as)) f)
      (g := BordismB.glue (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as)) g)
      (Tight.refl X) ψ (mapGlue (mapGlue id (cylinderCongrDiffeomorph φ.1)) e) :=
    isCellMap_mapGlue (f := BordismB.glue (BordismB.cylinder X.as) (BordismB.cylinder X.as))
      (f' := BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as)) (g := f) (g' := g)
      hglued hef
  obtain ⟨Φ, hΦx, hΦ⟩ := hall
  have hΦP : ∀ p, Φ (glueL _ f (glueL (BordismB.cylinder X.as) (BordismB.cylinder X.as) p)) =
      glueL _ g (glueL (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as) p) := fun p =>
    (hΦx _).trans ((mapGlue_glueL hglued hef _).trans (congrArg _ (mapGlue_glueL hcomp hseam p)))
  have hΦT : ∀ p, Φ (glueL _ f (glueR (BordismB.cylinder X.as) (BordismB.cylinder X.as) p)) =
      glueL _ g (glueR (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as)
        (cylinderCongrDiffeomorph φ.1 p)) := fun p =>
    (hΦx _).trans ((mapGlue_glueL hglued hef _).trans (congrArg _ (mapGlue_glueR hcomp hseam p)))
  have hΦQ : ∀ p, Φ (glueR _ f p) =
      glueR (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as)) g (e p) :=
    fun p => (hΦx _).trans (mapGlue_glueR hglued hef p)
  have hq : ∀ x, ((seamedDiffeo (BordismB.ofDiffeo φ.1 φ.2) g).trans (absorbDiffeo φ g)) (Φ x) =
      e (((seamedDiffeo (BordismB.cylinder X.as) f).trans (leftUnitDiffeo f 1 one_pos)) x) := by
    have hsq : ∀ c, e (leftUnitDiffeo f 1 one_pos (glueL (BordismB.cylinder X.as) f c)) =
        leftUnitDiffeo g 1 one_pos (glueL (BordismB.cylinder X'.as) g
          (cylinderCongrDiffeomorph φ.1 c)) := fun c => by
      obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph X.as).symm.surjective c
      exact map_leftUnitDiffeo_glueL one_pos hin u y
    have hout : ∀ t y, (id : (BordismB.cylinder X.as).carrier → _)
        (BordismB.outCollar (BordismB.cylinder X.as) (t, y)) =
          BordismB.outCollar (BordismB.ofDiffeo φ.1 φ.2) (t, φ.1 y) := fun t y =>
      congrArg (fun z => BordismB.outCollar (BordismB.cylinder X.as) (t, z))
        (φ.1.symm_apply_apply y).symm
    have hA : ∀ c, absorbDiffeo φ g (glueL (BordismB.ofDiffeo φ.1 φ.2) g c) =
        e (leftUnitDiffeo f 1 one_pos (glueL (BordismB.cylinder X.as) f c)) := fun c =>
      (congrArg (leftUnitDiffeo g 1 one_pos)
        (glueDiffeo_glueL (companionDiffeo φ) (CollarDiffeo.refl g) c)).trans (hsq c).symm
    intro x
    rcases glue_cases _ f x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rcases glue_cases _ (BordismB.cylinder X.as) v with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [hΦP]
        refine (congrArg (absorbDiffeo φ g) (glueDiffeo_glueL _ (CollarDiffeo.refl g) _)).trans
          ((hA _).trans ?_)
        refine congrArg e (congrArg (leftUnitDiffeo f 1 one_pos)
          ((congrArg (glueL (BordismB.cylinder X.as) f) ?_).trans
            (glueDiffeo_glueL _ (CollarDiffeo.refl f) _).symm))
        exact (map_rightUnitDiffeo_glueL (W := BordismB.cylinder X.as) (W' := BordismB.ofDiffeo φ.1 φ.2) (e := id) (ψ := φ.1) one_pos injective_id φ.1.surjective hout p).symm
      · rw [hΦT]
        refine (congrArg (absorbDiffeo φ g) (glueDiffeo_glueL _ (CollarDiffeo.refl g) _)).trans
          ((hA _).trans ?_)
        refine congrArg e (congrArg (leftUnitDiffeo f 1 one_pos)
          ((congrArg (glueL (BordismB.cylinder X.as) f) ?_).trans
            (glueDiffeo_glueL _ (CollarDiffeo.refl f) _).symm))
        obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph X.as).symm.surjective p
        exact (map_rightUnitDiffeo_glueR (W := BordismB.cylinder X.as) (W' := BordismB.ofDiffeo φ.1 φ.2) (e := id) (ψ := φ.1) one_pos hout u y).symm
    · rw [hΦQ]
      refine (congrArg (absorbDiffeo φ g) (glueDiffeo_glueR _ (CollarDiffeo.refl g) _)).trans ?_
      refine (congrArg (leftUnitDiffeo g 1 one_pos)
        (glueDiffeo_glueR (companionDiffeo φ) (CollarDiffeo.refl g) _)).trans ?_
      refine ((map_leftUnitDiffeo_glueR one_pos e.injective φ.1.surjective hin v).symm).trans ?_
      exact congrArg e (congrArg (leftUnitDiffeo f 1 one_pos)
        (glueDiffeo_glueR _ (CollarDiffeo.refl f) _).symm)
  have hΦT' : ∀ t p, Φ ((glueL _ f ∘ glueR (BordismB.cylinder X.as) (BordismB.cylinder X.as))
      (toPrismSpace 1 X.as.carrier (t, p))) =
      (glueL _ g ∘ glueR (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as))
        (toPrismSpace 1 X'.as.carrier (t, φ.1 p)) := fun t p =>
    (hΦT ((cylinderDiffeomorph X.as).symm (t, p))).trans (congrArg
      (fun c => glueL _ g (glueR (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as) c))
      (cylinderCongrDiffeomorph_apply φ.1 t p))
  have hout' : ∀ y, (id : (BordismB.cylinder X.as).carrier → _)
      (BordismB.outEnd (BordismB.cylinder X.as) y) =
        BordismB.outEnd (BordismB.ofDiffeo φ.1 φ.2) (φ.1 y) := fun y =>
    congrArg (fun z => BordismB.outCollar (BordismB.cylinder X.as) (Manifold.halfLineMk 0, z))
      (φ.1.symm_apply_apply y).symm
  have hp : BordismB.IsOver (S := f) (T := BordismB.readIn g φ) (Tight.refl X).1 ψ.1 e :=
    ⟨he.1, he.2.imp fun _ h => ⟨h.1, fun q _ => hin q.1 q.2, h.2.2⟩⟩
  have hkey := (IsPrismPiece.value_glue_moved.{s} (P := UA) (Q := PF) (R := J) (T := PF)
    (f := BordismB.cylinder X.as) (g := f)
    (h := BordismB.glue (BordismB.glue (BordismB.cylinder X.as) (BordismB.cylinder X.as)) f)
    (P₁ := MA) (Q₁ := PG) (R₁ := J₁) (T₁ := Z) (X := z') (X₁ := z')
    (f₁ := BordismB.ofDiffeo φ.1 φ.2) (g₁ := g)
    (h₁ := BordismB.glue (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as)) g)
    (φA := Tight.refl X) (φE := ψ) (φP := id) (φQ := e) k r D hD₀ hJ
    (isGluing_glueL_glueR (BordismB.cylinder X.as) (BordismB.cylinder X.as))
    (isGluing_glueL_glueR _ f) rfl hJ₁
    (isGluing_glueL_glueR (BordismB.ofDiffeo φ.1 φ.2) (BordismB.cylinder X'.as))
    (isGluing_glueL_glueR _ g) rfl (MarkedCurve.Correspondence.refl A) (fun _ _ _ h => h) cA hmA
    cB hmB RA hAfaces hApt hout' RF hFfaces hFpt (fun y => hin _ y) RZ hZfaces e hp hZpt Φ hΦ
    hΦP hΦQ hΦT' _ _ hq hY hz' hz rfl π π₁ hπ u x)
  refine (congrArg (J₁.value k r D Z Y₁ z' _) ?_).trans (hkey.trans (congrArg _ hunit))
  refine congrArg₂ (fun a b => (hJ₁.glued.{s} (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y₁ w' w z' π₁ a b) ?_ ?_
  · rfl
  · rfl

end In

section Out

omit [IsAlgClosed k] [IsFusion k C] [IsSpherical C] [MonoidalLinear k C] [MonoidalPreadditive C]
  [Linear k C] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- A piece is a relabelling of itself. -/
theorem isRelabelling_self :
    IsRelabelling PF.surface.closure PF.surface.closure (Equiv.refl _)
      ((Equiv.refl B.Letter).sumCongr (Equiv.refl A.Letter)) :=
  ⟨fun _ _ _ => Iff.rfl, fun d d' h => by obtain rfl : d' = d := Subtype.ext h; rfl,
    fun a => by cases a <;> rfl⟩

/-- Moving a piece to itself does not move a vector. -/
theorem moveVector_self (Yc : B.Letter → Center C) (Xc : A.Letter → Center C)
    (x : PF.space k ⟨r.1, r.2.1⟩ Yc Xc) :
    moveVector k ⟨r.1, r.2.1⟩ (isRelabelling_self (PF := PF)) (Y := Yc) (X := Xc) rfl rfl x = x := by
  have key : ∀ (c : (B.sum A.reverse).Letter ≃ (B.sum A.reverse).Letter) (_ : c = Equiv.refl _)
      (R : IsRelabelling PF.surface.closure PF.surface.closure (Equiv.refl _) c)
      (hc : Sum.elim Yc Xc = Sum.elim Yc Xc ∘ c),
      (R.rangeRelabel k ⟨r.1, r.2.1⟩ (Sum.elim Yc Xc)
        (rangeCast k PF.surface.closure ⟨r.1, r.2.1⟩ hc x)).1 = x.1 := by
    rintro c rfl R hc
    refine ((R.coe_rangeRelabel k ⟨r.1, r.2.1⟩ _ _).trans (congrArg
      (R.relabel k (Sum.elim Yc Xc) ⟨r.1, r.2.1⟩) ?_)).trans
      (IsRelabelling.relabel_refl_discs k (Sum.elim Yc Xc) ⟨r.1, r.2.1⟩ r.2.2.1 R x.1)
    rfl
  refine (moveVector_apply k ⟨r.1, r.2.1⟩ (isRelabelling_self (PF := PF)) (Y := Yc) (X := Xc)
    rfl rfl x).trans (Subtype.ext ?_)
  exact key _ (Equiv.ext fun c => by rcases c with c | c <;> rfl) (isRelabelling_self (PF := PF))
    (colours_sumCongr rfl rfl)

variable {UB : Piece B B (BordismB.cylinder Y.as)} {MB : Piece B B' (BordismB.ofDiffeo ψ.1 ψ.2)}
  {σB : Fin UB.surface.triangulation.numVertices ≃ Fin MB.surface.triangulation.numVertices}
  {Z : Piece A B' (BordismB.readOut f ψ)}
  {σZ : Fin PF.surface.triangulation.numVertices ≃ Fin Z.surface.triangulation.numVertices}
  {J : Piece A B (BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as))
    (BordismB.cylinder Y.as))}
  {gA : Fin PF.T.numVertices → Fin J.T.numVertices}
  {gR : Fin UB.T.numVertices → Fin J.T.numVertices}
  {J₁ : Piece A B' (BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as))
    (BordismB.ofDiffeo ψ.1 ψ.2))}
  {gA₁ : Fin PF.T.numVertices → Fin J₁.T.numVertices}
  {gR₁ : Fin MB.T.numVertices → Fin J₁.T.numVertices}

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- the glued pieces are compared through their carriers
include hmB in
/-- **A moved unit at the outgoing end is absorbed**: if `u` is absorbed by the squeeze into the
outgoing collar, then a vector glued with the moved `u` is absorbed by that of the cylinder of
`ψ`. -/
theorem value_absorbOut (hD₀ : D.1 ≠ 0)
    (RB : IsRelabelling UB.surface.closure MB.surface.closure σB
      (cB.letters.sumCongr (Equiv.refl _)))
    (hBfaces : ∀ s, s.image σB ∈ MB.surface.triangulation.faces ↔
      s ∈ UB.surface.triangulation.faces)
    (hBpt : ∀ (x : UB.surface.triangulation.complex.stdRealization)
      (x' : MB.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin MB.surface.triangulation.numVertices → ℝ) (σB u) =
        (x : Fin UB.surface.triangulation.numVertices → ℝ) u) →
      MB.surface.triangulation.toHomeomorph x' = UB.surface.triangulation.toHomeomorph x)
    (RZ : IsRelabelling PF.surface.closure Z.surface.closure σZ
      (cB.letters.sumCongr (Equiv.refl _)))
    (hZfaces : ∀ s, s.image σZ ∈ Z.surface.triangulation.faces ↔
      s ∈ PF.surface.triangulation.faces)
    (hZpt : ∀ (x : PF.surface.triangulation.complex.stdRealization)
      (x' : Z.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Z.surface.triangulation.numVertices → ℝ) (σZ u) =
        (x : Fin PF.surface.triangulation.numVertices → ℝ) u) →
      Z.surface.triangulation.toHomeomorph x' = PF.surface.triangulation.toHomeomorph x)
    (hJ : IsPrismPiece J PF UB (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder Y.as)) gA gR)
    (hJ₁ : IsPrismPiece J₁ PF MB (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder Y.as)) gA₁ gR₁)
    {Yc z : B.Letter → Center C} {Xc : A.Letter → Center C} {z' : B.Letter → Center C}
    {Y₁ : B'.Letter → Center C} (hY : Yc = Y₁ ∘ cB.letters)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (x : PF.space k ⟨r.1, r.2.1⟩ z Xc) (u : UB.space k ⟨r.1, r.2.1⟩ Yc z') (hz : z = Yc)
    (hunit : J.value k r D PF Yc Xc
        (Class.ofDiffeo ((seamedDiffeo f (BordismB.cylinder Y.as)).trans
          (rightUnitDiffeo f 1 one_pos)))
        ((hJ.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Yc z' z Xc π x u) = hz ▸ x) :
    J₁.value k r D Z Y₁ Xc
        (Class.ofDiffeo ((seamedDiffeo f (BordismB.ofDiffeo ψ.1 ψ.2)).trans
          ((rightUnitDiffeo f 1 one_pos).relabelOut ψ)))
        ((hJ₁.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y₁ z' z Xc π x (moveVector k ⟨r.1, r.2.1⟩ RB hY rfl u)) =
      moveVector k ⟨r.1, r.2.1⟩ RZ hY rfl (hz ▸ x) := by
  have hcomp : IsCellMap (f := BordismB.cylinder Y.as) (g := BordismB.ofDiffeo ψ.1 ψ.2)
      (Tight.refl Y) ψ id :=
    ⟨Diffeomorph.refl _ _ _, fun _ => rfl, (CollarDiffeo.refl (BordismB.cylinder Y.as)).preserves,
      1, one_pos, fun _ _ => rfl, fun q _ => congrArg (fun y => BordismB.outCollar
        (BordismB.cylinder Y.as) (q.1, y)) (ψ.1.symm_apply_apply q.2).symm⟩
  have hglued : IsCellMap (f := BordismB.glue f (BordismB.cylinder Y.as))
      (g := BordismB.glue f (BordismB.cylinder Y.as)) (Tight.refl X) (Tight.refl Y) id :=
    isCellMap_id _
  have hall : IsCellMap
      (f := BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as)) (BordismB.cylinder Y.as))
      (g := BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as)) (BordismB.ofDiffeo ψ.1 ψ.2))
      (Tight.refl X) ψ (mapGlue id id) :=
    isCellMap_mapGlue (f := BordismB.glue f (BordismB.cylinder Y.as))
      (f' := BordismB.glue f (BordismB.cylinder Y.as)) (g := BordismB.cylinder Y.as)
      (g' := BordismB.ofDiffeo ψ.1 ψ.2) hglued hcomp
  obtain ⟨Φ, hΦx, hΦ⟩ := hall
  have hΦL : ∀ v, Φ (glueL _ (BordismB.cylinder Y.as) v) =
      glueL (BordismB.glue f (BordismB.cylinder Y.as)) (BordismB.ofDiffeo ψ.1 ψ.2) v := fun v =>
    (hΦx _).trans (mapGlue_glueL hglued hcomp v)
  have hΦQ : ∀ p, Φ (glueR _ (BordismB.cylinder Y.as) p) =
      glueR (BordismB.glue f (BordismB.cylinder Y.as)) (BordismB.ofDiffeo ψ.1 ψ.2) p := fun p =>
    (hΦx _).trans (mapGlue_glueR hglued hcomp p)
  have hq : ∀ y, ((seamedDiffeo f (BordismB.ofDiffeo ψ.1 ψ.2)).trans
      ((rightUnitDiffeo f 1 one_pos).relabelOut ψ)) (Φ y) =
      ((seamedDiffeo f (BordismB.cylinder Y.as)).trans (rightUnitDiffeo f 1 one_pos)) y := by
    intro y
    rcases glue_cases _ (BordismB.cylinder Y.as) y with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hΦL]
      refine (congrArg ((rightUnitDiffeo f 1 one_pos).relabelOut ψ)
        (glueDiffeo_glueL (rightUnitDiffeo f 1 one_pos)
          (CollarDiffeo.refl (BordismB.ofDiffeo ψ.1 ψ.2)) _)).trans ?_
      exact congrArg (rightUnitDiffeo f 1 one_pos)
        (glueDiffeo_glueL (rightUnitDiffeo f 1 one_pos)
          (CollarDiffeo.refl (BordismB.cylinder Y.as)) v).symm
    · rw [hΦQ]
      refine (congrArg ((rightUnitDiffeo f 1 one_pos).relabelOut ψ)
        (glueDiffeo_glueR (rightUnitDiffeo f 1 one_pos)
          (CollarDiffeo.refl (BordismB.ofDiffeo ψ.1 ψ.2)) _)).trans ?_
      exact congrArg (rightUnitDiffeo f 1 one_pos)
        (glueDiffeo_glueR (rightUnitDiffeo f 1 one_pos)
          (CollarDiffeo.refl (BordismB.cylinder Y.as)) v).symm
  subst hz
  refine (IsPrismPiece.value_glue_moved.{s} (P := PF) (Q := UB) (R := J) (T := PF) (f := f)
    (g := BordismB.cylinder Y.as)
    (h := BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as)) (BordismB.cylinder Y.as))
    (P₁ := PF) (Q₁ := MB) (R₁ := J₁) (T₁ := Z) (X := Xc) (X₁ := Xc) (z := z) (z' := z') (w := z) (w' := z') (f₁ := f) (g₁ := BordismB.ofDiffeo ψ.1 ψ.2)
    (h₁ := BordismB.glue (BordismB.glue f (BordismB.cylinder Y.as)) (BordismB.ofDiffeo ψ.1 ψ.2))
    (φA := Tight.refl X) (φE := ψ) (φP := id) (φQ := id) k r D hD₀ hJ
    (isGluing_glueL_glueR f (BordismB.cylinder Y.as))
    (isGluing_glueL_glueR _ (BordismB.cylinder Y.as)) rfl hJ₁
    (isGluing_glueL_glueR f (BordismB.cylinder Y.as))
    (isGluing_glueL_glueR _ (BordismB.ofDiffeo ψ.1 ψ.2)) rfl
    (MarkedCurve.Correspondence.refl A) (fun _ _ _ h => h) (MarkedCurve.Correspondence.refl B)
    (fun _ _ _ h => h) cB hmB (σP := Equiv.refl _) isRelabelling_self
    (fun s => by simp) (fun x x' h => congrArg _ (Subtype.ext (funext h))) (fun _ => rfl) RB hBfaces
    hBpt (fun _ => rfl) RZ hZfaces (Diffeomorph.refl _ _ _)
    ⟨(CollarDiffeo.refl f).preserves, 1, one_pos, fun _ _ => rfl, fun q _ =>
      congrArg (fun y => BordismB.outCollar f (q.1, y)) (ψ.1.symm_apply_apply q.2).symm⟩
    hZpt Φ hΦ (fun p => hΦL _) hΦQ (fun t p => hΦL _) _ _ hq hY rfl rfl rfl π π
    (fun _ => (Category.id_comp _).symm) x u).trans (congrArg _ hunit) |>
    Eq.trans (congrArg _ ?_)
  exact congrArg₂ (fun a b => (hJ₁.glued.{s} (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y₁ z' _ Xc π a b)
    (moveVector_self k r z Xc x).symm rfl

end Out

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
