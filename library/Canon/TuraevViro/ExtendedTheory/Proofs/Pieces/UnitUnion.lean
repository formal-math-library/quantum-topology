/-
Unions of units.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedTensorValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitVectors

/-!
# Unions of units

The union of the units of two words, read on the piece of the cylinder of their union, is the unit
of that word.

## Main results

* `UnitVectors.IsUnit.value_unionEquiv`: **the union of units is a unit.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.UnitVectors

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {M N : BordismB.ClosedOrientedManifold 1}

/-- The seam of two cylinders is two squeezes, in classes. -/
theorem ofDiffeo_cylinderSeam_eq_vcomp (w : FreeMonoidalCategory PUnit.{1}) :
    Class.ofDiffeo (cylinderSeam w) =
      Class.vcomp (Class.hglue
        (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (circles w)) 1 one_pos))
          (Class.id (BordismB.cylinder (circles w))))
        (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (circles w)) 1 one_pos)) := by
  refine (Pieces.ofDiffeo_cylinderSeam w).trans ?_
  rw [← Class.ofDiffeo_refl (BordismB.cylinder (circles w)), Class.hglue_ofDiffeo,
    Class.vcomp_ofDiffeo]
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)

/-- **The seams of two cylinders side by side are the seam of the cylinder over the union**, past
the interchange. -/
theorem ofDiffeo_interchange_cylinderSum (M N : BordismB.ClosedOrientedManifold 1) :
    Class.vcomp (Class.ofDiffeo (interchangeDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
        (BordismB.cylinder M) (BordismB.cylinder N)))
      (Class.vcomp (Class.hglue (Class.hglue (Class.ofDiffeo (cylinderSumIso M N))
          (Class.id (BordismB.cylinder (M.sum N)))) (Class.ofDiffeo (cylinderSumIso M N)))
        (Class.vcomp (Class.hglue
            (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (M.sum N)) 1 one_pos))
            (Class.id (BordismB.cylinder (M.sum N))))
          (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (M.sum N)) 1 one_pos)))) =
      Class.vcomp (Class.sum
          (Class.vcomp (Class.hglue
              (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder M) 1 one_pos))
              (Class.id (BordismB.cylinder M)))
            (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder M) 1 one_pos)))
          (Class.vcomp (Class.hglue
              (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder N) 1 one_pos))
              (Class.id (BordismB.cylinder N)))
            (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder N) 1 one_pos))))
        (Class.ofDiffeo (cylinderSumIso M N)) := by
  have nat := Class.hcomp_id_vcomp_rightUnitDiffeo (Class.ofDiffeo (cylinderSumIso M N)) one_pos
  change Class.vcomp (Class.hglue (Class.ofDiffeo (cylinderSumIso M N))
      (Class.id (BordismB.cylinder (M.sum N))))
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (M.sum N)) 1 one_pos)) = _ at nat
  have hi : Class.ofDiffeo (interchangeDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
      (BordismB.cylinder M) (BordismB.cylinder N)) =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo (glue (BordismB.cylinder M) (BordismB.cylinder M))
          (glue (BordismB.cylinder N) (BordismB.cylinder N)) (BordismB.cylinder M)
          (BordismB.cylinder N)).symm)
        (Class.hglue (Class.vcomp
            (Class.ofDiffeo (sumGlueDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
              (BordismB.cylinder M) (BordismB.cylinder N)).symm)
            (Class.hglue (Class.id ((BordismB.cylinder M).sum (BordismB.cylinder N)))
              (Class.ofDiffeo (cylinderSumIso M N))))
          (Class.id ((BordismB.cylinder M).sum (BordismB.cylinder N)))) := by
    simp only [interchangeDiffeo, ← Class.vcomp_ofDiffeo, ← Class.hglue_ofDiffeo,
      Class.ofDiffeo_refl]
  have hU := sum_rightUnitDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
  have hW : Class.vcomp (Class.sum
        (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder M) 1 one_pos))
        (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder N) 1 one_pos)))
      (Class.ofDiffeo (cylinderSumIso M N)) =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
          (BordismB.cylinder M) (BordismB.cylinder N)).symm)
        (Class.vcomp (Class.hglue (Class.ofDiffeo (cylinderSumIso M N))
            (Class.ofDiffeo (cylinderSumIso M N)))
          (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (M.sum N)) 1 one_pos))) := by
    rw [hU, Class.vcomp_assoc, Class.vcomp_assoc, ← nat, ← Class.vcomp_assoc
      (Class.hglue (Class.id ((BordismB.cylinder M).sum (BordismB.cylinder N)))
        (Class.ofDiffeo (cylinderSumIso M N))), ← Class.hglue_eq_vcomp']
  -- the first seams
  rw [hi, Class.sum_vcomp, sum_hglue, Class.sum_id_id]
  simp only [Class.vcomp_assoc]
  refine congrArg (Class.vcomp _) ?_
  rw [hW, ← Class.vcomp_assoc (Class.ofDiffeo (sumGlueDiffeo _ _ _ _)),
    Class.vcomp_ofDiffeo_symm, Class.id_vcomp]
  simp only [← Class.vcomp_assoc, ← Class.hglue_vcomp, Class.id_vcomp, Class.vcomp_id]
  refine congrArg (fun c => Class.vcomp (Class.hglue c _) _) ?_
  simp only [Class.vcomp_assoc]
  rw [hW, ← Class.vcomp_assoc (Class.hglue (Class.id _) _), ← Class.hglue_eq_vcomp']

/-- The classes of three seams of cylinders are related through the interchange. -/
theorem ofDiffeo_interchange_seams {M N : BordismB.ClosedOrientedManifold 1}
    {sM : CollarDiffeo (glue (glue (BordismB.cylinder M) (BordismB.cylinder M))
      (BordismB.cylinder M)) (BordismB.cylinder M)}
    {sN : CollarDiffeo (glue (glue (BordismB.cylinder N) (BordismB.cylinder N))
      (BordismB.cylinder N)) (BordismB.cylinder N)}
    {sT : CollarDiffeo (glue (glue (BordismB.cylinder (M.sum N)) (BordismB.cylinder (M.sum N)))
      (BordismB.cylinder (M.sum N))) (BordismB.cylinder (M.sum N))}
    (hM : Class.ofDiffeo sM = Class.vcomp (Class.hglue
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder M) 1 one_pos))
        (Class.id (BordismB.cylinder M)))
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder M) 1 one_pos)))
    (hN : Class.ofDiffeo sN = Class.vcomp (Class.hglue
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder N) 1 one_pos))
        (Class.id (BordismB.cylinder N)))
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder N) 1 one_pos)))
    (hT : Class.ofDiffeo sT = Class.vcomp (Class.hglue
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (M.sum N)) 1 one_pos))
        (Class.id (BordismB.cylinder (M.sum N))))
      (Class.ofDiffeo (rightUnitDiffeo (BordismB.cylinder (M.sum N)) 1 one_pos))) :
    Class.ofDiffeo (((interchangeDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
        (BordismB.cylinder M) (BordismB.cylinder N)).trans
          (glueDiffeo (glueDiffeo (cylinderSumIso M N) (CollarDiffeo.refl _))
            (cylinderSumIso M N))).trans sT) =
      Class.ofDiffeo ((sM.sum sN).trans (cylinderSumIso M N)) := by
  simp only [← Class.vcomp_ofDiffeo, ← Class.sum_ofDiffeo, ← Class.hglue_ofDiffeo,
    Class.ofDiffeo_refl, Class.vcomp_assoc, hM, hN, hT]
  simpa only [Class.vcomp_assoc] using ofDiffeo_interchange_cylinderSum M N

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))

section General

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The pairings of two lists of colours are the pairings of their union. -/
theorem pairUnion_comp_heq {β : MarkedCurve M} {β' : MarkedCurve N} {I : Type}
    (obj dual : I → Center C)
    (p : ∀ i, dual i ⊗ obj i ⟶ 𝟙_ (Center C)) (f : β.Letter → I) (g : β'.Letter → I)
    (b : β.Letter ⊕ β'.Letter) :
    HEq (pairUnion (fun j => p (f j)) (fun j => p (g j)) b) (p (Sum.elim f g b)) := by
  cases b <;> exact HEq.rfl

variable {A : MarkedCurve M} {B : MarkedCurve N}
  {P : Piece A A (BordismB.cylinder M)} {Q : Piece B B (BordismB.cylinder N)}
  {W : Piece (A.sum B) (A.sum B) ((BordismB.cylinder M).sum (BordismB.cylinder N))}
  {Z : Piece (A.sum B) (A.sum B) (BordismB.cylinder (M.sum N))}
  {R : Piece A A (glue (glue (BordismB.cylinder M) (BordismB.cylinder M)) (BordismB.cylinder M))}
  {R' : Piece B B (glue (glue (BordismB.cylinder N) (BordismB.cylinder N)) (BordismB.cylinder N))}
  {RZ : Piece (A.sum B) (A.sum B) (glue (glue (BordismB.cylinder (M.sum N))
    (BordismB.cylinder (M.sum N))) (BordismB.cylinder (M.sum N)))}
  {gA gR : Fin P.T.numVertices → Fin R.T.numVertices}
  {gA' gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
  {GA GR : Fin Z.T.numVertices → Fin RZ.T.numVertices}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}

include hD₀ in
set_option maxHeartbeats 1000000 in
-- the glued pieces of the unions are compared
/-- **The product of unions is the union of products**, read along the seams. -/
theorem value_glue_union
    (hR : Piece.IsPrismPiece R P P (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA gR)
    (hR' : Piece.IsPrismPiece R' Q Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder N)) gA' gR')
    (hRZ : Piece.IsPrismPiece RZ Z Z (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (M.sum N))) GA GR)
    (hW : Piece.IsUnion W P Q i₁ i₂)
    (sM : CollarDiffeo (glue (glue (BordismB.cylinder M) (BordismB.cylinder M))
      (BordismB.cylinder M)) (BordismB.cylinder M))
    (sN : CollarDiffeo (glue (glue (BordismB.cylinder N) (BordismB.cylinder N))
      (BordismB.cylinder N)) (BordismB.cylinder N))
    (sT : CollarDiffeo (glue (glue (BordismB.cylinder (M.sum N)) (BordismB.cylinder (M.sum N)))
      (BordismB.cylinder (M.sum N))) (BordismB.cylinder (M.sum N)))
    (hs : Class.ofDiffeo (((interchangeDiffeo (BordismB.cylinder M) (BordismB.cylinder N)
        (BordismB.cylinder M) (BordismB.cylinder N)).trans
          (glueDiffeo (glueDiffeo (cylinderSumIso M N) (CollarDiffeo.refl _))
            (cylinderSumIso M N))).trans sT) =
      Class.ofDiffeo ((sM.sum sN).trans (cylinderSumIso M N)))
    {z' z : A.Letter → Center C} {w' w : B.Letter → Center C}
    {Zt' Zt : (A.sum B).Letter → Center C} (hz' : Sum.elim z' w' = Zt') (hz : Sum.elim z w = Zt)
    {gl : Glued.{0} k ⟨r.1, r.2.1⟩ P P R} (hgl : gl = hR.glued.{0} (isGluing_glueL_glueR _ _)
      (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1)
    {gl' : Glued.{0} k ⟨r.1, r.2.1⟩ Q Q R'} (hgl' : gl' = hR'.glued.{0} (isGluing_glueL_glueR _ _)
      (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1)
    {glT : Glued.{0} k ⟨r.1, r.2.1⟩ Z Z RZ} (hglT : glT = hRZ.glued.{0} (isGluing_glueL_glueR _ _)
      (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (πT : ∀ b, Zt' b ⊗ Zt b ⟶ 𝟙_ (Center C)) (hπ : ∀ b, HEq (pairUnion π π' b) (πT b))
    (u : P.space k ⟨r.1, r.2.1⟩ z z') (v : Q.space k ⟨r.1, r.2.1⟩ w w')
    {mul : Z.space k ⟨r.1, r.2.1⟩ Zt Zt' →ₗ[k] Z.space k ⟨r.1, r.2.1⟩ Zt Zt' →ₗ[k]
      Z.space k ⟨r.1, r.2.1⟩ Zt Zt'}
    {u' : P.space k ⟨r.1, r.2.1⟩ z z'}
    (hu : R.value k r D P z z' (Class.ofDiffeo sM) (gl.glue z z' z z' π u u) = u')
    {v' : Q.space k ⟨r.1, r.2.1⟩ w w'}
    (hv : R'.value k r D Q w w' (Class.ofDiffeo sN) (gl'.glue w w' w w' π' v v) = v')
    (hmul : ∀ x y, mul x y =
      RZ.value k r D Z Zt Zt' (Class.ofDiffeo sT) (glT.glue Zt Zt' Zt Zt' πT x y)) :
    mul (W.value k r D Z Zt Zt' (Class.ofDiffeo (cylinderSumIso M N))
          (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hz hz')
            (hW.unionEquiv k ⟨r.1, r.2.1⟩ z w z' w' (u ⊗ₜ v))))
        (W.value k r D Z Zt Zt' (Class.ofDiffeo (cylinderSumIso M N))
          (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hz hz')
            (hW.unionEquiv k ⟨r.1, r.2.1⟩ z w z' w' (u ⊗ₜ v)))) =
      W.value k r D Z Zt Zt' (Class.ofDiffeo (cylinderSumIso M N))
        (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hz hz')
          (hW.unionEquiv k ⟨r.1, r.2.1⟩ z w z' w' (u' ⊗ₜ v'))) := by
  refine (hmul _ _).trans ?_
  subst hz hz' hgl hgl' hglT hu hv
  obtain rfl : pairUnion π π' = πT := funext fun b => eq_of_heq (hπ b)
  obtain ⟨V, m₁, m₂, hV⟩ := Piece.exists_isUnion R R'
  obtain ⟨G, GA', GR', hG⟩ := Piece.exists_isPrismPiece
    (isGluing_glueL_glueR ((BordismB.cylinder M).sum (BordismB.cylinder N))
      (BordismB.cylinder (M.sum N))) (isGluing_glueL_glueR _ _) W W
  have h₁ := Piece.IsPrismPiece.value_glue.{0} k r D hG (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hRZ (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
    rfl rfl (cylinderSumIso M N) (cylinderSumIso M N)
    (glueDiffeo (glueDiffeo (cylinderSumIso M N) (CollarDiffeo.refl _)) (cylinderSumIso M N))
    (fun x => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (glueDiffeo_glueR _ _) (fun x => (glueDiffeo_glueL _ _ _).trans
      (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    (Sum.elim z w) (Sum.elim z' w') (Sum.elim z w) (Sum.elim z' w') (pairUnion π π')
    (hW.unionEquiv k ⟨r.1, r.2.1⟩ z w z' w' (u ⊗ₜ v))
    (hW.unionEquiv k ⟨r.1, r.2.1⟩ z w z' w' (u ⊗ₜ v))
  have h₂ := Piece.IsPrismPiece.value_interchange_glue.{0} k hR hR' hG hW hW hV r D hD₀
    z w z' z w' w z' w' π π' u u v v
  have h₃ := Piece.IsUnion.value_sum k r D hD₀ hV hW sM sN z w z' w'
  have hc : ∀ x, Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩
      (congrArg₂ Sum.elim (Eq.refl (Sum.elim z w)) (Eq.refl (Sum.elim z' w'))) x = x :=
    fun _ => rfl
  simp only [hc]
  simp only [← h₁]
  simp only [← h₂]
  have e : ∀ x : V.space k ⟨r.1, r.2.1⟩ (Sum.elim z w) (Sum.elim z' w'),
      RZ.value k r D Z _ _ (Class.ofDiffeo sT) (G.value k r D RZ _ _ (Class.ofDiffeo
          (glueDiffeo (glueDiffeo (cylinderSumIso M N) (CollarDiffeo.refl _)) (cylinderSumIso M N)))
        (V.value k r D G _ _ (Class.ofDiffeo (interchangeDiffeo (BordismB.cylinder M)
          (BordismB.cylinder N) (BordismB.cylinder M) (BordismB.cylinder N))) x)) =
      W.value k r D Z _ _ (Class.ofDiffeo (cylinderSumIso M N))
        (V.value k r D W _ _ (Class.ofDiffeo (sM.sum sN)) x) := fun x =>
    (congrArg _ (Piece.value_comp k r D V G RZ _ _ hD₀ _ _ x)).trans
      ((Piece.value_comp k r D V RZ Z _ _ hD₀ _ _ x).trans
        ((congrArg (fun c => V.value k r D Z _ _ c x) hs).trans
          (Piece.value_comp k r D V W Z _ _ hD₀ _ _ x).symm))
  exact (e _).trans (congrArg _ (h₃ _ _))

end General

omit [Unique A₀.Letter] in
/-- The product on a cylinder, on the canonical glued state. -/
theorem selfGlue_seamGlued {w : FreeMonoidalCategory PUnit.{1}}
    (P : Piece (wordCurve A₀ w) (wordCurve A₀ w) (BordismB.cylinder (circles w)))
    (X : WordColour κ.Colour w) (x y : colourSpace r κ P X X) :
    P.selfGlue D hD₀ X x y =
      (Piece.seamPiece P P).value k r D P (κ.obj ∘ letterColour w X) (κ.dual ∘ letterColour w X)
        (Class.ofDiffeo (cylinderSeam w))
        ((Piece.seamGlued (r := r) P P).glue (κ.obj ∘ letterColour w X)
          (κ.dual ∘ letterColour w X) (κ.obj ∘ letterColour w X) (κ.dual ∘ letterColour w X)
          (fun j => κ.pairing (letterColour w X j)) x y) := by
  rw [Piece.selfGlue_apply]
  refine congrArg _ ?_
  delta Piece.seamGlue
  with_reducible rfl

include hdim hobj hdual in
set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
-- the pieces of the union word are pieces of the union of the two cylinders only by unfolding
/-- **The union of units is a unit**, read along the isomorphism of the two cylinders with the
cylinder of the union. -/
theorem IsUnit.value_unionEquiv {U : UnitVectors A₀ r κ} (hU : U.IsUnit D hD₀)
    {a a' : FreeMonoidalCategory PUnit.{1}}
    {W : Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) ((wordCurve A₀ a).sum (wordCurve A₀ a'))
      ((BordismB.cylinder (circles a)).sum (BordismB.cylinder (circles a')))}
    {i₁ : Fin (U.piece a).surface.triangulation.numVertices →
      Fin W.surface.triangulation.numVertices}
    {i₂ : Fin (U.piece a').surface.triangulation.numVertices →
      Fin W.surface.triangulation.numVertices}
    (h : Piece.IsUnion W (U.piece a) (U.piece a') i₁ i₂) (X : WordColour κ.Colour a)
    (X' : WordColour κ.Colour a') :
    (W.value k r D (U.piece (a.tensor a')) (κ.obj ∘ letterColour (a.tensor a') (X, X'))
        (κ.dual ∘ letterColour (a.tensor a') (X, X'))
        (Class.ofDiffeo (cylinderSumIso (circles a) (circles a'))))
      (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj X X')
          (comp_letterColour_tensor κ.dual X X'))
        (h.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (U.vec a X ⊗ₜ U.vec a' X'))) =
      U.vec (a.tensor a') (X, X') := by
  obtain ⟨gA, gR, hR, eR⟩ : ∃ gA gR, ∃ hR : Piece.IsPrismPiece
      (Piece.seamPiece (U.piece a) (U.piece a)) (U.piece a) (U.piece a) _ _ _ gA gR,
      Piece.seamGlued (r := r) (U.piece a) (U.piece a) = hR.glued.{0} (isGluing_glueL_glueR _ _)
        (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1 :=
    ⟨_, _, (Piece.exists_isPrismPiece_seamPiece _ _).choose_spec.choose_spec, rfl⟩
  obtain ⟨gA', gR', hR', eR'⟩ : ∃ gA gR, ∃ hR : Piece.IsPrismPiece
      (Piece.seamPiece (U.piece a') (U.piece a')) (U.piece a') (U.piece a') _ _ _ gA gR,
      Piece.seamGlued (r := r) (U.piece a') (U.piece a') = hR.glued.{0} (isGluing_glueL_glueR _ _)
        (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩ r.2.2.1 :=
    ⟨_, _, (Piece.exists_isPrismPiece_seamPiece _ _).choose_spec.choose_spec, rfl⟩
  obtain ⟨GA, GR, hZ, eZ⟩ : ∃ gA gR, ∃ hR : Piece.IsPrismPiece
      (Piece.seamPiece (U.piece (a.tensor a')) (U.piece (a.tensor a'))) (U.piece (a.tensor a'))
      (U.piece (a.tensor a')) _ _ _ gA gR,
      Piece.seamGlued (r := r) (U.piece (a.tensor a')) (U.piece (a.tensor a')) =
        hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1 :=
    ⟨_, _, (Piece.exists_isPrismPiece_seamPiece _ _).choose_spec.choose_spec, rfl⟩
  refine hU.eq_vec D hD₀ hdim σ₀ hobj hdual (a.tensor a') (X, X') ?_ ?_
  · intro h0
    have h1 := (W.valueEquiv k r D (U.piece (a.tensor a')) _ _ hD₀
      (cylinderSumIso (circles a) (circles a'))).map_eq_zero_iff.1 h0
    replace h1 := (LinearEquiv.map_eq_zero_iff _).1 ((LinearEquiv.map_eq_zero_iff _).1 h1)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k (hU.ne_zero a X)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k (hU.ne_zero a' X')
    exact mul_ne_zero hφ hψ (by simpa using congrArg (TensorProduct.lift
      (LinearMap.compl₁₂ (LinearMap.mul k k) φ ψ)) h1)
  · have hs := ofDiffeo_interchange_seams (sM := cylinderSeam a) (sN := cylinderSeam a')
      (sT := cylinderSeam (a.tensor a')) (ofDiffeo_cylinderSeam_eq_vcomp a)
      (ofDiffeo_cylinderSeam_eq_vcomp a')
      (ofDiffeo_cylinderSeam_eq_vcomp (a.tensor a'))
    have hu := (selfGlue_seamGlued (w := a) D hD₀ (U.piece a) X (U.vec a X) (U.vec a X)).symm.trans
      (hU.idempotent a X)
    have hv := (selfGlue_seamGlued (w := a') D hD₀ (U.piece a') X' (U.vec a' X')
      (U.vec a' X')).symm.trans
      (hU.idempotent a' X')
    have key := value_glue_union D hD₀ hR hR' hZ h (cylinderSeam a) (cylinderSeam a')
      (cylinderSeam (a.tensor a')) hs (comp_letterColour_tensor κ.dual X X')
      (comp_letterColour_tensor κ.obj X X') eR eR' eZ (fun j => κ.pairing (letterColour a X j))
      (fun j => κ.pairing (letterColour a' X' j))
      (fun j => κ.pairing (letterColour (a.tensor a') (X, X') j))
      (fun j => pairUnion_comp_heq κ.obj κ.dual κ.pairing (letterColour a X) (letterColour a' X') j)
      (U.vec a X) (U.vec a' X') (mul := (U.piece (a.tensor a')).selfGlue D hD₀ (X, X'))
      (u' := U.vec a X) (v' := U.vec a' X')
      (by
        revert hu
        generalize Piece.seamGlued (r := r) (U.piece a) (U.piece a) = g
        generalize cylinderSeam a = s
        exact id)
      (by
        revert hv
        generalize Piece.seamGlued (r := r) (U.piece a') (U.piece a') = g
        generalize cylinderSeam a' = s
        exact id)
      (fun x y => by
        refine (selfGlue_seamGlued (w := a.tensor a') D hD₀ (U.piece (a.tensor a'))
          (X, X') x y).trans ?_
        generalize Piece.seamGlued (r := r) (U.piece (a.tensor a')) (U.piece (a.tensor a')) = g
        generalize cylinderSeam (a.tensor a') = s
        rfl)
    exact key

end ShortProofs.TuraevViroExtended.Pieces.UnitVectors

end
