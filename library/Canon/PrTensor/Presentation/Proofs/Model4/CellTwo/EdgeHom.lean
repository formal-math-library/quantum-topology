import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeCompat

/-!
# Morphisms of centred edge collages with given ends

Centred structures on edge collages of two bimodule categories between the same vertices are
given, with comparisons at the two points. A morphism of centred collages with these ends is, up
to an icon fixing the ends, the morphism of a bimodule functor that carries the crossings, and the
icons fixing the ends between two of these are the bimodule transformations.

## Main definitions

* `BraidedDualizability.BrTensModel.EdgeEnds`: comparisons at the two points.
* `BraidedDualizability.BrTensModel.CarriesEdge`: carrying the crossings over the edge.
* `BraidedDualizability.BrTensModel.EdgeEnds.edgeHom`: the morphism of a bimodule functor.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.ext_of_eq`: extensionality by comparisons.
* `BraidedDualizability.BrTensModel.EdgeEnds.edgeHomMap_bijective`: icons fixing the ends.
* `BraidedDualizability.BrTensModel.EdgeEnds.exists_edgeHom_iso`: morphisms with given ends.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [BraidedCategory A] [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A']
  [BraidedCategory A'] [Preadditive A'] [Linear k A']

namespace CentredCollage.Hom

variable {Q : Type} [Preorder Q] {M N : CentredCollage k Q A A'}

/-- Morphisms with equal morphisms of collages and equal comparisons are equal. -/
theorem ext_of_eq {F G : Hom M N} (h : F.hom = G.hom)
    (hl : ∀ q a, HEq (F.left.iso q a) (G.left.iso q a))
    (hr : ∀ q b, HEq (F.right.iso q b) (G.right.iso q b)) : F = G := by
  obtain ⟨f, l, r⟩ := F
  obtain ⟨g, l', r'⟩ := G
  cases h
  obtain rfl : l = l' :=
    CentralSystem.Compat.ext (funext fun q ↦ funext fun a ↦ eq_of_heq (hl q a))
  obtain rfl : r = r' :=
    CentralSystem.Compat.ext (funext fun q ↦ funext fun b ↦ eq_of_heq (hr q b))
  rfl

end CentredCollage.Hom

/-- An icon that is an identity changes no comparison of a morphism of centred collages. -/
theorem iso_comp_of_heq_id {M N : CentredCollage k (Fin 1) A A'} {K K₀ : CentredCollage.Hom M N}
    (h : K = K₀) (v : K.hom ⟶ K₀.hom) (hv : HEq v (𝟙 K.hom)) :
    (∀ a, (K.left.iso 0 a).hom ≫ (v.app 0 0 le_rfl).app ((M.left.obj 0).obj a) =
        (K₀.left.iso 0 a).hom) ∧
      ∀ b, (K.right.iso 0 b).hom ≫ (v.app 0 0 le_rfl).app ((M.right.obj 0).obj b) =
        (K₀.right.iso 0 b).hom := by
  subst h
  obtain rfl := eq_of_heq hv
  exact ⟨fun _ ↦ Category.comp_id _, fun _ ↦ Category.comp_id _⟩

variable {P R : PrCode k}
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory R.Obj] [MonoidalPreadditive R.Obj]
  [MonoidalLinear k R.Obj] [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : PrCode k} [MonoidalLeftAction P.Obj M.Obj] [MonoidalRightAction R.Obj M.Obj]
  [BimoduleCategory k P.Obj R.Obj M.Obj] [IsCocontinuousBimodule P.Obj R.Obj M.Obj]
  [MonoidalLeftAction P.Obj N.Obj] [MonoidalRightAction R.Obj N.Obj]
  [BimoduleCategory k P.Obj R.Obj N.Obj] [IsCocontinuousBimodule P.Obj R.Obj N.Obj]

/-- Comparisons at the source of two central systems on edge collages. -/
abbrev SourceCompat {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B] [Preadditive B]
    [Linear k B] {br : ∀ b b' : B, b ⊗ b' ≅ b' ⊗ b}
    (S : CentralSystem (Collage.edge P R M) B br)
    (S' : CentralSystem (Collage.edge P R N) B br) :=
  CentralSystem.Compat (CollageHom.id (Collage.point P)) (S.restrict sourcePoint)
    (S'.restrict sourcePoint)

/-- Comparisons at the target of two central systems on edge collages. -/
abbrev TargetCompat {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B] [Preadditive B]
    [Linear k B] {br : ∀ b b' : B, b ⊗ b' ≅ b' ⊗ b}
    (S : CentralSystem (Collage.edge P R M) B br)
    (S' : CentralSystem (Collage.edge P R N) B br) :=
  CentralSystem.Compat (CollageHom.id (Collage.point R)) (S.restrict targetPoint)
    (S'.restrict targetPoint)

set_option genSizeOf false in
set_option genInjectivity false in
/-- Comparisons at the two points of two centred structures on edge collages. -/
structure EdgeEnds (S : CentralSystem (Collage.edge P R M) A (fun a a' ↦ β_ a a'))
    (T : CentralSystem (Collage.edge P R M) A' (fun b b' ↦ (β_ b' b).symm))
    (S' : CentralSystem (Collage.edge P R N) A (fun a a' ↦ β_ a a'))
    (T' : CentralSystem (Collage.edge P R N) A' (fun b b' ↦ (β_ b' b).symm)) where
  /-- The systems of the first category at the source. -/
  leftSource : SourceCompat S S'
  /-- The systems of the first category at the target. -/
  leftTarget : TargetCompat S S'
  /-- The systems of the second category at the source. -/
  rightSource : SourceCompat T T'
  /-- The systems of the second category at the target. -/
  rightTarget : TargetCompat T T'

/-- The edge carries a crossing from one system to another, given the comparisons at the points. -/
def CarriesEdge (F : BimHom k P.Obj R.Obj M.Obj N.Obj) {B : Type (u + 1)} [Category.{u} B]
    [MonoidalCategory B] [Preadditive B] [Linear k B] {br : ∀ b b' : B, b ⊗ b' ≅ b' ⊗ b}
    {S : CentralSystem (Collage.edge P R M) B br} {S' : CentralSystem (Collage.edge P R N) B br}
    (c₀ : SourceCompat S S') (c₁ : TargetCompat S S') : Prop :=
  ∀ (b : B) (X : (Collage.edge P R M).Cell 0 1 (by decide)),
    (Collage.edge P R N).mulRight le_rfl (by decide) (c₀.iso 0 b).hom
          (((Collage.edgeMap F).app 0 1 (by decide)).obj X) ≫
        ((Collage.edgeMap F).μ le_rfl (by decide) ((S.obj 0).obj b) X).hom ≫
          ((Collage.edgeMap F).app 0 1 (by decide)).map (S.cross (by decide) b X).hom =
      (S'.cross (by decide) b (((Collage.edgeMap F).app 0 1 (by decide)).obj X)).hom ≫
        (Collage.edge P R N).mulLeft (by decide) le_rfl
            (((Collage.edgeMap F).app 0 1 (by decide)).obj X) (c₁.iso 0 b).hom ≫
          ((Collage.edgeMap F).μ (by decide) le_rfl X ((S.obj 1).obj b)).hom

namespace EdgeEnds

variable {S : CentralSystem (Collage.edge P R M) A (fun a a' ↦ β_ a a')}
  {T : CentralSystem (Collage.edge P R M) A' (fun b b' ↦ (β_ b' b).symm)}
  {S' : CentralSystem (Collage.edge P R N) A (fun a a' ↦ β_ a a')}
  {T' : CentralSystem (Collage.edge P R N) A' (fun b b' ↦ (β_ b' b).symm)}
  (E : EdgeEnds S T S' T')
  (hS : ∀ q (a : A) (b : A'),
    (S.cross (le_refl q) a ((T.obj q).obj b)).hom ≫
      (T.cross (le_refl q) b ((S.obj q).obj a)).hom = 𝟙 _)
  (hS' : ∀ q (a : A) (b : A'),
    (S'.cross (le_refl q) a ((T'.obj q).obj b)).hom ≫
      (T'.cross (le_refl q) b ((S'.obj q).obj a)).hom = 𝟙 _)

/-- The bimodule functor carries both pairs of crossings. -/
structure Carries (F : BimHom k P.Obj R.Obj M.Obj N.Obj) : Prop where
  /-- The crossings of the first category. -/
  left : CarriesEdge F E.leftSource E.leftTarget
  /-- The crossings of the second category. -/
  right : CarriesEdge F E.rightSource E.rightTarget

/-- The source comparison as a morphism of centred collages on a point. -/
abbrev sourceHom :
    CentredCollage.Hom ((CentredCollage.mk _ S T hS).restrict sourcePoint)
      ((CentredCollage.mk _ S' T' hS').restrict sourcePoint) :=
  ⟨CollageHom.id (Collage.point P), E.leftSource, E.rightSource⟩

/-- The target comparison as a morphism of centred collages on a point. -/
abbrev targetHom :
    CentredCollage.Hom ((CentredCollage.mk _ S T hS).restrict targetPoint)
      ((CentredCollage.mk _ S' T' hS').restrict targetPoint) :=
  ⟨CollageHom.id (Collage.point R), E.leftTarget, E.rightTarget⟩

/-- The morphism of centred collages of a bimodule functor that carries the crossings. -/
def edgeHom {F : BimHom k P.Obj R.Obj M.Obj N.Obj} (h : E.Carries F) :
    CentredCollage.Hom (CentredCollage.mk _ S T hS) (CentredCollage.mk _ S' T' hS') where
  hom := Collage.edgeMap F
  left := CentralSystem.Compat.ofEdge F E.leftSource E.leftTarget h.left
  right := CentralSystem.Compat.ofEdge F E.rightSource E.rightTarget h.right

/-- The morphism restricts to the comparison at the source. -/
theorem edgeHom_source {F : BimHom k P.Obj R.Obj M.Obj N.Obj} (h : E.Carries F) :
    (E.edgeHom hS hS' h).restrict sourcePoint = E.sourceHom hS hS' := by
  refine CentredCollage.Hom.ext rfl ?_ ?_ <;>
    exact heq_of_eq (CentralSystem.Compat.ext (funext fun q ↦ by fin_cases q; rfl))

/-- The morphism restricts to the comparison at the target. -/
theorem edgeHom_target {F : BimHom k P.Obj R.Obj M.Obj N.Obj} (h : E.Carries F) :
    (E.edgeHom hS hS' h).restrict targetPoint = E.targetHom hS hS' := by
  refine CentredCollage.Hom.ext rfl ?_ ?_ <;>
    exact heq_of_eq (CentralSystem.Compat.ext (funext fun q ↦ by fin_cases q; rfl))

/-- The icon of centred collages of a bimodule transformation. -/
def edgeHomMap {F G : BimHom k P.Obj R.Obj M.Obj N.Obj} (hF : E.Carries F) (hG : E.Carries G)
    (η : F ⟶ G) : E.edgeHom hS hS' hF ⟶ E.edgeHom hS hS' hG where
  icon := Collage.edgeIcon η
  left_comm q a := by
    fin_cases q
    · exact Category.comp_id _
    · exact Category.comp_id _
  right_comm q b := by
    fin_cases q
    · exact Category.comp_id _
    · exact Category.comp_id _

/-- The icons fixing the ends are exactly the bimodule transformations. -/
theorem edgeHomMap_bijective {F G : BimHom k P.Obj R.Obj M.Obj N.Obj} (hF : E.Carries F)
    (hG : E.Carries G) :
    Function.Bijective fun η : F ⟶ G ↦
      (⟨E.edgeHomMap hS hS' hF hG η, Collage.edgeIcon_fixesEnds η⟩ :
        { v : E.edgeHom hS hS' hF ⟶ E.edgeHom hS hS' hG // CollageHom.FixesEnds v.icon }) := by
  refine ⟨fun η θ h ↦ (Collage.edgeIcon_bijective F G).1 (Subtype.ext ?_), fun ⟨v, hv⟩ ↦ ?_⟩
  · exact congrArg (fun v ↦ v.1.icon) h
  · obtain ⟨η, hη⟩ := (Collage.edgeIcon_bijective F G).2 ⟨v.icon, hv⟩
    exact ⟨η, Subtype.ext (CentredCollage.Hom.hom_ext (congrArg Subtype.val hη))⟩

/-- A morphism with the given ends is that of a bimodule functor carrying the crossings, up to an
icon fixing the ends. -/
theorem exists_edgeHom_iso
    (H : CentredCollage.Hom (CentredCollage.mk _ S T hS) (CentredCollage.mk _ S' T' hS'))
    (h₀ : H.restrict sourcePoint = E.sourceHom hS hS')
    (h₁ : H.restrict targetPoint = E.targetHom hS hS') :
    ∃ (F : BimHom k P.Obj R.Obj M.Obj N.Obj) (hF : E.Carries F) (v : H ≅ E.edgeHom hS hS' hF),
      CollageHom.FixesEnds v.hom.icon := by
  obtain ⟨F, u, hu⟩ := Collage.exists_edgeMap_iso H.hom (congrArg (fun K ↦ K.hom) h₀)
    (congrArg (fun K ↦ K.hom) h₁)
  have k₀ := iso_comp_of_heq_id h₀
    ((CollageHom.restrictFunctor sourcePoint).map u.hom) (hu (SimplexCategory.const ⦋0⦌ _ 0))
  have k₁ := iso_comp_of_heq_id h₁
    ((CollageHom.restrictFunctor targetPoint).map u.hom) (hu (SimplexCategory.const ⦋0⦌ _ 1))
  have hF : E.Carries F := by
    refine ⟨fun a X ↦ ?_, fun b X ↦ ?_⟩
    · have h := CentralSystem.Compat.edge_cross F (H.left.ofIso u) a X
      have e₀ : ((H.left.ofIso u).iso 0 a).hom = (E.leftSource.iso 0 a).hom := k₀.1 a
      have e₁ : ((H.left.ofIso u).iso 1 a).hom = (E.leftTarget.iso 0 a).hom := k₁.1 a
      rw [e₀, e₁] at h
      exact h
    · have h := CentralSystem.Compat.edge_cross F (H.right.ofIso u) b X
      have e₀ : ((H.right.ofIso u).iso 0 b).hom = (E.rightSource.iso 0 b).hom := k₀.2 b
      have e₁ : ((H.right.ofIso u).iso 1 b).hom = (E.rightTarget.iso 0 b).hom := k₁.2 b
      rw [e₀, e₁] at h
      exact h
  refine ⟨F, hF, CentredCollage.Hom.isoMk (G := E.edgeHom hS hS' hF) u (fun q a ↦ ?_)
    (fun q b ↦ ?_), hu⟩
  · fin_cases q
    · exact k₀.1 a
    · exact k₁.1 a
  · fin_cases q
    · exact k₀.2 b
    · exact k₁.2 b

end EdgeEnds

end BraidedDualizability.BrTensModel

end
