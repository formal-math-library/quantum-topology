import Canon.Other.Proofs.TQFT.Extended.CorrespondsComp
import Canon.Other.Proofs.TQFT.Extended.Marking

/-!
# Cells between marked bordisms

A graph cell is a 2-morphism between marked bordisms with the same map of ends which corresponds
along markings to the cylinder between cylinders. Two marked bordisms with the same map of ends
have exactly one graph cell between them. Graph cells are closed under composition, inverses,
whiskering by marked bordisms and disjoint union, and contain the structure cells of the bordism
bicategory, so two 2-morphisms built from these with the same ends are equal.

## Main definitions

* `TwoCell.IsGraphCell η`: graph cells.
* `TwoCell.graphIso h`: the graph cell between marked bordisms with the same map of ends.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

open MooreBordism SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' Z Z' W : BordismPoints ε}

namespace TwoCell

/-- The cylinder on the source of a bordism with the length of the bordism. -/
abbrev sourceCylinder (K : MooreBordism X Y) : MooreBordism X X :=
  idOfLength X K.length K.length_nonneg

/-- The cylinder between the cylinders on the source of two bordisms. -/
abbrev sourceCell (K : MooreBordism X Y) (K' : MooreBordism X Y') :
    sourceCylinder K ⟶ sourceCylinder K' :=
  ofShapeEq rfl

/-- A graph cell: a 2-morphism between marked bordisms with the same map of ends, corresponding
along markings to the cylinder between cylinders on their source. -/
class IsGraphCell {K K' : X ⟶ Y} (η : K ⟶ K') : Prop where
  exists_corresponds : ∃ (μ : Marking K) (μ' : Marking K'),
    EqOn (endMap K (μ := μ)) (endMap K' (μ := μ')) X.toSubmanifold.carrier ∧
      Corresponds μ.toRelabelling μ'.toRelabelling (sourceCell K K') η

variable {K K' K'' : X ⟶ Y}

/-- A graph cell corresponds to the cylinder along any markings of its ends. -/
theorem IsGraphCell.corresponds (η : K ⟶ K') [h : IsGraphCell η] (μ : Marking K)
    (μ' : Marking K') :
    EqOn (endMap K (μ := μ)) (endMap K' (μ := μ')) X.toSubmanifold.carrier ∧
      Corresponds μ.toRelabelling μ'.toRelabelling (sourceCell K K') η := by
  obtain ⟨ν, ν', he, hc⟩ := h.exists_corresponds
  exact ⟨((μ.endMap_eqOn ν rfl).trans he).trans (ν'.endMap_eqOn μ' rfl),
    hc.congr (ν.eqOn μ rfl) (ν'.eqOn μ' rfl)⟩

/-- Two graph cells with the same ends are equal. -/
theorem eq_of_isGraphCell (η θ : K ⟶ K') [h : IsGraphCell η] [IsGraphCell θ] : η = θ := by
  obtain ⟨μ, μ', -, hc⟩ := h.exists_corresponds
  exact hc.eq_right (IsGraphCell.corresponds θ μ μ').2 (fun _ _ => rfl) fun _ _ => rfl

/-- The identity of a marked bordism is a graph cell. -/
instance isGraphCell_id (K : X ⟶ Y) [μ : Marking K] : IsGraphCell (𝟙 K) :=
  ⟨μ, μ, fun _ _ => rfl, by
    have h := Corresponds.id μ.toRelabelling
    rwa [← eqToHom_refl (idOfLength X _ _) rfl, eqToHom_eq_ofShapeEq] at h⟩

/-- A composite of graph cells is a graph cell. -/
instance isGraphCell_comp (η : K ⟶ K') (θ : K' ⟶ K'') [h : IsGraphCell η] [h' : IsGraphCell θ] :
    IsGraphCell (η ≫ θ) := by
  obtain ⟨μ, μ', he, hc⟩ := h.exists_corresponds
  obtain ⟨-, μ'', -, -⟩ := h'.exists_corresponds
  obtain ⟨he', hc'⟩ := IsGraphCell.corresponds θ μ' μ''
  refine ⟨μ, μ'', he.trans he', ?_⟩
  exact Eq.subst (motive := fun x => Corresponds μ.toRelabelling μ''.toRelabelling x (η ≫ θ))
    (ofShapeEq_trans (N := sourceCylinder K') _ _) (hc.comp hc')

/-- A cylinder between marked bordisms with one curve is a graph cell. -/
instance isGraphCell_ofShapeEq (h : K.toSubmanifold = K'.toSubmanifold) [μ : Marking K]
    [μ' : Marking K'] : IsGraphCell (ofShapeEq h) :=
  ⟨μ, μ', μ.endMap_eqOn μ' h,
    Corresponds.ofShapeEq μ.toRelabelling μ'.toRelabelling rfl h (μ.eqOn μ' h)⟩

/-- An identification of marked bordisms is a graph cell. -/
instance isGraphCell_eqToHom (h : K = K') [Marking K] : IsGraphCell (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  infer_instance

section graphIso

variable (K K') [μ : Marking K] [μ' : Marking K']

/-- The relabelling between the lengthenings of two marked bordisms which follows their arcs. -/
def graphRelabelling : (withLength K (max K.length K'.length) (le_max_left _ _)).Relabelling
    (withLength K' (max K'.length K.length) (le_max_left _ _)) :=
  (μ.toRelabelling.reshape (M₁ := idOfLength X (max K.length K'.length)
      (K.length_nonneg.trans (le_max_left _ _)))
    (N₁ := withLength K (max K.length K'.length) (le_max_left _ _))
      rfl rfl rfl (le_max_left _ _)).symm.trans
    (μ'.toRelabelling.reshape (N₁ := withLength K' (max K'.length K.length) (le_max_left _ _))
      rfl rfl (max_comm _ _) (le_max_right _ _))

/-- The relabelling following the arcs fixes the points of the source. -/
theorem graphRelabelling_source :
    EqOn (graphRelabelling K K').source.toFun _root_.id X.toSubmanifold.carrier := fun u hu => by
  show μ'.toRelabelling.source.toFun (μ.toRelabelling.source.invFun u) = u
  rw [eqOn_invFun_id μ.source_eq hu]
  exact μ'.source_eq hu

variable {K K'}

/-- The relabelling following the arcs fixes the points of the target if the maps of ends agree. -/
theorem graphRelabelling_target (h : EqOn (endMap K) (endMap K') X.toSubmanifold.carrier) :
    EqOn (graphRelabelling K K').target.toFun _root_.id Y.toSubmanifold.carrier := fun v hv => by
  show μ'.toRelabelling.target.toFun (μ.toRelabelling.target.invFun v) = v
  exact (h (μ.toRelabelling.target.isSignedMap_invFun.1 hv)).symm.trans
    (μ.toRelabelling.target.right_inv hv)

/-- The canonical isomorphism between marked bordisms with the same map of ends: they are lengthened
to a common length and compared along their arcs. It is the graph cell between them, which is
unique. -/
def graphIso (h : EqOn (endMap K) (endMap K') X.toSubmanifold.carrier) : K ≅ K' :=
  shapeIso (N := withLength K (max K.length K'.length) (le_max_left _ _)) rfl ≪≫
    TwoCell.ofRelabelling (graphRelabelling K K') (graphRelabelling_source K K')
      (graphRelabelling_target h) ≪≫
    shapeIso rfl

/-- The graph cell is a graph cell. -/
instance isGraphCell_graphIso (h : EqOn (endMap K) (endMap K') X.toSubmanifold.carrier) :
    IsGraphCell (graphIso h).hom := by
  set C : MooreBordism X X :=
    idOfLength X (max K.length K'.length) (K.length_nonneg.trans (le_max_left _ _))
  set r : C.Relabelling (withLength K (max K.length K'.length) (le_max_left _ _)) :=
    μ.toRelabelling.reshape rfl rfl rfl (le_max_left _ _)
  set r' : C.Relabelling (withLength K' (max K'.length K.length) (le_max_left _ _)) :=
    μ'.toRelabelling.reshape rfl rfl (max_comm _ _) (le_max_right _ _)
  have h₁ := Corresponds.ofShapeEq μ.toRelabelling r rfl rfl fun _ _ => rfl
  have h₂ : Corresponds r r' (𝟙 _) (ofRelabelling (graphRelabelling K K')
      (graphRelabelling_source K K') (graphRelabelling_target h)).hom := by
    refine ((Corresponds.id r).trans (corresponds_ofRelabelling _ _ _)).congr (fun _ _ => rfl)
      fun p hp => ?_
    show r'.toFun (r.invFun (r.toFun p)) = r'.toFun p
    rw [r.left_inv hp]
  have h₃ := Corresponds.ofShapeEq r' μ'.toRelabelling rfl rfl fun _ _ => rfl
  refine ⟨μ, μ', h, ?_⟩
  have := h₁.comp (h₂.comp h₃)
  rw [Category.id_comp] at this
  exact Eq.subst (motive := fun x => Corresponds μ.toRelabelling μ'.toRelabelling x
      (graphIso h).hom) (ofShapeEq_trans (N := C) _ _) this

end graphIso

/-- The inverse of a graph cell is a graph cell. -/
instance isGraphCell_inv (e : K ≅ K') [h : IsGraphCell e.hom] : IsGraphCell e.inv := by
  obtain ⟨μ, μ', he, -⟩ := h.exists_corresponds
  let := μ
  let := μ'
  have : e.inv = (graphIso he.symm).hom := by
    rw [← cancel_epi e.hom, e.hom_inv_id]
    exact eq_of_isGraphCell _ _
  rw [this]
  infer_instance

/-- The horizontal composite of cylinders between cylinders is a cylinder. -/
theorem hcomp_ofShapeEq_idOfLength (X : BordismPoints ε) {a a' b b' : ℝ} (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    TwoCell.hcomp (ofShapeEq (M := idOfLength X a ha) (N := idOfLength X a' ha') rfl)
        (ofShapeEq (M := idOfLength X b hb) (N := idOfLength X b' hb') rfl) =
      ofShapeEq ((idOfLength_comp_toSubmanifold X ha hb).trans
        (idOfLength_comp_toSubmanifold X ha' hb').symm) := by
  refine TwoCell.hcomp_mk ?_
  obtain ⟨k, hk, -⟩ := TwoBordism.exists_plateau_profile (M := idOfLength X a ha)
    (M' := idOfLength X a' ha') le_rfl (le_max_left a a') (le_max_right a a')
  refine ⟨k, hk, 1, one_pos, .refl _ _, ?_, ?_, ?_⟩
  · show SignedSubmanifold.AgreeOn _ (X.sheet.shear k hk.contDiff) _
    rw [SignedSubmanifold.shear_sheet]
    exact .refl _ _
  · show SignedSubmanifold.AgreeOn _ (MooreBordism.toSubmanifold _).cylinder _
    rw [idOfLength_comp_toSubmanifold]
    exact .refl _ _
  · show SignedSubmanifold.AgreeOn _ (MooreBordism.toSubmanifold _).cylinder
      (X.sheet.shear k hk.contDiff)
    rw [idOfLength_comp_toSubmanifold, SignedSubmanifold.shear_sheet]
    exact .refl _ _

/-- The relabelling of the cylinder of total length onto a composite of two cylinders. -/
def joinCylinders (K : MooreBordism X Y) (L : MooreBordism Y Z) :
    (sourceCylinder (K.comp L)).Relabelling
      ((sourceCylinder K).comp (idOfLength X L.length L.length_nonneg)) :=
  (Relabelling.refl ((sourceCylinder K).comp (idOfLength X L.length L.length_nonneg))).reshape
    (idOfLength_comp_toSubmanifold X _ _).symm rfl rfl le_rfl

/-- A horizontal composite of graph cells is a graph cell. -/
instance isGraphCell_hcomp {L L' : Y ⟶ Z} (η : K ⟶ K') (θ : L ⟶ L') [h : IsGraphCell η]
    [h' : IsGraphCell θ] : IsGraphCell (K := K ≫ L) (K' := K' ≫ L') (TwoCell.hcomp η θ) := by
  obtain ⟨μ, μ', he, hc⟩ := h.exists_corresponds
  obtain ⟨ν, ν', he', hd⟩ := h'.exists_corresponds
  refine ⟨markingComp K L, markingComp K' L', fun u hu => ?_, ?_⟩
  · show endMap L (endMap K u) = endMap L' (endMap K' u)
    rw [← he hu]
    exact he' (mapsTo_endMap K hu)
  have hθ := (Corresponds.ofShapeEq
    (Relabelling.ofPoints μ.toRelabelling.target _ (MooreBordism.length_nonneg L))
    (Relabelling.ofPoints μ'.toRelabelling.target _ (MooreBordism.length_nonneg L')) rfl rfl
    fun p (hp : p ∈ X.toSubmanifold.cylinder.carrier) => Prod.ext rfl (he hp.2)).trans hd
  have hh := hc.hcomp hθ
    (fun u hu => (ν.source_eq (μ.toRelabelling.target.isSignedMap_toFun.1 hu)).symm)
    (fun u hu => (ν'.source_eq (μ'.toRelabelling.target.isSignedMap_toFun.1 hu)).symm)
    fun u hu => (he hu).symm.trans
      (ν.source_eq (μ.toRelabelling.target.isSignedMap_toFun.1 hu)).symm
  rw [hcomp_ofShapeEq_idOfLength] at hh
  exact ((Corresponds.ofShapeEq (joinCylinders K L) (joinCylinders K' L') rfl _
    fun _ _ => rfl).trans hh).congr (fun _ _ => rfl) fun _ _ => rfl

/-- The disjoint union of cylinders on curves is the cylinder on their disjoint union. -/
theorem disjUnion_ofShapeEq {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}
    (h : M.toSubmanifold = N.toSubmanifold) (h' : M'.toSubmanifold = N'.toSubmanifold) :
    TwoCell.disjUnion (ofShapeEq h) (ofShapeEq h') =
      ofShapeEq (M := M.disjUnion M') (N := N.disjUnion N')
        (congr_arg₂ pointTags.prodId.union h h') :=
  congrArg TwoCell.mk (TwoBordism.ext (M.cylinder_disjUnion M').symm)

/-- The relabelling of the cylinder on a disjoint union onto the disjoint union of two cylinders. -/
def splitCylinder (K : MooreBordism X Y) (L : MooreBordism X' Y') :
    (sourceCylinder (K.disjUnion L)).Relabelling
      ((sourceCylinder K).disjUnion (sourceCylinder L)) :=
  (Relabelling.refl ((sourceCylinder K).disjUnion (sourceCylinder L))).reshape
    (pointTags.cylinder_union _ _) rfl rfl le_rfl

/-- A disjoint union of graph cells is a graph cell. -/
instance isGraphCell_disjUnion {L L' : X' ⟶ Y'} (η : K ⟶ K') (θ : L ⟶ L') [h : IsGraphCell η]
    [h' : IsGraphCell θ] : IsGraphCell (BordismPoints.sumHom₂ η θ) := by
  obtain ⟨μ, μ', he, hc⟩ := h.exists_corresponds
  obtain ⟨ν, ν', he', hd⟩ := h'.exists_corresponds
  refine ⟨markingDisjUnion K L, markingDisjUnion K' L', ?_, ?_⟩
  · rintro u (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [endMap_disjUnion, Tagging.unionMap_left, he hx]
    · simp [endMap_disjUnion, Tagging.unionMap_right, he' hx]
  have e : TwoCell.disjUnion (sourceCell K K') (sourceCell L L') =
      ofShapeEq (M := (sourceCylinder K).disjUnion (sourceCylinder L))
        (N := (sourceCylinder K').disjUnion (sourceCylinder L')) rfl :=
    @disjUnion_ofShapeEq _ _ _ _ _ _ (sourceCylinder K) (sourceCylinder K') (sourceCylinder L)
      (sourceCylinder L') rfl rfl
  have hh := hc.disjUnion hd
  rw [e] at hh
  exact ((Corresponds.ofShapeEq (splitCylinder K L) (splitCylinder K' L') rfl rfl
    fun _ _ => rfl).trans hh).congr (fun _ _ => rfl) fun _ _ => rfl

/-! ### The structure cells of the bordism bicategory -/

open Bicategory

variable {f f' : X ⟶ Y} {g g' : Y ⟶ Z}

/-- Whiskering a graph cell by a marked bordism on the left gives a graph cell. -/
instance isGraphCell_whiskerLeft (f : X ⟶ Y) [Marking f] (η : g ⟶ g') [IsGraphCell η] :
    IsGraphCell (f ◁ η) :=
  isGraphCell_hcomp (𝟙 f) η

/-- Whiskering a graph cell by a marked bordism on the right gives a graph cell. -/
instance isGraphCell_whiskerRight (η : f ⟶ f') (g : Y ⟶ Z) [IsGraphCell η] [Marking g] :
    IsGraphCell (η ▷ g) :=
  isGraphCell_hcomp η (𝟙 g)

/-- An associator between marked bordisms is a graph cell. -/
instance isGraphCell_associator (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) [Marking f] [Marking g]
    [Marking h] : IsGraphCell (α_ f g h).hom :=
  isGraphCell_eqToHom (K := (f ≫ g) ≫ h) (MooreBordism.comp_assoc f g h)

/-- A left unitor at a marked bordism is a graph cell. -/
instance isGraphCell_leftUnitor (f : X ⟶ Y) [Marking f] : IsGraphCell (λ_ f).hom :=
  isGraphCell_eqToHom (K := 𝟙 X ≫ f) (MooreBordism.id_comp f)

/-- A right unitor at a marked bordism is a graph cell. -/
instance isGraphCell_rightUnitor (f : X ⟶ Y) [Marking f] : IsGraphCell (ρ_ f).hom :=
  isGraphCell_eqToHom (K := f ≫ 𝟙 Y) (MooreBordism.comp_id f)

/-- The identification of a disjoint union of identities with the identity is a graph cell. -/
instance isGraphCell_eqToHom_id_disjUnion (X Y : BordismPoints ε) :
    IsGraphCell (eqToHom (MooreBordism.id_disjUnion_id X Y)) :=
  isGraphCell_eqToHom (K := BordismPoints.sumHom (𝟙 X) (𝟙 Y)) (MooreBordism.id_disjUnion_id X Y)

/-- The comparison of disjoint union and composition is a graph cell at marked bordisms. -/
instance isGraphCell_compDisjUnionIso (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z')
    [Marking f] [Marking f'] [Marking g] [Marking g'] :
    IsGraphCell (BordismPoints.compDisjUnionIso f f' g g').hom := by
  let : Marking (BordismPoints.padFst f f') := markingWithLength f _ _
  let : Marking (BordismPoints.padSnd f f') := markingWithLength f' _ _
  let : Marking (BordismPoints.padFst g g') := markingWithLength g _ _
  let : Marking (BordismPoints.padSnd g g') := markingWithLength g' _ _
  let p := BordismPoints.padFstIso f f'
  let p' := BordismPoints.padSndIso f f'
  let q := BordismPoints.padFstIso g g'
  let q' := BordismPoints.padSndIso g g'
  have : IsGraphCell p.hom := isGraphCell_ofShapeEq _
  have : IsGraphCell p'.hom := isGraphCell_ofShapeEq _
  have : IsGraphCell q.hom := isGraphCell_ofShapeEq _
  have : IsGraphCell q'.hom := isGraphCell_ofShapeEq _
  have n₁ := BordismPoints.compDisjUnionIso_naturality_left p.hom p'.hom g g'
  have n₂ := BordismPoints.compDisjUnionIso_naturality_right
    (BordismPoints.padFst f f') (BordismPoints.padSnd f f') q.hom q'.hom
  rw [BordismPoints.compDisjUnionIso_hom_of_length_eq (BordismPoints.length_pad f f')
    (BordismPoints.length_pad g g')] at n₂
  let a := whiskerRightIso (BordismPoints.sumIso p p') (BordismPoints.sumHom g g')
  let b := whiskerLeftIso
    (BordismPoints.sumHom (BordismPoints.padFst f f') (BordismPoints.padSnd f f'))
    (BordismPoints.sumIso q q')
  have e₁ := (Iso.eq_comp_inv a).2 n₁.symm
  have e₂ := (Iso.eq_comp_inv b).2 n₂.symm
  rw [e₁, e₂]
  have : IsGraphCell a.hom := isGraphCell_whiskerRight (BordismPoints.sumHom₂ p.hom p'.hom) _
  have : IsGraphCell b.hom := isGraphCell_whiskerLeft _ (BordismPoints.sumHom₂ q.hom q'.hom)
  infer_instance

end TwoCell

end Canon
