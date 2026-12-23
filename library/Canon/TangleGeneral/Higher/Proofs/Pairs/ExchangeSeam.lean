import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatCorner
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamMember
import Canon.TangleGeneral.Values.Proofs.Bridge.ShapeEdges
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.BentMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MorseModels

/-!
# The corner of the cubic is joined to the end of the seam

On every face of the corner two edges of marked tangles run from the planar member of the cubic to
the member of the flat birth: the bent one to the member of sheets of the cubic and the seam with
the moving mark.  Both lie in the step two above the number of negative squares and are natural in
the face, so in whatever receives a class with this step they join the corner of the cubic to any
map with the values of the end of the seam.  The mark at the start may be any with which the
cubic is allowed and from which the seam may move.

## Main definitions

* `TangleGeneral.Higher.AllowsCubic h w`: the marks with which the cubic is allowed.
* `TangleGeneral.Higher.cubicEdge`, `seamEdge`: the two edges at a face.

## Main results

* `TangleGeneral.Higher.π₀_mk_eq_of_seam`: **the corner of the cubic is joined.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open CobordismLow.Local (pairIndex pairCorner)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Continuous (constMark moveMark markedTangles)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (edgePlane shape labelledFace faceValue solidLevel memberTangles
  memberStep exchangeMark negativeCount negativeCount_eq cubicCorner cubicGrid cornerCubicHeight
  isShapeModel_cubic graphMember seamIntervals seamTime seamTime_ends IsSolidModel ModelTheory)
open Canon (mapSpace)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {j m c : ℕ} {ε : Fin m → ℝ} (h : IsTailSigns ε c)

include h in
/-- There are as many negative signs as rows of squares. -/
theorem IsTailSigns.negativeCount_eq : negativeCount ε = c := by
  rw [Values.negativeCount_eq h.neg_iff]
  have := h.le
  omega

/-- The multi-index of a face of the corner among the directions of the tangles. -/
abbrev seamIndex (j m : ℕ) (J : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (Fin (j + 1 + (m + 2)) → SimplexCategory)ᵒᵖ :=
  op ((solidLevel j m).obj ((consIndex (.mk 1) 2).obj J.unop))

/-- The map of these of a map of faces. -/
abbrev seamMap (j m : ℕ) {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (a : J ⟶ J') :
    seamIndex j m J ⟶ seamIndex j m J' :=
  ((solidLevel j m).map ((consIndex (.mk 1) 2).map a.unop)).op

variable {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
  (hf : labelledFace f ∈ pairCorner)

/-- The vertices of the three directions at a face of a face. -/
theorem seamVertices_comp (a : J ⟶ J') :
    seamVertices (f ≫ a) = (consIndex (.mk 1) 2).map a.unop ≫ seamVertices f :=
  (consIndex (.mk 1) 2).map_comp a.unop f.unop

/-- **The marks with which the cubic on the faces of the corner is allowed** in the step two
above the negative squares. -/
def AllowsCubic (w : Mark (j + 1) (m + 1)) : Prop :=
  ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J), labelledFace f ∈ pairCorner →
    ∃ hc : IsSolidModel (cubicGrid.reindex (seamVertices f)) cornerCubicHeight,
      ∀ L v, (memberStep j m (c + 2)).Mem ((Values.markedMember ε w hc h.abs_eq).app L v)

/-- The mark of the exchange is one. -/
theorem allowsCubic_exchangeMark : AllowsCubic (j := j) h (exchangeMark j ε) := fun f hf ↦
  (isShapeModel_cubic (ModelTheory.allowsMorse_ofTang ε (memberStep j m (c + 2)) (𝟙 _) h.abs_eq
    (monotone_markedPart (Nat.zero_le _))
    (le_of_eq (by rw [h.negativeCount_eq]))) f hf).2

variable {w : Mark (j + 1) (m + 1)} (hw : AllowsCubic h w)

section Edges

include hw hf

/-- **The bent edge of the cubic with a starting mark.** -/
def cubicEdge : ((memberTangles j m).obj (seamIndex j m J)) _⦋1⦌ :=
  ((constMark (j + 1) (m + 2) w).app (seamIndex j m J)).app (op ⦋1⦌)
    ((hw f hf).choose.bentEdge ε h.abs_eq (0 : ℝ))

/-- It lies in the step. -/
theorem cubicEdge_mem : (memberStep j m (c + 2)).Mem (cubicEdge h f hf hw) :=
  Values.constMark_bentEdge_mem ε _ _ h.abs_eq _
    ((hw f hf).choose_spec (op ⦋1⦌) fun _ ↦ 0)

omit hw

variable (v : Mark (j + 1) (m + 1))

/-- The member of the seam. -/
abbrev seamMember : Member (j + 1) (m + 1) 1 :=
  graphMember j (seamHeight j h) (contDiff_seamHeight h)

variable (w) in
/-- **The seam with the moving mark.** -/
def seamEdge : ((memberTangles j m).obj (seamIndex j m J)) _⦋1⦌ :=
  moveMark (Mark.segment w v) seamMarkTime
    ((seamMember (j := j) h).sheet.tangle (isPlaced_seamMember h f hf))

end Edges

/-- The bent edges are natural in the face. -/
theorem cubicEdge_comp (a : J ⟶ J') (hf' : labelledFace (f ≫ a) ∈ pairCorner) :
    cubicEdge h (f ≫ a) hf' hw =
      ((memberTangles j m).map (seamMap j m a)).app (op ⦋1⦌) (cubicEdge h f hf hw) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((constMark (j + 1) (m + 2) w).naturality (seamMap j m a)) (op ⦋1⦌)) _)
  refine congrArg (((constMark (j + 1) (m + 2) w).app (seamIndex j m J')).app
    (op ⦋1⦌)) ?_
  have key : ∀ (θ : (consIndex (.mk 1) 2).obj J'.unop ⟶ (consIndex (.mk 1) 2).obj pairIndex)
      (hθ : IsSolidModel (cubicGrid.reindex θ) cornerCubicHeight),
      θ = (consIndex (.mk 1) 2).map a.unop ≫ seamVertices f →
      hθ.bentEdge (j := j) ε h.abs_eq (0 : ℝ) =
        ((hw f hf).choose.bentEdge (j := j) ε h.abs_eq
          (0 : ℝ)).reindex
          fun i ↦ ((solidLevel j m).map ((consIndex (.mk 1) 2).map a.unop) i).toOrderHom := by
    rintro θ hθ rfl
    exact (IsSolidModel.bentEdge_reindex (j := j) ε (hw f hf).choose
      h.abs_eq (0 : ℝ) ((consIndex (.mk 1) 2).map a.unop)).symm
  exact key _ _ (seamVertices_comp f a)

variable (v : Mark (j + 1) (m + 1))

/-- The seams are natural in the face. -/
theorem seamEdge_comp (a : J ⟶ J') (hf' : labelledFace (f ≫ a) ∈ pairCorner) :
    seamEdge h (f ≫ a) hf' w v =
      ((memberTangles j m).map (seamMap j m a)).app (op ⦋1⦌) (seamEdge h f hf w v) := by
  refine Eq.trans ?_ (Continuous.moveMark_reindex _ _ _ _).symm
  refine congrArg (moveMark _ seamMarkTime) (Eq.trans ?_
    (Higher.Sheet.tangle_reindex (C := (seamMember (j := j) h).sheet)
      (isPlaced_seamMember h f hf) _).symm)
  exact (Member.SameOn.refl (seamMember (j := j) h)).tangle_eq
    ((congrArg (seamIntervals j m c) (seamVertices_comp f a)).trans
      (Values.seamIntervals_reindex (seamVertices f) ((consIndex (.mk 1) 2).map a.unop)).symm) _ _

/-- A member with a moving mark at a vertex where the mark is given. -/
theorem moveMark_tangle_spatial {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    (μ : C(unitInterval, Mark k n)) (t : C(ExtSimplex 1, unitInterval))
    {M : Member k n 1} {K : ∀ i, IntSimplex (d.unop i).len 1} (hK : M.sheet.IsPlaced K)
    (b : Fin 2) {r : unitInterval} (hr : ∀ s, t (ExtSimplex.map (fun _ : Fin 1 ↦ b) s) = r)
    {M' : Member k n 0} (so : (M.spatial fun _ : Fin 1 ↦ b).SameOn M')
    {T : ∀ i, IntSimplex (d.unop i).len 0}
    (eT : ∀ i, (K i).spatial (fun _ : Fin 1 ↦ b) = T i) (hT : M'.sheet.IsPlaced T) :
    (moveMark μ t (M.sheet.tangle hK)).spatial (fun _ : Fin 1 ↦ b) =
      ((constMark k (n + 1) (μ r)).app d).app (op ⦋0⦌) (M'.sheet.tangle hT) := by
  obtain rfl := funext eT
  have e : (M.sheet.tangle hK).spatial (fun _ : Fin 1 ↦ b) = M'.sheet.tangle hT :=
    (Member.tangle_spatial M hK (fun _ : Fin 1 ↦ b) (hK.spatial M.sheet _)).trans
      (so.tangle_eq rfl _ hT)
  refine (Continuous.moveMark_spatial μ (d := d) (L := op ⦋1⦌) (L' := op ⦋0⦌) t
    (M.sheet.tangle hK) (fun _ : Fin 1 ↦ b) (b := r) hr).trans ?_
  exact congrArg (((constMark k (n + 1) (μ r)).app d).app (op ⦋0⦌)) e

/-- The mark at a vertex. -/
theorem seamMarkTime_vertex (b : Fin 2) (s : ExtSimplex 0) :
    seamMarkTime (ExtSimplex.map (fun _ : Fin 1 ↦ b) s) = if b = 0 then 0 else 1 := by
  have hs := s.2
  rw [Fin.sum_univ_one] at hs
  refine Subtype.ext ?_
  fin_cases b <;> simp [seamMarkTime, ExtSimplex.map, ExtSimplex.pushforward, hs, seamTime_ends]

/-- At a vertex the seam is the member there with the mark there. -/
theorem seamEdge_spatial (b : Fin 2) {M' : Member (j + 1) (m + 1) 0}
    (so : ((seamMember (j := j) h).spatial fun _ : Fin 1 ↦ b).SameOn M')
    {T : ∀ i, IntSimplex ((seamIndex j m J).unop i).len 0}
    (eT : ∀ i, (seamIntervals j m c (seamVertices f) i).spatial (fun _ : Fin 1 ↦ b) = T i)
    (hT : M'.sheet.IsPlaced T) :
    ((memberTangles j m).obj (seamIndex j m J)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op
        (seamEdge h f hf w v) =
      ((constMark (j + 1) (m + 2) (Mark.segment w v
        (if b = 0 then 0 else 1))).app (seamIndex j m J)).app (op ⦋0⦌)
        (M'.sheet.tangle hT) := by
  exact moveMark_tangle_spatial (d := seamIndex j m J) _ _ (isPlaced_seamMember h f hf) b
    (seamMarkTime_vertex b) so eT hT

/-- **The first edge ends where the second starts.** -/
theorem cubicEdge_spatial_one :
    ((memberTangles j m).obj (seamIndex j m J)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (cubicEdge h f hf hw) =
      ((memberTangles j m).obj (seamIndex j m J)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (seamEdge h f hf w v) := by
  set hc := (hw f hf).choose
  refine ((ConcreteCategory.congr_hom (((constMark (j + 1) (m + 2) w).app
    (seamIndex j m J)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _).symm).trans ?_
  refine (congrArg (((constMark (j + 1) (m + 2) w).app (seamIndex j m J)).app
    (op ⦋0⦌)) (hc.bentEdge_spatial_one ε h.abs_eq (0 : ℝ))).trans ?_
  let hc' := hc.isPlanar (j := j) ε h.abs_eq fun _ : Fin 1 ↦ (0 : ℝ)
  refine Eq.symm ((seamEdge_spatial h f hf v 0
    (M' := graphMember (l := 0) j (Values.planarHeight ε fun x ↦ cornerCubicHeight (x.1, 0))
      (Values.contDiff_planarHeight ε hc'.smooth)) ?_ (fun i ↦
    Values.seamIntervals_spatial_zero (seamVertices f) i)
    (Values.isPlaced_graphMember _ _ hc'.exists_slope)).trans ?_)
  · refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun τ s ↦ ?_, rfl⟩
    show seamHeight j h (Values.planeTurned (m + 1) τ,
      (ExtSimplex.map (fun _ : Fin 1 ↦ (0 : Fin 2)) s).1) = _
    rw [seamHeight_zero h _ (by simp [ExtSimplex.map, ExtSimplex.pushforward])]
    rfl
  · rw [if_pos rfl, Mark.segment_zero]
    refine congrArg (((constMark (j + 1) (m + 2) w).app (seamIndex j m J)).app
      (op ⦋0⦌)) ((Member.SameOn.refl _).tangle_eq (funext fun i ↦ ?_) _ _)
    refine congrArg (fun D ↦ Values.solidIntervals m D (j + m)
      (Fin.cast (Values.solidLevel_count j m) i)) (funext fun r ↦ ?_)
    refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_) <;>
      simp [Values.SolidGrid.pull, Values.SolidGrid.comap, Values.SolidGrid.reindex,
        Values.interpolate_apply]

section Join

variable {S : Sub (memberTangles j m)} {C : Local.Diagram (j + 1 + (m + 2))}
  (y : S.toDiagram ⟶ C) (hS : memberStep j m (c + 2) ≤ S)
  (hp : IsSeamPath h w v)

include hS hw hp in
/-- **A corner with the values of the cubic is joined to every map with the values of the end of
the seam.** -/
theorem π₀_mk_eq_of_seam
    (u₀ u : (shape pairCorner).toDiagram ⟶ edgePlane ((solidLevel j m).op ⋙ C))
    (hu₀ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ∃ (hc : IsSolidModel (cubicGrid.reindex (seamVertices f)) cornerCubicHeight)
        (z : (S.toDiagram.obj (seamIndex j m J)) _⦋0⦌),
        z.1 = (Values.markedMember ε w hc h.abs_eq).app (op ⦋0⦌) (fun _ ↦ (0 : ℝ)) ∧
        faceValue (mapSpace.ofHom u₀) f hf = (y.app _).app (op ⦋0⦌) z)
    (hu : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ∃ (M' : Member (j + 1) (m + 1) 0) (T : ∀ i, IntSimplex ((seamIndex j m J).unop i).len 0)
        (hT : M'.sheet.IsPlaced T)
        (z : (S.toDiagram.obj (seamIndex j m J)) _⦋0⦌),
        ((seamMember (j := j) h).spatial fun _ : Fin 1 ↦ 1).SameOn M' ∧
        (∀ i, (seamIntervals j m c (seamVertices f) i).spatial (fun _ : Fin 1 ↦ 1) = T i) ∧
        z.1 = ((constMark (j + 1) (m + 2) v).app (seamIndex j m J)).app (op ⦋0⦌)
          (M'.sheet.tangle hT) ∧
        faceValue (mapSpace.ofHom u) f hf = (y.app _).app (op ⦋0⦌) z) :
    SSet.π₀.mk (mapSpace.ofHom u₀) = SSet.π₀.mk (mapSpace.ofHom u) := by
  let eA : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J),
      labelledFace f ∈ pairCorner → (S.toDiagram.obj (seamIndex j m J)) _⦋1⦌ :=
    fun f hf ↦ ⟨cubicEdge h f hf hw, hS _ (cubicEdge_mem h f hf hw)⟩
  let eB : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J),
      labelledFace f ∈ pairCorner → (S.toDiagram.obj (seamIndex j m J)) _⦋1⦌ :=
    fun f hf ↦ ⟨seamEdge h f hf w v, hS _ (moveMark_seam_mem h f hf hp)⟩
  let Y := edgePlane ((solidLevel j m).op ⋙ C)
  let push : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ},
      (S.toDiagram.obj (seamIndex j m J)) _⦋1⦌ → (Y.obj J) _⦋1⦌ :=
    fun {J} z ↦ (y.app (seamIndex j m J)).app (op ⦋1⦌) z
  have hpush : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (a : J ⟶ J')
      (z : (S.toDiagram.obj (seamIndex j m J)) _⦋1⦌),
      push ((S.toDiagram.map (seamMap j m a)).app (op ⦋1⦌) z) =
        (Y.map a).app (op ⦋1⦌) (push z) :=
    fun a z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality (seamMap j m a))
      (op ⦋1⦌)) z
  have hend : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (b : Fin 2)
      (z : (S.toDiagram.obj (seamIndex j m J)) _⦋1⦌),
      (Y.obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (push z) =
        (y.app (seamIndex j m J)).app (op ⦋0⦌)
          ((S.toDiagram.obj (seamIndex j m J)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op z) :=
    fun b z ↦ (ConcreteCategory.congr_hom
      ((y.app _).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op) z).symm
  have heA : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ pairCorner) (hf' : labelledFace (f ≫ a) ∈ pairCorner),
      push (eA (f ≫ a) hf') = (Y.map a).app (op ⦋1⦌) (push (eA f hf)) := fun f a hf hf' ↦
    (congrArg push (Subtype.ext (cubicEdge_comp h f hf hw a hf'))).trans (hpush a _)
  have heB : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ pairCorner) (hf' : labelledFace (f ≫ a) ∈ pairCorner),
      push (eB (f ≫ a) hf') = (Y.map a).app (op ⦋1⦌) (push (eB f hf)) := fun f a hf hf' ↦
    (congrArg push (Subtype.ext (seamEdge_comp h f hf v a hf'))).trans (hpush a _)
  -- the map in the middle
  let start : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J),
      labelledFace f ∈ pairCorner → (Y.obj J) _⦋0⦌ :=
    fun {J} f hf ↦ (Y.obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (push (eB f hf))
  have hstart : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ pairCorner) (hf' : labelledFace (f ≫ a) ∈ pairCorner),
      start (f ≫ a) hf' = (Y.map a).app (op ⦋0⦌) (start f hf) := fun {J J'} f a hf hf' ↦ by
    show (Y.obj J').map _ (push (eB (f ≫ a) hf')) = _
    rw [heB f a hf hf']
    exact (NatTrans.naturality_apply (Y.map a) _ _).symm
  let mid : (shape pairCorner).toDiagram ⟶ Y := Values.ofFaceValues start hstart
  refine (Values.π₀_mk_eq_of_edges _ mid (fun f hf ↦ push (eA f hf)) heA (fun {J} f hf ↦ ?_)
    fun {J} f hf ↦ ?_).trans
      (Values.π₀_mk_eq_of_edges mid u (fun f hf ↦ push (eB f hf)) heB
        (fun {J} f hf ↦ ?_) fun {J} f hf ↦ ?_)
  · obtain ⟨hc, z, hz, hval⟩ := hu₀ f hf
    refine (hend 0 _).trans (Eq.trans ?_ hval.symm)
    refine congrArg ((y.app _).app (op ⦋0⦌)) (Subtype.ext (Eq.trans ?_ hz.symm))
    refine ((ConcreteCategory.congr_hom (((constMark (j + 1) (m + 2) w).app
      (seamIndex j m J)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) _).symm).trans ?_
    exact congrArg (((constMark (j + 1) (m + 2) w).app (seamIndex j m J)).app
      (op ⦋0⦌)) ((hw f hf).choose.bentEdge_spatial_zero ε h.abs_eq (0 : ℝ))
  · refine ((hend 1 _).trans ?_).trans
      (Values.faceValue_ofFaceValues (e := start) hstart f hf).symm
    refine (congrArg ((y.app _).app (op ⦋0⦌)) (Subtype.ext ?_)).trans (hend 0 _).symm
    exact cubicEdge_spatial_one h f hf hw v
  · exact (Values.faceValue_ofFaceValues (e := start) hstart f hf).symm
  · obtain ⟨M', T, hT, z, so, eT, hz, hval⟩ := hu f hf
    refine (hend 1 _).trans (Eq.trans ?_ hval.symm)
    refine congrArg ((y.app _).app (op ⦋0⦌)) (Subtype.ext (Eq.trans ?_ hz.symm))
    refine (seamEdge_spatial h f hf v 1 so eT hT).trans ?_
    rw [if_neg (by simp), Mark.segment_one]

end Join

end TangleGeneral.Higher
