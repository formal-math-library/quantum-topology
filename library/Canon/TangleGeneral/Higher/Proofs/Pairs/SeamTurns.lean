import Canon.TangleGeneral.Higher.Proofs.Pairs.MarkedEdges
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamBirth
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.TwistedGraph

/-!
# The corner of births whose turn is reparametrised or goes the other way

A flat birth over the horizontal plane whose turn runs through the rotation of the axis of space
at any speed has the corner of the cubic.  One over the flipped plane, whose turn rotates the axis
of space the other way, has that of the cubic with the labels followed by the loop.

## Main definitions

* `TangleGeneral.Higher.endMember`: the member at the end of the seam.

## Main results

* `TangleGeneral.Higher.π₀_mk_eq_of_graphTurn`: **the component of the graph.**
* `TangleGeneral.Higher.π₀_mk_eq_of_flippedTurn`: **the flipped one.**
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
open CobordismLow.Local (pairIndex pairCorner)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Continuous (constMark)
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (edgePlane shape plane planeIndex labelledFace faceValue prefixFace
  solidLevel memberStep memberTangles edgePlane_solidLevel
  horizontalAxis graphPoint heightSlope graphMember graphDir graphAlong graphTurn axisFlip
  flippedMember planeTurned planeUnturned seamIntervals twistSub twistEdge isPlaced_graphMember
  isPlaced_flippedMember)
open Canon (mapSpace)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {j m c : ℕ} {ε : Fin m → ℝ} (h : IsTailSigns ε c)

/-- A member along an edge at a vertex. -/
theorem Member.map_vertex_tangle {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {N : Member k n 1} {T : ∀ i, IntSimplex (d.unop i).len 0}
    (hN : N.sheet.IsPlaced fun i ↦ (T i).spatial fun _ : Fin 2 ↦ 0) (b : Fin 2)
    {M : Member k n 0} (so : (N.spatial fun _ : Fin 1 ↦ b).SameOn M) (hT : M.sheet.IsPlaced T) :
    ((Tang 0 k (n + 1)).obj d).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (N.sheet.tangle hN) =
      M.sheet.tangle hT := by
  refine (N.tangle_spatial hN (fun _ : Fin 1 ↦ b) (hN.spatial N.sheet _)).trans
    (so.tangle_eq (funext fun i ↦ ?_) _ hT)
  exact IntSimplex.ext (funext fun t ↦ funext fun s ↦ congrArg ((T i).a t) (Member.map_vertex b s))
    (funext fun t ↦ funext fun s ↦ congrArg ((T i).b t) (Member.map_vertex b s))

/-- Tangles of members over the faces of the configuration in the plane are natural. -/
theorem Member.tangle_prefixFace_comp {l : ℕ} {N : Member (j + 1) (m + 1) l}
    {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
    (hN : N.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop l))
    (hN' : N.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) (f ≫ a)).unop l)) :
    N.sheet.tangle hN' =
      ((Tang 0 (j + 1) (m + 2)).map (planeFaceMap j m a)).app (op ⦋l⦌) (N.sheet.tangle hN) := by
  refine Eq.trans ?_ (Higher.Sheet.tangle_reindex (C := N.sheet) hN _).symm
  exact (Member.SameOn.refl N).tangle_eq (pairIntervals_prefixFace_comp f a) _ _

/-- A class with a member with a mark contains the edge of its turns. -/
theorem Member.constMark_retimed_mem {k n : ℕ} {V : Type} [TopologicalSpace V]
    {C : Continuous.MarkCondition k (n + 1) V} (v : V)
    {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {M : Member k n 0}
    (A : C(unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
    (hA : ∀ t, Injective (A t)) (hA₁ : A 1 = lastFrame k n) (φ : C(unitInterval, unitInterval))
    (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) (hM : ∀ q, M.turn q = A (φ q.2))
    {T : ∀ i, IntSimplex (d.unop i).len 0} (hT : M.sheet.IsPlaced T)
    (h : (Continuous.markedSub C (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app (op ⦋0⦌) (M.sheet.tangle hT))) :
    (Continuous.markedSub C (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app (op ⦋1⦌) ((M.retimed A hA hA₁ φ hφ₀ hφ₁ hM).sheet.tangle
        (M.isPlaced_retimed A hA hA₁ φ hφ₀ hφ₁ hM hT))) := by
  let θ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have h₁ : (Continuous.markedSub C (baseMap 0 k (n + 1))).Mem (((constMark k (n + 1) v).app d).app
      (op ⦋1⦌) (((Tang 0 k (n + 1)).obj d).map θ (M.sheet.tangle hT))) :=
    (congrArg (Continuous.markedSub C (baseMap 0 k (n + 1))).Mem
      (NatTrans.naturality_apply ((constMark k (n + 1) v).app d) θ _)).mpr
        (((Continuous.markedSub C (baseMap 0 k (n + 1))).set d).map θ h)
  refine Values.mem_markedSub_constMark_congr v ?_ h₁
  exact PBordSimplex.ext rfl rfl

/-- A class with an edge of tangles with a mark contains its ends. -/
theorem constMark_vertex_mem {k n : ℕ} {V : Type} [TopologicalSpace V]
    {S : Local.Sub (Continuous.markedTangles (baseMap 0 k n) V)} (v : V)
    {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {e : ((Tang 0 k n).obj d) _⦋1⦌}
    {e₀ : ((Tang 0 k n).obj d) _⦋0⦌} (b : Fin 2)
    (he : ((Tang 0 k n).obj d).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op e = e₀)
    (h : S.Mem (((constMark k n v).app d).app (op ⦋1⦌) e)) :
    S.Mem (((constMark k n v).app d).app (op ⦋0⦌) e₀) := by
  subst he
  rw [NatTrans.naturality_apply ((constMark k n v).app d)]
  exact (S.set d).map _ h

/-! ### The member at the end -/

variable (j) in
/-- The height of the seam at its end. -/
def endHeight (q : (Fin (m + 2) → ℝ) × (Fin (0 + 1) → ℝ)) : ℝ :=
  seamHeight j h (q.1, ExtSimplex.pushforward (fun _ : Fin 1 ↦ (1 : Fin 2)) q.2)

/-- It is smooth. -/
theorem contDiff_endHeight : ContDiff ℝ ∞ (endHeight j h) :=
  (contDiff_seamHeight h).comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward _).contDiff.comp contDiff_snd))

variable (j) in
/-- **The member at the end of the seam.** -/
abbrev endMember : Member (j + 1) (m + 1) 0 :=
  graphMember j (endHeight j h) (contDiff_endHeight h)

/-- It is a flat birth. -/
theorem isFlatBirth_endMember :
    (endMember j h).IsFlatBirth h.axis (pairAxisProfile true fun _ ↦ 0) :=
  isFlatBirth_seamHeight h (fun x ↦ ExtSimplex.pushforward (fun _ : Fin 1 ↦ (1 : Fin 2)) x)
    (ExtSimplex.pushforward _).contDiff fun s ↦ by
      have hs := s.2
      rw [Fin.sum_univ_one] at hs
      simp [ExtSimplex.pushforward, hs]

section Faces

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
  (hf : labelledFace f ∈ pairCorner)

include hf in
/-- Its height is placed on the faces of the corner in the plane. -/
theorem exists_slope_endHeight (x : Fin (m + 2) → ℝ) (s : ExtSimplex 0)
    (hx : (graphPoint j x (endHeight j h (x, s.1)), s) ∈
      boxFamily (pairIntervals (prefixFace (j + 1 + m) f).unop 0))
    (i : Fin (j + 1 + (m + 2)))
    (t : Fin (((planeIndex (j + 1 + m)).obj J.unop i).len + 1))
    (ha : (pairIntervals (prefixFace (j + 1 + m) f).unop 0 i).a t s ≤
      graphPoint j x (endHeight j h (x, s.1)) i)
    (hb : graphPoint j x (endHeight j h (x, s.1)) i ≤
      (pairIntervals (prefixFace (j + 1 + m) f).unop 0 i).b t s) :
    ∃ a : Fin (m + 2), horizontalAxis j a < i ∧ heightSlope (endHeight j h) x s.1 a ≠ 0 := by
  have key : ∀ (P : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 1 + (m + 2)) → SimplexCategory))
      (_ : consIndex (.mk 1) 2 ⋙ solidLevel j m = P)
      (T : ∀ i, IntSimplex (P.obj J.unop i).len 0),
      (∀ i (t : Fin ((P.obj J.unop i).len + 1))
        (t' : Fin (((solidLevel j m).obj ((consIndex (.mk 1) 2).obj J.unop) i).len + 1)),
        (t : ℕ) = t' →
        (T i).a t s =
            ((seamIntervals j m c (seamVertices f) i).spatial fun _ : Fin 1 ↦ 1).a t' s ∧
          (T i).b t s =
            ((seamIntervals j m c (seamVertices f) i).spatial fun _ : Fin 1 ↦ 1).b t' s) →
      (graphPoint j x (endHeight j h (x, s.1)), s) ∈ boxFamily T →
      ∀ i t, (T i).a t s ≤ graphPoint j x (endHeight j h (x, s.1)) i →
        graphPoint j x (endHeight j h (x, s.1)) i ≤ (T i).b t s →
        ∃ a : Fin (m + 2), horizontalAxis j a < i ∧ heightSlope (endHeight j h) x s.1 a ≠ 0 := by
    rintro P rfl T hT hbox i t h₁ h₂
    obtain ⟨a, hai, hne⟩ := exists_seam_slope f h
      (s := ExtSimplex.map (fun _ : Fin 1 ↦ (1 : Fin 2)) s) (x := x)
      (fun i ↦ ⟨((hT i 0 0 rfl).1.symm.trans_lt (hbox i).1),
        ((hbox i).2.trans_eq (hT i (Fin.last _) (Fin.last _) rfl).2)⟩)
      hf i t ((hT i t t rfl).1.symm.trans_le h₁) (h₂.trans_eq (hT i t t rfl).2)
    refine ⟨a, hai, fun e ↦ hne ?_⟩
    rw [heightSlope_eq_fderiv (contDiff_seamHeight h)]
    rw [heightSlope_eq_fderiv (contDiff_endHeight h)] at e
    exact e
  exact key _ (Values.consIndex_comp_solidLevel j m) _
    (fun i t t' e ↦ seamIntervals_end f i t t' e s) hx i t ha hb

include hf in
/-- So is the member. -/
theorem isPlaced_endMember :
    (endMember j h).sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop 0) :=
  isPlaced_graphMember _ _ (exists_slope_endHeight h f hf)

end Faces

/-! ### The two components -/

/-- The turn of the rotation as a path. -/
abbrev graphTurnPath (j n : ℕ) :
    C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (j + 1 + (n + 1)) → ℝ)) :=
  ⟨fun t ↦ graphTurn j n t, by unfold graphTurn; fun_prop⟩

/-- It ends at the frame of the last coordinates. -/
theorem graphTurnPath_one (j n : ℕ) : graphTurnPath j n 1 = lastFrame (j + 1) n :=
  (graphMember (l := 0) j (fun _ ↦ 0) contDiff_const).turn_one
    ⟨fun _ ↦ 1, by simp⟩

variable {i : ℕ} {X : Local.Diagram (j + 1 + (m + 2))}
  (y : (memberStep j m i).toDiagram ⟶ X) (hS₀ : memberStep j m 0 ≤ memberStep j m i)
  (hS : memberStep j m (c + 2) ≤ memberStep j m i) (v : Mark (j + 1) (m + 1))
  {w₀ : Mark (j + 1) (m + 1)} (hw₀ : AllowsCubic h w₀) (hp : IsSeamPath h w₀ v)
  {u₀ : (shape pairCorner).toDiagram ⟶ edgePlane ((solidLevel j m).op ⋙ X)}
  {M : Member (j + 1) (m + 1) 0}
  (hM : M.IsFlatBirth h.axis (pairAxisProfile true fun _ ↦ 0))
  (φ : C(I, I)) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1)
  {w : (shape pairCorner).toDiagram ⟶ plane (j + 1 + m) X}
  (hw : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (hf : labelledFace f ∈ pairCorner),
    ∃ (hT : M.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop 0))
      (z : ((memberStep j m i).toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌),
      z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌) (M.sheet.tangle hT) ∧
      faceValue (mapSpace.ofHom w) f hf = (y.app _).app (op ⦋0⦌) z)

include hw in
/-- A member whose turn is a reparametrised path is joined to the one with the path. -/
theorem exists_map_of_retimed (A : C(I, (Fin (m + 2) → ℝ) →L[ℝ] (Fin (j + 1 + (m + 2)) → ℝ)))
    (hA : ∀ t, Injective (A t)) (hA₁ : A 1 = lastFrame (j + 1) (m + 1)) (hφ₀ : φ 0 = 0)
    (hφ₁ : φ 1 = 1) (hturn : ∀ q, M.turn q = A (φ q.2)) {M' : Member (j + 1) (m + 1) 0}
    (hd : ∀ s : ExtSimplex 0, M.dir s.1 = M'.dir s.1)
    (ha : ∀ s : ExtSimplex 0, M.along s.1 = M'.along s.1)
    (hh : ∀ τ (s : ExtSimplex 0), M.height (τ, s.1) = M'.height (τ, s.1))
    (ht : ∀ q, M'.turn q = A q.2)
    (hM' : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J),
      labelledFace f ∈ pairCorner →
        M'.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop 0)) :
    ∃ u : (shape pairCorner).toDiagram ⟶ plane (j + 1 + m) X,
      SSet.π₀.mk (mapSpace.ofHom w) = SSet.π₀.mk (mapSpace.ofHom u) ∧
      ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
        (hf : labelledFace f ∈ pairCorner),
        ∃ z : ((memberStep j m i).toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌,
          z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)
            (M'.sheet.tangle (hM' f hf)) ∧
          faceValue (mapSpace.ofHom u) f hf = (y.app _).app (op ⦋0⦌) z := by
  let N := M.retimed A hA hA₁ φ hφ₀ hφ₁ hturn
  let E : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J),
      labelledFace f ∈ pairCorner → ((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)) _⦋1⦌ :=
    fun {J} f hf ↦
      have hT : N.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop 1) :=
        M.isPlaced_retimed A hA hA₁ φ hφ₀ hφ₁ hturn (hw f hf).1
      N.sheet.tangle hT
  have hE : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ pairCorner) (hf' : labelledFace (f ≫ a) ∈ pairCorner),
      E (f ≫ a) hf' =
        ((Tang 0 (j + 1) (m + 2)).map (planeFaceMap j m a)).app (op ⦋1⦌) (E f hf) :=
    fun f a _ _ ↦ Member.tangle_prefixFace_comp f a _ _
  have hmem : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      (memberStep j m i).Mem (((constMark (j + 1) (m + 2) v).app _).app (op ⦋1⦌) (E f hf)) :=
    fun {J} f hf ↦ by
    obtain ⟨hT, z, hz, -⟩ := hw f hf
    exact Member.constMark_retimed_mem v A hA hA₁ φ hφ₀ hφ₁ hturn hT (hz ▸ z.2)
  have hend₀ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E f hf) = M.sheet.tangle (hw f hf).1 :=
    fun f hf ↦ Member.map_vertex_tangle (d := planeFaceIndex j m _) _ 0
      (M.retimed_spatial_zero A hA hA₁ φ hφ₀ hφ₁ hturn) _
  have hend₁ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (E f hf) = M'.sheet.tangle (hM' f hf) :=
    fun f hf ↦ Member.map_vertex_tangle (d := planeFaceIndex j m _) _ 1
      (M.retimed_spatial_one A hA hA₁ φ hφ₀ hφ₁ hturn hd ha hh ht) _
  have hmem' : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      (memberStep j m i).Mem (((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)
        (M'.sheet.tangle (hM' f hf))) := fun f hf ↦
    constMark_vertex_mem (d := planeFaceIndex j m _) v 1 (hend₁ f hf) (hmem f hf)
  obtain ⟨u, hu⟩ := exists_map_markedValues y v (fun f hf ↦ M'.sheet.tangle (hM' f hf))
    (fun f a _ _ ↦ Member.tangle_prefixFace_comp f a _ _) hmem'
  refine ⟨u, π₀_mk_eq_of_markedEdges y v w u E hE hmem (fun f hf ↦ ?_) (fun f hf ↦ ?_), hu⟩
  · obtain ⟨hT, z, hz, hval⟩ := hw f hf
    exact ⟨z, hz.trans (congrArg _ (hend₀ f hf).symm), hval⟩
  · obtain ⟨z, hz, hval⟩ := hu f hf
    exact ⟨z, hz.trans (congrArg _ (hend₁ f hf).symm), hval⟩

include h hS hM hφ₀ hφ₁ hw

section Start

include hw₀ hp

/-- **The component of the graph**: flat births whose turn runs through the rotation have the
corner of every map with the values of the cubic. -/
theorem π₀_mk_eq_of_graphTurn
    (hu₀ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ∃ (hc : Values.IsSolidModel (Values.cubicGrid.reindex (seamVertices f))
          Values.cornerCubicHeight)
        (z : ((memberStep j m i).toDiagram.obj (seamIndex j m J)) _⦋0⦌),
        z.1 = (Values.markedMember ε w₀ hc h.abs_eq).app (op ⦋0⦌) (fun _ ↦ (0 : ℝ)) ∧
        faceValue (mapSpace.ofHom u₀) f hf = (y.app _).app (op ⦋0⦌) z)
    (hdir : ∀ s : ExtSimplex 0, M.dir s.1 = graphDir j (m + 1))
    (halong : ∀ s : ExtSimplex 0, M.along s.1 = graphAlong j (m + 1))
    (hturn : ∀ q, M.turn q = graphTurn j (m + 1) (φ q.2)) :
    SSet.π₀.mk (mapSpace.ofHom (u₀ ≫ eqToHom (edgePlane_solidLevel j m X))) =
      SSet.π₀.mk (mapSpace.ofHom w) := by
  obtain ⟨u, hwu, hu⟩ := exists_map_of_retimed y v φ hw (graphTurnPath j (m + 1))
    (fun t ↦ Values.injective_graphTurn _) (graphTurnPath_one j (m + 1)) hφ₀ hφ₁ hturn
    (M' := endMember j h) hdir halong
    (fun τ s ↦ by
      rw [hM.height_eq, (isFlatBirth_endMember h).height_eq, hdir]
      rfl)
    (fun _ ↦ rfl) fun f hf ↦ isPlaced_endMember h f hf
  refine Eq.trans ?_ hwu.symm
  exact π₀_mk_eq_corner h y hS v (isFlatBirth_endMember h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hw₀ hp u₀ hu₀ fun f hf ↦ ⟨isPlaced_endMember h f hf, hu f hf⟩

/-- **The flipped component**: flat births over the flipped plane whose turn runs through the
flipped rotation have the corner of every map with the values of the cubic whose labels are
followed by the loop. -/
theorem π₀_mk_eq_of_flippedTurn
    (hu₀ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ∃ (hc : Values.IsSolidModel (Values.cubicGrid.reindex (seamVertices f))
          Values.cornerCubicHeight)
        (z : ((memberStep j m i).toDiagram.obj (seamIndex j m J)) _⦋0⦌),
        z.1 = (Values.markedMember ε w₀ hc h.abs_eq).app (op ⦋0⦌) (fun _ ↦ (0 : ℝ)) ∧
        faceValue (mapSpace.ofHom u₀) f hf =
          ((twistSub (filtrationCondition (j + 1) (m + 1) i) ≫ y).app _).app (op ⦋0⦌) z)
    (hdir : ∀ s : ExtSimplex 0, M.dir s.1 = (axisFlip j).comp (graphDir j (m + 1)))
    (halong : ∀ s : ExtSimplex 0, M.along s.1 = (graphAlong j (m + 1)).comp (axisFlip j))
    (hturn : ∀ q, M.turn q = (axisFlip j).comp (graphTurn j (m + 1) (φ q.2))) :
    SSet.π₀.mk (mapSpace.ofHom (u₀ ≫ eqToHom (edgePlane_solidLevel j m X))) =
      SSet.π₀.mk (mapSpace.ofHom w) := by
  set f₀ := endHeight j h
  have hcut := fun {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (hf : labelledFace f ∈ pairCorner) ↦ exists_slope_endHeight (j := j) h f hf
  let A : C(I, (Fin (m + 2) → ℝ) →L[ℝ] (Fin (j + 1 + (m + 2)) → ℝ)) :=
    ⟨fun t ↦ (axisFlip j).comp (graphTurnPath j (m + 1) t),
      continuous_const.clm_comp (graphTurnPath j (m + 1)).continuous⟩
  let F := flippedMember j f₀ (contDiff_endHeight h)
  obtain ⟨u, hwu, hu⟩ := exists_map_of_retimed y v φ hw A
    (fun t ↦ F.injective_turn (⟨fun _ ↦ 1, by simp⟩, t))
    (F.turn_one ⟨fun _ ↦ 1, by simp⟩) hφ₀ hφ₁ hturn
    (M' := F) hdir halong
    (fun τ s ↦ by
      have e : graphDir j (m + 1) (planeUnturned (m + 1) (axisFlip 0 (planeTurned (m + 1) τ))) =
          axisFlip j (graphDir j (m + 1) τ) := by
        funext r
        simp only [graphDir, Values.axisFlip_apply, ContinuousLinearMap.coe_pi']
        by_cases hr : j ≤ (r : ℕ)
        · simp [hr, Values.axisFlip_apply]
          exact if_congr (by omega) rfl rfl
        · simp [hr]
      have e' := (isFlatBirth_endMember (j := j) h).height_eq
        (planeUnturned (m + 1) (axisFlip 0 (planeTurned (m + 1) τ))) s
      simp only [graphMember, Values.planeTurned_planeUnturned, e] at e'
      rw [hM.height_eq, hdir]
      exact e'.symm)
    (fun _ ↦ rfl) fun f hf ↦ isPlaced_flippedMember _ (hcut f hf)
  have hg : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      (memberStep j m i).Mem (((constMark (j + 1) (m + 2) v).app (planeFaceIndex j m J)).app
        (op ⦋0⦌) ((endMember j h).sheet.tangle (isPlaced_endMember h f hf))) := fun {J} f hf ↦ by
    obtain ⟨z, hz, -⟩ := hu f hf
    refine Values.mem_markedSub_constMark_congr v ?_ (hz ▸ z.2)
    rw [← Values.Hypersurface.toTang_ofHeightTwist_one (contDiff_endHeight h) _ (hcut f hf)
      (ContinuousMap.const _ 1) fun _ ↦ rfl, ← Values.Hypersurface.toTang_ofHeightBent_one f₀
        (contDiff_endHeight h) (hcut f hf) (fun _ ↦ 1) continuous_const fun _ ↦ rfl]
    exact Values.Hypersurface.ofHeightTwist_toBord (contDiff_endHeight h) _ (hcut f hf)
      (ContinuousMap.const _ 1)
  obtain ⟨g, hg'⟩ := exists_map_markedValues
    (twistSub (filtrationCondition (j + 1) (m + 1) i) ≫ y) v
    (fun f hf ↦ (endMember j h).sheet.tangle (isPlaced_endMember h f hf))
    (fun f a _ _ ↦ Member.tangle_prefixFace_comp f a _ _) hg
  refine Eq.trans (b := SSet.π₀.mk (mapSpace.ofHom g)) ?_ ((hwu.trans ?_).symm)
  · exact π₀_mk_eq_corner h _ hS v (isFlatBirth_endMember h) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hw₀ hp u₀ hu₀ fun f hf ↦ ⟨isPlaced_endMember h f hf, hg' f hf⟩
  refine (π₀_mk_eq_of_markedEdges y v g u
    (fun f hf ↦ twistEdge (contDiff_endHeight h) _ (hcut f hf)) (fun f a hf hf' ↦ ?_)
    (fun f hf ↦ Values.constMark_twistEdge_mem v (contDiff_endHeight h) _ (hcut f hf) _ (hg f hf))
    (fun f hf ↦ ?_) fun f hf ↦ ?_).symm
  · refine Eq.trans ?_ (Values.twistEdge_reindex (contDiff_endHeight h) _ (hcut f hf) _).symm
    congr 1
    exact pairIntervals_prefixFace_comp f a
  · obtain ⟨z, hz, hval⟩ := hg' f hf
    refine ⟨((twistSub (filtrationCondition (j + 1) (m + 1) i)).app _).app (op ⦋0⦌) z,
      Eq.trans ?_ (Values.constMark_twistEdge_spatial_zero v (contDiff_endHeight h) _
        (hcut f hf)).symm, hval⟩
    exact congrArg (((Values.twistMarked j (m + 1) _).app _).app (op ⦋0⦌)) hz
  · obtain ⟨z, hz, hval⟩ := hu f hf
    exact ⟨z, hz.trans (congrArg _
      (Values.twistEdge_spatial_one (contDiff_endHeight h) _ (hcut f hf)).symm), hval⟩

end Start

end TangleGeneral.Higher

end
