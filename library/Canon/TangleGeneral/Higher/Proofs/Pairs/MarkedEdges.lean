import Canon.TangleGeneral.Higher.Proofs.Pairs.Cells
import Canon.TangleGeneral.Higher.Proofs.Pairs.Configuration
import Canon.TangleGeneral.Values.Proofs.Bridge.ShapeEdges
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.BentMember
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedCorner

/-!
# Edges of tangles with a constant mark over the faces in the plane

Tangles with a constant mark, natural in the faces of a shape in the plane, are the values of a map
to whatever receives their class, and edges of them join two such maps.  A member whose turn is a
reparametrised path of frames is joined to the one with the path itself by an edge with the same
points.

## Main definitions

* `TangleGeneral.Higher.Member.retimed`: the edge between a reparametrised turn and the path.

## Main results

* `TangleGeneral.Higher.exists_map_markedValues`: maps with given marked values.
* `TangleGeneral.Higher.π₀_mk_eq_of_markedEdges`: **maps joined by marked edges.**
* `TangleGeneral.Higher.Member.retimed_spatial_zero`, `retimed_spatial_one`: the ends of the edge.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
open CobordismLow.Local (pairIndex)
open TangleGeneral.Continuous (constMark)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape plane planeIndex labelledFace faceValue memberTangles prefixFace)
open TangleGeneral.Generation (pairIntervals)
open Canon (mapSpace)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-! ### Intervals over the faces -/

/-- The intervals of the configuration of a pair at a face of a face are selected ones. -/
theorem pairIntervals_prefixFace_comp {N l : ℕ} {J J' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (a : J ⟶ J') :
    pairIntervals (prefixFace N (f ≫ a)).unop l = fun i ↦
      (pairIntervals (prefixFace N f).unop l i).reindex
        ((planeIndex N).map a.unop i).toOrderHom := by
  rw [Values.prefixFace_comp_right]
  rfl

/-! ### Maps and edges -/

section Marked

variable {j m : ℕ} {S : Sub (memberTangles j m)} {X : Local.Diagram (j + 1 + (m + 2))}
  (y : S.toDiagram ⟶ X) (v : Mark (j + 1) (m + 1)) {s : Values.Faces pairIndex}

/-- The index of a face in the plane. -/
abbrev planeFaceIndex (j m : ℕ) (J : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (Fin (j + 1 + (m + 2)) → SimplexCategory)ᵒᵖ :=
  (planeIndex (j + 1 + m)).op.obj J

/-- The map of these of a map of faces. -/
abbrev planeFaceMap (j m : ℕ) {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (a : J ⟶ J') :
    planeFaceIndex j m J ⟶ planeFaceIndex j m J' :=
  (planeIndex (j + 1 + m)).op.map a

/-- **Natural tangles with a mark in the class are the values of a map.** -/
theorem exists_map_markedValues
    (e : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J), labelledFace f ∈ s →
      ((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)) _⦋0⦌)
    (he : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ s) (hf' : labelledFace (f ≫ a) ∈ s),
      e (f ≫ a) hf' = ((Tang 0 (j + 1) (m + 2)).map (planeFaceMap j m a)).app (op ⦋0⦌) (e f hf))
    (hmem : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s),
      S.Mem (((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌) (e f hf))) :
    ∃ u : (shape s).toDiagram ⟶ plane (j + 1 + m) X,
      ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s),
        ∃ z : (S.toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌,
          z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌) (e f hf) ∧
          faceValue (mapSpace.ofHom u) f hf = (y.app _).app (op ⦋0⦌) z := by
  let val : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J), labelledFace f ∈ s →
      ((plane (j + 1 + m) X).obj J) _⦋0⦌ :=
    fun {J} f hf ↦ (y.app (planeFaceIndex j m J)).app (op ⦋0⦌) ⟨_, hmem f hf⟩
  have hval : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ s) (hf' : labelledFace (f ≫ a) ∈ s),
      val (f ≫ a) hf' = ((plane (j + 1 + m) X).map a).app (op ⦋0⦌) (val f hf) := fun f a hf hf' ↦ by
    refine Eq.trans (congrArg ((y.app _).app (op ⦋0⦌)) (Subtype.ext ?_))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality (planeFaceMap j m a))
        (op ⦋0⦌)) _)
    exact (congrArg (((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)) (he f a hf hf')).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((constMark (j + 1) (m + 2) v).naturality (planeFaceMap j m a)) (op ⦋0⦌)) _)
  exact ⟨Values.ofFaceValues val hval,
    fun f hf ↦ ⟨⟨_, hmem f hf⟩, rfl, Values.faceValue_ofFaceValues (e := val) hval f hf⟩⟩

/-- **Maps whose values are the two ends of natural edges with a mark lie in one component.** -/
theorem π₀_mk_eq_of_markedEdges (u w : (shape s).toDiagram ⟶ plane (j + 1 + m) X)
    (E : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J), labelledFace f ∈ s →
      ((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)) _⦋1⦌)
    (hE : ∀ {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ s) (hf' : labelledFace (f ≫ a) ∈ s),
      E (f ≫ a) hf' = ((Tang 0 (j + 1) (m + 2)).map (planeFaceMap j m a)).app (op ⦋1⦌) (E f hf))
    (hmem : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s),
      S.Mem (((constMark (j + 1) (m + 2) v).app _).app (op ⦋1⦌) (E f hf)))
    (h₀ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s),
      ∃ z : (S.toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌,
        z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)
          (((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E f hf)) ∧
        faceValue (mapSpace.ofHom u) f hf = (y.app _).app (op ⦋0⦌) z)
    (h₁ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s),
      ∃ z : (S.toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌,
        z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)
          (((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (E f hf)) ∧
        faceValue (mapSpace.ofHom w) f hf = (y.app _).app (op ⦋0⦌) z) :
    SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom w) := by
  let val : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J), labelledFace f ∈ s →
      ((plane (j + 1 + m) X).obj J) _⦋1⦌ :=
    fun {J} f hf ↦ (y.app (planeFaceIndex j m J)).app (op ⦋1⦌) ⟨_, hmem f hf⟩
  have hend : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ s) (b : Fin 2) (z : (S.toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌),
      z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)
        (((Tang 0 (j + 1) (m + 2)).obj (planeFaceIndex j m J)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (E f hf)) →
      ((plane (j + 1 + m) X).obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (val f hf) =
        (y.app _).app (op ⦋0⦌) z := fun {J} f hf b z hz ↦
    (ConcreteCategory.congr_hom
      ((y.app (planeFaceIndex j m J)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op) _).symm.trans
      (congrArg ((y.app _).app (op ⦋0⦌)) (Subtype.ext (Eq.trans
        (ConcreteCategory.congr_hom (((constMark (j + 1) (m + 2) v).app
          (planeFaceIndex j m J)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op) _).symm
        hz.symm)))
  refine Values.π₀_mk_eq_of_edges u w val (fun f a hf hf' ↦ ?_) (fun f hf ↦ ?_) fun f hf ↦ ?_
  · refine Eq.trans (congrArg ((y.app _).app (op ⦋1⦌)) (Subtype.ext ?_))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality (planeFaceMap j m a))
        (op ⦋1⦌)) _)
    exact (congrArg (((constMark (j + 1) (m + 2) v).app _).app (op ⦋1⦌)) (hE f a hf hf')).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((constMark (j + 1) (m + 2) v).naturality (planeFaceMap j m a)) (op ⦋1⦌)) _)
  · obtain ⟨z, hz, hu⟩ := h₀ f hf
    exact (hend f hf 0 z hz).trans hu.symm
  · obtain ⟨z, hz, hw⟩ := h₁ f hf
    exact (hend f hf 1 z hz).trans hw.symm

end Marked

/-! ### Turns along a reparametrised path -/

namespace Member

variable {k n : ℕ}

/-- The time between a reparametrised one and the given one. -/
def retime (φ : C(I, I)) : C(ExtSimplex 1 × I, I) :=
  ⟨fun q ↦ Set.projIcc 0 1 zero_le_one ((1 - q.1.1 1) * φ q.2 + q.1.1 1 * q.2),
    continuous_projIcc.comp <| by
      have h₁ : Continuous fun q : ExtSimplex 1 × I ↦ q.1.1 1 :=
        (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
      exact ((continuous_const.sub h₁).mul
        (continuous_subtype_val.comp (φ.continuous.comp continuous_snd))).add
          (h₁.mul (continuous_subtype_val.comp continuous_snd))⟩

variable (M : Member k n 0) (A : C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
  (hA : ∀ t, Injective (A t)) (hA₁ : A 1 = lastFrame k n) (φ : C(I, I))
  (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) (hM : ∀ q, M.turn q = A (φ q.2))

/-- At the start of time. -/
theorem retime_zero {φ : C(I, I)} (h : φ 0 = 0) (s : ExtSimplex 1) : retime φ (s, 0) = 0 := by
  simp [retime, h]

/-- At the end of time. -/
theorem retime_one {φ : C(I, I)} (h : φ 1 = 1) (s : ExtSimplex 1) : retime φ (s, 1) = 1 := by
  simp [retime, h]

/-- **The edge from the reparametrised turn to the path.** -/
def retimed : Member k n 1 :=
  { M.spatial fun _ : Fin 2 ↦ (0 : Fin 1) with
    turn := fun q ↦ A (retime φ q)
    continuous_turn := A.continuous.comp (retime φ).continuous
    injective_turn := fun _ ↦ hA _
    turn_zero := fun s ↦ by
      rw [retime_zero hφ₀, ← (M.spatial fun _ : Fin 2 ↦ (0 : Fin 1)).turn_zero s]
      exact ((hM _).trans (congrArg A hφ₀)).symm
    turn_one := fun s ↦ by rw [retime_one hφ₁, hA₁] }

/-- Placed with the member. -/
theorem isPlaced_retimed {kk : Fin (k + (n + 1)) → ℕ} {T : ∀ i, IntSimplex (kk i) 0}
    (hT : M.sheet.IsPlaced T) :
    (M.retimed A hA hA₁ φ hφ₀ hφ₁ hM).sheet.IsPlaced fun i ↦ (T i).spatial fun _ : Fin 2 ↦ 0 :=
  fun τ s hbox i j h h' ↦ hT.spatial M.sheet (fun _ : Fin 2 ↦ (0 : Fin 1)) τ s hbox i j h h'

/-- The one vertex goes to itself. -/
theorem map_vertex (b : Fin 2) (s : ExtSimplex 0) :
    ExtSimplex.map (fun _ : Fin 2 ↦ (0 : Fin 1)) (ExtSimplex.map (fun _ : Fin 1 ↦ b) s) = s :=
  (ExtSimplex.map_comp _ _ s).symm.trans
    ((congrArg (ExtSimplex.map · s) (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _ :
      (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ b) = id)).trans (ExtSimplex.map_id s))

/-- **It starts at the member.** -/
theorem retimed_spatial_zero :
    ((M.retimed A hA hA₁ φ hφ₀ hφ₁ hM).spatial fun _ : Fin 1 ↦ 0).SameOn M := by
  refine ⟨fun s ↦ congrArg (fun p : ExtSimplex 0 ↦ M.dir p.1) (map_vertex 0 s),
    fun s ↦ congrArg (fun p : ExtSimplex 0 ↦ M.along p.1) (map_vertex 0 s),
    fun τ s ↦ congrArg (fun p : ExtSimplex 0 ↦ M.height (τ, p.1)) (map_vertex 0 s),
    funext fun q ↦ ?_⟩
  refine Eq.trans ?_ (hM q).symm
  exact congrArg A (by simp [retime, ExtSimplex.map, ExtSimplex.pushforward])

/-- **It ends at a member with the path.** -/
theorem retimed_spatial_one {M' : Member k n 0} (hd : ∀ s : ExtSimplex 0, M.dir s.1 = M'.dir s.1)
    (ha : ∀ s : ExtSimplex 0, M.along s.1 = M'.along s.1)
    (hh : ∀ τ (s : ExtSimplex 0), M.height (τ, s.1) = M'.height (τ, s.1))
    (ht : ∀ q, M'.turn q = A q.2) :
    ((M.retimed A hA hA₁ φ hφ₀ hφ₁ hM).spatial fun _ : Fin 1 ↦ 1).SameOn M' := by
  refine ⟨fun s ↦ (congrArg (fun p : ExtSimplex 0 ↦ M.dir p.1) (map_vertex 1 s)).trans (hd s),
    fun s ↦ (congrArg (fun p : ExtSimplex 0 ↦ M.along p.1) (map_vertex 1 s)).trans (ha s),
    fun τ s ↦ (congrArg (fun p : ExtSimplex 0 ↦ M.height (τ, p.1)) (map_vertex 1 s)).trans
      (hh τ s), funext fun q ↦ ?_⟩
  refine Eq.trans ?_ (ht q).symm
  have hs := q.1.2
  rw [Fin.sum_univ_one] at hs
  exact congrArg A (by simp [retime, ExtSimplex.map, ExtSimplex.pushforward, hs])

end Member

end TangleGeneral.Higher

end
