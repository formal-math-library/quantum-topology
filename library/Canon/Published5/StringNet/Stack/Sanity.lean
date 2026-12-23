import Canon.Lemmas.Published5.StringNet.AnnulusEquiv
import Canon.Lemmas.Published5.StringNet.OneStrand
import Canon.Lemmas.Published5.StringNet.StackNear
import Canon.Published5.StringNet.Stack

/-!
# Tests for stacks of graphs on the annulus

* The upper quarter of the annulus shows the first graph and the lower quarter the second one
  (`mem_upper_iff`, `mem_lower_iff`), with the same colours at the vertices (`exists_vertex_upper`,
  `exists_vertex_lower`) and the same values in discs (`hasValue_upper`, `hasValue_lower`).
* In between there are only vertical strands at the points of the common boundary value
  (`mem_middle_iff`), and each of them is a part of one edge with the object at this point as its
  colour (`exists_edge`).
-/

namespace Published5.StringNet.StackSanity

universe v u

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C} (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X)

/-- **The upper quarter of a stack** shows the first graph. -/
theorem mem_upper_iff {x : AddCircle (1 : ℝ)} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((x, 3 / 4 + y / 4) : Cylinder) ∈ (stackGraph G₁ G₂).support ↔
      ((x, y) : Cylinder) ∈ G₁.support := by
  have e : heightMap squeezeUp (x, y) = ((x, 3 / 4 + y / 4) : Cylinder) :=
    Prod.ext rfl ((max_eq_right (by linarith [hy.2])).trans (by ring))
  have h := stackGraph_near_upper G₁ G₂ (x := ((x, 3 / 4 + y / 4) : Cylinder))
    (show (1 / 2 : ℝ) < 3 / 4 + y / 4 by linarith [hy.1])
  have h' := (heightMap squeezeUp).injective.mem_set_image (s := G₁.support) (a := (x, y))
  rw [← support_mapData, e] at h'
  exact Iff.trans ⟨h.mem_support, h.symm.mem_support⟩ h'

/-- **The lower quarter of a stack** shows the second graph. -/
theorem mem_lower_iff {x : AddCircle (1 : ℝ)} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((x, y / 4) : Cylinder) ∈ (stackGraph G₁ G₂).support ↔ ((x, y) : Cylinder) ∈ G₂.support := by
  have e : heightMap squeezeDown (x, y) = ((x, y / 4) : Cylinder) :=
    Prod.ext rfl (min_eq_right (by linarith [hy.1]))
  have h := stackGraph_near_lower G₁ G₂ (x := ((x, y / 4) : Cylinder))
    (show y / 4 < 1 / 2 by linarith [hy.2])
  have h' := (heightMap squeezeDown).injective.mem_set_image (s := G₂.support) (a := (x, y))
  rw [← support_mapData, e] at h'
  exact Iff.trans ⟨h.mem_support, h.symm.mem_support⟩ h'

/-- **The vertices of the first graph** are in the upper quarter, with their colours. -/
theorem exists_vertex_upper {v : Fin G₁.numVertices} (hv : (G₁.vertex v).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ w, (stackGraph G₁ G₂).vertex w = ((G₁.vertex v).1, 3 / 4 + (G₁.vertex v).2 / 4) ∧
      ∃ he : G₁.ends v = (stackGraph G₁ G₂).ends w,
        G₁.vertexColour v ≫ eqToHom (congrArg lineObj he) = (stackGraph G₁ G₂).vertexColour w := by
  have e : squeezeUp (G₁.vertex v).2 = 3 / 4 + (G₁.vertex v).2 / 4 :=
    (max_eq_right (by linarith [hv.2])).trans (by ring)
  obtain ⟨w, hw, h⟩ := (stackGraph_near_upper G₁ G₂ (x := heightMap squeezeUp (G₁.vertex v))
    (lt_of_lt_of_eq (by linarith [hv.1]) e.symm)).exists_vertex v rfl
  exact ⟨w, hw.trans (Prod.ext rfl e), h⟩

/-- **The vertices of the second graph** are in the lower quarter, with their colours. -/
theorem exists_vertex_lower {v : Fin G₂.numVertices} (hv : (G₂.vertex v).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ w, (stackGraph G₁ G₂).vertex w = ((G₂.vertex v).1, (G₂.vertex v).2 / 4) ∧
      ∃ he : G₂.ends v = (stackGraph G₁ G₂).ends w,
        G₂.vertexColour v ≫ eqToHom (congrArg lineObj he) = (stackGraph G₁ G₂).vertexColour w := by
  have e : squeezeDown (G₂.vertex v).2 = (G₂.vertex v).2 / 4 := min_eq_right (by linarith [hv.1])
  obtain ⟨w, hw, h⟩ := (stackGraph_near_lower G₁ G₂ (x := heightMap squeezeDown (G₂.vertex v))
    (lt_of_eq_of_lt e (by linarith [hv.2]))).exists_vertex v rfl
  exact ⟨w, hw.trans (Prod.ext rfl e), h⟩

/-- **Between the two graphs** there are vertical strands at the points of `W`. -/
theorem mem_middle_iff {x : Cylinder} (hx : x.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    x ∈ (stackGraph G₁ G₂).support ↔ ∃ p ∈ W.points, (p.1 : AddCircle (1 : ℝ)) = x.1 := by
  obtain ⟨R, hR⟩ := exists_verticalGraph W
  have ha := stackGraph_agreeOutside_vertical G₁ G₂
  have hK : IsClosed {x : Cylinder | x.2 ∉ Ioo (1 / 4 : ℝ) (3 / 4)} :=
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl
  constructor
  · intro h
    obtain ⟨q, hq, t, -, rfl⟩ := exists_of_mem_support_strands
      (mem_support_of_occurs (stackGraph G₁ G₂).toColouredGraph hK ha.1 h (not_not_intro hx))
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [vertical_apply]
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, e⟩
    rw [← hR] at ha
    refine mem_support_of_occurs R hK ha.2 ?_ (not_not_intro hx)
    obtain ⟨i, hi, hp⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := vertical 2 (-1)) hp)
    rw [hR]
    refine .inr (mem_iUnion.2 ⟨⟨i, hi⟩, (2 - x.2) / 3, ⟨?_, ?_⟩, ?_⟩)
    · linarith [hx.2]
    · linarith [hx.1]
    · refine (congrFun (congrArg Prod.fst hp) _).trans ((vertical_apply _ _ _ _).trans ?_)
      refine Prod.ext e ?_
      change 2 + (2 - x.2) / 3 * (-1 - 2) = x.2
      ring

/-- Each strand between the two graphs is a part of one edge, which runs downwards with the object
at its point as its colour. -/
theorem exists_edge {p : ℝ × C} (hp : p ∈ W.points) : ∃ e, (stackGraph G₁ G₂).colour e = p.2 ∧
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ (stackGraph G₁ G₂).edge e s = proj ⟨p.1, 5 / 8⟩ ∧
      (stackGraph G₁ G₂).edge e t = proj ⟨p.1, 3 / 8⟩ := by
  obtain ⟨i, hi, hp⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := vertical 2 (-1)) hp)
  have he : ∀ t, (strands (W.points.map (vertical 2 (-1)))).edge ⟨i, hi⟩ t =
      proj ⟨p.1, 2 + t * (-1 - 2)⟩ := fun t =>
    (congrFun (congrArg Prod.fst hp) t).trans (vertical_apply _ _ _ _)
  obtain ⟨e, ψ, hc, hψ, -, hm, h⟩ := (stackGraph_agreeOutside_vertical G₁ G₂).2.1 ⟨i, hi⟩ (11 / 24)
    (by norm_num) (13 / 24) (by norm_num) (by norm_num) fun t ht => by
      rw [he]
      exact not_not_intro ⟨show (1 / 4 : ℝ) < 2 + t * (-1 - 2) by linarith [ht.2],
        show 2 + t * (-1 - 2) < (3 / 4 : ℝ) by linarith [ht.1]⟩
  have h0 : (11 / 24 : ℝ) ∈ Icc (11 / 24 : ℝ) (13 / 24) := by norm_num
  have h1 : (13 / 24 : ℝ) ∈ Icc (11 / 24 : ℝ) (13 / 24) := by norm_num
  refine ⟨e, hc.trans (congrArg Prod.snd hp), ψ (11 / 24), ψ (13 / 24), (hm h0).1,
    hψ h0 h1 (by norm_num), (hm h1).2, (h _ h0).trans ((he _).trans ?_),
    (h _ h1).trans ((he _).trans ?_)⟩ <;> norm_num

section Value

variable [PivotalCategoryB C] {h h' : ℂ → Cylinder} {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}

omit [Preadditive C] in
/-- Values in a disc that is moved with the graph. -/
theorem hasValue_iff_of_near {G J : ColouredGraph C orientation (univ : Set Cylinder)}
    {f : ℝ ≃o ℝ} (hf : IsSurfaceAut orientation (heightMap f)) {K : Set Cylinder} (hK : IsClosed K)
    (ha : J.AgreeOutside (mapData (heightMap f) G.toGraphData) K)
    (he : EqOn h' (heightMap f ∘ h) unitSquare) (hd : ∀ z ∈ unitSquare, h' z ∉ K) :
    HasValue J.toGraphData h' unitSquare L c ↔ HasValue G.toGraphData h unitSquare L c := by
  have hd' : Disjoint ((heightMap f ∘ h) '' unitSquare) K :=
    disjoint_left.2 (forall_mem_image.2 fun z hz => he hz ▸ hd z hz)
  constructor
  · intro hv
    have : HasValue (mapData (heightMap f) G.toGraphData) (heightMap f ∘ h) unitSquare L c :=
      hasValue_of_agreeOutside (G' := mapGraph hf (mapsTo_univ _ _) G) hK ha
        (hasValue_congr_map hv isPiece_unitSquare he) isPiece_unitSquare hd'
    have := HasValue.mapData (heightMap f).symm.injective this
    rwa [← Function.comp_assoc, (heightMap f).symm_comp_self, Function.id_comp,
      mapData_symm_mapData] at this
  · intro hv
    exact hasValue_congr_map (hasValue_of_agreeOutside (G := mapGraph hf (mapsTo_univ _ _) G) hK
      ⟨ha.2, ha.1⟩ (HasValue.mapData (heightMap f).injective hv) isPiece_unitSquare hd')
        isPiece_unitSquare he.symm

variable (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
include hd

/-- The first graph in a disc and the stack in the smaller disc above have the same values. -/
theorem hasValue_upper : HasValue (stackGraph G₁ G₂).toGraphData
    (fun z => (((h z).1, 3 / 4 + (h z).2 / 4) : Cylinder)) unitSquare L c ↔
      HasValue G₁.toGraphData h unitSquare L c :=
  hasValue_iff_of_near (J := (stackGraph G₁ G₂).toColouredGraph) isSurfaceAut_squeezeUp
    (isClosed_support (lowerGraph G₂)) (meetAtLegs G₁ G₂).join_agreeOutside_left
    (fun z hz => Prod.ext rfl (((max_eq_right (by linarith [(hd.mapsTo hz).2])).trans
      (by ring)).symm)) fun z hz hz' => by
        have h1 : 3 / 4 + (h z).2 / 4 ≤ 1 / 2 := (height_of_mem_lowerGraph G₂ hz').1
        linarith [(hd.mapsTo hz).1]

/-- The second graph in a disc and the stack in the smaller disc below have the same values. -/
theorem hasValue_lower : HasValue (stackGraph G₁ G₂).toGraphData
    (fun z => (((h z).1, (h z).2 / 4) : Cylinder)) unitSquare L c ↔
      HasValue G₂.toGraphData h unitSquare L c :=
  hasValue_iff_of_near (J := (stackGraph G₁ G₂).toColouredGraph) isSurfaceAut_squeezeDown
    (isClosed_support (upperGraph G₁)) (meetAtLegs G₁ G₂).join_agreeOutside_right
    (fun z hz => Prod.ext rfl (min_eq_right (by linarith [(hd.mapsTo hz).1])).symm)
    fun z hz hz' => by
      have h1 : 1 / 2 ≤ (h z).2 / 4 := (height_of_mem_upperGraph G₁ hz').1
      linarith [(hd.mapsTo hz).2]

end Value

end Published5.StringNet.StackSanity
