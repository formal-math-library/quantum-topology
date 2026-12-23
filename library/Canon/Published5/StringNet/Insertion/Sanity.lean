import Canon.Lemmas.Published5.StringNet.CollarExamples
import Canon.Lemmas.Published5.StringNet.InsertionAssoc
import Canon.Lemmas.Published5.StringNet.InsertionClass
import Canon.Lemmas.Published5.StringNet.InsertionUnit
import Canon.Lemmas.Published5.StringNet.OneStrand
import Canon.Published5.StringNet.Insertion

/-!
# Tests for the composition of graphs on surfaces with graphs on annuli

* A graph has a given boundary value when its edges cross the boundary circles at the points of this
  value, out of the surface with the objects there as colours (`mem_points_iff`).
* The lower quarter of each collar shows the graph on its annulus and the upper quarter the graph on
  the surface (`mem_lower_iff`, `mem_upper_iff`), which stays the same outside the collars
  (`mem_iff`). The vertices keep their colours (`exists_vertex_annulus`, `exists_vertex_surface`).
* On the upper half of the cylinder the composites are the stacks of graphs on the annulus
  (`exists_upperHalf`, `insertion_upperHalf`).
* The class of the composite depends only on the classes of its parts (`mk_insertion_congr`).
  Identity graphs keep the class (`mk_insertion_identity`), and two annuli may be inserted one after
  the other or at once (`mk_insertion_stack`).
-/

namespace Published5.StringNet.InsertionSanity

universe w s v u

open CategoryTheory MonoidalCategory Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

section Value

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {V : A → CircleValue C}

/-- A neighbourhood of a number in the unit interval contains a closed interval around it. -/
theorem exists_Icc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 t, P s) :
    ∃ δ > 0, Icc (t - δ) (t + δ) ⊆ Icc 0 1 ∧ ∀ s ∈ Icc (t - δ) (t + δ), P s := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((isOpen_Ioo.eventually_mem ht).and h)
  rw [Real.closedBall_eq_Icc] at h
  exact ⟨δ, hδ, fun s hs => Ioo_subset_Icc_self (h hs).1, fun s hs => (h hs).2⟩

/-- **A graph has the given boundary value**: its edges cross a boundary circle exactly at the
points of the boundary value, and the object at a point is the colour of the edge in the direction
out of the surface. -/
theorem mem_points_iff (Γ : GraphWithLegs σ c.interior (c.value V)) {a : A} {x : AddCircle (1 : ℝ)}
    {X : C} : (∃ p ∈ (V a).points, (p.1 : AddCircle (1 : ℝ)) = x ∧ p.2 = X) ↔
      ∃ e, Γ.colour e = X ∧ ∃ t ∈ Ioo (0 : ℝ) 1, Γ.edge e t = c.map a (x, 0) ∧
        ∀ᶠ s in 𝓝[<] t, Γ.edge e s ∈ c.interior := by
  have := σ.t2Space
  obtain ⟨K, hK, hKc, h₁, h₂⟩ := Γ.agree
  have hx : c.map a (x, 0) ∉ K := fun h => lt_irrefl (0 : ℝ) ((c.map_mem_interior a _).1 (hK h))
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    have hmem : (c.map a ∘ (vertical (1 / 4) (-1) p).1, p.2) ∈ c.legs V :=
      List.mem_flatMap.2 ⟨a, by simp, List.mem_map_of_mem hp⟩
    obtain ⟨i, hi, hp'⟩ := List.getElem_of_mem hmem
    have he : ∀ t, (strands (c.legs V)).edge ⟨i, hi⟩ t =
        c.map a (proj ⟨p.1, 1 / 4 + t * (-1 - 1 / 4)⟩) := fun t =>
      (congrFun (congrArg Prod.fst hp') t).trans (congrArg (c.map a) (vertical_apply _ _ _ _))
    have ht : (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have he₀ : (strands (c.legs V)).edge ⟨i, hi⟩ (1 / 5) = c.map a ((p.1 : AddCircle (1 : ℝ)), 0) :=
      (he _).trans (congrArg (c.map a) (Prod.ext rfl
        (show (1 / 4 + 1 / 5 * (-1 - 1 / 4) : ℝ) = 0 by norm_num)))
    have hc : Continuous fun t => (strands (c.legs V)).edge ⟨i, hi⟩ t := by
      simp_rw [he]
      exact (c.isSurfaceEmbedding a).continuous.comp (continuous_proj.comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))))
    obtain ⟨δ, hδ, hI, hn⟩ := exists_Icc ht (hc.continuousAt.eventually_mem
      (hKc.isClosed.isOpen_compl.mem_nhds (show _ ∉ K by rwa [he₀])))
    obtain ⟨e, ψ, hψc, hψ, hψ', hm, h⟩ := h₂.1 ⟨i, hi⟩ (1 / 5 - δ) (hI ⟨le_rfl, by linarith⟩)
      (1 / 5 + δ) (hI ⟨by linarith, le_rfl⟩) (by linarith) hn
    have m₀ : 1 / 5 - δ ∈ Icc (1 / 5 - δ) (1 / 5 + δ) := ⟨le_rfl, by linarith⟩
    have m₁ : 1 / 5 ∈ Icc (1 / 5 - δ) (1 / 5 + δ) := ⟨by linarith, by linarith⟩
    have m₂ : 1 / 5 + δ ∈ Icc (1 / 5 - δ) (1 / 5 + δ) := ⟨by linarith, le_rfl⟩
    refine ⟨e, hψc.trans (congrArg Prod.snd hp'), ψ (1 / 5), ⟨(hm m₀).1.trans_lt
      (hψ m₀ m₁ (by linarith)), (hψ m₁ m₂ (by linarith)).trans_le (hm m₂).2⟩,
        (h _ m₁).trans he₀, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (hψ m₀ m₁ (by linarith))] with s hs
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo (by linarith)
      (hψ'.mono (Icc_subset_Icc_right m₁.2)) hs
    rw [h _ ⟨hr.1.le, hr.2.le.trans m₁.2⟩, he, c.map_mem_interior]
    change 0 < 1 / 4 + r * (-1 - 1 / 4)
    linarith [hr.2]
  · rintro ⟨e, rfl, t, ht, he, -⟩
    have hc := (continuousOn_graph_edge Γ.toColouredGraph e).continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨δ, hδ, hI, hn⟩ := exists_Icc ht
      (hc.eventually_mem (hKc.isClosed.isOpen_compl.mem_nhds (show _ ∉ K by rwa [he])))
    obtain ⟨i, ψ, hψc, -, -, -, h⟩ := h₁.1 e (t - δ) (hI ⟨le_rfl, by linarith⟩)
      (t + δ) (hI ⟨by linarith, le_rfl⟩) (by linarith) hn
    obtain ⟨b, -, hp⟩ := List.mem_flatMap.1 (List.getElem_mem i.2)
    obtain ⟨p, hp, hp'⟩ := List.mem_map.1 hp
    have h' := (congrFun (congrArg Prod.fst hp') (ψ t)).trans
      ((h t ⟨by linarith, by linarith⟩).trans he)
    obtain ⟨rfl, e'⟩ := c.eq_of_map_eq h'
    rw [vertical_apply] at e'
    exact ⟨p, hp, congrArg Prod.fst e', (congrArg Prod.snd hp').trans hψc⟩

end Value

section Parts

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {V W X : A → CircleValue C}
  (Γ : GraphWithLegs σ c.interior (c.value V)) (F : ∀ a, AnnulusGraph (V a) (W a))

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- Outside the collars the points stay where they are. -/
theorem shift_squeezeUp {x : S} (hx : ∀ a y, c.map a y = x → 1 ≤ y.2) :
    c.shift squeezeUp x = x := by
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
  · exact (c.shift_map squeezeUp a y).trans (congrArg (c.map a) (Prod.ext rfl
      (max_eq_left (by linarith [hx a y rfl]))))
  · exact c.shift_of_forall _ h

/-- **On the lower quarter of a collar** the composite shows the graph on the annulus. -/
theorem mem_lower_iff {a : A} {x : AddCircle (1 : ℝ)} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    c.map a (x, y / 4) ∈ (collarInsertion Γ F).support ↔ ((x, y) : Cylinder) ∈ (F a).support := by
  have e : heightMap squeezeDown (x, y) = ((x, y / 4) : Cylinder) :=
    Prod.ext rfl (min_eq_right (by linarith [hy.1]))
  have h := (c.insertion_near_collar Γ F (a := a) (y := ((x, y / 4) : Cylinder))
    (show y / 4 < 1 / 2 by linarith [hy.2])).trans (c.collarGraph_near F a _).symm
  have h' := (heightMap squeezeDown).injective.mem_set_image (s := (F a).support) (a := (x, y))
  rw [← support_mapData, e] at h'
  exact Iff.trans ⟨h.mem_support, h.symm.mem_support⟩ ((c.map_mem_collarGraph F).trans h')

/-- **On the upper quarter of a collar** the composite shows the graph on the surface. -/
theorem mem_upper_iff {a : A} {x : AddCircle (1 : ℝ)} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    c.map a (x, 3 / 4 + y / 4) ∈ (collarInsertion Γ F).support ↔ c.map a (x, y) ∈ Γ.support := by
  have e : c.shift squeezeUp (c.map a (x, y)) = c.map a (x, 3 / 4 + y / 4) :=
    (c.shift_map squeezeUp a _).trans (congrArg (c.map a) (Prod.ext rfl
      ((max_eq_right (by linarith [hy.2])).trans (by ring))))
  have h := c.insertion_near_pushed Γ F (x := c.map a (x, 3 / 4 + y / 4)) fun b z hz => by
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq hz
    exact (show (1 / 2 : ℝ) < 3 / 4 + y / 4 by linarith [hy.1])
  have h' := (c.isSurfaceEmbedding_shift isCollarChange_squeezeUp).injective.mem_set_image
    (s := Γ.support) (a := c.map a (x, y))
  rw [← support_mapData, e] at h'
  exact Iff.trans ⟨h.mem_support, h.symm.mem_support⟩ h'

/-- **Outside the collars** the composite shows the graph on the surface. -/
theorem mem_iff {x : S} (hx : ∀ a y, c.map a y = x → 1 ≤ y.2) :
    x ∈ (collarInsertion Γ F).support ↔ x ∈ Γ.support := by
  have e := shift_squeezeUp hx
  have h := c.insertion_near_pushed Γ F (x := x) fun a y hy => by linarith [hx a y hy]
  have h' := (c.isSurfaceEmbedding_shift isCollarChange_squeezeUp).injective.mem_set_image
    (s := Γ.support) (a := x)
  rw [← support_mapData, e] at h'
  exact Iff.trans ⟨h.mem_support, h.symm.mem_support⟩ h'

/-- **The vertices of the graph on an annulus** are in the lower quarter of its collar, with their
colours. -/
theorem exists_vertex_annulus {a : A} {v : Fin (F a).numVertices}
    (hv : ((F a).vertex v).2 ∈ Ioo (0 : ℝ) 1) : ∃ w, (collarInsertion Γ F).vertex w =
      c.map a (((F a).vertex v).1, ((F a).vertex v).2 / 4) ∧
        ∃ he : (F a).ends v = (collarInsertion Γ F).ends w, (F a).vertexColour v ≫
          eqToHom (congrArg lineObj he) = (collarInsertion Γ F).vertexColour w := by
  have e : squeezeDown ((F a).vertex v).2 = ((F a).vertex v).2 / 4 :=
    min_eq_right (by linarith [hv.1])
  obtain ⟨w, hw, h⟩ := (c.insertion_near_collar Γ F (y := heightMap squeezeDown ((F a).vertex v))
    (lt_of_eq_of_lt e (by linarith [hv.2]))).exists_vertex v rfl
  exact ⟨w, hw.trans (congrArg (c.map a) (Prod.ext rfl e)), h⟩

/-- **The vertices of the graph on the surface** outside the collars stay where they are, with their
colours. -/
theorem exists_vertex_surface {v : Fin Γ.numVertices}
    (hv : ∀ a y, c.map a y = Γ.vertex v → 1 ≤ y.2) :
    ∃ w, (collarInsertion Γ F).vertex w = Γ.vertex v ∧
      ∃ he : Γ.ends v = (collarInsertion Γ F).ends w, Γ.vertexColour v ≫
        eqToHom (congrArg lineObj he) = (collarInsertion Γ F).vertexColour w :=
  (c.insertion_near_pushed Γ F fun a y hy => by linarith [hv a y hy]).exists_vertex v
    (shift_squeezeUp hv)

end Parts

section Stack

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C} (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X)

/-- A graph on the annulus is also one on the upper half of the cylinder, where its upper legs are
ordinary edges with uncoloured ends. -/
theorem exists_upperHalf : ∃ Γ : GraphWithLegs orientation upperHalf.interior
    (upperHalf.value fun _ => W), Γ.toColouredGraph = G₁.toColouredGraph := by
  obtain ⟨K, hK, hKc, ha⟩ := G₁.agree
  have e : (upperHalf.value fun _ => W).1 = W.points.map (vertical (1 / 4) (-1)) := by
    change upperHalf.legs _ = _
    simp [Collars.legs, upperHalf, vertical]
  refine ⟨⟨G₁.toColouredGraph, K ∪ {x | x.2 ∈ Icc (3 / 4 : ℝ) 2}, ?_, hKc.union
    (isCompact_annulus _ _), AgreeOutside.trans (agreeOutside_mono subset_union_left ha) ⟨?_, ?_⟩⟩,
      rfl⟩
  · rw [interior_upperHalf]
    exact union_subset (fun x hx => (hK hx).1) fun x hx => lt_of_lt_of_le (by norm_num) hx.1
  · refine strands_occursOutside fun p hp a b ha hab hb hn => ?_
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      refine (hn a ⟨le_rfl, hab⟩ (.inr ?_)).elim
      rw [vertical_apply]
      exact ⟨show (3 / 4 : ℝ) ≤ 2 + a * (3 / 4 - 2) by linarith,
        show 2 + a * (3 / 4 - 2) ≤ (2 : ℝ) by linarith⟩
    · exact ⟨p, e ▸ hp, rfl, .refl ℝ, fun _ => rfl, ha, hb, fun _ => rfl, fun _ => rfl⟩
  · rw [e]
    exact strands_occursOutside_of_subset (List.subset_append_right _ _) _

/-- **On the upper half of the cylinder** the composites are the stacks. -/
theorem insertion_upperHalf {Γ : GraphWithLegs orientation upperHalf.interior
    (upperHalf.value fun _ => W)} (h : Γ.toColouredGraph = G₁.toColouredGraph) :
    (collarInsertion Γ fun _ => G₂).AgreeOutside (stackGraph G₁ G₂).toGraphData ∅ := by
  have hs : upperHalf.shift squeezeUp = heightMap squeezeUp := funext fun x =>
    upperHalf.shift_map squeezeUp () x
  have hp : (upperHalf.pushedGraph Γ).toGraphData = (upperGraph G₁).toGraphData := by
    change mapData (upperHalf.shift squeezeUp) Γ.toGraphData = _
    rw [hs, h]
    rfl
  refine agreeOutside_of_near (collarInsertion Γ fun _ => G₂).toColouredGraph
    (stackGraph G₁ G₂).toColouredGraph
    (F := (fun p : ℝ × C => proj ⟨p.1, 1 / 2⟩) '' {p | p ∈ W.points})
    ((List.finite_toSet _).image _) ?_ ?_ fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact upperHalf.insertion_vertex_ne Γ _ (a := ()) (y := proj ⟨p.1, 1 / 2⟩) rfl
  · rintro _ ⟨p, hp, rfl⟩ ⟨v, hv⟩
    exact stackGraph_vertex_ne G₁ G₂ v (congrArg Prod.snd hv)
  · rcases lt_trichotomy x.2 (1 / 2) with h | h | h
    · exact (upperHalf.insertion_near_collar Γ _ (a := ()) h).trans
        (stackGraph_near_lower G₁ G₂ h).symm
    · refine agreeNear_of_notMem _ _ (fun hm => hx ?_) fun hm => hx ?_
      · obtain ⟨p, hp, rfl⟩ := upperHalf.exists_of_mem_insertion Γ _ (a := ()) hm h
        exact mem_image_of_mem _ hp
      · obtain ⟨p, hp, rfl⟩ := exists_of_mem_stackGraph G₁ G₂ hm h
        exact mem_image_of_mem _ hp
    · refine AgreeNear.trans ?_ (stackGraph_near_upper G₁ G₂ h).symm
      have := upperHalf.insertion_near_pushed Γ (fun _ => G₂) (x := x) fun _ y (e : y = x) => e ▸ h
      rwa [hp] at this

end Stack

section Class

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {V W X : A → CircleValue C}
  {k : Type w} [Field k] [Linear k C] [PivotalCategoryB C]

/-- **The class of the composite** depends only on the classes of its parts. -/
theorem mk_insertion_congr {Γ Γ' : GraphWithLegs σ c.interior (c.value V)}
    {F F' : ∀ a, AnnulusGraph (V a) (W a)} (hΓ : SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ')
    (hF : ∀ a, SpaceWithLegs.mk k (F a) = SpaceWithLegs.mk k (F' a)) :
    SpaceWithLegs.mk k (collarInsertion Γ F) = SpaceWithLegs.mk k (collarInsertion Γ' F') :=
  c.mk_insertion_congr hΓ hF

variable (hC : IsUnitCentral C) (Γ : GraphWithLegs σ c.interior (c.value V))
include hC

/-- **Identity graphs** on the annuli keep the class of a graph. -/
theorem mk_insertion_identity :
    SpaceWithLegs.mk k (collarInsertion Γ fun a => identityGraph (V a)) = SpaceWithLegs.mk k Γ :=
  c.mk_insertion_identity Γ hC

/-- **Two annuli** may be glued to each circle one after the other or at once. -/
theorem mk_insertion_stack (F : ∀ a, AnnulusGraph (V a) (W a))
    (F' : ∀ a, AnnulusGraph (W a) (X a)) :
    SpaceWithLegs.mk k (collarInsertion (collarInsertion Γ F) F') =
      SpaceWithLegs.mk k (collarInsertion Γ fun a => stackGraph (F a) (F' a)) :=
  c.mk_insertion_stack Γ F F' hC

end Class

end Published5.StringNet.InsertionSanity
