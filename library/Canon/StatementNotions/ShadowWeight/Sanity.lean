/-
Tests for the weights of the colourings of a shadow.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.MultiplicitySums
import Canon.Lemmas.FurtherNotions.SymbolWeight.Weight
import Canon.Lemmas.StatementNotions.ShadowCircles.SwappedSheets
import Canon.Lemmas.StatementNotions.ShadowCircles.Values
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Lemmas.StatementNotions.ShadowLinks.HopfLink
import Canon.Lemmas.StatementNotions.ShadowLinks.OneVertexContraction
import Canon.Lemmas.StatementNotions.ShadowLinks.WithoutMultiplicities
import Canon.StatementNotions.ShadowWeight
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum.Sanity

/-!
# Tests for the weights of the colourings of a shadow

Circles keep their sheets if no triangle that is moved along them comes back as another one.  The
circle of three discs does, and a line in a projective plane with a disc on it does not.  Where the
sheets are kept, the sum of the weights is the state sum.  It is computed for three discs and for
the suspended tetrahedral graph.  Coloured links enter by discs that cap their components, or as the
boundary of the polyhedron, with states that extend their colours.  This gives dimensions for the
unknot, the S-matrix for the Hopf link, and products of 6j-symbols for fundamental shadow links.
The weight does not see the orientations of the regions and, without multiplicities, is a product of
6j-symbols of numbers.
-/

namespace StatementNotions.ShadowWeightSanity

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowFrames FurtherTheory.ThreeDiscs ShadowCircles SpineModels

universe w v u

/-! ### Circle edges and their sheets -/

section Sheets

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- Circle edges that share a point are the same. -/
theorem eq_of_mem_circleEdges {K L : Set E} (hK : K ∈ circleEdges T) (hL : L ∈ circleEdges T)
    {w : E} (h : w ∈ K) (h' : w ∈ L) : K = L := by
  obtain ⟨a, -, rfl, -⟩ := hK
  obtain ⟨b, -, rfl, -⟩ := hL
  have hsym : ∀ {x y}, Relation.ReflTransGen T.IsSingularEdge x y →
      Relation.ReflTransGen T.IsSingularEdge y x := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (isSingularEdge_symm h)
  ext x
  exact ⟨fun hx => (h'.trans (hsym h)).trans hx, fun hx => (h.trans (hsym h')).trans hx⟩

/-- **Circles keep their sheets** exactly if no triangle that is moved along them, from edge to edge
and from corner to corner, comes back as another one. -/
theorem keepsSheets_iff (hT : T.faces.Finite) (F : T.GermFrame) : KeepsSheets T ↔
    ∀ w x y y', OnCircleEdge T w → T.IsSingularEdge w x → T.IsOrderedFace ![w, x, y] →
      Relation.ReflTransGen (SheetStep T) (w, x, y) (w, x, y') → y = y' := by
  classical
  refine ⟨fun h w x y y' hw hx hy => eq_of_keepsSheets h hw hx hy, fun h => ?_⟩
  have hmem : ∀ {w}, OnCircleEdge T w → singularComponent T w ∈ circleEdges T := fun {w} hw => by
    rw [circleEdges_eq]
    exact ⟨w, hw, rfl⟩
  choose n c hc using fun K : circleEdges T => exists_circle_of_mem_circleEdges hT F K.2
    fun w hw x y y' => h w x y y' (by
      obtain ⟨a, -, e, ha⟩ := K.2
      rw [e] at hw
      exact fun z hz => ha z (e ▸ hw.trans hz))
  have turn : ∀ {w x y : E}, T.IsOrderedFace ![w, x, y] → T.IsOrderedFace ![x, w, y] := fun h => by
    rw [isOrderedFace_triple] at h ⊢
    rw [Finset.insert_comm]
    exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2⟩
  let P : E → Finset E → Fin 3 → Prop := fun w t j => ∃ K i, (c K).point (i + 1) = w ∧
    T.SameCorner w t {w, (c K).point (i + 1 + 1), (c K).sheet (i + 1) j}
  let sheet : E → Finset E → Fin 3 := fun w t => if h : ∃ j, P w t j then h.choose else 0
  have hsheet : ∀ K i t j, T.SameCorner ((c K).point (i + 1)) t {(c K).point (i + 1),
      (c K).point (i + 1 + 1), (c K).sheet (i + 1) j} → sheet ((c K).point (i + 1)) t = j := by
    intro K i t j ht
    have h' : ∃ j, P ((c K).point (i + 1)) t j := ⟨j, K, i, rfl, ht⟩
    obtain ⟨L, i', e, hj⟩ := h'.choose_spec
    obtain rfl : L = K := Subtype.ext (eq_of_mem_circleEdges L.2 K.2 ((hc L).subset ⟨_, e⟩)
      ((hc K).subset ⟨_, rfl⟩))
    obtain rfl : i' = i := add_right_cancel ((c L).injective e)
    refine (dif_pos h').trans ((c L).sheet_injective (i' + 1) ?_)
    have h1 := (c L).sameCorner i' j
    have hne := (c L).injective.ne (Circle.add_two_ne i').symm
    exact (sameCorner_unique (isSingularEdge_symm ((c L).isSingularEdge i'))
      (turn ((c L).isOrderedFace i' j)) ((c L).isSingularEdge (i' + 1))
      ((c L).isSingularEdge (i' + 1)) hne hne ((c L).isOrderedFace (i' + 1) _)
      ((c L).isOrderedFace (i' + 1) _) (h1.trans ((sameCorner_symm ht).trans hj)) h1).2
  have hleft : ∀ K i j, sheet ((c K).point i)
      {(c K).point i, (c K).point (i + 1), (c K).sheet i j} = j := by
    intro K i j
    obtain ⟨i, rfl⟩ : ∃ i', i' + 1 = i := ⟨i - 1, sub_add_cancel _ _⟩
    exact hsheet K i _ j .refl
  have hright : ∀ K i j, sheet ((c K).point (i + 1))
      {(c K).point i, (c K).point (i + 1), (c K).sheet i j} = j := by
    intro K i j
    rw [Finset.insert_comm]
    exact hsheet K i _ j ((c K).sameCorner i j)
  have htri : ∀ K i t, t ∈ edgeTriangles T ((c K).point i) ((c K).point (i + 1)) ↔
      ∃ j, {(c K).point i, (c K).point (i + 1), (c K).sheet i j} = t := by
    intro K i t
    constructor
    · rintro ⟨ht, h3, hw, hx⟩
      have hne := ((c K).isSingularEdge i).1
      obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {(c K).point i, (c K).point (i + 1)}) (t := t)
        (by rw [h3, Finset.card_pair hne]; decide)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← Ne.eq_def] at hy'
      have e : {(c K).point i, (c K).point (i + 1), y} = t := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hw, hx, hy])
        (by rw [h3, Finset.card_eq_three.2 ⟨_, _, _, hne, hy'.1.symm, hy'.2.symm, rfl⟩])
      obtain ⟨j, rfl⟩ := ((c K).isOrderedFace_iff F i y).1
        (isOrderedFace_triple.2 ⟨hne, hy'.1.symm, hy'.2.symm, e ▸ ht⟩)
      exact ⟨j, e⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := isOrderedFace_triple.1 ((c K).isOrderedFace i j)
      exact ⟨h4, Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩, by simp, by simp⟩
  refine ⟨sheet, fun w hw => ⟨fun s t hst => ?_, fun x hx => ?_⟩⟩
  · have e : P w s = P w t := funext fun j => propext ⟨
      fun ⟨K, i, hi, h'⟩ => ⟨K, i, hi, (sameCorner_symm hst).trans h'⟩,
      fun ⟨K, i, hi, h'⟩ => ⟨K, i, hi, hst.trans h'⟩⟩
    simp only [sheet, e]
  · obtain ⟨K, i, hi⟩ : ∃ K i, w = (c K).point i ∧ x = (c K).point (i + 1) ∨
        w = (c K).point (i + 1) ∧ x = (c K).point i :=
      ⟨⟨_, hmem hw⟩, (c _).exists_of_isSingularEdge hx ((hc ⟨_, hmem hw⟩).symm.subset .refl)⟩
    have swap : edgeTriangles T ((c K).point (i + 1)) ((c K).point i) =
        edgeTriangles T ((c K).point i) ((c K).point (i + 1)) := by
      ext t
      exact and_congr_right fun _ => and_congr_right fun _ => and_comm
    have key : ∀ {f : Finset E → Fin 3}, (∀ j, f {(c K).point i, (c K).point (i + 1),
        (c K).sheet i j} = j) →
          Set.BijOn f (edgeTriangles T ((c K).point i) ((c K).point (i + 1))) Set.univ := by
      intro f hf
      refine ⟨fun _ _ => Set.mem_univ _, fun s hs t ht hst => ?_, fun j _ =>
        ⟨_, (htri K i _).2 ⟨j, rfl⟩, hf j⟩⟩
      obtain ⟨j, rfl⟩ := (htri K i s).1 hs
      obtain ⟨j', rfl⟩ := (htri K i t).1 ht
      rw [hf, hf] at hst
      rw [hst]
    have heq : ∀ t ∈ edgeTriangles T ((c K).point i) ((c K).point (i + 1)),
        sheet ((c K).point i) t = sheet ((c K).point (i + 1)) t := fun t ht => by
      obtain ⟨j, rfl⟩ := (htri K i t).1 ht
      rw [hleft, hright]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hi
    · exact ⟨key (hleft K i), heq⟩
    · rw [swap]
      exact ⟨key (hright K i), fun t ht => (heq t ht).symm⟩

/-- The singular edges of three discs lie on a circle edge. -/
theorem onCircleEdge_threeDiscs {w x : Fin 5 → ℝ} (h : threeDiscs.IsSingularEdge w x) :
    OnCircleEdge threeDiscs w := fun y hy => by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ circle, corner a = y := by
    induction hy with
    | refl =>
      obtain ⟨-, h | h | h, -⟩ := isSingularEdge_iff.1 h <;> exact ⟨_, by decide, h.symm⟩
    | tail _ h _ =>
      obtain ⟨-, -, h | h | h⟩ := isSingularEdge_iff.1 h <;> exact ⟨_, by decide, h.symm⟩
  exact ncard_branches ha

/-- The circle edge of three discs has the vertices of the circle. -/
theorem singularComponent_threeDiscs {a : Fin 5} (ha : a ∈ circle) :
    singularComponent threeDiscs (corner a) = corner '' circle := by
  ext x
  constructor
  · intro hx
    induction hx with
    | refl => exact ⟨a, ha, rfl⟩
    | tail _ h _ =>
      obtain ⟨-, -, h | h | h⟩ := isSingularEdge_iff.1 h <;> exact ⟨_, by simp, h.symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain rfl | hab := eq_or_ne a b
    exacts [.refl, .single (isSingularEdge_corner.2 ⟨hab, ha, hb⟩)]

/-- Three discs on a circle: the numbers of the discs number the sheets along the circle. -/
theorem keepsSheets_threeDiscs : KeepsSheets threeDiscs := by
  refine ⟨fun _ => discOf, fun w hw => ⟨fun s t h =>
    eq_of_sameCorner (fun _ _ _ _ _ _ h => h) w s t h, fun x hx => ⟨?_, fun t _ => rfl⟩⟩⟩
  obtain ⟨a, rfl⟩ : ∃ a, corner a = w := by
    obtain ⟨-, h | h | h, -⟩ := isSingularEdge_iff.1 hx <;> exact ⟨_, h.symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, corner b = x := by
    obtain ⟨-, -, h | h | h⟩ := isSingularEdge_iff.1 hx <;> exact ⟨_, h.symm⟩
  obtain ⟨hab, ha, hb⟩ := isSingularEdge_corner.1 hx
  have key := (by decide +kernel : ∀ a b : Fin 5, a ≠ b → a ∈ circle → b ∈ circle →
    (∀ u u' : Finset (Fin 5), IsCell u → u.card = 3 → a ∈ u → b ∈ u → IsCell u' → u'.card = 3 →
      a ∈ u' → b ∈ u' → (if 3 ∈ u then (1 : Fin 3) else if 4 ∈ u then 2 else 0) =
        (if 3 ∈ u' then 1 else if 4 ∈ u' then 2 else 0) → u = u') ∧
      ∀ i : Fin 3, ∃ u : Finset (Fin 5), IsCell u ∧ u.card = 3 ∧ a ∈ u ∧ b ∈ u ∧
        (if 3 ∈ u then (1 : Fin 3) else if 4 ∈ u then 2 else 0) = i) a b hab ha hb
  have disc : ∀ u : Finset (Fin 5), discOf (u.image corner) =
      if 3 ∈ u then (1 : Fin 3) else if 4 ∈ u then 2 else 0 := fun u => by
    simp [discOf, corner_injective.eq_iff]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, fun i _ => ?_⟩
  · rintro s ⟨hs, hs3, hsa, hsb⟩ t ⟨ht, ht3, hta, htb⟩ (h : discOf s = discOf t)
    obtain ⟨u, hu, rfl⟩ := mem_faces.1 hs
    obtain ⟨u', hu', rfl⟩ := mem_faces.1 ht
    rw [Finset.card_image_of_injective _ corner_injective] at hs3 ht3
    simp only [Finset.mem_image, corner_injective.eq_iff, exists_eq_right] at hsa hsb hta htb
    rw [disc, disc] at h
    rw [key.1 u u' hu hs3 hsa hsb hu' ht3 hta htb h]
  · obtain ⟨u, hu, hu3, hua, hub, h⟩ := key.2 i
    exact ⟨u.image corner, ⟨image_mem_faces.2 hu,
      by rwa [Finset.card_image_of_injective _ corner_injective], Finset.mem_image_of_mem _ hua,
      Finset.mem_image_of_mem _ hub⟩, (disc u).trans h⟩

open SuspendedTetrahedron in
/-- The suspended tetrahedral graph has no circle edges: every singular edge has an apex. -/
theorem not_onCircleEdge_suspendedGraph (w : Fin 6 → ℝ) : ¬OnCircleEdge suspendedGraph w := by
  intro h
  have hL := isListed_suspendedGraph
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := suspendedGraph.branches w) (by
    rw [h w .refl]; decide)
  obtain ⟨i, j, rfl, rfl, -⟩ := (hL.isSingularEdge_iff
    ShadowModels.card_suspensionTriangles w x).1 hx
  have h1 := h _ .refl
  have h2 := h _ (.single hx)
  rw [SuspendedTetrahedron.ncard_branches hL] at h1 h2
  have h3 := (SuspendedTetrahedron.isSingularEdge_iff hL i j).1 hx
  clear h hx
  revert i j
  decide +kernel

/-- **Where all edges are arcs,** as in cellular polyhedra, no circle permutes its sheets. -/
theorem keepsSheets_of_arcs (h : ∀ w, ¬OnCircleEdge T w) : KeepsSheets T :=
  ⟨fun _ _ => 0, fun w hw => absurd hw (h w)⟩

open SuspendedTetrahedron in
/-- The edges of the suspended tetrahedral graph are arcs. -/
theorem keepsSheets_suspendedGraph : KeepsSheets suspendedGraph :=
  keepsSheets_of_arcs not_onCircleEdge_suspendedGraph

open TetrahedralSphere in
/-- A sphere has no edges. -/
theorem keepsSheets_sphere : KeepsSheets sphere :=
  keepsSheets_of_arcs fun w hw => by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := sphere.branches w) (by
      rw [hw w .refl]; decide)
    exact not_isSingularEdge_of_discPoints_eq discPoints_sphere w x hx

open TriangleModel in
/-- The line of a projective plane with a disc on it is a circle edge. -/
theorem onCircleEdge_planeWithDisc {w x : Fin 7 →₀ ℝ} (h : planeWithDisc.IsSingularEdge w x) :
    OnCircleEdge planeWithDisc w := fun y hy => by
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ ({0, 1, 2} : Finset (Fin 7)), pt i = y := by
    have hmem := (by decide +kernel : ∀ i, ∀ j ∈ nbrs planeTriangles i,
      i ∈ ({0, 1, 2} : Finset (Fin 7)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 7)))
    induction hy with
    | refl =>
      obtain ⟨i, j, rfl, -, hj⟩ := (isSingularEdge_planeWithDisc _ _).1 h
      exact ⟨i, (hmem i j hj).1, rfl⟩
    | tail _ h ih =>
      obtain ⟨i, j, -, rfl, hj⟩ := (isSingularEdge_planeWithDisc _ _).1 h
      exact ⟨j, (hmem i j hj).2, rfl⟩
  rw [ncard_branches_pt card_planeTriangles]
  exact (by decide +kernel : ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), (nbrs planeTriangles i).card = 2)
    i hi

open TriangleModel in
/-- **A projective plane with a disc on a line** does not keep its sheets: once round the line the
two sides of the plane have changed places. -/
theorem not_keepsSheets_planeWithDisc : ¬KeepsSheets planeWithDisc := fun h => by
  have h01 : planeWithDisc.IsSingularEdge (pt 0) (pt 1) :=
    (isSingularEdge_planeWithDisc _ _).2 ⟨0, 1, rfl, rfl, by decide +kernel⟩
  refine absurd (pt_injective (eq_of_keepsSheets h (onCircleEdge_planeWithDisc h01) h01 ?_
    sheetStep_planeWithDisc)) (by decide)
  exact (isOrderedFace_planeWithDisc 0 1 3).2 (by decide +kernel)

end Sheets

/-! ### The contraction along the arcs and the dimensions of the circles -/

section Contraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ} {V : ι → C} {r : ι → k} {ε : T.RegionOrientation}
  {col : Finset E → ι}

/-- If all singular edges lie on circles, there is nothing to contract along arcs. -/
theorem arcContraction_eq_one (F : T.GermFrame)
    (h : ∀ w x, T.IsSingularEdge w x → OnCircleEdge T w) : arcContraction k hθ V r ε F col = 1 := by
  have h1 : IsEmpty {e : FirstEnds F // ¬OnCircleEdge T e.1.1} := ⟨fun e => e.2 (h _ _ e.1.2.1)⟩
  have h2 : ∀ n : Nodes T, OnCircleEdge T (nodePoint n) := fun n => by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches (nodePoint n)) (by
      rcases n with ⟨w, hw⟩ | ⟨w, hw⟩ <;> simp [nodePoint, hw])
    exact h _ _ hx
  have h3 : IsEmpty {n : Nodes T // ¬OnCircleEdge T (nodePoint n)} := ⟨fun n => n.2 (h2 _)⟩
  rw [arcContraction, finsum_unique, finprod_of_isEmpty]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] (hθ)
  (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
  (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F : T.GermFrame)

include hcol in
/-- The two germs at a vertex of valence two have spaces of the same dimension. -/
theorem finrank_germSpace_turn {w x y : E} (hw : (T.branches w).ncard = 2)
    (hx : T.IsSingularEdge w x) (hy : T.IsSingularEdge w y) :
    Module.finrank k (germSpace V ε F col w x) = Module.finrank k (germSpace V ε F col w y) := by
  have key : Module.finrank k (germSpace V ε F col w (F.pairNumbering w 0)) =
      Module.finrank k (germSpace V ε F col w (F.pairNumbering w 1)) := by
    have e := germLeg_pairNumbering ε F hcol hw
    rw [← finrank_opposite, ← e, ← e, ← e]
    rfl
  obtain ⟨i, rfl⟩ := (F.pair_spec w hw).1.symm.subset (show x ∈ T.branches w from hx)
  obtain ⟨j, rfl⟩ := (F.pair_spec w hw).1.symm.subset (show y ∈ T.branches w from hy)
  fin_cases i <;> fin_cases j <;> first | rfl | exact key | exact key.symm

include hθ h hr in
/-- The two ends of a singular edge have spaces of the same dimension. -/
theorem finrank_germSpace_swap {w x : E} (hx : T.IsSingularEdge w x) :
    Module.finrank k (germSpace V ε F col x w) = Module.finrank k (germSpace V ε F col w x) := by
  have hs := fun i => germLeg_swap ε col (isOrderedFace_side F hx i)
  rw [← finrank_opposite k V (germLeg ε col w x _), ← hs, ← hs, ← hs]
  refine finrank_listing hθ h hr (germLeg ε col x w)
    (q := ![F.side w x 2, F.side w x 1, F.side w x 0]) (F.side_spec _ _ (isSingularEdge_symm hx)).1
    (injective_revListing (F.side_spec _ _ hx).1) ?_
  rw [range_revListing]
  exact Set.Subset.antisymm
    (by rintro _ ⟨j, rfl⟩; exact side_mem_swap F F (isSingularEdge_symm hx) j)
    (by rintro _ ⟨j, rfl⟩; exact side_mem_swap F F hx j)

include hθ h hr in
/-- The space of a singular edge has the dimension of the multiplicity space of the colours of its
three triangles, in any order. -/
theorem finrank_germSpace_eq {w x : E} (hx : T.IsSingularEdge w x) {p : Fin 3 → E}
    (hp : Function.Injective p) (hp' : ∀ i, T.IsOrderedFace ![w, x, p i]) :
    Module.finrank k (germSpace V ε F col w x) = Module.finrank k (multiplicitySpace V
      (germLeg ε col w x (p 0)) (germLeg ε col w x (p 1)) (germLeg ε col w x (p 2))) := by
  have hF := F.side_spec w x hx
  refine (finrank_listing hθ h hr (germLeg ε col w x) hp hF.1 (Set.eq_of_subset_of_ncard_le
    (Set.range_subset_iff.2 fun i => (hF.2 _).1 (hp' i)) ?_)).symm
  rw [Set.ncard_range_of_injective hF.1, Set.ncard_range_of_injective hp]

include hθ h hr hcol in
/-- **The dimension of a circle edge** is that of the multiplicity space at any of its germs. -/
theorem circleDim_eq_finrank {w x : E} (hw : OnCircleEdge T w) (hx : T.IsSingularEdge w x) :
    circleDim k V ε F col (singularComponent T w) =
      Module.finrank k (germSpace V ε F col w x) := by
  have key : ∀ y ∈ singularComponent T w, ∀ z, T.IsSingularEdge y z →
      Module.finrank k (germSpace V ε F col y z) =
        Module.finrank k (germSpace V ε F col w x) := fun y hy => by
    induction hy with
    | refl => exact fun z hz => finrank_germSpace_turn hcol F (hw w .refl) hz hx
    | tail hy h' ih => exact fun z hz => (finrank_germSpace_turn hcol F (hw _ (.tail hy h')) hz
        (isSingularEdge_symm h')).trans ((finrank_germSpace_swap hθ h hr F h').trans (ih _ h'))
  have : Nonempty {e : E × E // e.1 ∈ singularComponent T w ∧ T.IsSingularEdge e.1 e.2} :=
    ⟨⟨(w, x), .refl, hx⟩⟩
  exact (iSup_congr fun e => key _ e.2.1 _ e.2.2).trans ciSup_const

/-- Without circle edges the contraction along the arcs is that along all edges. -/
theorem arcContraction_eq_contraction (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (h0 : ∀ w, ¬OnCircleEdge T w) :
    arcContraction k hθ V r ε F col = contraction k hθ V r ε F col := by
  rw [arcContraction_eq, contraction_eq, ← partFactor_univ hT hval]
  simp only [h0, not_false_eq_true, Set.ofPred_true]

open TensorCat.Pointed TensorCat.Pointed.ShadowModels in
/-- Vector spaces graded by `ℤ/2`, without signs, are a ribbon category with the trivial twist. -/
theorem isRibbon_flat : IsRibbon (autOfUnits (b := flat) fun _ => 1) :=
  (isRibbon_autOfUnits_iff _).2 ⟨(isTwist_autOfUnits_iff _).2 fun _ _ => by simp [flat],
    fun _ => rfl⟩

open TriangleModel TensorCat.Pointed.ShadowModels in
/-- **Permuted sheets.**  The line in a projective plane with a disc on it permutes its sheets.  For
the unit object with the root `-1` of its twist the contraction is `-1` there, and the dimension of
the circle is `1`. -/
theorem contraction_planeWithDisc_ne :
    contraction ℚ isRibbon_flat unitColour (fun _ => -1) planeOrientation planeFrame
        (fun _ => ()) ≠
      arcContraction ℚ isRibbon_flat unitColour (fun _ => -1) planeOrientation planeFrame
          (fun _ => ()) *
        ∏ᶠ c : {c // ∃ w, OnCircleEdge planeWithDisc w ∧ c = singularComponent planeWithDisc w},
          (circleDim ℚ unitColour planeOrientation planeFrame (fun _ => ()) c.1 : ℚ) := by
  rw [contraction_eq, vertexEdgeFactor_planeWithDisc,
    arcContraction_eq_one _ fun _ _ => onCircleEdge_planeWithDisc, finprod_eq_one_of_forall_eq_one]
  · norm_num
  rintro ⟨_, w, hw, rfl⟩
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := planeWithDisc.branches w) (by
    rw [hw w .refl]; decide)
  have : Nonempty {e : (Fin 7 →₀ ℝ) × (Fin 7 →₀ ℝ) // e.1 ∈ singularComponent planeWithDisc w ∧
      planeWithDisc.IsSingularEdge e.1 e.2} := ⟨⟨(w, x), .refl, hx⟩⟩
  rw [circleDim, iSup_congr fun e => finrank_unitColour _ _ _, ciSup_const, Nat.cast_one]

end Contraction

/-! ### Permuted sheets -/

section Permuted

open TriangleModel

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} (r : ι → k) {col : Finset (Fin 7 →₀ ℝ) → ι}

/-- A transposition of two legs for the opposite roots of the twists is the opposite one. -/
theorem relist_neg {E : Type*} [DecidableEq E] {leg : E → ι × Bool} {p q : Fin 3 → E} (h : q ≠ p)
    (h' : q = ![p 1, p 0, p 2]) (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V (fun i => -r i) leg p q f = (-1 : k) • relist k V r leg p q f := by
  have e : ∀ {x y z : ι × Bool} (f : multiplicitySpace V x y z),
      swapFirst k V (fun i => -r i) f = (-1 : k) • swapFirst k V r f := fun f => by
    rw [swapFirst, swapFirst, smul_smul, neg_mul_neg, div_neg, neg_one_mul]
  rw [relist, if_neg h, if_pos h', relist, if_neg h, if_pos h', e, recast, recast]
  split_ifs
  · rw [Linear.smul_comp]
  · rw [smul_zero]

/-- With the opposite roots of the twists the vector at one germ of the line is the opposite one,
and the others are the same. -/
theorem germVector_neg (s : EdgeStates k V planeOrientation planeFrame col) (w x : Fin 7 →₀ ℝ) :
    germVector k θ V (fun i => -r i) planeOrientation planeFrame col s w x =
      (if w = pt 0 ∧ x = pt 2 then (-1 : k) else 1) •
        germVector k θ V r planeOrientation planeFrame col s w x := by
  by_cases h : planeWithDisc.IsSingularEdge w x ∧ planeFrame.isFirst w x
  · rw [germVector, dif_pos h, germVector, dif_pos h, if_neg, one_smul]
    rintro ⟨rfl, rfl⟩
    exact absurd h.2 (by simp [planeFrame, planePair])
  by_cases h' : planeWithDisc.IsSingularEdge x w ∧ planeFrame.isFirst x w
  · rw [germVector, dif_neg h, dif_pos h', germVector, dif_neg h, dif_pos h']
    obtain ⟨i, j, rfl, rfl, hij⟩ := (isSingularEdge_planeWithDisc x w).1 h'.1
    obtain rfl : j = planePair i 0 := by simpa [planeFrame] using h'.2
    have hside : ∀ i j, planeFrame.side (pt i) (pt j) = pt ∘ planeSide i j := fun i j => by
      ext l : 1
      simp [planeFrame]
    by_cases hi : i = 2
    · subst hi
      rw [if_pos ⟨rfl, rfl⟩]
      refine relist_neg r ?_ ?_ _
      · rw [hside, hside]
        intro e
        have := congrFun e 0
        simp [planePair, planeSide, pt_injective.eq_iff] at this
      · rw [hside, hside]
        ext l : 1
        fin_cases l <;> rfl
    · rw [if_neg fun e => hi (pt_injective e.2), one_smul]
      have hq : planeFrame.side (pt (planePair i 0)) (pt i) =
          ![planeFrame.side (pt i) (pt (planePair i 0)) 2,
            planeFrame.side (pt i) (pt (planePair i 0)) 1,
            planeFrame.side (pt i) (pt (planePair i 0)) 0] := by
        rw [hside, hside]
        have key : ∀ i, planePair i 0 ∈ nbrs planeTriangles i → i ≠ 2 →
            planeSide (planePair i 0) i = ![planeSide i (planePair i 0) 2,
              planeSide i (planePair i 0) 1, planeSide i (planePair i 0) 0] := by
          decide +kernel
        rw [key i hij hi]
        ext l : 1
        fin_cases l <;> rfl
      rw [relist, if_pos hq, relist, if_pos hq]
  · rw [germVector, dif_neg h, dif_neg h', germVector, dif_neg h, dif_neg h', smul_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- **With the opposite roots of the twists** the contraction round the line is the opposite one. -/
theorem vertexEdgeFactor_neg :
    vertexEdgeFactor k θ V (fun i => -r i) planeOrientation planeFrame col =
      -vertexEdgeFactor k θ V r planeOrientation planeFrame col := by
  have := finite_nodes (T := planeWithDisc) (finite_faces planeTriangles)
  have h2 : Finite {w // (planeWithDisc.branches w).ncard = 2} :=
    .of_injective (Sum.inl : _ → Nodes planeWithDisc) Sum.inl_injective
  have h4 : IsEmpty {w // (planeWithDisc.branches w).ncard = 4} := ⟨fun ⟨w, h⟩ => by
    obtain ⟨i, rfl⟩ := exists_pt_of_branches card_planeTriangles (ne_of_eq_of_ne h four_ne_zero)
    rw [ncard_branches_pt card_planeTriangles] at h
    revert i
    decide +kernel⟩
  have h0 : (planeWithDisc.branches (pt 0)).ncard = 2 := by
    rw [ncard_branches_pt card_planeTriangles]
    decide +kernel
  have hp : ∀ s (w : {w // (planeWithDisc.branches w).ncard = 2}),
      pairValue k θ V (fun i => -r i) planeOrientation planeFrame col s w =
        (if w.1 = pt 0 then -1 else 1) * pairValue k θ V r planeOrientation planeFrame col s w := by
    rintro s ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := exists_pt_of_branches card_planeTriangles (ne_of_eq_of_ne hw two_ne_zero)
    have e : ∀ l, planeFrame.pairNumbering (pt i) l = pt (planePair i l) := fun l => by
      simp [planeFrame]
    have h1 : i = 0 → planePair i 0 = 1 ∧ planePair i 1 = 2 := by
      rintro rfl
      exact ⟨rfl, rfl⟩
    have hc : ∀ (c : k) {x y z x' y' z' : ι × Bool} (f : multiplicitySpace V x y z),
        recast V (c • f) = c • (recast V f : multiplicitySpace V x' y' z') :=
      fun c _ _ _ _ _ _ f => (isLinearMap_recast (k := k) (V := V)).map_smul c f
    simp only [pairValue, germVector_neg, e, pt_injective.eq_iff, hc]
    rw [if_neg (fun h => absurd ((h1 h.1).1.symm.trans h.2) (by decide)), one_smul,
      Shadow.multiplicityPairing_eq_pairForm, Shadow.multiplicityPairing_eq_pairForm, map_smul,
      smul_eq_mul]
    congr 1
    exact if_congr (and_iff_left_of_imp fun h => (h1 h).2) rfl rfl
  have e4 : ∀ f : {w // (planeWithDisc.branches w).ncard = 4} → k, ∏ᶠ w, f w = 1 :=
    fun f => finprod_of_isEmpty f
  simp only [vertexEdgeFactor, ← finsum_neg_distrib, e4, mul_one]
  refine finsum_congr fun s => ?_
  rw [finprod_congr (hp s), finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
    finprod_eq_single _ ⟨pt 0, h0⟩ fun w hw => if_neg fun e => hw (Subtype.ext e), if_pos rfl,
    neg_one_mul]

/-- **No dimension for all roots.**  In a modular category the contraction round the line changes
its sign with the roots of the twists.  So no number other than `0`, such as the dimension of the
circle edge, is the contraction for both of them. -/
theorem contraction_planeWithDisc_ne_or (hC : IsModular k θ) (h2 : (2 : k) ≠ 0)
    (r : SimpleClass C → k) (col : Finset (Fin 7 →₀ ℝ) → SimpleClass C) {d : k} (hd : d ≠ 0) :
    contraction k hC.1.2 SimpleClass.out r planeOrientation planeFrame col ≠ d ∨
      contraction k hC.1.2 SimpleClass.out (fun a => -r a) planeOrientation planeFrame col ≠ d := by
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  rw [contraction_eq, contraction_eq, vertexEdgeFactor_neg]
  by_contra! h
  exact mul_ne_zero h2 hd (by linear_combination -h.1 - h.2)

end Permuted

/-! ### Weights -/

section Weights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  {r : SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)

include hS in
/-- **The weight of a colouring is its summand in the state sum** of a closed simple polyhedron in
which no circle permutes its sheets. -/
theorem shadowWeight_eq_mul_contraction [IsFusion k C] (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (ε : T.RegionOrientation) (F : T.GermFrame)
    (g : Regions T.space → ℤ) (φ : Regions T.space → SimpleClass C) (hs : KeepsSheets T) :
    shadowWeight hC r ε F g φ =
      (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        contraction k hC.1.2 SimpleClass.out r ε F (faceColour φ (SimpleClass.unit k C)) :=
  shadowWeight_eq_of_valence hC hS hr hr' hT (fun _ _ => SimpleComplex.ncard_branches hT hX) ε F g φ
    (fun _ _ _ => (colours_faceColour φ _).eq_of_sameCorner hT hX) hs

include hS in
/-- **The sum of the weights is the state sum** of a closed simple polyhedron in which no circle
permutes its sheets. -/
theorem finsum_shadowWeight (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ) (hs : KeepsSheets T) :
    ∑ᶠ φ, shadowWeight hC r ε F g φ = shadowStateSum hC r ε F g :=
  (shadowStateSum_eq_finsum_shadowWeight hT hX hC hS hr hr' ε g F hs).symm

include hS in
/-- **The orientations of the regions do not matter** for the sum of the weights, in which reversed
regions have the dual colours. -/
theorem finsum_shadowWeight_eq_of_orientations (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (ε ε' : T.RegionOrientation) (F F' : T.GermFrame)
    (g : Regions T.space → ℤ) (hs : KeepsSheets T) :
    ∑ᶠ φ, shadowWeight hC r ε F g φ = ∑ᶠ φ, shadowWeight hC r ε' F' g φ := by
  have := hC.1.1
  rw [finsum_shadowWeight hC hS hr hr' hT hX ε F g hs,
    finsum_shadowWeight hC hS hr hr' hT hX ε' F' g hs]
  exact ShadowSanity.shadowStateSum_eq_of_frames hT hX hC hS hr hr' ε ε' F F' g

include hS in
/-- **The frame does not matter** for the weight of a colouring. -/
theorem shadowWeight_eq_of_frame (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (F F' : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → SimpleClass C) (hs : KeepsSheets T) :
    shadowWeight hC r ε F' g φ = shadowWeight hC r ε F g φ :=
  shadowWeight_eq_of_frames hT hX hC hS hr hr' ε g F F' φ hs

include hS in
/-- **The orientations of the regions do not matter** for the weight of a colouring, in which the
regions that are turned round get the dual colours. -/
theorem shadowWeight_eq_of_orientations (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (ε ε' : T.RegionOrientation) (F F' : T.GermFrame)
    (g : Regions T.space → ℤ) {φ φ' : Regions T.space → SimpleClass C} (hs : KeepsSheets T)
    (hφ : haveI := hC.1.1; ∀ Y, φ' Y =
      bif SimpleComplex.regionAgree ε ε' Y then φ Y else SimpleClass.dual k (φ Y)) :
    shadowWeight hC r ε' F' g φ' = shadowWeight hC r ε F g φ :=
  ShadowCircles.shadowWeight_eq_of_orientations hT hX hC hS hr hr' ε g F ε' F' hs hφ

include hS in
/-- **The weight by 6j-symbols.**  In a multiplicity-free modular category the weight of a colouring
is the product of the scalar 6j-symbols of the true vertices, for normalised vectors at the edges,
and of the powers of the dimensions and twists of the colours of the regions. -/
theorem shadowWeight_eq_iff_isSymbolWeight (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (ε : T.RegionOrientation) (F : T.GermFrame)
    (g : Regions T.space → ℤ) (φ : Regions T.space → SimpleClass C) (hs : KeepsSheets T)
    (hm : FurtherNotions.IsMultiplicityFree k C) (z : k) :
    shadowWeight hC r ε F g φ = z ↔ FurtherNotions.IsSymbolWeight hC r ε F g φ z :=
  eq_comm.trans (FurtherNotions.SymbolWeight.isSymbolWeight_iff hC hS hr hr' ε F g φ hs hm hT hX z).symm

open TetrahedralSphere in
/-- A sphere of gleam `n / 2` with the colour `a` has the weight `dim a ^ 2 * r a ^ n`. -/
theorem shadowWeight_sphere (ε : sphere.RegionOrientation) (F : sphere.GermFrame) (n : ℤ)
    (a : SimpleClass C) :
    shadowWeight hC r ε F (fun _ => n) (fun _ => a) (_hs := keepsSheets_sphere) =
      ribbonScalarDim k θ a.out ^ 2 * r a ^ n := by
  have h := not_isSingularEdge_of_discPoints_eq discPoints_sphere
  have : IsEmpty {c // ∃ w, OnCircleEdge sphere w ∧ c = singularComponent sphere w} :=
    ⟨fun ⟨_, w, hw, _⟩ => by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := sphere.branches w) (by
        rw [hw w .refl]; decide)
      exact h w x hx⟩
  let u := uniqueRegion discPoints_sphere isPreconnected_sphere sphereRegion
  simp only [shadowWeight, arcContraction_eq_one F fun w x hx => absurd hx (h w x),
    finprod_of_isEmpty, finprod_unique, mul_one]
  rw [coe_region_eq_space discPoints_sphere isPreconnected_sphere, ShadowSanity.regionEuler_space,
    show sphere.eulerChar = 2 by
      rw [eulerChar, finsum_faces_sphere fun m => (-1 : ℤ) ^ (m + 1)]; norm_num, zpow_ofNat]

/-- The points of the three discs have two or no singular edges. -/
theorem ncard_branches_threeDiscs (w x : Fin 5 → ℝ) (h : threeDiscs.IsSingularEdge w x) :
    (threeDiscs.branches w).ncard = 2 ∨ (threeDiscs.branches w).ncard = 4 :=
  .inl (onCircleEdge_threeDiscs h w .refl)

/-- The triangles of one disc have one colour. -/
theorem faceColour_eq_of_discOf {ι : Type*} (φ : Regions threeDiscs.space → ι) (a : ι)
    (s : Finset (Fin 5 → ℝ)) (hs : s ∈ threeDiscs.faces) (t : Finset (Fin 5 → ℝ))
    (ht : t ∈ threeDiscs.faces) (hs3 : s.card = 3) (ht3 : t.card = 3) (h : discOf s = discOf t) :
    faceColour φ a s = faceColour φ a t := by
  rw [ShadowSanity.faceColour_threeDiscs φ a hs hs3, ShadowSanity.faceColour_threeDiscs φ a ht ht3,
    h]

/-- Whether the disc `i` of the three discs induces the direction from `corner 0` to `corner 1` on
the circle. -/
def inducesCircle (ε : threeDiscs.RegionOrientation) (i : Fin 3) : Bool :=
  ε.toFun ![corner 0, corner 1, corner (![2, 3, 4] i)] = 1

include hS in
/-- **Three discs on a circle** with the colours `φ i` and the gleams `g i / 2`.  The circle counts
by the dimension of the multiplicity space of the three colours, with the dual of a colour if its
disc induces the opposite orientation on the circle. -/
theorem shadowWeight_threeDiscs (ε : threeDiscs.RegionOrientation) (F : threeDiscs.GermFrame)
    (g : Fin 3 → ℤ) (φ : Fin 3 → SimpleClass C) :
    shadowWeight hC r ε F (g ∘ regionsEquiv) (φ ∘ regionsEquiv) (_hs := keepsSheets_threeDiscs) =
      (∏ i, ribbonScalarDim k θ (φ i).out * r (φ i) ^ g i) *
        Module.finrank k (multiplicitySpace SimpleClass.out (φ 0, inducesCircle ε 0)
          (φ 1, inducesCircle ε 1) (φ 2, inducesCircle ε 2)) := by
  have := hC.1.1
  have hcol := faceColour_eq_of_discOf (φ ∘ regionsEquiv) (SimpleClass.unit k C)
  rw [shadowWeight_eq_of_valence hC hS hr hr' finite_faces ncard_branches_threeDiscs ε F _ _
    (eq_of_sameCorner hcol) keepsSheets_threeDiscs, contraction_eq]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  have hleg : ∀ i, germLeg ε (faceColour (φ ∘ regionsEquiv) (SimpleClass.unit k C)) (corner 0)
      (corner 1) (corner (![2, 3, 4] i)) = (φ i, inducesCircle ε i) := fun i => by
    have ht : ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)).image corner =
        {corner 0, corner 1, corner (![2, 3, 4] i)} := by simp [Finset.image_insert]
    have hd := (by decide +kernel : ∀ i : Fin 3, IsCell {0, 1, ![2, 3, 4] i} ∧
      ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)).card = 3 ∧
      (if 3 ∈ ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)) then 1 else
        if 4 ∈ ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)) then 2 else 0) = i) i
    rw [germLeg, ← ht, ShadowSanity.faceColour_threeDiscs _ _ (image_mem_faces.2 hd.1)
      (by rw [Finset.card_image_of_injective _ corner_injective, hd.2.1]), discOf]
    simp only [Finset.mem_image, corner_injective.eq_iff, exists_eq_right, hd.2.2,
      Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  have h0 := hleg 0
  have h1 := hleg 1
  have h2 := hleg 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [vertexEdgeFactor_eq_finrank hC.1.2 (fun a => (h a).1) (fun a => (h a).2) hcol, h0, h1, h2,
    ← finprod_eq_prod_of_fintype]
  congr 1
  exact finprod_eq_of_bijective _ regionsEquiv.bijective fun Y => by
    rw [ShadowSanity.regionEuler_threeDiscs, zpow_one]; rfl

include hS in
/-- Three discs on a circle of gleams `0`: the sum of the weights is the square of `∑ dim²`. -/
theorem finsum_shadowWeight_threeDiscs (ε : threeDiscs.RegionOrientation)
    (F : threeDiscs.GermFrame) :
    ∑ᶠ φ, shadowWeight hC r ε F (fun _ => 0) φ (_hs := keepsSheets_threeDiscs) =
      premodularDim k θ ^ 2 := by
  have := hC.1.1
  exact (finsum_congr fun φ => shadowWeight_eq_of_valence hC hS hr hr' finite_faces
    ncard_branches_threeDiscs ε F _ _ (eq_of_sameCorner (faceColour_eq_of_discOf φ _))
    keepsSheets_threeDiscs).trans <| (shadowStateSum_of_boundary hC hr hr' ε F _ _
      ShadowSanity.space_boundary_threeDiscs).symm.trans
        (ShadowSanity.shadowStateSum_threeDiscs_zero hC hr hr' ε F hS)

open SuspendedTetrahedron in
include hS in
/-- The suspended tetrahedral graph, with two true vertices and no circles: for gleams `0` the sum
of the weights is the cube of `∑ dim²`. -/
theorem finsum_shadowWeight_suspendedGraph (ε : suspendedGraph.RegionOrientation)
    (F : suspendedGraph.GermFrame) :
    ∑ᶠ φ, shadowWeight hC r ε F (fun _ => 0) φ (_hs := keepsSheets_suspendedGraph) =
      premodularDim k θ ^ 3 := by
  rw [finsum_shadowWeight hC hS hr hr' (finite_faces_realise _)
    isClosedPLSimplePolyhedron_suspendedGraph ε F _ keepsSheets_suspendedGraph]
  exact ShadowSanity.shadowStateSum_suspendedGraph hC hS hr hr' ε F

/-! ### Coloured links

A shadow that ends at a link is closed by discs that cap the components of the link.  The region
that a cap completes has the colour of the component, and the cap multiplies the weight by the
dimension of this colour. -/

/-- **The Hopf link** with the colours `b` and `c` and the framings `m` and `n`.  A disc of gleam
`1` with two annuli on its boundary circle ends at this link, and two caps close it.  The sum over
the colour of the disc is the entry of the S-matrix, with the twists of the framings and the
dimensions of the caps.  The orientations tell whether the entry is that of `c` or of its dual. -/
theorem finsum_shadowWeight_hopfLink [IsAlgClosed k] (ε : threeDiscs.RegionOrientation)
    (F : threeDiscs.GermFrame) (m n : ℤ) (b c : SimpleClass C) :
    haveI := hC.1.1
    ∑ᶠ a, shadowWeight hC r ε F (![2, 2 * (m - 1), 2 * (n - 1)] ∘ regionsEquiv)
      (![a, b, c] ∘ regionsEquiv) (_hs := keepsSheets_threeDiscs) =
        ribbonScalarDim k θ b.out * ribbonScalarDim k θ c.out *
          (twistScalar k θ b.out ^ m * twistScalar k θ c.out ^ n * sMatrix k θ b
            (if inducesCircle ε 1 = inducesCircle ε 2 then c else SimpleClass.dual k c)) := by
  have := hC.1.1
  have := hC.2.1
  have := Fintype.ofFinite (SimpleClass C)
  have hz : ∀ a (m : ℤ), r a ^ (2 * (m - 1)) * twistScalar k θ a.out = twistScalar k θ a.out ^ m :=
    fun a m => by
      have h0 := twistScalar_out_ne_zero k θ a
      rw [zpow_mul, zpow_ofNat, hr, zpow_sub_one₀ h0, inv_mul_cancel_right₀ h0]
  choose f hf using ShadowSanity.exists_equiv_legObj hC.1.2 hr' (Equiv.refl _)
    fun a => ⟨rfl, ⟨Iso.refl a.out⟩⟩
  obtain ⟨s, hs, hw⟩ : ∃ s, inducesCircle ε = s ∧
      ∀ a, shadowWeight hC r ε F (![2, 2 * (m - 1), 2 * (n - 1)] ∘ regionsEquiv)
        (![a, b, c] ∘ regionsEquiv) (_hs := keepsSheets_threeDiscs) =
          (∏ i, ribbonScalarDim k θ (![a, b, c] i).out *
            r (![a, b, c] i) ^ (![2, 2 * (m - 1), 2 * (n - 1)] : Fin 3 → ℤ) i) *
              Module.finrank k (multiplicitySpace SimpleClass.out (a, s 0) (b, s 1) (c, s 2)) :=
    ⟨_, rfl, fun a => shadowWeight_threeDiscs hC
      (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) hr hr' ε F _ _⟩
  have hS : sMatrix k θ (f (s 1) b) (f (s 2) c) =
      sMatrix k θ b (if s 1 = s 2 then c else SimpleClass.dual k c) := by
    have h2 := hC.1.2.sMatrix_dual_dual k
    have hf₁ : ∀ a, f true a = a := fun a =>
      (SimpleClass.eq_of_nonempty_out_iso (hf true a).1.2).symm
    have hf₀ : ∀ a, f false a = SimpleClass.dual k a := fun a => by
      obtain ⟨x⟩ := (hf false a).1.2
      obtain ⟨y⟩ := SimpleClass.nonempty_dual_out_iso k a ((a.out)ᘁ : C)
      exact (SimpleClass.eq_of_nonempty_out_iso ⟨y ≪≫ x⟩).symm
    cases s 1 <;> cases s 2 <;> simp [hf₀, hf₁, h2]
    rw [← h2 b, SimpleClass.dual_involutive k c]
  rw [hs]
  have h := congrArg (ribbonScalarDim k θ b.out * r b ^ (2 * (m - 1)) *
    (ribbonScalarDim k θ c.out * r c ^ (2 * (n - 1))) * ·)
      (finsum_twistScalar_mul_finrank hC (f (s 1) b) (f (s 2) c))
  simp only [hS, finsum_eq_sum_of_fintype, Finset.mul_sum, ← hr, (hf _ _).1.1] at h
  rw [← (f (s 0)).sum_comp] at h
  rw [finsum_eq_sum_of_fintype, ← hz b, ← hz c, ← hr, ← hr]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans (by ring))
  rw [hw, (Linear.homCongr k (Iso.refl _) ((hf _ _).1.2.some ⊗ᵢ ((hf _ _).1.2.some ⊗ᵢ
    (hf _ _).1.2.some))).finrank_eq, Fin.prod_univ_three, (hf _ _).2, (hf _ _).1.1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_ofNat]
  ring

open SuspendedTetrahedron in
include hS in
/-- **A fundamental shadow link.**  A neighbourhood of two true vertices that four edges join ends
at a link with six components, and the caps close it to the suspended tetrahedral graph.  The
colours `φ i` admit one vector up to scalars at each edge, and `f e` at one vertex pairs to `1` with
`f' e` at the other.  The weight is the product of the 6j-symbols at the two vertices, with the
twists of the gleams and the dimensions of the caps. -/
theorem shadowWeight_suspendedGraph (F : suspendedGraph.GermFrame) (g : Fin 6 → ℤ)
    (φ : Fin 6 → SimpleClass C) {f : ∀ e, edgeSpace SimpleClass.out φ e}
    {f' : ∀ e, oppositeSpace SimpleClass.out φ e}
    (hf : ∀ e, Module.finrank k (edgeSpace SimpleClass.out φ e) ≤ 1 ∧
      multiplicityPairing k θ SimpleClass.out (f e) (f' e) = 1) :
    shadowWeight hC r (regionOrientation isListed_suspendedGraph) F (g ∘ regionsEquiv)
      (φ ∘ regionsEquiv) (_hs := keepsSheets_suspendedGraph) =
        (∏ i, ribbonScalarDim k θ (φ i).out * r (φ i) ^ g i) *
          symbolProduct k θ SimpleClass.out f f' := by
  have := hC.1.1
  have := hC.2.1
  obtain ⟨col, hcol, h'⟩ :=
    exists_shadowWeight_suspendedGraph_eq hC hS hr hr' F g φ keepsSheets_suspendedGraph
  rw [h']
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  rw [vertexEdgeFactor_eq_symbolProduct hC.1.2 (fun a => (h a).1) (fun a => (h a).2)
    isListed_suspendedGraph hcol hf]

open SuspendedTetrahedron in
include hS in
/-- The weight is `0` if the three colours at one of the four edges are not admissible. -/
theorem shadowWeight_suspendedGraph_eq_zero (F : suspendedGraph.GermFrame) (g : Fin 6 → ℤ)
    (φ : Fin 6 → SimpleClass C) {e : Fin 4} (he : Subsingleton (edgeSpace SimpleClass.out φ e)) :
    shadowWeight hC r (regionOrientation isListed_suspendedGraph) F (g ∘ regionsEquiv)
      (φ ∘ regionsEquiv) (_hs := keepsSheets_suspendedGraph) = 0 := by
  have := hC.1.1
  have := hC.2.1
  obtain ⟨col, hcol, h'⟩ :=
    exists_shadowWeight_suspendedGraph_eq hC hS hr hr' F g φ keepsSheets_suspendedGraph
  rw [h']
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  rw [vertexEdgeFactor_eq_zero hC.1.2 (fun a => (h a).1) (fun a => (h a).2) isListed_suspendedGraph
    hcol he, mul_zero]

end Weights

/-! ### Shadows that end at a coloured link

The formula for the weight also holds for a shadow whose boundary is a link `L` with coloured
components.  Its states are the colourings of the regions that extend the colours of `L`. -/

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

variable (T) (k) in
/-- **The states of a coloured link.**  The link is the boundary of `T`, formed by the edges in one
triangle, and `b` gives the colours of its points.  A state is a colouring of the regions that
extends them: the triangle at each edge of the link has the colour of the edge. -/
def linkStates [IsFusion k C] (b : E → SimpleClass C) : Set (Regions T.space → SimpleClass C) :=
  {φ | ∀ w x t, w ≠ x → edgeTriangles T w x = {t} → faceColour φ (SimpleClass.unit k C) t = b w}

open TriangleModel ShadowLinks in
omit [BraidedCategory C] [RightRigidCategory C] in
/-- The states of a coloured link with a table of regions and with the vertices `B r` on the
boundary of each region. -/
theorem mem_linkStates_iff [IsFusion k C] {n : ℕ} {κ : Type*} {Δ : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → κ} {L : κ → List (Finset (Fin n))} (h : IsRegionTable Δ c L)
    {B : κ → Finset (Fin n)} (hB : ∀ r i, i ∈ B r ↔ ∃ t ∈ Δ, (c t = r ∧ i ∈ t) ∧
      ∃ j ∈ t, i ≠ j ∧ Δ.filter (fun s => i ∈ s ∧ j ∈ s) = {t})
    {b : (Fin n → ℝ) → SimpleClass C} {φ : κ → SimpleClass C} :
    φ ∘ h.regionsEquiv ∈ linkStates (listed Δ) k b ↔ ∀ r, ∀ i ∈ B r, φ r = b (corner i) := by
  have hcol := fun t ht => h.faceColour_eq φ (SimpleClass.unit k C) (t := t) ht
  constructor
  · rintro hφ r i hi
    obtain ⟨t, ht, ⟨rfl, -⟩, j, -, hij, e⟩ := (hB r i).1 hi
    rw [← hcol t ht]
    refine hφ _ (corner j) _ (corner_injective.ne hij) (Set.ext fun s => ?_)
    rw [mem_edgeTriangles_iff h.card_eq, e]
    simp [eq_comm]
  · rintro hφ w x t hwx e
    obtain ⟨ht', h3, hw, hx⟩ : t ∈ edgeTriangles (listed Δ) w x := e ▸ rfl
    obtain ⟨t, ht, rfl⟩ := (isListed_listed Δ).exists_image_eq h.card_eq ht' h3
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    refine (hcol t ht).trans (hφ _ i ((hB _ i).2 ⟨t, ht, ⟨rfl, hi⟩, j, hj, fun h => hwx (h ▸ rfl),
      Finset.ext fun s => ?_⟩))
    have := Set.ext_iff.1 e (s.image corner)
    rw [mem_edgeTriangles_iff h.card_eq] at this
    simpa [(Finset.image_injective corner_injective).eq_iff] using this

open TriangleModel ShadowLinks in
omit [BraidedCategory C] [RightRigidCategory C] in
/-- If each region is at the link, there is one state. -/
theorem linkStates_eq_singleton [IsFusion k C] {n : ℕ} {κ : Type*} {Δ : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → κ} {L : κ → List (Finset (Fin n))} (h : IsRegionTable Δ c L)
    {B : κ → Finset (Fin n)} (hB : ∀ r i, i ∈ B r ↔ ∃ t ∈ Δ, (c t = r ∧ i ∈ t) ∧
      ∃ j ∈ t, i ≠ j ∧ Δ.filter (fun s => i ∈ s ∧ j ∈ s) = {t}) (hne : ∀ r, (B r).Nonempty)
    {b : (Fin n → ℝ) → SimpleClass C} {x : κ → SimpleClass C}
    (hb : ∀ r, ∀ i ∈ B r, b (corner i) = x r) :
    linkStates (listed Δ) k b = {x ∘ h.regionsEquiv} := by
  ext φ
  obtain ⟨φ, rfl⟩ : ∃ ψ, ψ ∘ h.regionsEquiv = φ := ⟨φ ∘ h.regionsEquiv.symm, by ext; simp⟩
  rw [mem_linkStates_iff h hB]
  refine ⟨fun hφ => congrArg (· ∘ _) (funext fun r => ?_), fun hφ r i hi => ?_⟩
  · obtain ⟨i, hi⟩ := hne r
    exact (hφ r i hi).trans (hb r i hi)
  · rw [h.regionsEquiv.surjective.injective_comp_right hφ, hb r i hi]

variable (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  {r : SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)

/-- The simple objects are simple over the field, and `r` gives square roots of the twists, the same
for dual objects. -/
structure IsTwistRoot (hC : IsModular k θ) (r : SimpleClass C → k) : Prop where
  isSimpleObject : ∀ X : C, Simple X → IsSimpleObject k X
  sq : ∀ a, r a ^ 2 = twistScalar k θ a.out
  dual : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a

open ShadowLinks in
/-- A triangle.  Its boundary is an unknot. -/
noncomputable abbrev triangle : SimplicialComplex ℝ (Fin 4 → ℝ) :=
  listed {{0, 1, 2}}

open ShadowLinks in
/-- A triangle has one region. -/
theorem isRegionTable_triangle : IsRegionTable {({0, 1, 2} : Finset (Fin 4))} (fun _ => ())
    fun _ => [{0, 1, 2}] := by
  constructor <;> decide

open ShadowLinks in
/-- A triangle has no singular edges. -/
theorem not_isSingularEdge_triangle (w y : Fin 4 → ℝ) : ¬triangle.IsSingularEdge w y := fun h => by
  obtain ⟨i, j, -, -, h⟩ :=
    ((isListed_listed _).isSingularEdge_iff isRegionTable_triangle.card_eq w y).1 h
  revert i j
  decide

/-- A triangle has no circle edges. -/
theorem not_onCircleEdge_triangle (w : Fin 4 → ℝ) : ¬OnCircleEdge triangle w := fun hw => by
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := triangle.branches w) (by
    rw [hw w .refl]; decide)
  exact not_isSingularEdge_triangle w y hy

/-- **The unknot** with the colour `x`.  For the gleam `n / 2` its only state has the weight
`dim x * v ^ (n / 2)`, with `v` the twist of `x`. -/
theorem finsum_shadowWeight_unknot [IsFusion k C] (ε : triangle.RegionOrientation)
    (F : triangle.GermFrame) (n : ℤ) (x : SimpleClass C) :
    ∑ᶠ φ ∈ linkStates triangle k fun _ => x, shadowWeight hC r ε F (fun _ => n) φ
        (_hs := keepsSheets_of_arcs not_onCircleEdge_triangle) =
      ribbonScalarDim k θ x.out * r x ^ n := by
  have hT := isRegionTable_triangle
  have : IsEmpty {c // ∃ w, OnCircleEdge triangle w ∧ c = singularComponent triangle w} :=
    ⟨fun ⟨_, w, hw, _⟩ => not_onCircleEdge_triangle w hw⟩
  have hχ : ∀ Y : Regions triangle.space, regionEuler triangle Y.1 = 1 := fun Y => by
    have h : 2 * regionEuler triangle Y.1 = _ := hT.two_mul_regionEuler Y
    rw [(by decide : ∀ r, (∑ t ∈ ({{0, 1, 2}} : Finset (Finset (Fin 4))) with () = r,
      (2 - ((t.powersetCard 2).filter fun u => ShadowLinks.degree {{0, 1, 2}} u = 2).card : ℤ)) =
        2)] at h
    omega
  let u := hT.regionsEquiv.unique
  rw [linkStates_eq_singleton hT (B := fun _ => {0, 1, 2}) (by decide) (by decide)
    (x := fun _ => x) fun _ _ _ => rfl, finsum_mem_singleton]
  simp only [shadowWeight, arcContraction_eq_one F fun w y h =>
    absurd h (not_isSingularEdge_triangle w y), hχ, zpow_one, finprod_of_isEmpty, finprod_unique,
    mul_one, Function.comp_apply]

/-- **One circle edge.**  If the singular edges form one circle that keeps its sheets, the weight is
that of the regions times the dimension of the multiplicity space at any edge of the circle. -/
theorem shadowWeight_of_circle [IsFusion k C] (h : IsTwistRoot hC r) (hs : KeepsSheets T) {w x : E}
    (hx : T.IsSingularEdge w x) (hw : OnCircleEdge T w)
    (hc : ∀ y z, T.IsSingularEdge y z → y ∈ singularComponent T w)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    {φ : Regions T.space → SimpleClass C} (hcol : ∀ u s t, T.SameCorner u s t →
      faceColour φ (SimpleClass.unit k C) s = faceColour φ (SimpleClass.unit k C) t) :
    shadowWeight hC r ε F g φ (_hr := h.sq) (_hr' := h.dual) =
      (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) * Module.finrank k
        (germSpace SimpleClass.out ε F (faceColour φ (SimpleClass.unit k C)) w x) := by
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h' := twist_eq_and_root_ne_zero h.isSimpleObject h.sq
  have ho : ∀ y, y ∈ singularComponent T w → OnCircleEdge T y := fun y hy z hz => hw z (hy.trans hz)
  have e : ∀ c : {c // ∃ w, OnCircleEdge T w ∧ c = singularComponent T w},
      c = ⟨_, w, hw, rfl⟩ := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches y) (by
      rw [hy y .refl]; decide)
    refine Subtype.ext (eq_of_mem_circleEdges (T := T) ?_ ?_ .refl (hc y z hz)) <;>
      rw [circleEdges_eq]
    exacts [⟨y, hy, rfl⟩, ⟨w, hw, rfl⟩]
  rw [shadowWeight, arcContraction_eq_one F fun y z hy => ho y (hc y z hy), mul_one]
  congr 1
  refine (finprod_eq_single _ _ fun c hc => absurd (e c) hc).trans ?_
  rw [circleDim_eq_finrank hC.1.2 (fun a => (h' a).1) (fun a => (h' a).2) hcol F hw hx]

open TriangleModel ShadowLinks HopfLink in
include hS in
/-- A disc with the colour `φ 0` and two annuli with the colours `φ 1` and `φ 2` meet at a circle.
The other ends of the annuli are a link with two components. -/
theorem shadowWeight_hopfLink [IsFusion k C] (F : (listed HopfLink.triangles).GermFrame)
    (g : Fin 3 → ℤ) (φ : Fin 3 → SimpleClass C) :
    shadowWeight hC r isOrientationTable.orientation F (g ∘ isRegionTable.regionsEquiv)
        (φ ∘ isRegionTable.regionsEquiv) (_hs := keepsSheets) =
      ribbonScalarDim k θ (φ 0).out * (∏ i, r (φ i) ^ g i) *
        Module.finrank k (𝟙_ C ⟶ (φ 0).out ⊗ (φ 1).out ⊗ (φ 2).out) := by
  have hcol := fun t ht => isRegionTable.faceColour_eq φ (SimpleClass.unit k C) (t := t) ht
  have hl := fun l => germLeg_eq hcol l
  have h01 := (HopfLink.isSingularEdge_iff 0 1).2 (by decide)
  have hw : OnCircleEdge (listed HopfLink.triangles) (corner 0) := fun y hy => by
    induction hy with
    | refl => exact (HopfLink.circle h01).2
    | tail _ h _ => exact (HopfLink.circle (isSingularEdge_symm h)).2
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h' := twist_eq_and_root_ne_zero hS hr
  rw [shadowWeight_of_circle hC ⟨hS, hr, hr'⟩ keepsSheets h01 hw
    (fun w x h => (HopfLink.circle h).1) _ F _ fun _ _ _ => isRegionTable.eq_of_sameCorner hcol,
    finrank_germSpace_eq hC.1.2
      (fun a => (h' a).1) (fun a => (h' a).2) F h01 (p := fun l => corner (![2, 3, 6] l))
        (corner_injective.comp (by decide)) HopfLink.isOrderedFace, hl, hl, hl]
  congr 1
  rw [finprod_eq_of_bijective (g := fun i => ribbonScalarDim k θ (φ i).out ^ (![1, 0, 0] i : ℤ) *
    r (φ i) ^ g i) _ isRegionTable.regionsEquiv.bijective fun Y => by
      rw [HopfLink.regionEuler_eq]; rfl, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]
  simp [Fin.prod_univ_three]

open ShadowLinks HopfLink in
omit [BraidedCategory C] [RightRigidCategory C] in
/-- The states of a link of two components with the colours `x` and `y` give the disc any colour. -/
theorem finsum_linkStates_hopfLink [IsFusion k C] {x y : SimpleClass C}
    {b : (Fin 9 → ℝ) → SimpleClass C} (hx : ∀ i ∈ HopfLink.boundary 1, b (corner i) = x)
    (hy : ∀ i ∈ HopfLink.boundary 2, b (corner i) = y)
    (f : (Regions (listed HopfLink.triangles).space → SimpleClass C) → k) :
    ∑ᶠ φ ∈ linkStates (listed HopfLink.triangles) k b, f φ =
      ∑ᶠ a, f (![a, x, y] ∘ isRegionTable.regionsEquiv) := by
  have hinj := isRegionTable.regionsEquiv.surjective.injective_comp_right (γ := SimpleClass C)
  have e : linkStates (listed HopfLink.triangles) k b =
      Set.range fun a => ![a, x, y] ∘ isRegionTable.regionsEquiv := by
    ext φ
    obtain ⟨φ, rfl⟩ : ∃ ψ, ψ ∘ isRegionTable.regionsEquiv = φ :=
      ⟨φ ∘ isRegionTable.regionsEquiv.symm, by ext; simp⟩
    rw [mem_linkStates_iff isRegionTable HopfLink.mem_boundary_iff]
    constructor
    · intro h
      refine ⟨φ 0, congrArg (· ∘ _) (funext fun i => ?_)⟩
      fin_cases i
      exacts [rfl, ((h 1 3 (by decide)).trans (hx 3 (by decide))).symm,
        ((h 2 6 (by decide)).trans (hy 6 (by decide))).symm]
    · rintro ⟨a, h⟩ i j hj
      rw [← hinj h]
      fin_cases i
      exacts [absurd hj (Finset.notMem_empty j), (hx j hj).symm, (hy j hj).symm]
  rw [e, finsum_mem_range fun a a' h => congrFun (hinj h) 0]

open ShadowLinks HopfLink in
include hS in
/-- **The Hopf link** with the colours `x` and `y`.  For the gleams `1`, `-1` and `-1` the sum of
the weights of its states is the entry of the S-matrix at `x` and `y`. -/
theorem finsum_linkStates_shadowWeight_hopfLink [IsFusion k C] [IsAlgClosed k]
    (F : (listed HopfLink.triangles).GermFrame) {x y : SimpleClass C}
    {b : (Fin 9 → ℝ) → SimpleClass C} (hx : ∀ i ∈ HopfLink.boundary 1, b (corner i) = x)
    (hy : ∀ i ∈ HopfLink.boundary 2, b (corner i) = y) :
    ∑ᶠ φ ∈ linkStates (listed HopfLink.triangles) k b, shadowWeight hC r
        isOrientationTable.orientation F (![2, -2, -2] ∘ isRegionTable.regionsEquiv) φ
          (_hs := keepsSheets) = sMatrix k θ x y := by
  have h0 := fun a => (twist_eq_and_root_ne_zero hS hr a).2
  have key := finsum_twistScalar_mul_finrank hC x y
  simp only [← hr] at key
  rw [finsum_linkStates_hopfLink hx hy]
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (h0 x)) (pow_ne_zero 2 (h0 y)))
    (Eq.trans ?_ key)
  refine (mul_finsum _ _).trans (finsum_congr fun a => ?_)
  rw [shadowWeight_hopfLink hC hS hr hr', Fin.prod_univ_three]
  have h1 := h0 x
  have h2 := h0 y
  simp only [Matrix.cons_val, zpow_neg, zpow_ofNat]
  field_simp
  rfl

open ShadowLinks HopfLink in
/-- **The unlink** of two components with the colours `x` and `y` has the same shadow with the
gleams `0`.  The sum of the weights of its states is `dim x * dim y`. -/
theorem finsum_shadowWeight_unlink [IsFusion k C] (h : IsTwistRoot hC r)
    (F : (listed HopfLink.triangles).GermFrame) {x y : SimpleClass C}
    {b : (Fin 9 → ℝ) → SimpleClass C}
    (hx : ∀ i ∈ HopfLink.boundary 1, b (corner i) = x)
    (hy : ∀ i ∈ HopfLink.boundary 2, b (corner i) = y) :
    ∑ᶠ φ ∈ linkStates (listed HopfLink.triangles) k b,
        shadowWeight hC r isOrientationTable.orientation F (fun _ => 0) φ (_hr := h.sq)
          (_hr' := h.dual) (_hs := keepsSheets) =
      ribbonScalarDim k θ x.out * ribbonScalarDim k θ y.out := by
  rw [finsum_linkStates_hopfLink hx hy]
  refine (finsum_congr fun a => ?_).trans
    ((finsum_ribbonScalarDim_mul_finrank hC h.isSimpleObject (x.out ⊗ y.out)).trans ?_)
  · refine (shadowWeight_hopfLink hC h.isSimpleObject h.sq h.dual F 0 ![a, x, y]).trans ?_
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
    rfl
  · have := hC.1.1
    exact hC.1.2.1.ribbonScalarDim_tensor k IsTensor.unit_end _ _

/-- The complex is a shadow of a fundamental shadow link: its edges are arcs between true vertices,
and each region is an annulus at a component of the link. -/
structure IsFundamentalShadow (T : SimplicialComplex ℝ E) : Prop where
  finite_faces : T.faces.Finite
  ncard_branches : ∀ w x, T.IsSingularEdge w x →
    (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4
  not_onCircleEdge : ∀ w, ¬OnCircleEdge T w
  regionEuler_eq_zero : ∀ Y : Regions T.space, regionEuler T Y.1 = 0

/-- For gleams `0` the weight of such a shadow is the contraction of the 6j-symbols of the true
vertices. -/
theorem shadowWeight_of_annuli [IsFusion k C] (h : IsTwistRoot hC r) (hT : IsFundamentalShadow T)
    (ε : T.RegionOrientation) (F : T.GermFrame) (φ : Regions T.space → SimpleClass C) :
    shadowWeight hC r ε F (fun _ => 0) φ (_hr := h.sq) (_hr' := h.dual)
        (_hs := keepsSheets_of_arcs hT.not_onCircleEdge) =
      contraction k hC.1.2 SimpleClass.out r ε F (faceColour φ (SimpleClass.unit k C)) := by
  have : IsEmpty {c // ∃ w, OnCircleEdge T w ∧ c = singularComponent T w} :=
    ⟨fun ⟨_, w, hw, _⟩ => hT.not_onCircleEdge w hw⟩
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  simp only [shadowWeight, hT.regionEuler_eq_zero, zpow_zero, mul_one, finprod_one, one_mul,
    finprod_of_isEmpty]
  exact arcContraction_eq_contraction hC.1.2 F hT.finite_faces hT.ncard_branches hT.not_onCircleEdge

variable (k θ) in
/-- Vectors at the ends of the singular edges, for colours that have no others: those at the two
ends of an edge pair to `1`, and likewise those at a vertex of valence two. -/
structure GermVectors (r : SimpleClass C → k) (ε : T.RegionOrientation) (F : T.GermFrame)
    (col : Finset E → SimpleClass C) where
  /-- The vectors at the first ends. -/
  first : ∀ e, firstSpace SimpleClass.out ε F col e
  /-- The vectors at the second ends. -/
  second : ∀ e, secondSpace SimpleClass.out ε F col e
  finrank_le_one : ∀ e, Module.finrank k (firstSpace SimpleClass.out ε F col e) ≤ 1
  pairing_eq_one : ∀ e, multiplicityPairing k θ SimpleClass.out (first e) (second e) = 1
  pairValueOf_eq_one : ∀ w, (T.branches w).ncard = 2 → pairValueOf k θ SimpleClass.out ε F col
    (germVectorOf k SimpleClass.out r ε F col first second) w = 1

/-- **Fundamental shadow links** with any number of true vertices.  For gleams `0`, and for colours
that have one vector at each edge, the weight is the product of the 6j-symbols of the true
vertices. -/
theorem shadowWeight_fundamentalShadowLink [IsFusion k C] (h : IsTwistRoot hC r)
    (hT : IsFundamentalShadow T) (ε : T.RegionOrientation) (F : T.GermFrame)
    (φ : Regions T.space → SimpleClass C)
    (u : GermVectors k θ r ε F (faceColour φ (SimpleClass.unit k C))) :
    shadowWeight hC r ε F (fun _ => 0) φ (_hr := h.sq) (_hr' := h.dual)
        (_hs := keepsSheets_of_arcs hT.not_onCircleEdge) =
      ∏ᶠ w : {w : E // (T.branches w).ncard = 4}, quadValueOf k θ SimpleClass.out ε F _
        (germVectorOf k SimpleClass.out r ε F _ u.first u.second) w := by
  rw [shadowWeight_of_annuli hC h hT, contraction_eq]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  exact ShadowLinks.vertexEdgeFactor_eq_finprod θ hT.finite_faces hT.ncard_branches F u.first
    u.second (fun e => ⟨u.finrank_le_one e, u.pairing_eq_one e⟩) u.pairValueOf_eq_one

variable (θ) in
/-- The 6j-symbol of a true vertex, contracted along two loops: sums over the bases `f` and `f'` of
the multiplicity spaces at the loops and the dual bases. -/
noncomputable def loopSymbol {x y z : SimpleClass C} {m n : ℕ}
    (f : Module.Basis (Fin m) k (multiplicitySpace SimpleClass.out (x, true) (z, false) (z, true)))
    (f' : Module.Basis (Fin n) k
      (multiplicitySpace SimpleClass.out (z, false) (y, true) (z, true))) : k :=
  ∑ i, ∑ j, normalisedSixJ k θ SimpleClass.out (f i) (f' j) (dualGermVector k θ _ f i)
    (dualGermVector k θ _ f' j)

open TriangleModel ShadowLinks OneVertex in
/-- **A fundamental shadow link with one true vertex** and the colours `x`, `y` and `z`.  It has one
state, and its weight is the 6j-symbol of the colours, contracted along the two loops. -/
theorem finsum_shadowWeight_oneVertex [IsFusion k C] (h : IsTwistRoot hC r)
    (F : (listed OneVertex.triangles).GermFrame) (x y z : SimpleClass C)
    (b : (Fin 15 → ℝ) → SimpleClass C)
    (hb : ∀ j, ∀ i ∈ OneVertex.boundary j, b (corner i) = ![x, y, z] j) {m n : ℕ}
    (f : Module.Basis (Fin m) k (multiplicitySpace SimpleClass.out (x, true) (z, false) (z, true)))
    (f' : Module.Basis (Fin n) k
      (multiplicitySpace SimpleClass.out (z, false) (y, true) (z, true))) :
    ∑ᶠ φ ∈ linkStates (listed OneVertex.triangles) k b,
        shadowWeight hC r isOrientationTable.orientation F (fun _ => 0) φ (_hr := h.sq)
          (_hr' := h.dual) (_hs := keepsSheets_of_arcs not_onCircleEdge) = loopSymbol θ f f' := by
  have e : linkStates (listed OneVertex.triangles) k b =
      {![x, y, z] ∘ isRegionTable.regionsEquiv} := by
    ext φ
    obtain ⟨φ, rfl⟩ : ∃ ψ, ψ ∘ isRegionTable.regionsEquiv = φ :=
      ⟨φ ∘ isRegionTable.regionsEquiv.symm, by ext; simp⟩
    rw [mem_linkStates_iff isRegionTable OneVertex.mem_boundary_iff]
    have hne := (by decide : ∀ j, ∃ i, i ∈ OneVertex.boundary j)
    constructor
    · intro h
      refine congrArg (· ∘ _) (funext fun j => ?_)
      obtain ⟨i, hi⟩ := hne j
      exact (h j i hi).trans (hb j i hi)
    · intro h j i hi
      rw [isRegionTable.regionsEquiv.surjective.injective_comp_right h, hb j i hi]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have := hC.2.1
  have h' := twist_eq_and_root_ne_zero h.isSimpleObject h.sq
  rw [e, finsum_mem_singleton, shadowWeight_of_annuli hC h ⟨finite_faces_listed _, fun _ _ =>
    ncard_branches_eq_two_or_four, not_onCircleEdge, regionEuler_eq_zero⟩, contraction_eq]
  exact vertexEdgeFactor_eq_sum_bases hC.1.2 (fun a => (h' a).1) (fun a => (h' a).2)
    (fun t ht => isRegionTable.faceColour_eq ![x, y, z] _ ht) F f f'

include hS in
/-- **Framings.**  If the gleam of a region grows by one, as at a component of the link whose
framing gets one more turn, the weight is multiplied by the twist of the colour. -/
theorem shadowWeight_gleam_add_one [Finite (Regions T.space)] (ε : T.RegionOrientation)
    (F : T.GermFrame) (g : Regions T.space → ℤ) (φ : Regions T.space → SimpleClass C)
    (Y : Regions T.space) [DecidableEq (Regions T.space)] (hs : KeepsSheets T) :
    shadowWeight hC r ε F (Function.update g Y (g Y + 2)) φ =
      twistScalar k θ (φ Y).out * shadowWeight hC r ε F g φ := by
  have h := (twist_eq_and_root_ne_zero hS hr (φ Y)).2
  have e : ∀ Z, ribbonScalarDim k θ (φ Z).out ^ regionEuler T Z.1 *
      r (φ Z) ^ Function.update g Y (g Y + 2) Z = (if Z = Y then r (φ Y) ^ 2 else 1) *
        (ribbonScalarDim k θ (φ Z).out ^ regionEuler T Z.1 * r (φ Z) ^ g Z) := fun Z => by
    obtain rfl | hZ := eq_or_ne Z Y
    · rw [Function.update_self, if_pos rfl, zpow_add₀ h, zpow_ofNat]
      ring
    · rw [Function.update_of_ne hZ, if_neg hZ, one_mul]
  simp only [shadowWeight]
  rw [finprod_congr e, finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
    finprod_eq_single _ Y fun Z hZ => if_neg hZ, if_pos rfl, hr]
  ring

/-- **States that are not admissible**, in which the colours at some edge have no vectors, have the
weight `0`. -/
theorem shadowWeight_eq_zero [IsFusion k C] (hr : IsTwistRoot hC r) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → SimpleClass C) (hcol : ∀ u s t, T.SameCorner u s t →
      faceColour φ (SimpleClass.unit k C) s = faceColour φ (SimpleClass.unit k C) t)
    (hs : KeepsSheets T) {w x : E} (h : T.IsSingularEdge w x) (h0 : Module.finrank k
      (germSpace SimpleClass.out ε F (faceColour φ (SimpleClass.unit k C)) w x) = 0) :
    shadowWeight hC r ε F g φ (_hr := hr.sq) (_hr' := hr.dual) = 0 := by
  rw [shadowWeight_eq_of_valence hC hr.isSimpleObject hr.sq hr.dual hT hval ε F g φ hcol hs]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h' := twist_eq_and_root_ne_zero hr.isSimpleObject hr.sq
  wlog hf : F.isFirst w x generalizing w x
  · exact this (isSingularEdge_symm h) ((finrank_germSpace_swap hC.1.2 (fun a => (h' a).1)
      (fun a => (h' a).2) F h).trans h0) (not_not.1 ((not_congr (F.isFirst_spec w x h)).1 hf))
  have := IsLocallyFinite.finite_hom (k := k) (C := C)
  have : IsEmpty (EdgeStates k SimpleClass.out ε F (faceColour φ (SimpleClass.unit k C))) := by
    refine ⟨fun s => ?_⟩
    have := Module.finrank_zero_iff.1 h0
    exact (Module.Free.chooseBasis k _).ne_zero (s ⟨(w, x), h, hf⟩) (Subsingleton.elim _ _)
  rw [contraction, finsum_of_isEmpty, mul_zero]

end Links

/-! ### Values in the modular category of quantum `sl₂` at a root of unity of order `16` -/

section Values

open QuantumSl2.FundamentalQuotient

variable {k : Type} [Field k] {s : kˣ} (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
  {r : SimpleClass (QuantumSl2.FundamentalQuotient s) → k}
  (hr : ∀ a, r a ^ 2 = twistScalar k (twist s) a.out)
  (hr' : haveI := (isModular_twist_four hs).1.1; ∀ a, r (SimpleClass.dual k a) = r a)

/-- Three discs on a circle, for simple objects of dimensions `1`, `√2` and `1`: the sum is `16`. -/
theorem finsum_shadowWeight_threeDiscs_quantumSl2 (ε : threeDiscs.RegionOrientation)
    (F : threeDiscs.GermFrame) :
    ∑ᶠ φ, shadowWeight (isModular_twist_four hs) r ε F (fun _ => 0) φ
      (_hs := keepsSheets_threeDiscs) = 16 := by
  rw [finsum_shadowWeight_threeDiscs _ (fun X _ => bijective_algebraMap_end_of_simple (by norm_num)
    hs X) hr hr' ε F, premodularDim_twist_four hs]
  norm_num

open SuspendedTetrahedron in
/-- The suspended tetrahedral graph, with the same simple objects: the sum is `64`. -/
theorem finsum_shadowWeight_suspendedGraph_quantumSl2 (ε : suspendedGraph.RegionOrientation)
    (F : suspendedGraph.GermFrame) :
    ∑ᶠ φ, shadowWeight (isModular_twist_four hs) r ε F (fun _ => 0) φ
      (_hs := keepsSheets_suspendedGraph) = 64 := by
  rw [finsum_shadowWeight_suspendedGraph _ (fun X _ => bijective_algebraMap_end_of_simple
    (by norm_num) hs X) hr hr' ε F, premodularDim_twist_four hs]
  norm_num

end Values

end StatementNotions.ShadowWeightSanity
