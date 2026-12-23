import Canon.Lemmas.Published5.StringNet.AnnulusCut
import Canon.Lemmas.Published5.StringNet.AnnulusLegs
import Canon.Lemmas.Published5.StringNet.Coupon
import Canon.Lemmas.Published5.StringNet.Strands
import Canon.Lemmas.TensorCat.PointedSkelCutNets
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Lemmas.TensorCat.TubeNetPointed
import Canon.Published5.StringNet.Annulus
import Canon.Published5.StringNet.CircleCat.Sanity
import Canon.Published5.StringNet.CircleValue.Sanity
import Canon.Published5.StringNet.Legs.Sanity

/-!
# Tests for string nets on the annulus

* The vertical strands at the points of `V` are a graph from `V` to `V` (`exists_vertical`), and all
  legs can end at one vertex in the annulus, with any colour (`exists_coupon`).
* A graph from `V` to `W` meets the upper circle in the points of `V` and the lower circle in those
  of `W` (`mem_upper_circle`, `mem_lower_circle`), where its edges run downwards with the objects
  there (`exists_upper_edge`, `exists_lower_edge`), and its loose ends have the heights `2` and `-1`
  (`exists_loose_end`). It has no other boundary values (`eq_of_toGraphData_eq`).
* The string-net space is the space of cut nets (`nonempty_equiv_tube`), which for colours in a
  finite group has one basis vector for every strand around the annulus that the colours allow
  (`finrank_pointedSkel`).
* String nets merge two neighbouring points into one with the product of their colours, and split it
  again (`exists_merge`).
-/

namespace Published5.StringNet.AnnulusSanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

section Graph

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W : CircleValue C}

variable (V) in
/-- The vertical strands at the points of `V` are a graph from `V` to `V`. -/
theorem exists_vertical :
    ∃ G : AnnulusGraph V V, G.toGraphData = strands (V.points.map (vertical 2 (-1))) := by
  obtain ⟨G, hG⟩ := exists_verticalGraph V
  obtain ⟨K, hK, hc, ha⟩ := verticalGraph_agree V
  exact ⟨⟨G, K, hK, hc, hG ▸ ha⟩, hG⟩

/-- Off the middle of the annulus the points of a graph are those of the legs. -/
theorem mem_support_iff (G : AnnulusGraph V W) {x : Cylinder} (h : x.2 ∉ Ioo (0 : ℝ) 1) :
    x ∈ G.support ↔ x ∈ (strands (annulusLegs V W)).support := by
  obtain ⟨L, hL⟩ := exists_legsGraph V W
  obtain ⟨K, hK, hc, ha⟩ := G.agree
  rw [← hL] at ha ⊢
  have hx : x ∉ K := fun hx => h (hK hx)
  exact ⟨fun h => support_sdiff_subset hc.isClosed ha.1 ⟨h, hx⟩,
    fun h => support_sdiff_subset hc.isClosed ha.2 ⟨h, hx⟩⟩

/-- The points of a graph of strands. -/
theorem mem_support_strands {L : List ((ℝ → Cylinder) × C)} {x : Cylinder} :
    x ∈ (strands L).support ↔ ∃ p ∈ L, ∃ t ∈ Icc (0 : ℝ) 1, p.1 t = x := by
  refine ⟨exists_of_mem_support_strands, ?_⟩
  rintro ⟨p, hp, t, ht, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact .inr (mem_iUnion.2 ⟨⟨i, hi⟩, t, ht, rfl⟩)

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the cylinder on a vertical strand. -/
theorem vertical_apply (a b : ℝ) (p : ℝ × C) (t : ℝ) :
    (vertical a b p).1 t = proj ⟨p.1, a + t * (b - a)⟩ :=
  congrArg proj (Complex.ext (by rw [lineMap_re]; simp) (lineMap_im _ _ _))

/-- A graph from `V` to `W` meets the upper circle in the points of `V`. -/
theorem mem_upper_circle (G : AnnulusGraph V W) {x : Cylinder} (h : x.2 = 1) :
    x ∈ G.support ↔ ∃ p ∈ V.points, (p.1 : AddCircle (1 : ℝ)) = x.1 := by
  rw [mem_support_iff G (by simp [h]), mem_support_strands]
  constructor
  · rintro ⟨q, hq, t, ht, rfl⟩
    rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq <;>
      rw [vertical_apply] at h ⊢
    · exact ⟨p, hp, rfl⟩
    · have h : 1 / 4 + t * (-1 - 1 / 4) = 1 := h
      linarith [ht.1]
  · rintro ⟨p, hp, e⟩
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hp), 4 / 5,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [vertical_apply]
    exact Prod.ext e (h.symm ▸ by change (2 : ℝ) + 4 / 5 * (3 / 4 - 2) = 1; norm_num)

/-- A graph from `V` to `W` meets the lower circle in the points of `W`. -/
theorem mem_lower_circle (G : AnnulusGraph V W) {x : Cylinder} (h : x.2 = 0) :
    x ∈ G.support ↔ ∃ p ∈ W.points, (p.1 : AddCircle (1 : ℝ)) = x.1 := by
  rw [mem_support_iff G (by simp [h]), mem_support_strands]
  constructor
  · rintro ⟨q, hq, t, ht, rfl⟩
    rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq <;>
      rw [vertical_apply] at h ⊢
    · have h : 2 + t * (3 / 4 - 2) = 0 := h
      linarith [ht.2]
    · exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, e⟩
    refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem hp), 1 / 5, ⟨by norm_num, by norm_num⟩,
      ?_⟩
    rw [vertical_apply]
    exact Prod.ext e (h.symm ▸ by change (1 / 4 : ℝ) + 1 / 5 * (-1 - 1 / 4) = 0; norm_num)

/-- The boundary of the annulus consists of the circles at the heights `0` and `1`. -/
theorem mem_frontier_iff {x : Cylinder} :
    x ∈ frontier {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} ↔ x.2 = 0 ∨ x.2 = 1 := by
  have h := (isOpenMap_snd (X := AddCircle (1 : ℝ))).preimage_frontier_eq_frontier_preimage
    continuous_snd (Ioo (0 : ℝ) 1)
  rw [frontier_Ioo zero_lt_one] at h
  exact (Set.ext_iff.1 h x).symm

/-- Where a leg crosses the boundary of the annulus downwards, so does an edge with its colour. -/
theorem exists_edge_vertical (G : AnnulusGraph V W) {p : ℝ × C} {a b y t : ℝ}
    (hp : vertical a b p ∈ annulusLegs V W) (ht : t ∈ Ioo (0 : ℝ) 1) (hab : b < a)
    (hy : a + t * (b - a) = y) (h : y = 0 ∨ y = 1) :
    ∃ e, G.colour e = p.2 ∧ ∃ q r s, 0 ≤ q ∧ q < r ∧ r < s ∧ s ≤ 1 ∧ y < (G.edge e q).2 ∧
      G.edge e r = proj ⟨p.1, y⟩ ∧ (G.edge e s).2 < y := by
  subst hy
  obtain ⟨e, hc, c, hct, d, hd, ψ, hψ, he⟩ :=
    LegsSanity.exists_edge G hp ht (vertical_apply a b p t ▸ mem_frontier_iff.2 h)
  have hcm : c ∈ Icc c d := ⟨le_rfl, (hct.trans hd).le⟩
  have htm : t ∈ Icc c d := ⟨hct.le, hd.le⟩
  have hdm : d ∈ Icc c d := ⟨(hct.trans hd).le, le_rfl⟩
  refine ⟨e, hc, ψ c, ψ t, ψ d, (he c hcm).1.1, hψ hcm htm hct, hψ htm hdm hd, (he d hdm).1.2, ?_,
    (he t htm).2.trans (vertical_apply ..), ?_⟩
  · rw [(he c hcm).2, vertical_apply]
    change a + t * (b - a) < a + c * (b - a)
    nlinarith
  · rw [(he d hdm).2, vertical_apply]
    change a + d * (b - a) < a + t * (b - a)
    nlinarith

/-- At a point of `V` on the upper circle an edge with the object there runs down into the
annulus. -/
theorem exists_upper_edge (G : AnnulusGraph V W) {p : ℝ × C} (hp : p ∈ V.points) :
    ∃ e, G.colour e = p.2 ∧ ∃ q r s, 0 ≤ q ∧ q < r ∧ r < s ∧ s ≤ 1 ∧ 1 < (G.edge e q).2 ∧
      G.edge e r = proj ⟨p.1, 1⟩ ∧ (G.edge e s).2 < 1 :=
  exists_edge_vertical G (t := 4 / 5) (List.mem_append_left _ (List.mem_map_of_mem hp))
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (.inr rfl)

/-- At a point of `W` on the lower circle an edge with the object there runs down out of the
annulus. -/
theorem exists_lower_edge (G : AnnulusGraph V W) {p : ℝ × C} (hp : p ∈ W.points) :
    ∃ e, G.colour e = p.2 ∧ ∃ q r s, 0 ≤ q ∧ q < r ∧ r < s ∧ s ≤ 1 ∧ 0 < (G.edge e q).2 ∧
      G.edge e r = proj ⟨p.1, 0⟩ ∧ (G.edge e s).2 < 0 :=
  exists_edge_vertical G (t := 1 / 5) (List.mem_append_right _ (List.mem_map_of_mem hp))
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (.inl rfl)

/-- The legs at the points of `V` start at the height `2`, those at the points of `W` end at the
height `-1`. -/
theorem exists_loose_end (G : AnnulusGraph V W) :
    (∀ p ∈ V.points, ∃ e, G.colour e = p.2 ∧ G.edge e 0 = proj ⟨p.1, 2⟩) ∧
      ∀ p ∈ W.points, ∃ e, G.colour e = p.2 ∧ G.edge e 1 = proj ⟨p.1, -1⟩ :=
  ⟨fun _ hp => let ⟨e, hc, _, he⟩ := exists_top G hp; ⟨e, hc, he⟩,
    fun _ hp => let ⟨e, hc, _, he⟩ := exists_bottom G hp; ⟨e, hc, he⟩⟩

/-- The boundary values of a graph are determined by it. -/
theorem eq_of_toGraphData_eq {V' W' : CircleValue C} (G : AnnulusGraph V W)
    (G' : AnnulusGraph V' W') (h : G.toGraphData = G'.toGraphData) : V = V' ∧ W = W' := by
  have key : ∀ {V W V' W' : CircleValue C} (G : AnnulusGraph V W) (G' : AnnulusGraph V' W'),
      G.toGraphData = G'.toGraphData → (∀ x ∈ V.points, x ∈ V'.points) ∧
        ∀ x ∈ W.points, x ∈ W'.points := by
    intro V W V' W' G G' h
    have hI : ∀ {U U' : CircleValue C} {p q : ℝ × C} {y : ℝ}, p ∈ U.points → q ∈ U'.points →
        proj ⟨p.1, y⟩ = proj ⟨q.1, y⟩ → p.1 = q.1 := fun hp hq e =>
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using CircleValue.mem _ _ hp)
        (by simpa using CircleValue.mem _ _ hq)).1 (congrArg Prod.fst e)
    constructor <;> intro p hp
    · obtain ⟨e, hc, hh, he⟩ := exists_top G hp
      obtain ⟨q, hq, hpq⟩ := (height_of_mem_support G' (x := proj ⟨p.1, 2⟩)
        (h ▸ he ▸ edge_mem_support G.toGraphData e ⟨le_rfl, zero_le_one⟩)).2.2 rfl
      obtain ⟨e', hc', hh', he'⟩ := h ▸ exists_top G' hq
      have hs : G.source e = G.source e' := G.vertex_injective (by
        rw [← G.edge_zero, ← G.edge_zero, he, he', hpq])
      obtain rfl : e = e' := congrArg Prod.fst (List.singleton_inj.1 (hh.symm.trans (hs ▸ hh')))
      rwa [show p = q from Prod.ext (hI hp hq hpq) (hc.symm.trans hc')]
    · obtain ⟨e, hc, hh, he⟩ := exists_bottom G hp
      obtain ⟨q, hq, hpq⟩ := (height_of_mem_support G' (x := proj ⟨p.1, -1⟩)
        (h ▸ he ▸ edge_mem_support G.toGraphData e ⟨zero_le_one, le_rfl⟩)).2.1 rfl
      obtain ⟨e', hc', hh', he'⟩ := h ▸ exists_bottom G' hq
      have hs : G.target e = G.target e' := G.vertex_injective (by
        rw [← G.edge_one, ← G.edge_one, he, he', hpq])
      obtain rfl : e = e' := congrArg Prod.fst (List.singleton_inj.1 (hh.symm.trans (hs ▸ hh')))
      rwa [show p = q from Prod.ext (hI hp hq hpq) (hc.symm.trans hc')]
  exact ⟨CircleValueSanity.eq_of_mem_iff fun x => ⟨(key G G' h).1 x, (key G' G h.symm).1 x⟩,
    CircleValueSanity.eq_of_mem_iff fun x => ⟨(key G G' h).2 x, (key G' G h.symm).2 x⟩⟩

end Graph

section Space

variable (k : Type w) [Field k]

/-- All legs can end at one vertex in the annulus, and this vertex can have any colour. -/
theorem exists_coupon {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    {V W : CircleValue C} (hV : ∀ x ∈ V.points, 0 < x.1) (hW : ∀ x ∈ W.points, 0 < x.1)
    (c : 𝟙_ C ⟶ lineObj (W.points.map (fun x => (x.2, true)) ++
      V.points.reverse.map fun x => (x.2, false))) :
    ∃ (G : AnnulusGraph V W) (v : Fin G.numVertices) (e : _ = G.ends v),
      (∀ w, (G.vertex w).2 ∈ Ioo (0 : ℝ) 1 → w = v) ∧ G.vertexColour v = c ≫ castLine e :=
  Published5.StringNet.exists_coupon (isUnitCentral_of_surjective k hk) hV hW c

/-- The string nets from `V` to `W`, cut along a radius, are the morphisms from the product of a
strand around the annulus and the objects of `V` to that of the objects of `W` and the strand, up to
the slides of morphisms along the strand. -/
theorem nonempty_equiv_tube {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (V W : CircleValue C) :
    Nonempty (AnnulusSpace k V W ≃ₗ[k]
      Tube.Hom k (listObj (fun X => X) V.colours) (listObj (fun X => X) W.colours)) := by
  obtain ⟨δ, -, h⟩ := exists_angle (V.points ++ W.points) fun x hx =>
    (List.mem_append.1 hx).elim (V.mem x) (W.mem x)
  exact ⟨cutEquiv k (isUnitCentral_of_surjective k hk)
    (fun x hx => h x (List.mem_append_left _ hx)) fun x hx => h x (List.mem_append_right _ hx)⟩

/-- For colours in a finite group the dimension is the number of elements that conjugate the product
of the colours of `V` to that of the colours of `W`. -/
theorem finrank_pointedSkel {A : Type u} [Group A] [Fintype A] [DecidableEq A]
    [PivotalCategoryB (PointedSkel k A)] (V W : CircleValue (PointedSkel k A)) :
    Module.finrank k (AnnulusSpace k V W) = Fintype.card {x : A //
      x * (V.colours.map PointedSkel.as).prod = (W.colours.map PointedSkel.as).prod * x} := by
  have hk : Function.Surjective (algebraMap k (End (𝟙_ (PointedSkel k A)))) :=
    fun (f : 𝟙_ (PointedSkel k A) ⟶ 𝟙_ _) => ⟨f.1, by
      rw [Algebra.algebraMap_eq_smul_one]
      exact PointedSkel.hom_ext (mul_one f.1)⟩
  obtain ⟨e⟩ := nonempty_equiv_tube k hk V W
  rw [e.finrank_eq, Tube.finrank_hom_pointedSkel]
  simp only [PointedSkel.listObj_as]

/-- Two neighbouring points can be merged into one with the product of their colours: the string
nets that merge and split them are inverse to each other, up to the vertical strands. -/
theorem exists_merge [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {V W : CircleValue C}
    {X Y : C} {L M : List C} (hV : V.points.map Prod.snd = L ++ X :: Y :: M)
    (hW : W.points.map Prod.snd = L ++ (X ⊗ Y) :: M) :
    ∃ (f : AnnulusSpace k V W) (g : AnnulusSpace k W V),
      stackSpace k f g = SpaceWithLegs.mk k (identityGraph V) ∧
        stackSpace k g f = SpaceWithLegs.mk k (identityGraph W) := by
  obtain ⟨i⟩ := CircleCatSanity.nonempty_iso_merge k hV hW
  exact ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩

end Space

end Published5.StringNet.AnnulusSanity
