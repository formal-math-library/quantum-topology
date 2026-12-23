import Canon.Lemmas.BordismPresentation.StringNet.Planar.Space
import Canon.Lemmas.Published5.StringNet.StrandPieces
import Canon.Lemmas.Published5.StringNet.StripSpace
import Canon.Lemmas.TensorCat.PointedSkelCutNets
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Published5.StringNet.Legs

/-!
# Tests for string nets with a boundary value

* Each strand of a boundary value meets the boundary of the surface in one point
  (`exists_mem_frontier_iff`), different strands in different points (`eq_of_apply_eq`), and a graph
  with this boundary value meets the boundary in these points only (`mem_support_iff`), where it has
  an edge with the colour of the strand (`exists_edge`).
* Without legs the graphs are the coloured graphs in the interior of the surface
  (`support_subset`, `exists_equiv_colouredGraph`), the null combinations are those of the interior
  (`exists_equiv_nullSubspace`) and so is the string-net space (`exists_equiv_netSpace`).
* The order of the legs does not matter (`exists_equiv_of_perm`).
* A graph with a vertex of the colour zero in the interior is null (`single_mem_nullWithLegs`).
* On a disc, the strip from one side of a square to the opposite one, the string-net space with
  legs coloured `V` into the disc above and legs coloured `W` out of it below is the space of
  morphisms from the product of `V` to the product of `W` (`nonempty_strip_equiv`), and vertical
  strands are the identity (`exists_strip_equiv_id`), which is not zero (`mk_vertical_ne_zero`,
  `nontrivial_strand`), so they are not null (`vertical_notMem_nullWithLegs`). For colours in a
  group the space is a line or zero (`finrank_strip_pointedSkel`).
* Classes of graphs span the space (`span_mk`), and graphs with values in one disc of the interior,
  and equal outside it, satisfy the linear relations of the values (`sum_smul_mk_eq_zero`). So a
  disc without legs has finitely many string nets over a finite field (`card_disc`).
-/

namespace Published5.StringNet.LegsSanity

universe w s v u

open CategoryTheory MonoidalCategory Autonomous Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

section Boundary

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {U : Set S} {V : LegFamily C U} {p q : (ℝ → S) × C}

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A path that leaves the surface across the boundary meets the boundary at one time. -/
theorem exists_of_leavesAcross (hU : IsOpen U) {γ : ℝ → S} (h : LeavesAcross U γ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ frontier U ↔ r = t := by
  obtain ⟨t, ht, hf, h0, h1⟩ := h
  refine ⟨t, ht, fun r hr => ⟨fun hr' => ?_, fun h => h ▸ hf⟩⟩
  rcases lt_trichotomy r t with h | h | h
  · exact (hr'.2 (hU.interior_eq.symm ▸ h0 ⟨hr.1, h⟩)).elim
  · exact h
  · exact (h1 ⟨h, hr.2⟩ hr'.1).elim

/-- Each strand of a boundary value meets the boundary at one time, and not in an end. -/
theorem exists_mem_frontier_iff (hp : p ∈ V.1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, p.1 r ∈ frontier U ↔ r = t := by
  rcases (V.2.2.2 p hp).2.2 with h | h
  · exact exists_of_leavesAcross V.2.1 h
  · obtain ⟨t, ht, hu⟩ := exists_of_leavesAcross V.2.1 h
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun r hr => ?_⟩
    have := hu (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [sub_sub_cancel] at this
    rw [this]
    constructor <;> intro h <;> linarith

/-- Different strands of a boundary value have different points. -/
theorem eq_of_apply_eq (hp : p ∈ V.1) (hq : q ∈ V.1) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : p.1 s = q.1 t) : p = q ∧ s = t := by
  have key : p = q := by
    by_contra hpq
    have : Std.Symm fun p q : (ℝ → S) × C => Disjoint (p.1 '' Icc 0 1) (q.1 '' Icc 0 1) :=
      ⟨fun _ _ h => h.symm⟩
    exact disjoint_left.1 (V.2.2.1.forall hp hq hpq) ⟨s, hs, rfl⟩ ⟨t, ht, h.symm⟩
  subst key
  exact ⟨rfl, (V.2.2.2 p hp).2.1 hs ht h⟩

end Boundary

section Graph

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U}

/-- Where a strand of the boundary value meets the boundary, a graph has an edge with its colour,
which runs in the same direction there. -/
theorem exists_edge (G : GraphWithLegs σ U V) {p : (ℝ → S) × C} (hp : p ∈ V.1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : p.1 t ∈ frontier U) : ∃ e, G.colour e = p.2 ∧
      ∃ a < t, ∃ b > t, ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc a b) ∧
        ∀ s ∈ Icc a b, ψ s ∈ Icc (0 : ℝ) 1 ∧ G.edge e (ψ s) = p.1 s := by
  have := σ.t2Space
  obtain ⟨K, hK, hc, ha⟩ := G.agree
  have hpc : ContinuousAt p.1 t := (continuousOn_iff_continuous_domRestrict.2
    (V.2.2.2 p hp).1.1 t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Icc_mem_nhds ht.1 ht.2)
    (hpc.preimage_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds
      fun hm => h.2 (V.2.1.interior_eq.symm ▸ hK hm))))
  have hI : ∀ s ∈ Icc (t - ε / 2) (t + ε / 2), s ∈ Icc (0 : ℝ) 1 ∧ p.1 s ∉ K := fun s hs =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨e, ψ, hcol, hψ, -, hm, he⟩ := ha.2.1 ⟨i, hi⟩ (t - ε / 2)
    (hI _ ⟨le_rfl, by linarith⟩).1 (t + ε / 2) (hI _ ⟨by linarith, le_rfl⟩).1 (by linarith)
    fun s hs => (hI s hs).2
  exact ⟨e, hcol, t - ε / 2, by linarith, t + ε / 2, by linarith, ψ, hψ,
    fun s hs => ⟨hm hs, he s hs⟩⟩

/-- A graph meets the boundary in the points of its boundary value. -/
theorem mem_support_iff (G : GraphWithLegs σ U V) {x : S} (hx : x ∈ frontier U) :
    x ∈ G.support ↔ ∃ p ∈ V.1, ∃ t ∈ Icc (0 : ℝ) 1, p.1 t = x := by
  have := σ.t2Space
  constructor
  · intro h
    obtain ⟨K, hK, hc, ha⟩ := G.agree
    exact exists_of_mem_support_strands (mem_support_of_occurs G.toColouredGraph hc.isClosed ha.1 h
      fun hm => hx.2 (V.2.1.interior_eq.symm ▸ hK hm))
  · rintro ⟨p, hp, t, ht, rfl⟩
    obtain ⟨t', ht', hu⟩ := exists_mem_frontier_iff hp
    obtain rfl := (hu t ht).1 hx
    obtain ⟨e, -, a, ha, b, hb, ψ, -, h⟩ := exists_edge G hp ht' hx
    obtain ⟨h1, h2⟩ := h t ⟨ha.le, hb.le⟩
    exact h2 ▸ edge_mem_support G.toGraphData e h1

/-- A graph without legs lies in the interior of the surface. -/
theorem support_subset (hV : V.1 = []) (G : GraphWithLegs σ U V) : G.support ⊆ U :=
  G.support_subset hV

/-- The graphs without legs are the coloured graphs in the interior. -/
theorem exists_equiv_colouredGraph (hV : V.1 = []) :
    ∃ e : GraphWithLegs σ U V ≃ ColouredGraph C σ U, ∀ G, (e G).toGraphData = G.toGraphData :=
  ⟨noLegsEquiv hV, toGraphData_noLegsEquiv hV⟩

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]

/-- Without legs the null combinations are those of the coloured graphs in the interior. -/
theorem exists_equiv_nullSubspace (hV : V.1 = []) :
    ∃ e : GraphWithLegs σ U V ≃ ColouredGraph C σ U, (∀ G, (e G).toGraphData = G.toGraphData) ∧
      ∀ c, c ∈ nullWithLegs k σ U V ↔ c.mapDomain e ∈ nullSubspace k C σ U := by
  refine ⟨noLegsEquiv hV, toGraphData_noLegsEquiv hV, fun c => ?_⟩
  rw [← map_nullWithLegs hV k, ← Finsupp.equivMapDomain_eq_mapDomain]
  exact (Function.Injective.mem_set_image
    (Finsupp.domLCongr (R := k) (M := k) (noLegsEquiv hV)).injective).symm

/-- The order of the legs does not matter: with the same legs in another order the coloured graphs
and their null combinations are the same. -/
theorem exists_equiv_of_perm {V' : LegFamily C U} (h : V.1.Perm V'.1) :
    ∃ e : GraphWithLegs σ U V ≃ GraphWithLegs σ U V',
      (∀ G, (e G).toColouredGraph = G.toColouredGraph) ∧
        ∀ c, c ∈ nullWithLegs k σ U V ↔ c.mapDomain e ∈ nullWithLegs k σ U V' := by
  have agree {V V' : LegFamily C U} (h : V.1.Perm V'.1) (G : GraphWithLegs σ U V) :
      ∃ K ⊆ U, IsCompact K ∧ G.AgreeOutside (strands V'.1) K :=
    G.agree.imp fun K hK => ⟨hK.1, hK.2.1, AgreeOutside.trans hK.2.2
      ⟨strands_occursOutside_of_subset h.subset K, strands_occursOutside_of_subset h.symm.subset K⟩⟩
  have key {V V' : LegFamily C U} (e : GraphWithLegs σ U V → GraphWithLegs σ U V')
      (he : ∀ G, (e G).toColouredGraph = G.toColouredGraph) :
      nullWithLegs k σ U V ≤ (nullWithLegs k σ U V').comap (Finsupp.lmapDomain k k e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, x, G, M, f, y, hd, hy, ha, h0, rfl⟩
    refine Submodule.subset_span
      ⟨n, x, fun i => e (G i), M, f, y, hd, fun i => ?_, fun i j => ?_, h0, by simp⟩
    · rw [he]
      exact hy i
    · rw [he, he]
      exact ha i j
  let e : GraphWithLegs σ U V ≃ GraphWithLegs σ U V' :=
    ⟨fun G => ⟨G.toColouredGraph, agree h G⟩, fun G => ⟨G.toColouredGraph, agree h.symm G⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, fun _ => rfl, fun c => ⟨fun hc => key e (fun _ => rfl) hc, fun hc => ?_⟩⟩
  have h' := key e.symm (fun _ => rfl) hc
  rwa [Submodule.mem_comap, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, e.symm_comp_self,
    Finsupp.mapDomain_id] at h'

/-- A graph is null if one of its vertices in the interior has the colour zero. -/
theorem single_mem_nullWithLegs (G : GraphWithLegs σ U V) {v : Fin G.numVertices}
    (hv : G.vertex v ∈ U) (h0 : G.vertexColour v = 0) :
    Finsupp.single G 1 ∈ nullWithLegs k σ U V := by
  obtain ⟨g, hg, hs⟩ := G.star v
  obtain ⟨r, hr, hgr, hsmall⟩ := exists_isEmbeddedDisc_homothety hg
    (V.2.1.mem_nhds (hs.2.2.2.1 ▸ hv : g squareCentre ∈ U))
  let q : List ℂ := (List.range (G.halfEdges v).length).map fun i =>
    ⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩
  have hq : q.length = (G.ends v).length := by simp [q, GraphData.ends]
  let L : List (Leg C) := (q.zip (G.ends v)).map fun p => ⟨p.1, p.2⟩
  have hp : L.map Leg.point = q := by
    simpa [L, Function.comp_def] using List.map_fst_zip hq.le
  have hcol : G.ends v = L.map Leg.colour := by
    simpa [L, Function.comp_def] using (List.map_snd_zip hq.ge).symm
  refine Submodule.subset_span ⟨1, fun _ => 1, fun _ => G, L, _, fun _ => G.vertexColour v ≫
    castLine hcol, ⟨hgr.isPLMap, hgr.injOn, fun z hz => (hsmall z hz).2, hgr.positive⟩,
    fun _ => .vertex v squareCentre hcol ?_, fun _ _ => agreeOutside_self _ _, by simp [h0],
    by simp⟩
  rw [hp]
  exact IsStar.shrink hg.injOn hs
    (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr

/-- Without legs the string-net space is that of the interior, and the class of a graph is its
class there. -/
theorem exists_equiv_netSpace (hV : V.1 = []) :
    ∃ e : SpaceWithLegs k σ U V ≃ₗ[k] NetSpace k C σ U,
      ∀ (G : GraphWithLegs σ U V) (G' : ColouredGraph C σ U), G.toGraphData = G'.toGraphData →
        e (SpaceWithLegs.mk k G) = netClass k σ (Finsupp.single G' 1) :=
  ⟨spaceNoLegsEquiv hV k, fun G G' h => by
    rw [show G = ofColouredGraph hV G' from GraphWithLegs.ext_toGraphData h, spaceNoLegsEquiv_mk]⟩

/-- The classes of the graphs span the string-net space. -/
theorem span_mk : Submodule.span k (range (SpaceWithLegs.mk k (σ := σ) (U := U) (V := V))) = ⊤ :=
  eq_top_iff.2 fun z _ => by
    obtain ⟨n, x, G, rfl⟩ := z.exists_sum
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨G i, rfl⟩)

/-- Graphs that are equal outside a disc in the interior satisfy the linear relations between their
values in the disc. -/
theorem sum_smul_mk_eq_zero {n : ℕ} {x : Fin n → k} {G : Fin n → GraphWithLegs σ U V}
    {M : List (Leg C)} {h : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj M)} (hd : IsEmbeddedDisc σ U h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (G i) = 0 :=
  SpaceWithLegs.sum_smul_mk k hd hy ha h0

end Graph

section Disc

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CircleValue C}

/-- Over a finite field a disc without legs has as many string nets as the field has elements if the
unit object is simple. -/
theorem card_disc (hk : Function.Bijective (algebraMap k (End (𝟙_ C)))) {S : Type s}
    [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {σ : SurfaceOrientation S} {h : ℂ → S} (hd : IsEmbeddedDisc σ univ h)
    {V : LegFamily C (h '' openUnitSquare)} (hV : V.1 = []) :
    Nat.card (SpaceWithLegs k σ (h '' openUnitSquare) V) = Nat.card k := by
  have := σ.t2Space
  obtain ⟨e, -⟩ := exists_netSpace_openDisc_equiv hk hd
  exact Nat.card_congr ((spaceNoLegsEquiv hV k).trans e).toEquiv

/-- On a disc string nets are morphisms, from the product of the objects of the legs that run into
it above to the product of those of the legs that run out of it below. -/
theorem nonempty_strip_equiv (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ x ∈ V.points, 0 < x.1) (hW : ∀ x ∈ W.points, 0 < x.1) :
    Nonempty (SpaceWithLegs k orientation strip (stripLegs hV hW) ≃ₗ[k]
      (listObj (fun X => X) V.colours ⟶ listObj (fun X => X) W.colours)) :=
  ⟨stripEquiv hV hW k (isUnitCentral_of_surjective k hk)⟩

/-- Vertical strands through the disc are the identity. -/
theorem exists_strip_equiv_id (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ x ∈ V.points, 0 < x.1) :
    ∃ e : SpaceWithLegs k orientation strip (stripLegs hV hV) ≃ₗ[k]
      (listObj (fun X => X) V.colours ⟶ listObj (fun X => X) V.colours), ∀ G,
        G.toGraphData = strands (V.points.map (vertical 2 (-1))) →
          e (SpaceWithLegs.mk k G) = 𝟙 _ :=
  ⟨stripEquiv hV hV k (isUnitCentral_of_surjective k hk), fun _ hG => stripEquiv_vertical hV _ hG⟩

/-- Vertical strands through the disc are not zero if the product of their objects is not. -/
theorem mk_vertical_ne_zero (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ x ∈ V.points, 0 < x.1) (h : 𝟙 (listObj (fun X => X) V.colours) ≠ 0)
    {G : GraphWithLegs orientation strip (stripLegs hV hV)}
    (hG : G.toGraphData = strands (V.points.map (vertical 2 (-1)))) :
    SpaceWithLegs.mk k G ≠ 0 := fun h0 => by
  obtain ⟨e, he⟩ := exists_strip_equiv_id k hk hV
  exact h ((he G hG).symm.trans (by rw [h0, map_zero]))

/-- Vertical strands through the disc are not null if the product of their objects is not zero. -/
theorem vertical_notMem_nullWithLegs (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ x ∈ V.points, 0 < x.1) (h : 𝟙 (listObj (fun X => X) V.colours) ≠ 0)
    {G : GraphWithLegs orientation strip (stripLegs hV hV)}
    (hG : G.toGraphData = strands (V.points.map (vertical 2 (-1)))) :
    Finsupp.single G 1 ∉ nullWithLegs k orientation strip (stripLegs hV hV) := fun h0 =>
  mk_vertical_ne_zero k hk hV h hG ((Submodule.Quotient.mk_eq_zero _).2 h0)

/-- A strand through a disc with an object that is not zero is not killed by the relations, which
come from discs in the interior: a disc around an end of a leg would kill it. -/
theorem nontrivial_strand (hk : Function.Surjective (algebraMap k (End (𝟙_ C)))) {X : C}
    (hX : 𝟙 X ≠ 0) {V : LegFamily C {x : Cylinder | x.1 ≠ 0 ∧ x.2 ∈ Ioo (0 : ℝ) 1}}
    (hV : V.1 = [(fun t => proj (AffineMap.lineMap ⟨1 / 2, 2⟩ ⟨1 / 2, 3 / 4⟩ t), X),
      (fun t => proj (AffineMap.lineMap ⟨1 / 2, 1 / 4⟩ ⟨1 / 2, -1⟩ t), X)]) :
    Nontrivial (SpaceWithLegs k orientation _ V) := by
  let P : CircleValue C := ⟨[(1 / 2, X)], List.pairwise_singleton _ _, by norm_num⟩
  have hP : ∀ x ∈ P.points, 0 < x.1 := by simp [P]
  obtain rfl : V = stripLegs hP hP := Subtype.ext hV
  obtain ⟨e⟩ := nonempty_strip_equiv k hk hP hP
  have : Nontrivial (X ⊗ 𝟙_ C ⟶ X ⊗ 𝟙_ C) := ⟨𝟙 _, 0, fun h => hX (by
    have := congrArg (fun f => (ρ_ X).inv ≫ f ≫ (ρ_ X).hom) h
    simpa using this)⟩
  exact @Equiv.nontrivial _ _ e.toEquiv this

/-- For colours in a group the string-net space of the disc is a line if the product of the colours
above is that of the colours below, and zero otherwise. -/
theorem finrank_strip_pointedSkel {A : Type u} [Group A] [DecidableEq A]
    [PivotalCategoryB (PointedSkel k A)] {V W : CircleValue (PointedSkel k A)}
    (hV : ∀ x ∈ V.points, 0 < x.1) (hW : ∀ x ∈ W.points, 0 < x.1) :
    Module.finrank k (SpaceWithLegs k orientation strip (stripLegs hV hW)) =
      if (V.colours.map PointedSkel.as).prod = (W.colours.map PointedSkel.as).prod then 1
      else 0 := by
  have hk : Function.Surjective (algebraMap k (End (𝟙_ (PointedSkel k A)))) :=
    fun (f : 𝟙_ (PointedSkel k A) ⟶ 𝟙_ _) => ⟨f.1, by
      rw [Algebra.algebraMap_eq_smul_one]
      exact PointedSkel.hom_ext (mul_one f.1)⟩
  obtain ⟨e⟩ := nonempty_strip_equiv k hk hV hW
  rw [e.finrank_eq, PointedSkel.finrank_hom, PointedSkel.listObj_as, PointedSkel.listObj_as]

end Disc

end Published5.StringNet.LegsSanity
