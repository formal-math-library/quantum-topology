import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# A graph as a part of another

When the image of a graph under an injective map makes up all of another graph inside the image of
a set, the pictures presented by the first are carried to the second, and if two such bigger
graphs are equal elsewhere, agreement outside a disc is inherited from the parts.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe s s' v u

variable {S : Type s} [TopologicalSpace S] {S' : Type s'} [TopologicalSpace S'] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {B : BoundaryValue S C}
  {B' : BoundaryValue S' C}

/-- The image of `G` under `R` makes up all of `G'` inside `R '' U`; an edge of `G` fills an
initial part of its edge of `G'`, all of it if a vertex is at its end. -/
structure GraphData.PartMap (G : GraphData B) (G' : GraphData B') (R : S → S') (U : Set S) where
  /-- The vertices. -/
  vertexMap : Fin G.numVertices → Fin G'.numVertices
  /-- The edges. -/
  edgeMap : Fin G.numEdges → Fin G'.numEdges
  /-- The part of an edge of the bigger graph that the edge fills. -/
  scale : Fin G.numEdges → ℝ
  /-- It is an initial part. -/
  scale_mem : ∀ e, scale e ∈ Ioc (0 : ℝ) 1
  /-- It is all of the edge if a vertex is at the end. -/
  scale_end : ∀ e v, G.target e = Sum.inl v → scale e = 1
  /-- The vertices are moved by the map. -/
  vertex_eq : ∀ v, G'.vertex (vertexMap v) = R (G.vertex v)
  /-- The edges are moved by the map. -/
  edge_eq : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G'.edge (edgeMap e) (scale e * t) = R (G.edge e t)
  /-- The edges keep their colours. -/
  colour_eq : ∀ e, G'.colour (edgeMap e) = G.colour e
  /-- The half-edges correspond, in order. -/
  halfEdges_eq : ∀ v, G'.halfEdges (vertexMap v) =
    (G.halfEdges v).map fun a => (edgeMap a.1, a.2)
  /-- The vertices keep their colours. -/
  vertexColour_eq : ∀ v, ∃ he : G.ends v = G'.ends (vertexMap v),
    G.vertexColour v ≫ eqToHom (congrArg (endsObject id) he) = G'.vertexColour (vertexMap v)
  /-- All vertices of the bigger graph in `R '' U` come from the part. -/
  vertex_cover : ∀ v', G'.vertex v' ∈ R '' U → ∃ v, vertexMap v = v'
  /-- All points of edges of the bigger graph in `R '' U` come from the part. -/
  edge_cover : ∀ e', ∀ t ∈ Icc (0 : ℝ) 1, G'.edge e' t ∈ R '' U →
    ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, G'.edge e' t = R (G.edge e s)

omit [TopologicalSpace S] in
/-- The picture of a vertex with equal ends and colour is presented alike. -/
theorem GraphData.presents_vertex_congr {G : GraphData B} {h : ℂ → S} {L L' : List (TangleEnd C)}
    (he : L = L') {φ : 𝟙_ C ⟶ endsObject id L} {φ' : 𝟙_ C ⟶ endsObject id L'}
    (hc : φ ≫ eqToHom (congrArg (endsObject id) he) = φ')
    (hp : G.Presents h (.vertex [] [] .empty L φ)) :
    G.Presents h (.vertex [] [] .empty L' φ') := by
  subst he
  simpa [← hc] using hp

namespace GraphData.PartMap

variable {G : GraphData B} {G' : GraphData B'} {R : S → S'} {U : Set S}

omit [TopologicalSpace S] in
/-- The part of a parameter is a parameter. -/
theorem scale_mul_mem (P : G.PartMap G' R U) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P.scale e * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (P.scale_mem e).1.le ht.1, mul_le_one₀ (P.scale_mem e).2 ht.1 ht.2⟩

omit [TopologicalSpace S] in
/-- Pictures presented by the part are presented by the bigger graph in the image disc, provided
the map is injective on a set that holds the part. -/
theorem presentsOn (P : G.PartMap G' R U) {V : Set S} (hR : InjOn R V) (hUV : U ⊆ V)
    (hGe : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ V) (hGv : ∀ v, G.vertex v ∈ V)
    (hmem : ∀ v a, a ∈ G.halfEdges v → a.2 = false → G.target a.1 = Sum.inl v)
    {h : ℂ → S} (hU : MapsTo h unitSquare U) {L : List (TangleEnd C)} {N : SlicedNet C L}
    (hp : G.Presents h N) : G'.Presents (R ∘ h) N := by
  have himg : (R ∘ h) '' unitSquare ⊆ R '' U := by
    rw [image_comp]; exact image_mono (image_subset_iff.2 hU)
  have hrun : ∀ s e φ, G.RunsAlong h s e φ →
      G'.RunsAlong (R ∘ h) s (P.edgeMap e) fun t => P.scale e * φ t :=
    fun s e φ ⟨hc, h1, h2, h3, h4⟩ => ⟨hc.trans (P.colour_eq e).symm,
      fun a ha b hb hab => mul_lt_mul_of_pos_left (h1 ha hb hab) (P.scale_mem e).1,
      continuousOn_const.mul h2, fun t ht => P.scale_mul_mem e (h3 ht),
      fun t ht => (P.edge_eq e _ (h3 ht)).trans (congrArg R (h4 t ht))⟩
  refine ⟨fun s hs => ?_, fun e' t ht hm => ?_, fun w hw => ?_, fun v' hv => ?_⟩
  · obtain ⟨e, φ, h'⟩ := hp.segment s hs
    exact ⟨_, _, hrun s e φ h'⟩
  · obtain ⟨e, s, hs, he⟩ := P.edge_cover e' t ht (himg hm)
    obtain ⟨z, hz, hze⟩ := hm
    obtain ⟨σ, hσ, u, hu, hσu⟩ := hp.edge_mem e s hs
      ⟨z, hz, hR (hUV (hU hz)) (hGe e s hs) (hze.trans he)⟩
    exact ⟨σ, hσ, u, hu, he.trans (congrArg R hσu)⟩
  · obtain ⟨v, hv, he, hc, hseg⟩ := hp.vertex w hw
    obtain ⟨he', hc'⟩ := P.vertexColour_eq v
    refine ⟨P.vertexMap v, (P.vertex_eq v).trans (congrArg R hv), he'.symm.trans he, ?_,
      fun i => ?_⟩
    · rw [← hc', Category.assoc, eqToHom_trans]
      exact hc
    · obtain ⟨⟨e, d⟩, φ, ha, hr, hend⟩ := hseg i
      refine ⟨(P.edgeMap e, d), _, by simp [P.halfEdges_eq, ha], hrun _ _ _ hr, ?_⟩
      rcases d
      · have := P.scale_end e v (hmem v (e, false) (List.mem_of_getElem? ha) rfl)
        simpa [this] using hend
      · simpa using Or.inr hend
  · obtain ⟨v, rfl⟩ := P.vertex_cover v' (himg hv)
    obtain ⟨z, hz, hze⟩ := hv
    obtain ⟨w, hw, hvw⟩ := hp.vertex_mem v
      ⟨z, hz, hR (hUV (hU hz)) (hGv v) (hze.trans (P.vertex_eq v))⟩
    exact ⟨w, hw, (P.vertex_eq v).trans (congrArg R hvw)⟩

/-- Pictures presented by the part are presented by the bigger graph in the image disc. -/
theorem presents (P : G.PartMap G' R U) (hR : Function.Injective R)
    (hmem : ∀ v a, a ∈ G.halfEdges v → a.2 = false → G.target a.1 = Sum.inl v)
    {h : ℂ → S} (hU : MapsTo h unitSquare U) {L : List (TangleEnd C)} {N : SlicedNet C L}
    (hp : G.Presents h N) : G'.Presents (R ∘ h) N :=
  P.presentsOn hR.injOn (subset_univ U) (fun _ _ _ => mem_univ _) (fun _ => mem_univ _) hmem hU hp

variable {o : SurfaceOrientation S} {G₁ G₂ : ColouredGraph o U B} {G₁' G₂' : GraphData B'}

/-- Agreement outside a set is inherited from the parts by bigger graphs that are equal apart
from them. -/
theorem occursOutside (P₁ : G₁.toGraphData.PartMap G₁' R U)
    (P₂ : G₂.toGraphData.PartMap G₂' R U) {K : Set S}
    (hK : G₁.OccursOutside G₂.toGraphData K)
    (hleg : ∀ e b, G₁.target e = Sum.inr b → ∀ e₂, G₂.target e₂ = Sum.inr b →
      P₂.scale e₂ = P₁.scale e ∧ ∀ t ∈ Icc (P₁.scale e) 1,
        G₂'.edge (P₂.edgeMap e₂) t = G₁'.edge (P₁.edgeMap e) t)
    (hother : ∀ e', e' ∉ range P₁.edgeMap → ∃ e'', G₂'.colour e'' = G₁'.colour e' ∧
      EqOn (G₂'.edge e'') (G₁'.edge e') (Icc 0 1))
    (hvertex : ∀ v', v' ∉ range P₁.vertexMap → ∃ v'', G₂'.vertex v'' = G₁'.vertex v' ∧
      ∃ he : G₁'.ends v' = G₂'.ends v'',
        G₁'.vertexColour v' ≫ eqToHom (congrArg (endsObject id) he) = G₂'.vertexColour v'' ∧
        ∀ (i : ℕ) a, (G₁'.halfEdges v')[i]? = some a →
          ∃ a', (G₂'.halfEdges v'')[i]? = some a' ∧
            ∃ ε ∈ Ioc (0 : ℝ) 1, EqOn (G₂'.germ a') (G₁'.germ a) (Icc 0 ε)) :
    G₁'.OccursOutside G₂' (R '' K) := by
  have hnotvertex : ∀ (v : Fin G₂.numVertices) b, G₂.vertex v ≠ B.point b := fun v b hvb => by
    obtain ⟨h, hh, hv, -⟩ := G₂.star v
    obtain ⟨z, hz, hze⟩ := hv
    exact (hh.mapsTo hz).2 ⟨b, hvb.symm.trans hze.symm⟩
  refine ⟨fun e' a ha b hb hab hav => ?_, fun v' hv' => ?_⟩
  · by_cases hr : e' ∈ range P₁.edgeMap
    swap
    · obtain ⟨e'', hc, he⟩ := hother e' hr
      exact ⟨e'', id, hc, strictMonoOn_id, continuousOn_id,
        fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
        fun t ht => he ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩⟩
    obtain ⟨e, rfl⟩ := hr
    set σ := P₁.scale e with hσ
    have hσ0 : 0 < σ := (P₁.scale_mem e).1
    have hσ1 : σ ≤ 1 := (P₁.scale_mem e).2
    have havoid : ∀ t ∈ Icc (0 : ℝ) 1, σ * t ∈ Icc a b → G₁.edge e t ∉ K := fun t ht htab hK' =>
      hav _ htab ⟨_, hK', (P₁.edge_eq e t ht).symm⟩
    have hmem : ∀ t ∈ Icc (0 : ℝ) σ, t / σ ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨div_nonneg ht.1 hσ0.le, (div_le_one hσ0).2 ht.2⟩
    rcases le_or_gt b σ with hbσ | hbσ
    · obtain ⟨e₂, ψ, hc, h1, h2, h3, h4⟩ := hK.1 e (a / σ) (hmem a ⟨ha.1, hab.le.trans hbσ⟩)
        (b / σ) (hmem b ⟨hb.1, hbσ⟩) ((div_lt_div_iff_of_pos_right hσ0).2 hab) fun t ht =>
          havoid t ⟨(div_nonneg ha.1 hσ0.le).trans ht.1, ht.2.trans (hmem b ⟨hb.1, hbσ⟩).2⟩
            ⟨(div_le_iff₀' hσ0).1 ht.1, (le_div_iff₀' hσ0).1 ht.2⟩
      have hin : MapsTo (fun t => t / σ) (Icc a b) (Icc (a / σ) (b / σ)) := fun t ht =>
        ⟨(div_le_div_iff_of_pos_right hσ0).2 ht.1, (div_le_div_iff_of_pos_right hσ0).2 ht.2⟩
      refine ⟨P₂.edgeMap e₂, fun t => P₂.scale e₂ * ψ (t / σ),
        (P₂.colour_eq e₂).trans (hc.trans (P₁.colour_eq e).symm), fun x hx y hy hxy =>
          mul_lt_mul_of_pos_left (h1 (hin hx) (hin hy) ((div_lt_div_iff_of_pos_right hσ0).2 hxy))
            (P₂.scale_mem e₂).1,
        continuousOn_const.mul (h2.comp (continuousOn_id.div_const σ) hin),
        fun t ht => P₂.scale_mul_mem e₂ (h3 (hin ht)), fun t ht => ?_⟩
      rw [P₂.edge_eq e₂ _ (h3 (hin ht)), h4 _ (hin ht),
        ← P₁.edge_eq e _ (hmem t ⟨ha.1.trans ht.1, ht.2.trans hbσ⟩), ← hσ,
        mul_div_cancel₀ _ hσ0.ne']
    · obtain ⟨q, hq⟩ : ∃ q, G₁.target e = Sum.inr q := by
        rcases htgt : G₁.target e with v | q
        · exact absurd (P₁.scale_end e v htgt) (by linarith [hb.2])
        · exact ⟨q, rfl⟩
      obtain ⟨e₂, he₂, huniq⟩ := G₂.existsUnique_leg q
      obtain ⟨hscale, hrest⟩ := hleg e q hq e₂ he₂
      have hcol : G₂'.colour (P₂.edgeMap e₂) = G₁'.colour (P₁.edgeMap e) := by
        rw [P₂.colour_eq, P₁.colour_eq, G₂.leg_colour e₂ q he₂, G₁.leg_colour e q hq]
      rcases le_or_gt σ a with haσ | haσ
      · exact ⟨P₂.edgeMap e₂, id, hcol, strictMonoOn_id, continuousOn_id,
          fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
          fun t ht => hrest t ⟨haσ.trans ht.1, ht.2.trans hb.2⟩⟩
      have haσ' := hmem a ⟨ha.1, haσ.le⟩
      obtain ⟨e₃, ψ, hc, h1, h2, h3, h4⟩ := hK.1 e (a / σ) haσ' 1 (by simp)
        ((div_lt_one hσ0).2 haσ) fun t ht => havoid t ⟨haσ'.1.trans ht.1, ht.2⟩
          ⟨(div_le_iff₀' hσ0).1 ht.1, (mul_le_of_le_one_right hσ0.le ht.2).trans hbσ.le⟩
      have hmax : (1 : ℝ) ∈ Icc (a / σ) 1 := ⟨haσ'.2, le_rfl⟩
      have hend : G₂.edge e₃ (ψ 1) = B.point q := by
        rw [h4 1 hmax, G₁.edge_one e, hq]
        rfl
      have hψ1 : ψ 1 = 1 := by
        rcases eq_or_lt_of_le (h3 hmax).2 with h | h
        · exact h
        rcases eq_or_lt_of_le (h3 hmax).1 with h0 | h0
        · rw [← h0, G₂.edge_zero] at hend
          exact absurd hend (hnotvertex _ q)
        · exact absurd (Or.inr ⟨q, hend.symm⟩) (G₂.edge_mem e₃ _ ⟨h0, h⟩).2
      obtain rfl : e₃ = e₂ := by
        refine huniq e₃ ?_
        rw [hψ1, G₂.edge_one] at hend
        rcases htgt : G₂.target e₃ with v | q'
        · exact absurd (by simpa [htgt] using hend) (hnotvertex v q)
        · exact congrArg Sum.inr (B.point_injective (by simpa [htgt] using hend))
      let χ : ℝ → ℝ := fun t => if t ≤ σ then σ * ψ (t / σ) else t
      have hin : ∀ t ∈ Icc a b, t ≤ σ → t / σ ∈ Icc (a / σ) 1 := fun t ht h =>
        ⟨(div_le_div_iff_of_pos_right hσ0).2 ht.1, (div_le_one hσ0).2 h⟩
      refine ⟨P₂.edgeMap e₃, χ, hcol, fun x hx y hy hxy => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · by_cases hyσ : y ≤ σ
        · simp only [χ, hyσ, hxy.le.trans hyσ, if_true]
          exact mul_lt_mul_of_pos_left (h1 (hin x hx (hxy.le.trans hyσ)) (hin y hy hyσ)
            ((div_lt_div_iff_of_pos_right hσ0).2 hxy)) hσ0
        · by_cases hxσ : x ≤ σ
          · simp only [χ, hyσ, hxσ, if_true, if_false]
            exact (mul_le_of_le_one_right hσ0.le (h3 (hin x hx hxσ)).2).trans_lt (not_le.1 hyσ)
          · simpa [χ, hyσ, hxσ] using hxy
      · refine (ContinuousOn.if (s := Icc a b) (p := fun t => t ≤ σ) ?_ ?_ ?_ :
          ContinuousOn χ (Icc a b))
        · intro t ht
          obtain rfl : t = σ := by
            simpa [frontier_Iic, show {t | t ≤ σ} = Iic σ from rfl] using ht.2
          simp [div_self hσ0.ne', hψ1]
        · refine continuousOn_const.mul (h2.comp (continuousOn_id.div_const σ) fun t ht => ?_)
          exact hin t ht.1 (by simpa [show {t | t ≤ σ} = Iic σ from rfl] using ht.2)
        · exact continuousOn_id
      · by_cases htσ : t ≤ σ
        · simp only [χ, htσ, if_true]
          exact ⟨mul_nonneg hσ0.le (h3 (hin t ht htσ)).1,
            (mul_le_of_le_one_right hσ0.le (h3 (hin t ht htσ)).2).trans hσ1⟩
        · simpa [χ, htσ] using And.intro (ha.1.trans ht.1) (ht.2.trans hb.2)
      · by_cases htσ : t ≤ σ
        · simp only [χ, htσ, if_true]
          rw [show σ * ψ (t / σ) = P₂.scale e₃ * ψ (t / σ) by rw [hscale]]
          rw [P₂.edge_eq e₃ _ (h3 (hin t ht htσ)), h4 _ (hin t ht htσ),
            ← P₁.edge_eq e _ (hmem t ⟨ha.1.trans ht.1, htσ⟩), ← hσ, mul_div_cancel₀ _ hσ0.ne']
        · simp only [χ, htσ, if_false]
          exact hrest t ⟨(not_le.1 htσ).le, ht.2.trans hb.2⟩
  · by_cases hr : v' ∈ range P₁.vertexMap
    swap
    · obtain ⟨v'', hv, he, hc, hg⟩ := hvertex v' hr
      refine ⟨v'', hv, he, hc, fun i a ha => ?_⟩
      obtain ⟨a', ha', ε, hε, hEq⟩ := hg i a ha
      exact ⟨a', ha', ε, hε, id, rfl, strictMonoOn_id, continuousOn_id,
        fun t ht => ⟨ht.1, ht.2.trans hε.2⟩, hEq⟩
    obtain ⟨v, rfl⟩ := hr
    obtain ⟨v₂, hv₂, he, hc, hg⟩ := hK.2 v fun h => hv' ⟨_, h, (P₁.vertex_eq v).symm⟩
    obtain ⟨he₁, hc₁⟩ := P₁.vertexColour_eq v
    obtain ⟨he₂, hc₂⟩ := P₂.vertexColour_eq v₂
    refine ⟨P₂.vertexMap v₂, by rw [P₂.vertex_eq, P₁.vertex_eq, hv₂],
      he₁.symm.trans (he.trans he₂), ?_, fun i a ha => ?_⟩
    · rw [← hc₁, ← hc₂, ← hc]
      simp
    obtain ⟨⟨e, d⟩, hd, rfl⟩ : ∃ a₀, (G₁.halfEdges v)[i]? = some a₀ ∧
        (P₁.edgeMap a₀.1, a₀.2) = a := by
      rw [P₁.halfEdges_eq, List.getElem?_map, Option.map_eq_some_iff] at ha
      exact ha
    obtain ⟨⟨e₂, d₂⟩, hd₂, ε, hε, ψ, hψ0, h1, h2, h3, h4⟩ := hg i (e, d) hd
    have hdd : d₂ = d := by
      have h' := congrArg (fun l => (l[i]?).map Prod.snd) he
      simpa [GraphData.ends, hd, hd₂] using h'.symm
    subst hdd
    refine ⟨(P₂.edgeMap e₂, d₂), by simp [P₂.halfEdges_eq, hd₂], P₁.scale e * ε,
      ⟨mul_pos (P₁.scale_mem e).1 hε.1, mul_le_one₀ (P₁.scale_mem e).2 hε.1.le hε.2⟩,
      fun t => P₂.scale e₂ * ψ (t / P₁.scale e), by simp [hψ0], ?_⟩
    have hσ0 := (P₁.scale_mem e).1
    have hin : MapsTo (fun t => t / P₁.scale e) (Icc 0 (P₁.scale e * ε)) (Icc 0 ε) := fun t ht =>
      ⟨div_nonneg ht.1 hσ0.le, (div_le_iff₀' hσ0).2 ht.2⟩
    refine ⟨fun x hx y hy hxy => mul_lt_mul_of_pos_left (h1 (hin hx) (hin hy)
        ((div_lt_div_iff_of_pos_right hσ0).2 hxy)) (P₂.scale_mem e₂).1,
      continuousOn_const.mul (h2.comp (continuousOn_id.div_const _) hin),
      fun t ht => P₂.scale_mul_mem e₂ (h3 (hin ht)), fun t ht => ?_⟩
    have hu : t / P₁.scale e ∈ Icc (0 : ℝ) 1 := ⟨(hin ht).1, (hin ht).2.trans hε.2⟩
    have key := congrArg R (h4 _ (hin ht))
    rcases d₂
    · have s₁ := P₁.scale_end e v ((G₁.mem_halfEdges v (e, false)).1 (List.mem_of_getElem? hd))
      have s₂ := P₂.scale_end e₂ v₂
        ((G₂.mem_halfEdges v₂ (e₂, false)).1 (List.mem_of_getElem? hd₂))
      simp only [s₁, div_one] at key hu ⊢
      have hw := h3 (x := t) (by simpa [s₁] using hin ht)
      have e₁' := P₁.edge_eq e (1 - t) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
      have e₂' := P₂.edge_eq e₂ (1 - ψ t) ⟨sub_nonneg.2 hw.2, sub_le_self _ hw.1⟩
      simp only [GraphData.germ, cond_false, s₁, s₂, one_mul] at key e₁' e₂' ⊢
      rw [e₁', e₂', key]
    · simp only [GraphData.germ, cond_true] at key ⊢
      rw [P₂.edge_eq e₂ _ (h3 (hin ht)), key, ← P₁.edge_eq e _ hu, mul_div_cancel₀ _ hσ0.ne']

end GraphData.PartMap

end Canon.StringNet
