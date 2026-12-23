/-
A triangulated extended surface subdivided at a chord.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.CentreSubdivision
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.CentredNets
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.SurfaceOrders

/-!
# A triangulated extended surface subdivided at a chord

A chord is a simplex off the circles with all vertices on them.  Its barycentre can be made the
last vertex: this gives an extended surface on the same surface, with the circles cut as before
and with fewer chords and an isomorphic space.

## Main results

* `ShortProofs.TuraevViroExtended.chords`: the chords of a triangulated extended surface.
* `ShortProofs.TuraevViroExtended.exists_subdivision`: the surface subdivided at a chord.
-/

open BordismB TuraevViro AbstractSimplicialComplex CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} (T : SurfaceTriangulation reversed S p)

/-- The simplices off the circles with all vertices on the circles. -/
def chords : Set (Finset (Fin T.triangulation.numVertices)) :=
  {a | a ∈ T.triangulation.faces ∧ (∀ v ∈ a, T.OnCircles {v}) ∧ ¬ T.OnCircles a}

/-- A surface without chords is chord-free. -/
theorem isChordFree_of_chords_eq_empty (h : chords T = ∅) : T.IsChordFree := fun a ha hv => by
  by_contra hc
  exact (h ▸ (⟨ha, hv, hc⟩ : a ∈ chords T) : a ∈ (∅ : Set _))

variable {T}

/-- A chord has two vertices or three. -/
theorem card_of_mem_chords {σ : Finset (Fin T.triangulation.numVertices)} (hσ : σ ∈ chords T) :
    1 < σ.card ∧ σ.card ≤ 3 := by
  refine ⟨?_, T.closure.card_le_three σ hσ.1⟩
  by_contra hc
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1
    (le_antisymm (not_lt.1 hc) (Finset.card_pos.2 (T.triangulation.nonempty_of_mem σ hσ.1)))
  exact hσ.2.2 (hv ▸ hσ.2.1 v (hv ▸ Finset.mem_singleton_self v))

variable {σ : Finset (Fin T.triangulation.numVertices)} {h2 : 1 < σ.card}
  {hσ : σ ∈ T.triangulation.faces}
  {g : (centreComplex T.triangulation.complex σ h2 hσ).stdRealization ≃ₜ
    T.triangulation.complex.stdRealization}
  (hg : ∀ f, (g f : Fin T.triangulation.numVertices → ℝ) =
    stellarMap σ (f : Fin (T.triangulation.numVertices + 1) → ℝ))

include hg in
/-- The pieces of the positively ordered triangles are those of the subdivided surface. -/
theorem isCentredOrder_subdivideAt (hchord : ¬ T.OnCircles σ) :
    Surfaces.IsCentredOrder T.triangulation.complex.toPreAbstractSimplicialComplex
      {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
      (subdivideAt (g := g)).complex.toPreAbstractSimplicialComplex
      {s : Fin 3 → Fin (T.triangulation.numVertices + 1) |
        (subdivideAt (g := g)).IsPositiveOrdering (orientBy reversed S.orientation) s} σ := by
  classical
  have hcoh := isCoherent_positive T
  have htr : ∀ a b c : Fin T.triangulation.numVertices,
      oldTrace ({a.castSucc, b.castSucc, c.castSucc} : Finset _) = {a, b, c} := fun a b c => by
    ext i
    simp
  have himg : ∀ a b c : Fin T.triangulation.numVertices,
      Finset.univ.image ![a, b, c] = {a, b, c} := fun a b c => by
    ext i
    simp [Fin.exists_fin_succ, eq_comm]
  have hcover : ∀ s ∈ (centreComplex T.triangulation.complex σ h2 hσ).faces, s.card = 3 →
      ∃ a b c, T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) ![a, b, c] ∧
        ((¬ σ ⊆ {a, b, c} ∧ s = {a.castSucc, b.castSucc, c.castSucc}) ∨
          (σ ⊆ {a, b, c} ∧ c ∈ σ ∧ s = {a.castSucc, b.castSucc, Fin.last _})) := by
    rintro s ⟨-, hns, hf⟩ h3
    have hsplit : s = (oldTrace s).map Fin.castSuccEmb ∪
        (if Fin.last T.triangulation.numVertices ∈ s then {Fin.last _} else ∅) := by
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · split_ifs with h <;> simp [h, Fin.castSucc_ne_last]
      · split_ifs with h <;> simp [Fin.castSucc_ne_last]
    by_cases hm : Fin.last T.triangulation.numVertices ∈ s
    · rw [if_pos hm] at hf hsplit
      have hc2 : (oldTrace s).card = 2 := by
        have := congrArg Finset.card hsplit
        rw [Finset.card_union_of_disjoint (by simp [Fin.castSucc_ne_last]), Finset.card_map,
          Finset.card_singleton] at this
        omega
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc2
      obtain ⟨c, hc, hcn⟩ := Finset.not_subset.1 hns
      have hca : c ≠ a := fun e => hcn (he ▸ by simp [e])
      have hcb : c ≠ b := fun e => hcn (he ▸ by simp [e])
      have hle := T.closure.card_le_three _ hf
      have hset : oldTrace s ∪ σ = {a, b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [Finset.mem_union_left _ (he ▸ by simp), Finset.mem_union_left _ (he ▸ by simp),
            Finset.mem_union_right _ hc]
        · exact hle.trans_eq (Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩).symm
      have hsub : σ ⊆ {a, b, c} := hset ▸ Finset.subset_union_right
      have hs : s = {a.castSucc, b.castSucc, Fin.last _} := by
        rw [hsplit, he]
        ext j
        simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Fin.coe_castSuccEmb]
        tauto
      rcases hcoh.positive a b c hab hca.symm hcb.symm (hset ▸ hf) with hp | hp
      · exact ⟨a, b, c, hp, Or.inr ⟨hsub, hc, hs⟩⟩
      · refine ⟨b, a, c, hcoh.rotate _ _ _ (hcoh.rotate _ _ _ hp), Or.inr ⟨?_, hc, ?_⟩⟩
        · rwa [Finset.insert_comm]
        · rwa [Finset.insert_comm]
    · rw [if_neg hm] at hf hsplit
      rw [Finset.union_empty] at hsplit
      obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.1
        (show (oldTrace s).card = 3 by
          have := congrArg Finset.card hsplit
          rw [Finset.card_map] at this
          omega)
      have hs : s = {a.castSucc, b.castSucc, c.castSucc} := by
        rw [hsplit, he]
        simp
      rcases hcoh.positive a b c hab hac hbc (he ▸ hf) with hp | hp
      · exact ⟨a, b, c, hp, Or.inl ⟨he ▸ hns, hs⟩⟩
      · refine ⟨a, c, b, hp, Or.inl ⟨?_, ?_⟩⟩
        · rw [Finset.pair_comm]
          exact he ▸ hns
        · rw [Finset.pair_comm]
          exact hs
  refine
    { coherent := hcoh
      rotate := fun a b c h => positive_rotate (T := subdivideAt (g := g)) h
      triangle := fun a b c h => positive_triangle (T := subdivideAt (g := g)) h
      asymm := fun a b c h => positive_asymm (T := subdivideAt (g := g)) h
      two_le := h2
      mem_faces := hσ
      card_le_three := fun s hs => ?_
      old := fun a b c hp hns => ?_
      new := fun a b c hp hs hc => ?_
      cover := hcover
      edge_old := fun a b hf => ?_
      edge_new := fun a hf => ?_
      inner := fun d hd hfree => hchord (hd ▸ onCircles_of_isFree T hfree) }
  · obtain ⟨-, hns, hf⟩ := hs
    have hle : s.card ≤ (oldTrace s).card +
        (if Fin.last T.triangulation.numVertices ∈ s then 1 else 0) := by
      have hsub : s ⊆ (oldTrace s).map Fin.castSuccEmb ∪
          (if Fin.last T.triangulation.numVertices ∈ s then {Fin.last _} else ∅) := fun j hj => by
        refine Fin.lastCases (fun hj => ?_) (fun i hi => ?_) j hj
        · simp [hj]
        · simp [hi]
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_map]
      split_ifs <;> simp
    by_cases hm : Fin.last T.triangulation.numVertices ∈ s
    · rw [if_pos hm] at hf hle
      have hlt : (oldTrace s).card < (oldTrace s ∪ σ).card := Finset.card_lt_card
        ⟨Finset.subset_union_left, fun h => hns (Finset.subset_union_right.trans h)⟩
      have := T.closure.card_le_three _ hf
      omega
    · rw [if_neg hm] at hf hle
      exact hle.trans (T.closure.card_le_three _ hf)
  · have h := isPositiveOrdering_centre_old hg hp (by rw [himg]; exact hns)
    rwa [show (fun l => (![a, b, c] l).castSucc) = ![a.castSucc, b.castSucc, c.castSucc] by
      funext l; fin_cases l <;> rfl] at h
  · have h := isPositiveOrdering_centre_new hg hp (i := 2) (by simpa using hc)
      (by rw [himg]; exact hs)
    rwa [show Function.update (fun l => (![a, b, c] l).castSucc) 2 (Fin.last _) =
        ![a.castSucc, b.castSucc, Fin.last _] by
      funext l; fin_cases l <;> simp [Function.update]] at h
  · obtain ⟨-, hns, hf⟩ := hf
    have : oldTrace ({a.castSucc, b.castSucc} : Finset _) = {a, b} := by
      ext i
      simp
    rw [if_neg (by simp [(Fin.castSucc_ne_last _).symm]), this] at hf
    exact ⟨hf, this ▸ hns⟩
  · obtain ⟨-, -, hf⟩ := hf
    have : oldTrace ({a.castSucc, Fin.last _} : Finset _) = {a} := by
      ext i
      simp [Fin.castSucc_ne_last]
    rwa [if_pos (by simp), this, ← Finset.insert_eq] at hf

include hg in
/-- A point off the open star of `σ` keeps its coordinates. -/
theorem subdivideAt_map_castSucc {x : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    {i₀ : Fin T.triangulation.numVertices} (hi₀ : i₀ ∈ σ)
    (h0 : (x : Fin T.triangulation.numVertices → ℝ) i₀ = 0) :
    ∃ hx' : (stdSimplex.map Fin.castSucc x : Fin (T.triangulation.numVertices + 1) → ℝ) ∈
        (subdivideAt (g := g)).complex.stdRealization,
      (subdivideAt (g := g)).toHomeomorph ⟨_, hx'⟩ = T.triangulation.toHomeomorph ⟨_, hx⟩ := by
  classical
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
  have hsupp : (Finset.univ.filter fun i => (x : Fin T.triangulation.numVertices → ℝ) i ≠ 0) ⊆ t :=
    fun i hi => by
      by_contra hit
      exact (Finset.mem_filter.1 hi).2 (hxt.2 i hit)
  set u := Finset.univ.filter fun i => (x : Fin T.triangulation.numVertices → ℝ) i ≠ 0 with hu
  have hne : u.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    refine one_ne_zero (x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    by_contra hi
    exact absurd (he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) (Finset.notMem_empty i)
  have htr : oldTrace (u.map Fin.castSuccEmb) = u := by
    ext i
    simp
  have hface : u.map Fin.castSuccEmb ∈
      (centreComplex T.triangulation.complex σ h2 hσ).faces := by
    refine ⟨hne.map, fun h => ?_, ?_⟩
    · rw [htr] at h
      exact (Finset.mem_filter.1 (h hi₀)).2 h0
    · rw [if_neg (by simp [Fin.castSucc_ne_last]), htr]
      exact T.triangulation.down_closed t ht _ hsupp hne
  have hlast : (stdSimplex.map Fin.castSucc x : Fin (T.triangulation.numVertices + 1) → ℝ)
      (Fin.last _) = 0 :=
    map_apply_of_notMem _ fun l => Fin.castSucc_ne_last _
  refine ⟨closedFace_subset_realization _ hface ⟨(stdSimplex.map Fin.castSucc x).2, fun j => ?_⟩,
    congrArg T.triangulation.toHomeomorph (Subtype.ext ((hg _).trans (funext fun i => ?_)))⟩
  · refine Fin.lastCases (fun _ => hlast) (fun i hi => ?_) j
    rw [map_apply_of_injective (Fin.castSucc_injective _)]
    by_contra hxi
    exact hi (Finset.mem_map.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩, rfl⟩)
  · show (stdSimplex.map Fin.castSucc x : Fin (T.triangulation.numVertices + 1) → ℝ) i.castSucc +
      (if i ∈ σ then (stdSimplex.map Fin.castSucc x : Fin (T.triangulation.numVertices + 1) → ℝ)
        (Fin.last _) / σ.card else 0) = _
    rw [hlast, zero_div, ite_self, add_zero, map_apply_of_injective (Fin.castSucc_injective _)]

/-- The closed vertex is the one point with weight one at it. -/
theorem eq_single_of_mem_closedFace {m : ℕ} {y : Fin m → ℝ} {v : Fin m}
    (hy : y ∈ closedFace ({v} : Finset (Fin m))) : y = Pi.single v 1 := by
  classical
  have hv : y v = 1 := by
    rw [← hy.1.2, Finset.sum_eq_single v (fun j _ hj => hy.2 j (by simpa using hj)) (by simp)]
  funext i
  by_cases hi : i = v
  · rw [hi, hv, Pi.single_eq_same]
  · rw [hy.2 i (by simpa using hi), Pi.single_eq_of_ne hi]

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The surface subdivided at a chord** cuts the circles alike, has fewer chords and an
isomorphic space. -/
theorem exists_subdivision
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {σ : Finset (Fin T.triangulation.numVertices)} (hσc : σ ∈ chords T) :
    ∃ T₁ : SurfaceTriangulation reversed S p, T₁.AgreeOnCircles T ∧
      (chords T₁).ncard < (chords T).ncard ∧ ∀ Y : ι → Center C, Nonempty
        (LinearMap.range (T₁.closure.projector k Y r) ≃ₗ[k]
          LinearMap.range (T.closure.projector k Y r)) := by
  classical
  obtain ⟨h2, -⟩ := card_of_mem_chords hσc
  have hσ := hσc.1
  obtain ⟨g, hg⟩ := exists_centreHomeomorph T.triangulation.complex σ h2 hσ
  have hord := isCentredOrder_subdivideAt (T := T) hg hσc.2.2
  obtain ⟨S₁⟩ := hord.nonempty_discClosure T.closure
  have hsmooth : (subdivideAt (g := g)).IsSmoothlyOrientable (orientBy reversed S.orientation)
      id 2 := fun s hs => by
    refine ⟨hord.card_le_three s hs, fun h3 => ?_⟩
    obtain ⟨a, b, c, hp, ⟨hns, e⟩ | ⟨hsub, hc, e⟩⟩ := hord.cover s hs h3
    · refine ⟨![a.castSucc, b.castSucc, c.castSucc], ?_, hord.old a b c hp hns⟩
      rw [e]
      ext z
      simp [Fin.exists_fin_succ, eq_comm]
    · refine ⟨![a.castSucc, b.castSucc, Fin.last _], ?_, hord.new a b c hp hsub hc⟩
      rw [e]
      ext z
      simp [Fin.exists_fin_succ, eq_comm]
  have hpoint : ∀ v : Fin T.triangulation.numVertices, ∀ y,
      y ∈ (subdivideAt (g := g)).simplex {v.castSucc} ↔ y ∈ T.triangulation.simplex {v} := by
    intro v y
    let x : stdSimplex ℝ (Fin T.triangulation.numVertices) := stdSimplex.vertex v
    have hx : (x : Fin T.triangulation.numVertices → ℝ) ∈
        closedFace ({v} : Finset (Fin T.triangulation.numVertices)) :=
      ⟨x.2, fun i hi => Pi.single_eq_of_ne (by simpa using hi) _⟩
    obtain ⟨i₀, hi₀, hiv⟩ := Finset.exists_mem_ne h2 v
    obtain ⟨hx', he⟩ := subdivideAt_map_castSucc hg
      (closedFace_subset_realization _ (T.triangulation.singleton_mem v) hx) hi₀
      (hx.2 i₀ (by simpa using hiv))
    have hz : (stdSimplex.map Fin.castSucc x : Fin (T.triangulation.numVertices + 1) → ℝ) =
        Pi.single v.castSucc 1 := by
      rw [stdSimplex.map_vertex]
      rfl
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨(x : Fin T.triangulation.numVertices → ℝ),
        closedFace_subset_realization T.triangulation.complex (T.triangulation.singleton_mem v) hx⟩,
        hx, ?_⟩
      rw [← he]
      exact congrArg _ (Subtype.ext (hz.trans (eq_single_of_mem_closedFace hw).symm))
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨_, hx'⟩, ?_, he.trans (congrArg _ (Subtype.ext ?_))⟩
      · show (stdSimplex.map Fin.castSucc x : Fin (T.triangulation.numVertices + 1) → ℝ) ∈
          closedFace {v.castSucc}
        rw [hz]
        exact single_mem_closedFace (Finset.mem_singleton_self _)
      · exact (eq_single_of_mem_closedFace hw).symm
  let T₁ : SurfaceTriangulation reversed S p :=
    { triangulation := subdivideAt (g := g)
      smooth := hsmooth
      marked := fun j => (T.marked j).castSucc
      simplex_marked := fun j => (Set.ext (hpoint (T.marked j))).trans (T.simplex_marked j)
      closure := S₁ }
  -- the old vertices on the circles
  have hmap : SurfaceTriangulation.IsCircleMap T T₁ Fin.castSucc := by
    refine ⟨(Fin.strictMono_castSucc).strictMonoOn _, fun x y hxy => ?_⟩
    obtain ⟨hx, he⟩ := hxy
    obtain ⟨i₀, hi₀, h0⟩ : ∃ i ∈ σ, (x : Fin T.triangulation.numVertices → ℝ) i = 0 := by
      by_contra! hcon
      exact hσc.2.2 ⟨x, y, ⟨hx, he⟩, fun i hi => lt_of_le_of_ne (x.2.1 i) (hcon i hi).symm⟩
    obtain ⟨hx', he'⟩ := subdivideAt_map_castSucc hg hx hi₀ h0
    exact ⟨hx', he'.trans he⟩
  refine ⟨T₁, SurfaceTriangulation.AgreeOnCircles.symm (fun _ => ⟨_, hmap⟩), ?_,
    fun Y => nonempty_range_equiv_of_isCentredOrder hord T.closure S₁ k hdim Y r⟩
  -- a new chord is an old one, and `σ` is none
  have hpull : ∀ a ∈ chords T₁, (oldTrace a).map Fin.castSuccEmb = a ∧
      oldTrace a ∈ chords T ∧ oldTrace a ≠ σ := by
    rintro a ⟨hf, hv, hnot⟩
    have hlast : Fin.last T.triangulation.numVertices ∉ a := fun hl => by
      obtain ⟨b, -, hb⟩ := hmap.exists_preimage (hv _ hl)
      have hm : Fin.last T.triangulation.numVertices ∈ b.image Fin.castSucc :=
        hb.symm ▸ Finset.mem_singleton_self _
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
      exact Fin.castSucc_ne_last i hi
    have heq : (oldTrace a).map Fin.castSuccEmb = a := map_filter_castSucc a hlast
    obtain ⟨hne, hns, hK⟩ := hf
    rw [if_neg hlast] at hK
    refine ⟨heq, ⟨hK, fun v hv' => ?_, fun hon => hnot ?_⟩, fun e => hns e.ge⟩
    · obtain ⟨b, hb, hb'⟩ := hmap.exists_preimage (hv v.castSucc (Finset.mem_filter.1 hv').2)
      rwa [show b = {v} from Finset.image_injective (Fin.castSucc_injective _)
        (hb'.trans (Finset.image_singleton _ _).symm)] at hb
    · have := hmap.onCircles_image hon
      rw [show (oldTrace a).image Fin.castSucc = a from
        (Finset.map_eq_image Fin.castSuccEmb _).symm.trans heq] at this
      exact this
  have hle : (chords T₁).ncard ≤ (chords T \ {σ}).ncard :=
    Set.ncard_le_ncard_of_injOn oldTrace (fun a ha => ⟨(hpull a ha).2.1, (hpull a ha).2.2⟩)
      fun a ha b hb e => by rw [← (hpull a ha).1, ← (hpull b hb).1, e]
  exact hle.trans_lt (Set.ncard_sdiff_singleton_lt_of_mem hσc)

end ShortProofs.TuraevViroExtended
