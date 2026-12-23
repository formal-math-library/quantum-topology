/-
Tests for the trace of a surface on the triangles.
-/
import Canon.Published2.NormalSurface.Trace
import Canon.Published2.Triangulation.Carrier.Sanity
import Canon.Export.Knot.NormalPattern.Sanity
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface Published2.Triangulation
open TriangulationCarrierTests (mem_simplex_iff carrier_mem)

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {S : Set X}
  {P : Export.ArcPattern T.complex.toPreAbstractSimplicialComplex}
  {τ : Finset (Fin T.numVertices) × ℤ → X}

/-- A point that two different edges have in common is a vertex. -/
theorem eq_of_mem_inter {e f : Finset (Fin T.numVertices)} (he : e.card = 2) (hf : f.card = 2)
    {q : X} (hqe : q ∈ T.simplex e) (hqf : q ∈ T.simplex f) (hq : ∀ v, q ∉ T.simplex {v}) :
    e = f := by
  rw [mem_simplex_iff] at hqe hqf
  have h2 : 1 < (carrier T q).card := by
    by_contra! h
    obtain ⟨v, hv⟩ := card_eq_one.1
      (h.antisymm (card_pos.2 (T.nonempty_of_mem _ (carrier_mem T q))))
    exact hq v ((mem_simplex_iff T q _).2 hv.subset)
  rw [← eq_of_subset_of_card_le hqe (by omega), ← eq_of_subset_of_card_le hqf (by omega)]

/-- The place of a point is on its edge. -/
theorem place_mem (h : IsTrace T S P τ) {x : Finset (Fin T.numVertices) × ℤ} (hx : x ∈ P.points) :
    τ x ∈ S ∩ T.simplex x.1 := by
  rw [h.inter_edge x.1 (P.edge_mem x hx).1 (P.edge_mem x hx).2]
  exact ⟨x, ⟨hx, rfl⟩, rfl⟩

/-- Different points of the pattern are at different places. -/
theorem place_injOn (h : IsTrace T S P τ) : Set.InjOn τ P.points := by
  intro x hx y hy hxy
  have hmem := place_mem h hx
  have he : x.1 = y.1 := eq_of_mem_inter (P.edge_mem x hx).2 (P.edge_mem y hy).2 hmem.2
    (hxy ▸ (place_mem h hy).2) fun v hv => Set.disjoint_left.1 (h.disjoint_vertex v) hmem.1 hv
  obtain ⟨e, i⟩ := x
  obtain ⟨f, j⟩ := y
  obtain rfl : e = f := he
  obtain ⟨a, b, hlt, rfl⟩ : ∃ a b, a < b ∧ e = {a, b} := by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (P.edge_mem _ hx).2
    rcases hab.lt_or_gt with hab | hab
    · exact ⟨a, b, hab, rfl⟩
    · exact ⟨b, a, hab, pair_comm a b⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd (congrArg (barycentricCoord T · b) hxy) (h.lt_of_lt a b i j hlt hx hy hij).ne
  · rfl
  · exact absurd (congrArg (barycentricCoord T · b) hxy) (h.lt_of_lt a b j i hlt hy hx hij).ne'

/-- The number of points on an edge is the number of points in which the surface meets it. -/
theorem ncard_inter_edge_eq_count (h : IsTrace T S P τ) {e : Finset (Fin T.numVertices)}
    (he : e ∈ T.complex) (he2 : e.card = 2) : (S ∩ T.simplex e).ncard = P.count e := by
  have hset : {x | x ∈ P.points ∧ x.1 = e} = ({x ∈ P.points | x.1 = e} : Finset _) := by
    ext x
    simp
  rw [h.inter_edge e he he2, ((place_injOn h).mono fun x hx => hx.1).ncard_image,
    hset, Set.ncard_coe_finset, Export.ArcPattern.count]

/-- An arc has only two ends. -/
theorem start_eq_of_range_eq [T2Space X] {a b c d : X} {γ : Path a b} {δ : Path c d}
    (hγ : Function.Injective γ) (hδ : Function.Injective δ) (h : Set.range γ = Set.range δ) :
    c = a ∨ c = b := by
  let e := (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
  let g : unitInterval → unitInterval := fun t => e.symm ⟨δ t, h ▸ Set.mem_range_self t⟩
  have hg : ∀ t, γ (g t) = δ t := fun t => congrArg Subtype.val
    (e.apply_symm_apply ⟨δ t, h ▸ Set.mem_range_self t⟩)
  have hc : Continuous g := e.symm.continuous.comp (δ.continuous.subtype_mk _)
  have hi : Function.Injective g := fun s t hst => hδ (by rw [← hg s, ← hg t, hst])
  have hs : Function.Surjective g := fun t => by
    obtain ⟨s, hs⟩ : γ t ∈ Set.range δ := h ▸ Set.mem_range_self t
    exact ⟨s, hγ (by rw [hg, hs])⟩
  have h01 : g 0 = 0 ∨ g 0 = 1 := by
    rcases hc.strictMono_of_inj_boundedOrder' hi with hm | ha
    · obtain ⟨a, ha⟩ := hs 0
      exact Or.inl (((hm.monotone unitInterval.nonneg').trans_eq ha).antisymm unitInterval.nonneg')
    · obtain ⟨b, hb⟩ := hs 1
      exact Or.inr (unitInterval.le_one'.antisymm (hb.symm.trans_le (ha.antitone
        unitInterval.nonneg')))
  refine h01.imp (fun h => ?_) fun h => ?_
  · rw [← δ.source, ← hg, h, γ.source]
  · rw [← δ.source, ← hg, h, γ.target]

/-- The arcs are determined by the surface: two points on the sides of a triangle are the ends of an
arc of the pattern if and only if they are on one component of the surface in the triangle. -/
theorem place_mem_component_iff (h : IsTrace T S P τ) {F : Finset (Fin T.numVertices)}
    (hF : F ∈ T.complex) (h3 : F.card = 3) {x y : Finset (Fin T.numVertices) × ℤ}
    (hx : x ∈ P.points) (hxF : x.1 ⊆ F) (hy : y ∈ P.points) (hyF : y.1 ⊆ F) :
    τ y ∈ connectedComponentIn (S ∩ T.simplex F) (τ x) ↔ y = x ∨ y = P.partner F x := by
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  obtain ⟨γ, hγ, hγC⟩ := h.arc F hF h3 x hx hxF
  have hp := P.partner_mem F x ⟨hF, h3, hx, hxF⟩
  constructor
  · intro hyC
    obtain ⟨δ, hδ, hδC⟩ := h.arc F hF h3 y hy hyF
    rw [← connectedComponentIn_eq hyC, ← hγC] at hδC
    rcases start_eq_of_range_eq hγ hδ hδC.symm with h' | h'
    · exact Or.inl (place_injOn h (mem_coe.2 hy) (mem_coe.2 hx) h')
    · exact Or.inr (place_injOn h (mem_coe.2 hy) (mem_coe.2 hp.2.2.1) h')
  · rintro (rfl | rfl)
    · rw [← hγC]
      exact ⟨0, γ.source⟩
    · rw [← hγC]
      exact ⟨1, γ.target⟩

/-- A set that contains a vertex has no trace: it is not in general position. -/
theorem not_isTrace_of_vertex {X : Type} [TopologicalSpace X] (T : TriangulationB X) (S : Set X)
    (P : Export.ArcPattern T.complex.toPreAbstractSimplicialComplex)
    (τ : Finset (Fin T.numVertices) × ℤ → X) (v : Fin T.numVertices)
    (hv : (S ∩ T.simplex {v}).Nonempty) : ¬ IsTrace T S P τ :=
  fun h => Set.not_disjoint_iff_nonempty_inter.2 hv (h.disjoint_vertex v)

/-- The trace of the empty set has no points. -/
theorem points_eq_empty {X : Type} [TopologicalSpace X] (T : TriangulationB X)
    (P : Export.ArcPattern T.complex.toPreAbstractSimplicialComplex)
    (τ : Finset (Fin T.numVertices) × ℤ → X) (h : IsTrace T ∅ P τ) : P.points = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => (place_mem h hx).1

/-- A set with points in a triangle that meets no edge, such as a circle inside a triangle, is not
described by a pattern. -/
theorem not_isTrace_of_disjoint {F : Finset (Fin T.numVertices)} (hF : F ∈ T.complex)
    (h3 : F.card = 3) (hne : (S ∩ T.simplex F).Nonempty)
    (hS : ∀ e ∈ T.complex, e.card = 2 → Disjoint S (T.simplex e)) : ¬ IsTrace T S P τ := fun h => by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨x, hx, -⟩ := h.exists_arc F hF h3 q hq
  exact Set.disjoint_left.1 (hS x.1 (P.edge_mem x hx).1 (P.edge_mem x hx).2) (place_mem h hx).1
    (place_mem h hx).2

/-! ### Points on an interval -/

/-- Two points inside an interval, numbered in the order from the vertex `0` to the vertex `1`, are
the trace of the pattern with two points. -/
theorem isTrace_pair
    (P : Export.ArcPattern (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex)
    (hP : P.points = {({0, 1}, 0), ({0, 1}, 1)})
    (p q : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) (hp : 0 < p.1 1)
    (hpq : p.1 1 < q.1 1) (hq : q.1 1 < 1) :
    IsTrace (.ofHomeomorph ⊤ (.refl _)) {p, q} P fun x => if x.2 = 0 then p else q := by
  have hcard : ∀ F : Finset (Fin 2), F.card ≠ 3 := by decide
  have hmem : ∀ r : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization,
      r.1 ∈ stdSimplex ℝ (Fin 2) := fun r => by
    obtain ⟨s, hs, hr⟩ := Set.mem_iUnion₂.1 r.2
    exact hr.1
  have hsum : ∀ r : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization, r.1 0 + r.1 1 = 1 :=
    fun r => by simpa using (hmem r).2
  have hpts : ∀ e i, (e, i) ∈ P.points → i = 0 ∨ i = 1 := fun e i h => by
    simp only [hP, mem_insert, mem_singleton, Prod.mk.injEq] at h
    exact h.imp And.right And.right
  constructor
  · intro v
    refine Set.disjoint_left.2 ?_
    rintro _ hr ⟨r, hr', rfl⟩
    have hr : r = p ∨ r = q := hr
    have h1 := hsum r
    fin_cases v
    · have := hr'.2 1 (by decide)
      rcases hr with rfl | rfl <;> linarith
    · have := hr'.2 0 (by decide)
      rcases hr with rfl | rfl <;> linarith
  · intro e _ he
    obtain rfl := (by decide : ∀ e : Finset (Fin 2), e.card = 2 → e = {0, 1}) e he
    ext r
    constructor
    · rintro ⟨rfl | rfl, -⟩
      · exact ⟨({0, 1}, 0), ⟨by simp [hP], rfl⟩, rfl⟩
      · exact ⟨({0, 1}, 1), ⟨by simp [hP], rfl⟩, rfl⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨by dsimp only; split_ifs <;> simp, _,
        ⟨hmem _, fun i hi => absurd (by decide +revert) hi⟩, rfl⟩
  · intro a b i j hab hi hj hij
    obtain ⟨rfl, rfl⟩ := (by decide : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1) a b hab
    obtain rfl : i = 0 := by have := hpts _ _ hi; have := hpts _ _ hj; omega
    obtain rfl : j = 1 := by have := hpts _ _ hj; omega
    exact hpq
  · exact fun F _ h => absurd h (hcard F)
  · exact fun F _ h => absurd h (hcard F)

/-! ### An arc in a triangle -/

open AbstractSimplicialComplex (closedFace)
open Export.ArcPatternTest (complexOf patternOf)

/-- The triangle with its vertices and edges. -/
abbrev triangleComplex : AbstractSimplicialComplex (Fin 3) where
  toPreAbstractSimplicialComplex :=
    complexOf (({{0, 1, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))
  singleton_mem v := ⟨singleton_nonempty v, {0, 1, 2}, by simp, by decide +revert⟩

/-- The standard triangle, triangulated by itself. -/
abbrev standardTriangle : TriangulationB triangleComplex.stdRealization :=
  .ofHomeomorph triangleComplex (.refl _)

/-- One arc from the side `{0, 1}` to the side `{0, 2}`. -/
def oneArc : Export.ArcPattern
    (complexOf (({{0, 1, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))) :=
  patternOf {{0, 1, 2}} {({0, 1}, 0), ({0, 2}, 0)} [({0, 1, 2}, ({0, 1}, 0), ({0, 2}, 0))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The closed simplices of the standard triangle. -/
theorem mem_simplex_standardTriangle {s : Finset (Fin 3)} {x : triangleComplex.stdRealization} :
    x ∈ standardTriangle.simplex s ↔ x.1 ∈ closedFace s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The points of the triangle half way between the vertex `0` and the opposite side. -/
noncomputable def midline (t : unitInterval) : triangleComplex.stdRealization :=
  ⟨![1 / 2, (1 - t) / 2, t / 2], Set.mem_biUnion (x := {0, 1, 2})
    ⟨insert_nonempty _ _, {0, 1, 2}, by simp, Subset.refl _⟩ ⟨⟨fun i => by
      have h0 := t.2.1
      have h1 := t.2.2
      fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]; ring⟩,
      fun i hi => absurd (by decide +revert) hi⟩⟩

/-- The segment half way between the vertex `0` and the opposite side has the trace of one arc. -/
theorem isTrace_midline : IsTrace standardTriangle (Set.range midline) oneArc
    fun x => if x.1 = {0, 1} then midline 0 else midline 1 := by
  have hpts : ∀ x, x ∈ oneArc.points ↔ x = ({0, 1}, 0) ∨ x = ({0, 2}, 0) := fun x => by
    simp [oneArc, patternOf]
  have hinj : Function.Injective midline := fun s t h => by
    have := congrFun (congrArg Subtype.val h) 2
    simp only [midline, Matrix.cons_val] at this
    exact Subtype.ext (by linarith)
  have hcont : Continuous midline := by
    unfold midline
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop
  have hmem : ∀ (t : unitInterval) (s : Finset (Fin 3)), midline t ∈ standardTriangle.simplex s →
      0 ∈ s ∧ (1 ∉ s → t = 1) ∧ (2 ∉ s → t = 0) := by
    intro t s h
    obtain ⟨-, h⟩ := mem_simplex_standardTriangle.1 h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [midline, Matrix.cons_val] at h0 h1 h2
    refine ⟨by_contra fun hs => absurd (h0 hs) (by norm_num), fun hs => Subtype.ext ?_,
      fun hs => Subtype.ext ?_⟩
    · have := h1 hs
      change (t : ℝ) = 1
      linarith
    · have := h2 hs
      change (t : ℝ) = 0
      linarith
  have hall : ∀ t, midline t ∈ standardTriangle.simplex {0, 1, 2} := fun t => by
    obtain ⟨s, hs, ht⟩ := Set.mem_iUnion₂.1 (midline t).2
    exact mem_simplex_standardTriangle.2 ⟨ht.1, fun i hi => absurd (by decide +revert) hi⟩
  have hS : Set.range midline ∩ standardTriangle.simplex {0, 1, 2} = Set.range midline :=
    Set.inter_eq_left.2 (by rintro _ ⟨t, rfl⟩; exact hall t)
  have hF : ∀ F : Finset (Fin 3), F.card = 3 → F = {0, 1, 2} := by decide
  have hcomp : ∀ q ∈ Set.range midline, connectedComponentIn (Set.range midline) q =
      Set.range midline := fun q hq => (isPreconnected_range hcont).connectedComponentIn hq
  have hplace : ∀ x : Finset (Fin 3) × ℤ,
      (if x.1 = {0, 1} then midline 0 else midline 1) ∈ Set.range midline := fun x => by
    split_ifs <;> exact ⟨_, rfl⟩
  constructor
  · intro v
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ht
    obtain ⟨h0, h1, h2⟩ := hmem t {v} ht
    obtain rfl : (0 : Fin 3) = v := by simpa using h0
    exact absurd ((h1 (by decide)).symm.trans (h2 (by decide))) one_ne_zero
  · intro e _ he
    ext q
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      obtain ⟨h0, h1, h2⟩ := hmem t e ht
      rcases (by decide : ∀ e : Finset (Fin 3), e.card = 2 → 0 ∈ e → e = {0, 1} ∨ e = {0, 2})
        e he h0 with rfl | rfl
      · exact ⟨({0, 1}, 0), ⟨(hpts _).2 (Or.inl rfl), rfl⟩, by simp [h2 (by decide)]⟩
      · exact ⟨({0, 2}, 0), ⟨(hpts _).2 (Or.inr rfl), rfl⟩,
          (if_neg (by decide)).trans (by rw [h1 (by decide)])⟩
    · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
      refine ⟨hplace x, ?_⟩
      rcases (hpts x).1 hx with rfl | rfl
      · change midline 0 ∈ standardTriangle.simplex {0, 1}
        refine mem_simplex_standardTriangle.2 ⟨(mem_simplex_standardTriangle.1 (hall 0)).1, ?_⟩
        intro i hi
        obtain rfl : i = 2 := by decide +revert
        simp [midline]
      · change midline 1 ∈ standardTriangle.simplex {0, 2}
        refine mem_simplex_standardTriangle.2 ⟨(mem_simplex_standardTriangle.1 (hall 1)).1, ?_⟩
        intro i hi
        obtain rfl : i = 1 := by decide +revert
        simp [midline]
  · intro a b i j _ hi hj hij
    have hi' := (hpts _).1 hi
    have hj' := (hpts _).1 hj
    simp only [Prod.mk.injEq] at hi' hj'
    omega
  · intro F _ h3 x hx _
    obtain rfl := hF F h3
    rw [hS, hcomp _ (hplace x)]
    let γ : Path (midline 0) (midline 1) := ⟨⟨midline, hcont⟩, rfl, rfl⟩
    have h1 : oneArc.partner {0, 1, 2} ({0, 1}, 0) = ({0, 2}, 0) := by decide +kernel
    have h2 : oneArc.partner {0, 1, 2} ({0, 2}, 0) = ({0, 1}, 0) := by decide +kernel
    rcases (hpts x).1 hx with rfl | rfl
    · rw [h1]
      exact ⟨γ, hinj, rfl⟩
    · rw [h2]
      exact ⟨γ.symm, hinj.comp unitInterval.symm_bijective.injective, γ.symm_range⟩
  · intro F _ h3 q hq
    obtain rfl := hF F h3
    rw [hS] at hq ⊢
    exact ⟨({0, 1}, 0), (hpts _).2 (Or.inl rfl), by decide, by rwa [hcomp _ (hplace _)]⟩

end Published2.NormalSurfaceTest
