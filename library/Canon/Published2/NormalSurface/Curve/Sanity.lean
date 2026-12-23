/-
Tests for the curves, arcs and edge weights of patterns.
-/
import Canon.Published2.NormalSurface.Curve
import Canon.Export.Knot.NormalPattern.Sanity
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface
open Export.ArcPatternTest (solid links quad octagon returning complexOf)

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Export.ArcPattern K}
  {t F : Finset V} {x y z : Finset V × ℤ}

/-! ### Arcs -/

/-- An arc from `x` to `y` is an arc from `y` to `x`. -/
theorem isArc_symm (h : IsArc P F x y) : IsArc P F y x :=
  h.2 ▸ ⟨P.partner_mem F x h.1, P.partner_partner F x h.1⟩

/-- The two ends of an arc are distinct points of the pattern on the sides of its triangle. -/
theorem isArc_ne (h : IsArc P F x y) : x ≠ y ∧ x ∈ P.points ∧ x.1 ⊆ F ∧ y ∈ P.points ∧ y.1 ⊆ F :=
  ⟨fun hxy => P.partner_ne F x h.1 (h.2.trans hxy.symm), h.1.2.2.1, h.1.2.2.2,
    (isArc_symm h).1.2.2.1, (isArc_symm h).1.2.2.2⟩

/-- Each point on a side of a triangle is an end of exactly one arc in it. -/
theorem existsUnique_isArc (hF : F ∈ K.faces) (h3 : F.card = 3) (hx : x ∈ P.points)
    (hxF : x.1 ⊆ F) : ∃! y, IsArc P F x y :=
  ⟨P.partner F x, ⟨⟨hF, h3, hx, hxF⟩, rfl⟩, fun _ h => h.2.symm⟩

/-- A pattern is normal when the ends of each of its arcs are on different sides. -/
theorem isNormal_iff_isArc : P.IsNormal ↔ ∀ F x y, IsArc P F x y → x.1 ≠ y.1 :=
  ⟨fun h F x _ hxy => hxy.2 ▸ (h F x hxy.1).symm, fun h F x hx => (h F x _ ⟨hx, rfl⟩).symm⟩

/-! ### Curves -/

theorem mem_curve : y ∈ curve P t x ↔ y ∈ P.points ∧ y.1 ⊆ t ∧ P.OnSameCurve t x y := by
  classical exact mem_filter

/-- Each point on an edge of `t` is on its own curve. -/
theorem mem_curve_self (hx : x ∈ P.points) (hxt : x.1 ⊆ t) : x ∈ curve P t x :=
  mem_curve.2 ⟨hx, hxt, .refl _⟩

/-- Two curves on the boundary of `t` with a common point are equal. -/
theorem curve_eq_of_mem (hy : y ∈ curve P t x) : curve P t y = curve P t x := by
  have h := (mem_curve.1 hy).2.2
  ext z
  simp only [mem_curve]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun hz => .trans _ _ _ h hz, fun hz => .trans _ _ _ (.symm _ _ h) hz⟩

/-- The curves follow the arcs in the faces of `t`. -/
theorem mem_curve_of_isArc (hy : y ∈ curve P t x) (hF : F ⊆ t) (h : IsArc P F y z) :
    z ∈ curve P t x :=
  mem_curve.2 ⟨(isArc_symm h).1.2.2.1, (isArc_symm h).1.2.2.2.trans hF,
    .trans _ _ _ (mem_curve.1 hy).2.2 (.rel _ _ ⟨F, hF, h⟩)⟩

/-- The curve through `x` is contained in every set that contains `x` and the second end of each arc
with one end in it. -/
theorem curve_subset {S : Finset (Finset V × ℤ)} (hx : x ∈ S)
    (hS : ∀ F ⊆ t, ∀ y z, IsArc P F y z → y ∈ S → z ∈ S) : curve P t x ⊆ S := by
  intro y hy
  have key : ∀ a b, P.OnSameCurve t a b → (a ∈ S ↔ b ∈ S) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨F, hF, h⟩ := h
      exact ⟨hS F hF a b h, hS F hF b a (isArc_symm h)⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key x y (mem_curve.1 hy).2.2).1 hx

/-- There is no curve through a point that the pattern does not have. -/
theorem curve_eq_empty (hx : x ∉ P.points) : curve P t x = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => hx ?_
  have h := curve_subset (S := {x}) (P := P) (t := t) (mem_singleton_self x)
    (fun F _ y z h hy => absurd (mem_singleton.1 hy ▸ (isArc_ne h).2.1) hx) hy
  exact mem_singleton.1 h ▸ (mem_curve.1 hy).1

/-- A pattern is reduced when no curve on a tetrahedron has two points on one edge. -/
theorem isReduced_iff_curve : P.IsReduced ↔ ∀ t ∈ K.faces, t.card = 4 → ∀ x,
    Set.InjOn Prod.fst (curve P t x : Set (Finset V × ℤ)) := by
  constructor
  · intro h t ht h4 x a ha b hb hab
    have ha' := mem_curve.1 (mem_coe.1 ha)
    have hb' := mem_curve.1 (mem_coe.1 hb)
    exact h t ht h4 a ha'.1 b hb'.1 ha'.2.1 (.trans _ _ _ (.symm _ _ ha'.2.2) hb'.2.2) hab
  · intro h t ht h4 x hx y hy hxt hxy he
    exact h t ht h4 x (mem_coe.2 (mem_curve_self hx hxt))
      (mem_coe.2 (mem_curve.2 ⟨hy, he ▸ hxt, hxy⟩)) he

/-- A curve is found by following it once round. -/
theorem curve_eq_of_isChain (ht : t ∈ K.faces) (hx : x ∈ P.points) {l : List (Finset V × ℤ)}
    (hl : (x :: l).IsChain fun a b => ∃ F ∈ t.powersetCard 3, a.1 ⊆ F ∧ P.partner F a = b)
    (hc : ∀ a ∈ x :: l, a.1 ⊆ t ∧ ∀ F ∈ t.powersetCard 3, P.partner F a ∈ x :: l) :
    curve P t x = (x :: l).toFinset := by
  refine (curve_subset (by simp) ?_).antisymm ?_
  · rintro F hF y z ⟨h, rfl⟩ hy
    rw [List.mem_toFinset] at hy ⊢
    exact (hc y hy).2 F (mem_powersetCard.2 ⟨hF, h.2.1⟩)
  · have key : ∀ (l : List (Finset V × ℤ)) (y : Finset V × ℤ), y ∈ curve P t x →
        ((y :: l).IsChain fun a b => ∃ F ∈ t.powersetCard 3, a.1 ⊆ F ∧ P.partner F a = b) →
          ∀ z ∈ y :: l, z ∈ curve P t x := by
      intro l
      induction l with
      | nil => exact fun y hy _ z hz => List.mem_singleton.1 hz ▸ hy
      | cons b l ih =>
        intro y hy hl z hz
        rw [List.isChain_cons_cons] at hl
        obtain ⟨⟨F, hF, hyF, hb⟩, hl⟩ := hl
        obtain ⟨hFt, h3⟩ := mem_powersetCard.1 hF
        have hFK := (K.isRelLowerSet_faces ht).2 hFt (card_pos.1 (by omega))
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact ih b (mem_curve_of_isArc hy hFt ⟨⟨hFK, h3, (mem_curve.1 hy).1, hyF⟩, hb⟩) hl z hz
    intro z hz
    exact key l x (mem_curve_self hx (hc x (by simp)).1) hl z (List.mem_toFinset.1 hz)

/-- The tetrahedron is a face of itself. -/
theorem solid_mem :
    ({0, 1, 2, 3} : Finset (Fin 4)) ∈ (complexOf (solid : Set (Finset (Fin 4)))).faces :=
  ⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, Subset.refl _⟩

/-- The second of the two curves round the vertex `0` has three points. -/
theorem curve_links : curve links {0, 1, 2, 3} ({0, 1}, 1) =
    {({0, 1}, 1), ({0, 2}, 1), ({0, 3}, 1)} :=
  (curve_eq_of_isChain (l := [({0, 2}, 1), ({0, 3}, 1)]) solid_mem (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

/-- The curve that separates two opposite edges has four points. -/
theorem curve_quad : curve quad {0, 1, 2, 3} ({0, 2}, 0) =
    {({0, 2}, 0), ({0, 3}, 0), ({1, 2}, 0), ({1, 3}, 0)} :=
  (curve_eq_of_isChain (l := [({0, 3}, 0), ({1, 3}, 0), ({1, 2}, 0)]) solid_mem (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

/-- The octagon is a single curve with eight points. -/
theorem card_curve_octagon : (curve octagon {0, 1, 2, 3} ({0, 1}, 0)).card = 8 := by
  rw [curve_eq_of_isChain (l := [({0, 2}, 0), ({2, 3}, 0), ({1, 2}, 0), ({0, 1}, 1), ({1, 3}, 0),
    ({2, 3}, 1), ({0, 3}, 0)]) solid_mem (by decide +kernel) (by decide +kernel)
      (by decide +kernel)]
  decide +kernel

/-! ### Short curves -/

/-- A curve has an even number of points on the sides of each face, and for a normal pattern at most
half of them are on the same side. -/
theorem even_card_sides (ht : t ∈ K.faces) (hF : F ∈ t.powersetCard 3) :
    Even {y ∈ curve P t x | y.1 ⊆ F}.card ∧ (P.IsNormal → ∀ e ⊆ F,
      2 * {y ∈ curve P t x | y.1 = e}.card ≤ {y ∈ curve P t x | y.1 ⊆ F}.card) := by
  obtain ⟨hFt, h3⟩ := mem_powersetCard.1 hF
  have hFK := (K.isRelLowerSet_faces ht).2 hFt (card_pos.1 (by omega))
  have key : ∀ y ∈ {y ∈ curve P t x | y.1 ⊆ F}, IsArc P F y (P.partner F y) := fun y hy =>
    ⟨⟨hFK, h3, (mem_curve.1 (mem_filter.1 hy).1).1, (mem_filter.1 hy).2⟩, rfl⟩
  have hmem : ∀ y ∈ {y ∈ curve P t x | y.1 ⊆ F}, P.partner F y ∈ {y ∈ curve P t x | y.1 ⊆ F} :=
    fun y hy => mem_filter.2 ⟨mem_curve_of_isArc (mem_filter.1 hy).1 hFt (key y hy),
        (isArc_ne (key y hy)).2.2.2.2⟩
  constructor
  · have h : ∑ y ∈ {y ∈ curve P t x | y.1 ⊆ F}, (1 : ZMod 2) = 0 :=
      sum_involution (fun y _ => P.partner F y) (fun _ _ => by decide)
        (fun y hy _ => P.partner_ne F y (key y hy).1) hmem
        fun y hy => P.partner_partner F y (key y hy).1
    rw [sum_const, nsmul_one, ZMod.natCast_eq_zero_iff] at h
    exact even_iff_two_dvd.2 h
  · intro hP e he
    have h : {y ∈ curve P t x | y.1 = e}.card ≤
        {y ∈ {y ∈ curve P t x | y.1 ⊆ F} | ¬ y.1 = e}.card := by
      have hsub : ∀ y ∈ {y ∈ curve P t x | y.1 = e}, y ∈ {y ∈ curve P t x | y.1 ⊆ F} := fun y hy =>
        mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2 ▸ he⟩
      refine card_le_card_of_injOn (P.partner F) (fun y hy => ?_) fun y hy z hz hyz => ?_
      · have h := hsub y (mem_coe.1 hy)
        exact mem_coe.2 (mem_filter.2 ⟨hmem y h, (mem_filter.1 (mem_coe.1 hy)).2 ▸
          hP F y (key y h).1⟩)
      · rw [← P.partner_partner F y (key y (hsub y (mem_coe.1 hy))).1, hyz,
          P.partner_partner F z (key z (hsub z (mem_coe.1 hz))).1]
    have h' := card_filter_add_card_filter_not (s := {y ∈ curve P t x | y.1 ⊆ F}) (fun y => y.1 = e)
    have h'' : {y ∈ {y ∈ curve P t x | y.1 ⊆ F} | y.1 = e} = {y ∈ curve P t x | y.1 = e} := by
      ext y
      simp only [mem_filter, and_assoc]
      exact and_congr_right fun _ => ⟨And.right, fun h => ⟨h ▸ he, h⟩⟩
    rw [h''] at h'
    omega

/-- The number of points of a curve in a face of `t`, or in all of `t`, edge by edge. -/
theorem card_curve_eq_sum (f : Fin 4 ↪ V) (S : Finset (Fin 4)) :
    {y ∈ curve P t x | y.1 ⊆ S.map f}.card =
      ∑ e ∈ S.powersetCard 2, {y ∈ curve P t x | y.1 = e.map f}.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (S.map f).powersetCard 2) fun y hy => ?_,
    powersetCard_map, sum_map]
  · refine sum_congr rfl fun e he => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun y _ => ⟨And.right, fun h => ⟨h ▸ map_subset_map.2 ?_, h⟩⟩
    exact (mem_powersetCard.1 he).1
  · obtain ⟨hy, hyS⟩ := mem_filter.1 (mem_coe.1 hy)
    exact mem_coe.2 (mem_powersetCard.2 ⟨hyS, (P.edge_mem y (mem_curve.1 hy).1).2⟩)

/-- A curve of a normal pattern has at most one point on each edge of the tetrahedron if and only if
it has three or four points. -/
theorem injOn_curve_iff (hP : P.IsNormal) (ht : t ∈ K.faces) (h4 : t.card = 4) (hx : x ∈ P.points)
    (hxt : x.1 ⊆ t) : Set.InjOn Prod.fst (curve P t x : Set (Finset V × ℤ)) ↔
      (curve P t x).card = 3 ∨ (curve P t x).card = 4 := by
  let f := (t.orderEmbOfFin h4).toEmbedding
  have hf : univ.map f = t := t.map_orderEmbOfFin_univ h4
  have hinj : Set.InjOn Prod.fst (curve P t x : Set (Finset V × ℤ)) ↔
      ∀ e ∈ (univ : Finset (Fin 4)).powersetCard 2, {y ∈ curve P t x | y.1 = e.map f}.card ≤ 1 := by
    constructor
    · intro h e _
      refine card_le_one.2 fun y hy z hz => ?_
      obtain ⟨hy, hye⟩ := mem_filter.1 hy
      obtain ⟨hz, hze⟩ := mem_filter.1 hz
      exact h (mem_coe.2 hy) (mem_coe.2 hz) (hye.trans hze.symm)
    · intro h y hy z hz hyz
      have hy' := mem_curve.1 (mem_coe.1 hy)
      have he : y.1 ∈ (univ.map f).powersetCard 2 :=
        mem_powersetCard.2 ⟨hf ▸ hy'.2.1, (P.edge_mem y hy'.1).2⟩
      rw [powersetCard_map] at he
      obtain ⟨e, he, hey⟩ := mem_map.1 he
      exact card_le_one.1 (h e he) y (mem_filter.2 ⟨hy, hey.symm⟩) z
        (mem_filter.2 ⟨hz, hyz ▸ hey.symm⟩)
  have hpos : 0 < (curve P t x).card := card_pos.2 ⟨x, mem_curve_self hx hxt⟩
  have hsum := card_curve_eq_sum (P := P) (t := t) (x := x) f univ
  rw [hf, filter_true_of_mem fun y hy => (mem_curve.1 hy).2.1] at hsum
  have hface : ∀ F ∈ (univ : Finset (Fin 4)).powersetCard 3,
      (∑ e ∈ F.powersetCard 2, {y ∈ curve P t x | y.1 = e.map f}.card) % 2 = 0 ∧
      ∀ e ∈ F.powersetCard 2, 2 * {y ∈ curve P t x | y.1 = e.map f}.card ≤
        ∑ e ∈ F.powersetCard 2, {y ∈ curve P t x | y.1 = e.map f}.card := fun F hF => by
    have h := even_card_sides (P := P) (x := x) ht (F := F.map f) (mem_powersetCard.2
      ⟨hf ▸ map_subset_map.2 (subset_univ F), by simpa using (mem_powersetCard.1 hF).2⟩)
    rw [card_curve_eq_sum] at h
    exact ⟨Nat.even_iff.1 h.1, fun e he => h.2 hP _ (map_subset_map.2 (mem_powersetCard.1 he).1)⟩
  rw [hinj]
  rw [show (univ : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
    by decide] at hsum ⊢
  have h012 := hface {0, 1, 2} (by decide)
  have h013 := hface {0, 1, 3} (by decide)
  have h023 := hface {0, 2, 3} (by decide)
  have h123 := hface {1, 2, 3} (by decide)
  rw [show ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide] at h012
  rw [show ({0, 1, 3} : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {0, 3}, {1, 3}} by decide] at h013
  rw [show ({0, 2, 3} : Finset (Fin 4)).powersetCard 2 = {{0, 2}, {0, 3}, {2, 3}} by decide] at h023
  rw [show ({1, 2, 3} : Finset (Fin 4)).powersetCard 2 = {{1, 2}, {1, 3}, {2, 3}} by decide] at h123
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsum
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at h012 h013 h023 h123
  simp only [forall_mem_insert, mem_singleton, forall_eq] at h012 h013 h023 h123 ⊢
  generalize {y ∈ curve P t x | y.1 = map f {0, 1}}.card = m01 at *
  generalize {y ∈ curve P t x | y.1 = map f {0, 2}}.card = m02 at *
  generalize {y ∈ curve P t x | y.1 = map f {0, 3}}.card = m03 at *
  generalize {y ∈ curve P t x | y.1 = map f {1, 2}}.card = m12 at *
  generalize {y ∈ curve P t x | y.1 = map f {1, 3}}.card = m13 at *
  generalize {y ∈ curve P t x | y.1 = map f {2, 3}}.card = m23 at *
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with rfl | rfl <;> omega
  · omega

/-! ### Weights of edges -/

/-- With the weight `1` for each edge the weight is the number of points. -/
theorem weightedCount_one : weightedCount P (fun _ => 1) = P.weight := by
  simp [weightedCount, Export.ArcPattern.weight]

/-- For the edges of a subcomplex it is the number of points on the subcomplex. -/
theorem weightedCount_indicator (L : Finset (Finset V)) :
    weightedCount P (fun e => if e ∈ L then 1 else 0) = ∑ e ∈ L, P.count e := by
  simp only [weightedCount, Export.ArcPattern.count, card_filter]
  rw [sum_comm]
  simp

/-- The weight is the sum over the edges of the numbers of points, each with the weight of its
edge. -/
theorem weightedCount_eq_sum {R : Type*} [AddCommMonoid R] (w : Finset V → R) :
    weightedCount P w = ∑ e ∈ P.points.image Prod.fst, P.count e • w e := by
  rw [weightedCount, ← sum_fiberwise_of_maps_to (g := Prod.fst) fun _ h => mem_image_of_mem _ h]
  refine sum_congr rfl fun e _ => ?_
  rw [Export.ArcPattern.count, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.1 hx).2

/-- The octagon has two points on each of two edges and one on each of the four others. -/
theorem weightedCount_octagon :
    weightedCount octagon (fun e => if e = {0, 1} then 10 else if e = {0, 2} then 7 else 1) =
      32 := by
  decide +kernel

end Published2.NormalSurfaceTest
