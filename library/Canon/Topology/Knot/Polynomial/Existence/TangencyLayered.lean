import Canon.Topology.Knot.Khovanov.Diagram

/-!
# Following the two arcs through a tangency move

Before a tangency move in a disc, the diagram meets the disc in two disjoint arcs. We carry these
arcs along the isotopy and so describe the part of the new diagram in the disc: again two arcs,
with ends on the rim. If all crossings in the disc are between the two arcs, and one and the same
arc is always the upper one, it follows that the new diagram is layered there.
-/

open Set

namespace Khovanov.PlaneDiagram.TangencyArcs

/-- The image of a diagram contains the projection of each point of each component. -/
lemma mem_image {P : PlaneDiagram} (k : Fin P.n) (u : ℝ) :
    (P.toFun k u).1 ∈ P.image :=
  mem_iUnion.mpr ⟨k, u, rfl⟩

/-- A closed disc in the plane is compact, and therefore closed. -/
lemma isClosed_of_disc {W : Set (ℝ × ℝ)}
    (disc : CurveDiagram.IsClosedDisc (ℝ × ℝ) W) : IsClosed W := by
  rcases disc with ⟨f, hf, rfl⟩
  have ball : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  exact IsCompact.isClosed (isCompact_range hf.continuous)

/-- An interval on which the projection of a component is injective is shorter than one
period. -/
lemma lt_add_one_of_injOn {P : PlaneDiagram} {k : Fin P.n} {x y : ℝ}
    (ord : x ≤ y) (inj : InjOn (fun u => (P.toFun k u).1) (Icc x y)) :
    y < x + 1 := by
  refine not_le.1 fun far => ?_
  have wrap : x + 1 = x :=
    inj ⟨by linarith, far⟩ (left_mem_Icc.2 ord) (congrArg Prod.fst (P.periodic k x))
  exact (lt_add_one x).ne' wrap

/-- A homeomorphism of a product that fixes all points outside the cylinder over `V` preserves
this cylinder and its complement. -/
private lemma fst_mem_iff_of_fixed
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V : Set X}
    (g : (X × Y) ≃ₜ (X × Y)) (fixes : ∀ p : X × Y, p.1 ∉ V → g p = p)
    (p : X × Y) : (g p).1 ∈ V ↔ p.1 ∈ V := by
  refine not_iff_not.1 ⟨fun out => ?_, fun out => ?_⟩
  · have same : g p = p := g.injective (fixes (g p) out)
    rwa [same] at out
  · rwa [fixes p out]

/-- An isotopy in `W` matches the components of the two diagrams and changes their parameters
periodically. Outside the interior of `W` matched points are equal; matched points are over the
interior together; and two points coincide in space before the isotopy exactly when they do so
after it. -/
theorem isotopicIn_data {P Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    (iso : P.IsotopicIn W Q) :
    ∃ (τ : Fin P.n ≃ Fin Q.n) (ρ : Fin P.n → ℝ ≃ₜ ℝ),
      (∀ k, StrictMono (ρ k)) ∧
      (∀ k u, ρ k (u + 1) = ρ k u + 1) ∧
      (∀ k u, (P.toFun k u).1 ∉ interior W → Q.toFun (τ k) (ρ k u) = P.toFun k u) ∧
      (∀ k u, ((Q.toFun (τ k) (ρ k u)).1 ∈ interior W ↔ (P.toFun k u).1 ∈ interior W)) ∧
      (∀ k u l v, Q.toFun (τ k) (ρ k u) = Q.toFun (τ l) (ρ l v) →
        P.toFun k u = P.toFun l v) ∧
      (∀ k u l v, P.toFun k u = P.toFun l v →
        Q.toFun (τ k) (ρ k u) = Q.toFun (τ l) (ρ l v)) ∧
      ∃ G : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
        Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => G p.1 p.2) ∧
        G 0 = Homeomorph.refl _ ∧ (∀ t p, p.1 ∉ interior W → G t p = p) ∧
        ∀ k u, G 1 (P.toFun k u) = Q.toFun (τ k) (ρ k u) := by
  obtain ⟨G, contG, startG, fixG, τ, param⟩ := iso
  choose ρ incr turn land using param
  have still : ∀ k u, (P.toFun k u).1 ∉ interior W →
      Q.toFun (τ k) (ρ k u) = P.toFun k u := fun k u out =>
    calc Q.toFun (τ k) (ρ k u) = G 1 (P.toFun k u) := (land k u).symm
      _ = P.toFun k u := fixG 1 _ out
  have inner : ∀ k u,
      ((Q.toFun (τ k) (ρ k u)).1 ∈ interior W ↔ (P.toFun k u).1 ∈ interior W) := by
    intro k u
    rw [← land k u]
    exact fst_mem_iff_of_fixed (G 1) (fixG 1) (P.toFun k u)
  have coincide : ∀ k u l v, Q.toFun (τ k) (ρ k u) = Q.toFun (τ l) (ρ l v) ↔
      P.toFun k u = P.toFun l v := by
    intro k u l v
    rw [← land k u, ← land l v]
    exact (G 1).injective.eq_iff
  exact ⟨τ, ρ, incr, turn, still, inner, fun k u l v => (coincide k u l v).1,
    fun k u l v => (coincide k u l v).2, G, contG, startG, fixG, land⟩

/-- The isotopy of a tangency move carries the two disjoint arcs of the old diagram to two arcs
of the new one. These make up the new diagram in `W`, have their ends on the rim, and have no
common point in space. -/
theorem exists_arcs {P Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    (move : P.IsTangencyMove W Q) :
    ∃ (γ : Fin 2 → Fin Q.n) (x y : Fin 2 → ℝ),
      (∀ k, x k < y k ∧ y k < x k + 1 ∧
        (Q.toFun (γ k) (x k)).1 ∈ frontier W ∧ (Q.toFun (γ k) (y k)).1 ∈ frontier W ∧
        ∀ u ∈ Ioo (x k) (y k), (Q.toFun (γ k) u).1 ∈ interior W) ∧
      Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k) ∧
      (∀ u ∈ Icc (x 0) (y 0), ∀ v ∈ Icc (x 1) (y 1),
        Q.toFun (γ 0) u ≠ Q.toFun (γ 1) v) ∧
      (∀ l w, (Q.toFun l w).1 ∈ W →
        ∃ k, ∃ u ∈ Icc (x k) (y k), Q.toFun (γ k) u = Q.toFun l w) ∧
      ∃ (G : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin P.n) (x₀ y₀ : Fin 2 → ℝ) (ρ : Fin 2 → ℝ ≃ₜ ℝ),
        Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => G p.1 p.2) ∧
        G 0 = Homeomorph.refl _ ∧ (∀ t p, p.1 ∉ interior W → G t p = p) ∧
        Disjoint ((fun u => (P.toFun (γ₀ 0) u).1) '' Icc (x₀ 0) (y₀ 0))
          ((fun u => (P.toFun (γ₀ 1) u).1) '' Icc (x₀ 1) (y₀ 1)) ∧
        ∀ k, (x₀ k < y₀ k ∧ InjOn (fun u => (P.toFun (γ₀ k) u).1) (Icc (x₀ k) (y₀ k)) ∧
          ∀ u ∈ Ioo (x₀ k) (y₀ k), (P.toFun (γ₀ k) u).1 ∈ interior W) ∧
          StrictMono (ρ k) ∧ x k = ρ k (x₀ k) ∧ y k = ρ k (y₀ k) ∧
          ∀ u, G 1 (P.toFun (γ₀ k) u) = Q.toFun (γ k) (ρ k u) := by
  obtain ⟨disc, iso, free, -, -, -, -, δ, p, q, fill, arc, apart, rim⟩ := move
  obtain ⟨τ, ρ, incr, turn, still, inner, back, forth, G, contG, startG, fixG, land⟩ :=
    isotopicIn_data iso
  -- the four ends are on the rim, where the isotopy does nothing
  have onRim : ∀ k u, u = p k ∨ u = q k →
      (Q.toFun (τ (δ k)) (ρ (δ k) u)).1 ∈ frontier W := by
    intro k u tip
    have old : (P.toFun (δ k) u).1 ∈ P.image ∩ frontier W := by
      rw [rim]
      refine mem_iUnion_of_mem k ?_
      rcases tip with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have same := still (δ k) u fun deep =>
      Set.disjoint_left.1 disjoint_interior_frontier deep old.2
    rw [same]
    exact old.2
  have onIcc : ∀ k u, ρ (δ k) u ∈ Icc (ρ (δ k) (p k)) (ρ (δ k) (q k)) ↔
      u ∈ Icc (p k) (q k) := by
    intro k u
    simp only [mem_Icc, (incr (δ k)).le_iff_le]
  have inside : ∀ k, ∀ u ∈ Ioo (ρ (δ k) (p k)) (ρ (δ k) (q k)),
      (Q.toFun (τ (δ k)) u).1 ∈ interior W := by
    rintro k u ⟨lo, hi⟩
    obtain ⟨v, rfl⟩ := (ρ (δ k)).surjective u
    refine (inner (δ k) v).2 ((arc k).2.2 v ⟨?_, ?_⟩)
    · exact (incr (δ k)).lt_iff_lt.1 lo
    · exact (incr (δ k)).lt_iff_lt.1 hi
  -- in space, too, the two arcs contain all points over the disc
  have reach : ∀ l w, (Q.toFun l w).1 ∈ W →
      ∃ k, ∃ u ∈ Icc (ρ (δ k) (p k)) (ρ (δ k) (q k)),
        Q.toFun (τ (δ k)) u = Q.toFun l w := by
    intro l w inW
    obtain ⟨m, rfl⟩ := τ.surjective l
    obtain ⟨v, rfl⟩ := (ρ m).surjective w
    have oldW : (P.toFun m v).1 ∈ W := by
      by_contra out
      have same := still m v fun deep => out (interior_subset deep)
      rw [same] at inW
      exact out inW
    obtain ⟨k, t, ht, proj⟩ := mem_iUnion.1 (fill.subset ⟨mem_image m v, oldW⟩)
    have joined : P.toFun (δ k) t = P.toFun m v := by
      by_contra differ
      have bad : (P.toFun m v).1 ∈ P.crossings ∩ W :=
        ⟨⟨δ k, m, t, v, proj, rfl, differ⟩, oldW⟩
      exact eq_empty_iff_forall_notMem.1 free _ bad
    exact ⟨k, ρ (δ k) t, (onIcc k t).2 ht, forth (δ k) t m v joined⟩
  have whole : Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (τ (δ k)) u).1) ''
      Icc (ρ (δ k) (p k)) (ρ (δ k) (q k)) := by
    apply Subset.antisymm
    · rintro z ⟨hz, inW⟩
      obtain ⟨l, w, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨k, u, hu, same⟩ := reach l w inW
      exact mem_iUnion.2 ⟨k, u, hu, congrArg Prod.fst same⟩
    · refine iUnion_subset fun k => ?_
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨mem_image (τ (δ k)) u, ?_⟩
      have closed : IsClosed W := isClosed_of_disc disc
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | mid
      · exact closed.frontier_subset (onRim k (p k) (Or.inl rfl))
      · exact closed.frontier_subset (onRim k (q k) (Or.inr rfl))
      · exact interior_subset (inside k u mid)
  have short : ∀ k, ρ (δ k) (q k) < ρ (δ k) (p k) + 1 := fun k =>
    calc ρ (δ k) (q k) < ρ (δ k) (p k + 1) :=
          incr (δ k) (lt_add_one_of_injOn (arc k).1.le (arc k).2.1)
      _ = ρ (δ k) (p k) + 1 := turn (δ k) (p k)
  have skew : ∀ u ∈ Icc (ρ (δ 0) (p 0)) (ρ (δ 0) (q 0)),
      ∀ v ∈ Icc (ρ (δ 1) (p 1)) (ρ (δ 1) (q 1)),
        Q.toFun (τ (δ 0)) u ≠ Q.toFun (τ (δ 1)) v := by
    intro u hu v hv touch
    obtain ⟨u', rfl⟩ := (ρ (δ 0)).surjective u
    obtain ⟨v', rfl⟩ := (ρ (δ 1)).surjective v
    have old := congrArg Prod.fst (back (δ 0) u' (δ 1) v' touch)
    exact Set.disjoint_left.1 apart ⟨u', (onIcc 0 u').1 hu, rfl⟩
      ⟨v', (onIcc 1 v').1 hv, old.symm⟩
  exact ⟨fun k => τ (δ k), fun k => ρ (δ k) (p k), fun k => ρ (δ k) (q k),
    fun k => ⟨incr (δ k) (arc k).1, short k, onRim k (p k) (Or.inl rfl),
      onRim k (q k) (Or.inr rfl), inside k⟩,
    whole, skew, reach, G, δ, p, q, fun k => ρ (δ k), contG, startG, fixG, apart,
    fun k => ⟨arc k, incr (δ k), rfl, rfl, land (δ k)⟩⟩

/-- If the diagram in `W` is connected and consists of two arcs without a common point in space,
then somewhere in `W` one of these arcs crosses the other. -/
theorem exists_crossing_between {Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    {γ : Fin 2 → Fin Q.n} {x y : Fin 2 → ℝ} (ord : ∀ k, x k ≤ y k)
    (fill : Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k))
    (skew : ∀ u ∈ Icc (x 0) (y 0), ∀ v ∈ Icc (x 1) (y 1),
      Q.toFun (γ 0) u ≠ Q.toFun (γ 1) v)
    (joined : IsConnected (Q.image ∩ W)) :
    ∃ z ∈ Q.crossings ∩ W, ∃ u ∈ Icc (x 0) (y 0), ∃ v ∈ Icc (x 1) (y 1),
      Q.IsCrossing z (γ 0) u (γ 1) v ∨ Q.IsCrossing z (γ 1) v (γ 0) u := by
  let S : Fin 2 → Set (ℝ × ℝ) := fun k =>
    (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k)
  have total : Q.image ∩ W = ⋃ k, S k := fill
  have shut : ∀ k, IsClosed (S k) := fun k =>
    (isCompact_Icc.image (Q.smooth (γ k)).continuous.fst).isClosed
  have either : ∀ k, S k ⊆ S 0 ∪ S 1 :=
    Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩
  have hit : ∀ k, (Q.image ∩ W ∩ S k).Nonempty := by
    intro k
    have tip : (Q.toFun (γ k) (x k)).1 ∈ S k := ⟨x k, left_mem_Icc.2 (ord k), rfl⟩
    exact ⟨_, total.symm.subset (mem_iUnion_of_mem k tip), tip⟩
  -- a connected set is not the union of two disjoint nonempty closed parts
  have common : (Q.image ∩ W ∩ (S 0 ∩ S 1)).Nonempty :=
    isPreconnected_closed_iff.1 joined.isPreconnected (S 0) (S 1) (shut 0) (shut 1)
      (total.subset.trans (iUnion_subset either)) (hit 0) (hit 1)
  obtain ⟨z, hz, ⟨u, hu, zu⟩, v, hv, zv⟩ := common
  have differ := skew u hu v hv
  have heights : (Q.toFun (γ 0) u).2 ≠ (Q.toFun (γ 1) v).2 := fun same =>
    differ (Prod.ext (zu.trans zv.symm) same)
  refine ⟨z, ⟨⟨γ 0, γ 1, u, v, zu, zv, differ⟩, hz.2⟩, u, hu, v, hv, ?_⟩
  rcases lt_or_gt_of_ne heights with below | above
  · exact Or.inr ⟨zv, zu, below⟩
  · exact Or.inl ⟨zu, zv, above⟩

/-- An arc shorter than one period projects injectively if its points with equal projections are
already equal in space. -/
lemma injOn_of_noSelf {Q : PlaneDiagram} {k : Fin Q.n} {x y : ℝ}
    (short : y < x + 1)
    (noSelf : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y,
      (Q.toFun k u).1 = (Q.toFun k v).1 → Q.toFun k u = Q.toFun k v) :
    InjOn (fun u => (Q.toFun k u).1) (Icc x y) := by
  intro u hu v hv proj
  obtain ⟨-, m, shift⟩ := Q.eq k k u v (noSelf u hu v hv proj)
  have small : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := by
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have lower : -1 < m := by exact_mod_cast small.1
  have upper : m < 1 := by exact_mod_cast small.2
  have none : m = 0 := by omega
  rw [none, Int.cast_zero] at shift
  linarith

/-- A criterion for layers after a tangency move: both new arcs project injectively, and at every
crossing in `W` the same arc passes over the other. -/
theorem exists_hasLayersIn_of_steps {P Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    (move : P.IsTangencyMove W Q)
    (steps : ∀ (γ : Fin 2 → Fin Q.n) (x y : Fin 2 → ℝ),
      (∀ k, x k < y k ∧ y k < x k + 1 ∧
        (Q.toFun (γ k) (x k)).1 ∈ frontier W ∧ (Q.toFun (γ k) (y k)).1 ∈ frontier W ∧
        ∀ u ∈ Ioo (x k) (y k), (Q.toFun (γ k) u).1 ∈ interior W) →
      Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k) →
      (∀ u ∈ Icc (x 0) (y 0), ∀ v ∈ Icc (x 1) (y 1),
        Q.toFun (γ 0) u ≠ Q.toFun (γ 1) v) →
      (∀ l w, (Q.toFun l w).1 ∈ W →
        ∃ k, ∃ u ∈ Icc (x k) (y k), Q.toFun (γ k) u = Q.toFun l w) →
      (∃ (G : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin P.n) (x₀ y₀ : Fin 2 → ℝ) (ρ : Fin 2 → ℝ ≃ₜ ℝ),
        Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => G p.1 p.2) ∧
        G 0 = Homeomorph.refl _ ∧ (∀ t p, p.1 ∉ interior W → G t p = p) ∧
        Disjoint ((fun u => (P.toFun (γ₀ 0) u).1) '' Icc (x₀ 0) (y₀ 0))
          ((fun u => (P.toFun (γ₀ 1) u).1) '' Icc (x₀ 1) (y₀ 1)) ∧
        ∀ k, (x₀ k < y₀ k ∧ InjOn (fun u => (P.toFun (γ₀ k) u).1) (Icc (x₀ k) (y₀ k)) ∧
          ∀ u ∈ Ioo (x₀ k) (y₀ k), (P.toFun (γ₀ k) u).1 ∈ interior W) ∧
          StrictMono (ρ k) ∧ x k = ρ k (x₀ k) ∧ y k = ρ k (y₀ k) ∧
          ∀ u, G 1 (P.toFun (γ₀ k) u) = Q.toFun (γ k) (ρ k u)) →
      (∀ k, InjOn (fun u => (Q.toFun (γ k) u).1) (Icc (x k) (y k))) ∧
      ∃ k l : Fin 2, l ≠ k ∧ ∀ z ∈ Q.crossings ∩ W, ∃ u ∈ Icc (x k) (y k),
        ∃ v ∈ Icc (x l) (y l), Q.IsCrossing z (γ k) u (γ l) v) :
    ∃ γ x y, Q.HasLayersIn W (m := 2) γ x y := by
  obtain ⟨γ, x, y, arc, fill, skew, reach, old⟩ := exists_arcs move
  obtain ⟨inj, up, low, differ, over⟩ := steps γ x y arc fill skew reach old
  -- the lower arc gets the number `0`, the upper one the number `1`
  obtain ⟨e, rfl, rfl⟩ : ∃ e : Fin 2 ≃ Fin 2, e 0 = low ∧ e 1 = up := by
    have other : ∀ i j : Fin 2, j ≠ i → Equiv.swap 1 i 0 = j := by decide
    exact ⟨Equiv.swap 1 up, other up low differ, Equiv.swap_apply_left 1 up⟩
  refine ⟨fun k => γ (e k), fun k => x (e k), fun k => y (e k), fun k => ?_, ?_,
    fun z hz => ⟨1, 0, zero_lt_one, over z hz⟩⟩
  · obtain ⟨pos, short, first, last, mid⟩ := arc (e k)
    exact ⟨pos, short, first, last, mid, inj (e k)⟩
  · refine fill.trans (Eq.symm ?_)
    exact e.surjective.iUnion_comp fun k =>
      (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k)

variable {D D₁ : PlaneDiagram}
variable {K : Set (ℝ × ℝ)}

/-- Another form of `exists_hasLayersIn_of_steps`: in place of injective projections it is enough
to know that neither of the two arcs crosses itself. -/
theorem exists_hasLayersIn_of_noSelf {P Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    (move : P.IsTangencyMove W Q)
    (steps : ∀ (γ : Fin 2 → Fin Q.n) (x y : Fin 2 → ℝ),
      (∀ k, x k < y k ∧ y k < x k + 1 ∧
        (Q.toFun (γ k) (x k)).1 ∈ frontier W ∧ (Q.toFun (γ k) (y k)).1 ∈ frontier W ∧
        ∀ u ∈ Ioo (x k) (y k), (Q.toFun (γ k) u).1 ∈ interior W) →
      Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k) →
      (∀ u ∈ Icc (x 0) (y 0), ∀ v ∈ Icc (x 1) (y 1),
        Q.toFun (γ 0) u ≠ Q.toFun (γ 1) v) →
      (∀ l w, (Q.toFun l w).1 ∈ W →
        ∃ k, ∃ u ∈ Icc (x k) (y k), Q.toFun (γ k) u = Q.toFun l w) →
      (∃ (G : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin P.n) (x₀ y₀ : Fin 2 → ℝ) (ρ : Fin 2 → ℝ ≃ₜ ℝ),
        Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => G p.1 p.2) ∧
        G 0 = Homeomorph.refl _ ∧ (∀ t p, p.1 ∉ interior W → G t p = p) ∧
        Disjoint ((fun u => (P.toFun (γ₀ 0) u).1) '' Icc (x₀ 0) (y₀ 0))
          ((fun u => (P.toFun (γ₀ 1) u).1) '' Icc (x₀ 1) (y₀ 1)) ∧
        ∀ k, (x₀ k < y₀ k ∧ InjOn (fun u => (P.toFun (γ₀ k) u).1) (Icc (x₀ k) (y₀ k)) ∧
          ∀ u ∈ Ioo (x₀ k) (y₀ k), (P.toFun (γ₀ k) u).1 ∈ interior W) ∧
          StrictMono (ρ k) ∧ x k = ρ k (x₀ k) ∧ y k = ρ k (y₀ k) ∧
          ∀ u, G 1 (P.toFun (γ₀ k) u) = Q.toFun (γ k) (ρ k u)) →
      (∀ k, ∀ u ∈ Icc (x k) (y k), ∀ v ∈ Icc (x k) (y k),
        (Q.toFun (γ k) u).1 = (Q.toFun (γ k) v).1 → Q.toFun (γ k) u = Q.toFun (γ k) v) ∧
      ∃ k l : Fin 2, l ≠ k ∧ ∀ z ∈ Q.crossings ∩ W, ∃ u ∈ Icc (x k) (y k),
        ∃ v ∈ Icc (x l) (y l), Q.IsCrossing z (γ k) u (γ l) v) :
    ∃ γ x y, Q.HasLayersIn W (m := 2) γ x y := by
  apply exists_hasLayersIn_of_steps move
  intro γ x y arc fill skew reach old
  exact (steps γ x y arc fill skew reach old).imp_left
    fun noSelf k => injOn_of_noSelf (arc k).2.1 (noSelf k)

/-- If both arcs go through every crossing in `W`, then neither crosses itself there: otherwise
three different points of the diagram would have the same projection. -/
lemma noSelf_of_between {Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    {γ : Fin 2 → Fin Q.n} {x y : Fin 2 → ℝ}
    (fill : Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k))
    (skew : ∀ u ∈ Icc (x 0) (y 0), ∀ v ∈ Icc (x 1) (y 1),
      Q.toFun (γ 0) u ≠ Q.toFun (γ 1) v)
    (both : ∀ z ∈ Q.crossings ∩ W, ∃ u ∈ Icc (x 0) (y 0), ∃ v ∈ Icc (x 1) (y 1),
      (Q.toFun (γ 0) u).1 = z ∧ (Q.toFun (γ 1) v).1 = z) :
    ∀ k, ∀ u ∈ Icc (x k) (y k), ∀ v ∈ Icc (x k) (y k),
      (Q.toFun (γ k) u).1 = (Q.toFun (γ k) v).1 → Q.toFun (γ k) u = Q.toFun (γ k) v := by
  -- both arcs go through a self-crossing of either one
  have meet : ∀ k, ∀ u ∈ Icc (x k) (y k), ∀ v,
      (Q.toFun (γ k) u).1 = (Q.toFun (γ k) v).1 → Q.toFun (γ k) u ≠ Q.toFun (γ k) v →
      ∃ p ∈ Icc (x 0) (y 0), ∃ q ∈ Icc (x 1) (y 1),
        (Q.toFun (γ 0) p).1 = (Q.toFun (γ k) u).1 ∧
        (Q.toFun (γ 1) q).1 = (Q.toFun (γ k) u).1 := by
    intro k u hu v proj differ
    have inW : (Q.toFun (γ k) u).1 ∈ Q.image ∩ W := by
      rw [fill]
      exact mem_iUnion.2 ⟨k, u, hu, rfl⟩
    exact both _ ⟨⟨γ k, γ k, u, v, rfl, proj.symm, differ⟩, inW.2⟩
  -- a third point with the same projection forces the first two to be equal
  have third : ∀ k l u v w, (Q.toFun (γ k) u).1 = (Q.toFun (γ k) v).1 →
      (Q.toFun (γ l) w).1 = (Q.toFun (γ k) u).1 →
      Q.toFun (γ k) u ≠ Q.toFun (γ l) w → Q.toFun (γ k) v ≠ Q.toFun (γ l) w →
      Q.toFun (γ k) u = Q.toFun (γ k) v := by
    intro k l u v w proj over offU offV
    rcases Q.no_triple (γ k) (γ k) (γ l) u v w proj over.symm with same | bad | bad
    · exact same
    · exact absurd bad offU
    · exact absurd bad offV
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro u hu v hv proj
    by_contra differ
    obtain ⟨_, _, q, hq, _, atQ⟩ := meet 0 u hu v proj differ
    exact differ (third 0 1 u v q proj atQ (skew u hu q hq) (skew v hv q hq))
  · intro u hu v hv proj
    by_contra differ
    obtain ⟨p, hp, _, _, atP, _⟩ := meet 1 u hu v proj differ
    exact differ (third 1 0 u v p proj atP (skew p hp u hu).symm (skew p hp v hv).symm)

/-- A criterion in terms of crossings alone: the new diagram of a tangency move is layered in `W`
if both arcs go through each of its crossings there, and the same arc is always the upper one. -/
theorem exists_hasLayersIn_of_between {P Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
    (move : P.IsTangencyMove W Q)
    (steps : ∀ (γ : Fin 2 → Fin Q.n) (x y : Fin 2 → ℝ),
      (∀ k, x k < y k ∧ y k < x k + 1 ∧
        (Q.toFun (γ k) (x k)).1 ∈ frontier W ∧ (Q.toFun (γ k) (y k)).1 ∈ frontier W ∧
        ∀ u ∈ Ioo (x k) (y k), (Q.toFun (γ k) u).1 ∈ interior W) →
      Q.image ∩ W = ⋃ k, (fun u => (Q.toFun (γ k) u).1) '' Icc (x k) (y k) →
      (∀ u ∈ Icc (x 0) (y 0), ∀ v ∈ Icc (x 1) (y 1),
        Q.toFun (γ 0) u ≠ Q.toFun (γ 1) v) →
      (∀ l w, (Q.toFun l w).1 ∈ W →
        ∃ k, ∃ u ∈ Icc (x k) (y k), Q.toFun (γ k) u = Q.toFun l w) →
      (∃ (G : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin P.n) (x₀ y₀ : Fin 2 → ℝ) (ρ : Fin 2 → ℝ ≃ₜ ℝ),
        Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => G p.1 p.2) ∧
        G 0 = Homeomorph.refl _ ∧ (∀ t p, p.1 ∉ interior W → G t p = p) ∧
        Disjoint ((fun u => (P.toFun (γ₀ 0) u).1) '' Icc (x₀ 0) (y₀ 0))
          ((fun u => (P.toFun (γ₀ 1) u).1) '' Icc (x₀ 1) (y₀ 1)) ∧
        ∀ k, (x₀ k < y₀ k ∧ InjOn (fun u => (P.toFun (γ₀ k) u).1) (Icc (x₀ k) (y₀ k)) ∧
          ∀ u ∈ Ioo (x₀ k) (y₀ k), (P.toFun (γ₀ k) u).1 ∈ interior W) ∧
          StrictMono (ρ k) ∧ x k = ρ k (x₀ k) ∧ y k = ρ k (y₀ k) ∧
          ∀ u, G 1 (P.toFun (γ₀ k) u) = Q.toFun (γ k) (ρ k u)) →
      (∀ z ∈ Q.crossings ∩ W, ∃ u ∈ Icc (x 0) (y 0), ∃ v ∈ Icc (x 1) (y 1),
        (Q.toFun (γ 0) u).1 = z ∧ (Q.toFun (γ 1) v).1 = z) ∧
      ∃ k l : Fin 2, l ≠ k ∧ ∀ z ∈ Q.crossings ∩ W, ∃ u ∈ Icc (x k) (y k),
        ∃ v ∈ Icc (x l) (y l), Q.IsCrossing z (γ k) u (γ l) v) :
    ∃ γ x y, Q.HasLayersIn W (m := 2) γ x y := by
  apply exists_hasLayersIn_of_noSelf move
  intro γ x y arc fill skew reach old
  exact (steps γ x y arc fill skew reach old).imp_left
    fun both => noSelf_of_between fill skew both

end TangencyArcs

end Khovanov.PlaneDiagram
