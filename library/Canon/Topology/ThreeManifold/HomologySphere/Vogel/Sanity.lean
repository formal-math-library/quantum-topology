import Canon.Topology.ThreeManifold.HomologySphere.Vogel
import Canon.Lemmas.SharedLemmasB.JacobiReading.Basic
import Canon.Lemmas.JacobiDiagram.CircleTripod
import Canon.Lemmas.JacobiDiagram.OfGraph
import Canon.Lemmas.JacobiDiagram.SoThree
import Canon.Published2.JacobiDiagram.Theta

/-!
# Tests for the theta graph and for connected Jacobi diagrams

The theta graph is drawn in the plane, with the counterclockwise order at both vertices.  It is the
graph `Published2.JacobiDiagram.theta`, and the `so(3)` weight system has the value `-6` at it.

A Jacobi diagram is stored as a set of half-edges with a pairing; two half-edges are adjacent when
they form an edge or sit at the same trivalent vertex, and the diagram is connected when it is not
empty and any two of its half-edges are joined by a chain of adjacencies.  The tests below check
this on the theta graph, on one strut and on two disjoint struts, and characterise connectedness
by the absence of a proper union of components.  On the circle, one chord and the tripod are
connected and two chords side by side are not: the skeleton does not join the feet that lie on
it.  A connected diagram has at least two half-edges.
-/

namespace JacobiDiagram.VogelSanity

open JacobiDiagram (HalfEdge)

variable {X : TangleSkeleton} {Y : Type*}

/-- Adjacency of half-edges in `D`: the two ends of an edge, or two slots of one trivalent
vertex. -/
abbrev Adj (D : JacobiDiagram X Y) (a b : HalfEdge X Y) : Prop :=
  b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k'

/-- Adjacency is symmetric. -/
theorem adj_symm (D : JacobiDiagram X Y) {a b : HalfEdge X Y} (h : Adj D a b) : Adj D b a := by
  rcases h with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact .inl (D.pair_pair a).symm
  · exact .inr ⟨v, k', k, rfl, rfl⟩

/-- Being joined by a chain of adjacencies is symmetric. -/
theorem reachable_symm (D : JacobiDiagram X Y) {a b : HalfEdge X Y}
    (h : Relation.ReflTransGen (Adj D) a b) : Relation.ReflTransGen (Adj D) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (adj_symm D hbc) ih

/-- A diagram is connected as soon as one of its half-edges is joined to all the others. -/
theorem isConnected_of_forall_reachable {D : JacobiDiagram X Y} {e₀ : HalfEdge X Y}
    (h₀ : e₀ ∈ D.ends) (h : ∀ e ∈ D.ends, Relation.ReflTransGen (Adj D) e₀ e) : D.IsConnected :=
  ⟨⟨e₀, h₀⟩, fun e he e' he' => (reachable_symm D (h e he)).trans (h e' he')⟩

/-- A diagram without half-edges is not connected. -/
theorem not_isConnected_of_ends_eq_empty {D : JacobiDiagram X Y} (h : D.ends = ∅) :
    ¬ D.IsConnected := fun hD => Finset.not_nonempty_empty (h ▸ hD.1)

/-- The partner of a half-edge of `D` is a half-edge of `D`. -/
theorem pair_mem {D : JacobiDiagram X Y} {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra hn
  exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he

/-- Connectedness says that the diagram has exactly one component: it is not empty, and a set of
half-edges closed under both adjacencies is empty or everything. -/
theorem isConnected_iff_forall_isUnionOfComponents (D : JacobiDiagram X Y) :
    D.IsConnected ↔ D.ends.Nonempty ∧
      ∀ S, D.IsUnionOfComponents S → S = ∅ ∨ S = D.ends := by
  classical
  constructor
  · rintro ⟨hne, hD⟩
    refine ⟨hne, fun S ⟨hS, hpair, hvert⟩ => ?_⟩
    rcases S.eq_empty_or_nonempty with h | ⟨e, he⟩
    · exact .inl h
    · refine .inr (Finset.Subset.antisymm hS fun e' he' => ?_)
      have key : ∀ b, Relation.ReflTransGen (Adj D) e b → b ∈ S := fun b hb => by
        induction hb with
        | refl => exact he
        | tail _ hbc ih =>
          rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
          · exact hpair _ ih
          · exact hvert v k k' ih
      exact key e' (hD e (hS he) e' he')
  · rintro ⟨⟨e₀, h₀⟩, hD⟩
    refine isConnected_of_forall_reachable h₀ fun e he => ?_
    have hS : D.IsUnionOfComponents
        (D.ends.filter fun b => Relation.ReflTransGen (Adj D) e₀ b) := by
      refine ⟨Finset.filter_subset _ _, fun b hb => ?_, fun v k k' hb => ?_⟩
      · rw [Finset.mem_filter] at hb ⊢
        exact ⟨pair_mem hb.1, hb.2.tail (.inl rfl)⟩
      · rw [Finset.mem_filter] at hb ⊢
        exact ⟨D.inner_mem v k k' hb.1, hb.2.tail (.inr ⟨v, k, k', rfl, rfl⟩)⟩
    rcases hD _ hS with h | h
    · exact absurd (Finset.mem_filter.2 ⟨h₀, Relation.ReflTransGen.refl⟩)
        (by rw [h]; exact Finset.notMem_empty _)
    · exact (Finset.mem_filter.1 (h ▸ he)).2

/-- The half-edges of the theta graph are the three slots of its two trivalent vertices. -/
theorem mem_ends_theta (e : HalfEdge (.twist 0) Empty) :
    e ∈ theta.ends ↔ ∃ k, e = .inner 0 k ∨ e = .inner 1 k := by
  simp [theta, Fin.exists_fin_succ]
  tauto

/-- The half-edges of a graph with the trivalent vertices `0` and `1` and no legs, as half-edges of a
`JacobiDiagram`: the slot `i` of the vertex `v` stays the slot `i` of the vertex `v`. -/
def slot : Jacobi.HalfEdge (Fin 2) Empty → HalfEdge (.twist 0) Empty :=
  Sum.elim (fun x => .inner x.1 x.2) Empty.elim

/-- Different half-edges of the graph become different half-edges of the diagram. -/
theorem slot_injective : slot.Injective := by
  rintro (⟨v, i⟩ | ⟨⟨⟩⟩) (⟨w, j⟩ | ⟨⟨⟩⟩) h
  obtain ⟨h, rfl⟩ := HalfEdge.inner.inj h
  exact congrArg (fun u => Sum.inl (u, i)) (Fin.ext h)

/-- The half-edges of the theta graph are those that come from the graph. -/
theorem mem_ends_theta_iff_slot (e : HalfEdge (.twist 0) Empty) :
    e ∈ theta.ends ↔ ∃ x, slot x = e := by
  rw [mem_ends_theta]
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨.inl (0, k), rfl⟩
    · exact ⟨.inl (1, k), rfl⟩
  · rintro ⟨⟨v, k⟩ | ⟨⟨⟩⟩, rfl⟩
    match v with
    | 0 => exact ⟨k, .inl rfl⟩
    | 1 => exact ⟨k, .inr rfl⟩

open SharedLemmasB.JacobiReading in
/-- The theta graph is the one of `Published2.JacobiDiagram.theta`, in the other encoding of Jacobi
diagrams: its half-edges are the slots of the same two vertices, in the same cyclic orders, and the
edges are the same. -/
theorem reads_theta : Reads theta (.mk (Fin 2) Empty Published2.JacobiDiagram.theta (fun _ => [])
    (fun _ => List.nodup_nil) (fun _ _ _ => List.disjoint_nil_left _) nofun) :=
  ⟨slot, IsStraight.isPlacement ⟨slot_injective, fun v => ⟨Fin.val (n := 2) v, fun _ => rfl⟩,
    fun _ => ⟨Empty.elim, nofun, .nil⟩⟩, mem_ends_theta_iff_slot, by decide⟩

/-- Exchanging the slots `1` and `2` at one vertex of the theta graph gives the graph whose edges
follow each other in the same order at both vertices. -/
def twistedTheta : JacobiDiagram (.twist 0) Empty :=
  relabelOn (Equiv.swap (HalfEdge.inner 1 1) (.inner 1 2)) theta (by decide) (by decide)

/-- The `so(3)` weight system has the value `-6` at the theta graph: its three edges have
different colours in six ways, and the colours follow each other in opposite orders at the two
vertices. -/
theorem theta_soThreeWeight : theta.soThreeWeight = -6 := by
  have h := soThreeWeight_add_of_isRelabel (D' := twistedTheta) (v := 1) (by decide)
    (isRelabel_relabelOn _ _ _ _) (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    fun _ => Equiv.swap_apply_of_ne_of_ne
  rw [soThreeWeight_theta (D := twistedTheta) zero_ne_one mem_ends_theta (by decide)] at h
  omega

/-- The theta graph is connected: every half-edge is joined to slot `0` of vertex `0` through the
vertex `0` and one edge. -/
theorem theta_isConnected : theta.IsConnected := by
  refine isConnected_of_forall_reachable (e₀ := .inner 0 0) (by simp [theta]) fun e he => ?_
  rcases e with ⟨_ | _ | v, k⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩
  · exact .single (.inr ⟨0, 0, k, rfl, rfl⟩)
  · exact .tail (.single (.inr ⟨0, 0, -k, rfl, rfl⟩)) (.inl (congrArg _ (neg_neg k).symm))
  · exact absurd he (by simp [theta])
  · exact absurd he (by simp [theta])

/-- The theta graph has no univalent vertex, so it is connected without being
boundary-connected: the two notions differ on vacuum diagrams. -/
theorem not_isBoundaryConnected_theta : ¬ theta.IsBoundaryConnected := by
  intro h
  obtain ⟨e', he', hr⟩ := h (.inner 0 0) (by simp [theta])
  have key : ∀ b, Relation.ReflTransGen (Adj theta) (.inner 0 0) b → b.isInner = true :=
    fun b hb => by
      induction hb with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
        · rcases b with ⟨_ | _ | v, k⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩
          · rfl
          · rfl
          · rfl
          · exact absurd ih (by simp [HalfEdge.isInner])
        · rfl
  rw [key e' hr] at he'
  exact Bool.noConfusion he'

/-- A connected diagram with a univalent vertex is boundary-connected. -/
theorem IsConnected.isBoundaryConnected {D : JacobiDiagram X Y} (hD : D.IsConnected)
    {e₀ : HalfEdge X Y} (h₀ : e₀ ∈ D.ends) (hi : e₀.isInner = false) : D.IsBoundaryConnected :=
  fun e he => ⟨e₀, hi, hD.2 e he e₀ h₀⟩

/-- The pairing of `m` struts on the legs `0, 1, …, 2m - 1` of one colour: `2i ↔ 2i + 1`. -/
def strutPair (m n : ℕ) : ℕ :=
  if n < 2 * m then (if n % 2 = 0 then n + 1 else n - 1) else n

theorem strutPair_strutPair (m n : ℕ) : strutPair m (strutPair m n) = n := by
  unfold strutPair
  split_ifs <;> omega

theorem strutPair_eq_self (m n : ℕ) : strutPair m n = n ↔ ¬ n < 2 * m := by
  unfold strutPair
  split_ifs <;> omega

/-- The disjoint union of `m` struts, on the legs `0, 1, …, 2m - 1` of the one colour. -/
def struts (X : TangleSkeleton) (m : ℕ) : JacobiDiagram X Unit where
  ends := (Finset.range (2 * m)).map ⟨HalfEdge.leg (), fun _ _ h => by injection h⟩
  pair
    | .leg y n => .leg y (strutPair m n)
    | e => e
  pair_pair
    | .leg y n => by simp only [strutPair_strutPair]
    | .inner .. | .foot .. => rfl
  pair_eq_self
    | .leg y n => by
      simp only [HalfEdge.leg.injEq, true_and, strutPair_eq_self, Finset.mem_map,
        Finset.mem_range]
      exact not_congr ⟨fun h => ⟨n, h, rfl⟩, fun ⟨a, ha, h⟩ => by injection h with _ h; exact h ▸ ha⟩
    | .inner .. | .foot .. => by simp
  inner_mem _ _ _ h := by simp at h

theorem mem_struts_ends {m : ℕ} {e : HalfEdge X Unit} :
    e ∈ (struts X m).ends ↔ ∃ n < 2 * m, e = .leg () n := by
  simp only [struts, Finset.mem_map, Finset.mem_range]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- One strut is connected: its two legs form an edge. -/
theorem isConnected_struts_one : (struts X 1).IsConnected := by
  refine isConnected_of_forall_reachable (e₀ := .leg () 0)
    (mem_struts_ends.2 ⟨0, by omega, rfl⟩) fun e he => ?_
  obtain ⟨n, hn, rfl⟩ := mem_struts_ends.1 he
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact .refl
  · exact .single (.inl rfl)

/-- Two disjoint struts are not connected: the first strut is a union of components that is
neither empty nor everything. -/
theorem not_isConnected_struts_two : ¬ (struts X 2).IsConnected := by
  intro h
  have hS : (struts X 2).IsUnionOfComponents (struts X 1).ends := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun v k k' he => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := mem_struts_ends.1 he
      exact mem_struts_ends.2 ⟨n, by omega, rfl⟩
    · obtain ⟨n, hn, rfl⟩ := mem_struts_ends.1 he
      refine mem_struts_ends.2 ⟨strutPair 2 n, ?_, rfl⟩
      unfold strutPair
      split_ifs <;> omega
    · obtain ⟨n, -, hn⟩ := mem_struts_ends.1 he
      cases hn
  rcases ((isConnected_iff_forall_isUnionOfComponents _).1 h).2 _ hS with h0 | h1
  · exact absurd (mem_struts_ends.2 ⟨0, by omega, rfl⟩ : HalfEdge.leg () 0 ∈ (struts X 1).ends)
      (by rw [h0]; exact Finset.notMem_empty _)
  · have h2 : HalfEdge.leg () 2 ∈ (struts X 1).ends := by
      rw [h1]; exact mem_struts_ends.2 ⟨2, by omega, rfl⟩
    obtain ⟨n, hn, hn'⟩ := mem_struts_ends.1 h2
    injection hn' with _ hn''
    omega

/-- A connected diagram has at least two half-edges: it has a half-edge, and the other half of
the edge of this half-edge is another one. -/
theorem two_le_card_ends_of_isConnected {D : JacobiDiagram X Y} (hD : D.IsConnected) :
    2 ≤ D.ends.card := by
  obtain ⟨e, he⟩ := hD.1
  have hne : D.pair e ≠ e := fun h => (D.pair_eq_self e).1 h he
  exact Finset.one_lt_card.2 ⟨D.pair e, pair_mem he, e, he, hne⟩

/-- The diagram of `m` chords on the circle, side by side: its half-edges are the feet
`0, 1, …, 2m - 1` on the circle, and the chord number `i` joins the feet `2i` and `2i + 1`. -/
def chords (m : ℕ) : JacobiDiagram WilsonLoop Empty where
  ends := (Finset.range (2 * m)).map
    ⟨HalfEdge.foot WilsonLoop.circle, fun _ _ h => by injection h⟩
  pair
    | .foot j n => .foot j (strutPair m n)
    | e => e
  pair_pair
    | .foot j n => by simp only [strutPair_strutPair]
    | .inner .. | .leg .. => rfl
  pair_eq_self
    | .foot j n => by
      obtain rfl := WilsonLoop.eq_circle j
      simp only [HalfEdge.foot.injEq, true_and, strutPair_eq_self, Finset.mem_map,
        Finset.mem_range]
      exact not_congr
        ⟨fun h => ⟨n, h, rfl⟩, fun ⟨a, ha, h⟩ => by injection h with _ h; exact h ▸ ha⟩
    | .inner .. | .leg .. => by simp
  inner_mem _ _ _ h := by simp at h

theorem mem_chords_ends {m : ℕ} {e : HalfEdge WilsonLoop Empty} :
    e ∈ (chords m).ends ↔ ∃ n < 2 * m, e = .foot WilsonLoop.circle n := by
  simp only [chords, Finset.mem_map, Finset.mem_range]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- One chord on the circle is connected: its two feet form an edge. -/
theorem isConnected_chords_one : (chords 1).IsConnected := by
  refine isConnected_of_forall_reachable (e₀ := .foot WilsonLoop.circle 0)
    (mem_chords_ends.2 ⟨0, by omega, rfl⟩) fun e he => ?_
  obtain ⟨n, hn, rfl⟩ := mem_chords_ends.1 he
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact .refl
  · exact .single (.inl rfl)

/-- Two chords side by side on the same circle are not connected: the circle does not join
the feet that lie on it, and the first chord is a union of components that is neither empty
nor everything. -/
theorem not_isConnected_chords_two : ¬ (chords 2).IsConnected := by
  intro h
  have hS : (chords 2).IsUnionOfComponents (chords 1).ends := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun v k k' he => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := mem_chords_ends.1 he
      exact mem_chords_ends.2 ⟨n, by omega, rfl⟩
    · obtain ⟨n, hn, rfl⟩ := mem_chords_ends.1 he
      refine mem_chords_ends.2 ⟨strutPair 2 n, ?_, rfl⟩
      unfold strutPair
      split_ifs <;> omega
    · obtain ⟨n, -, hn⟩ := mem_chords_ends.1 he
      cases hn
  rcases ((isConnected_iff_forall_isUnionOfComponents _).1 h).2 _ hS with h0 | h1
  · exact absurd (mem_chords_ends.2 ⟨0, by omega, rfl⟩ :
      HalfEdge.foot WilsonLoop.circle 0 ∈ (chords 1).ends)
      (by rw [h0]; exact Finset.notMem_empty _)
  · have h2 : HalfEdge.foot WilsonLoop.circle 2 ∈ (chords 1).ends := by
      rw [h1]; exact mem_chords_ends.2 ⟨2, by omega, rfl⟩
    obtain ⟨n, hn, hn'⟩ := mem_chords_ends.1 h2
    injection hn' with _ hn''
    omega

/-- The tripod on the circle, one trivalent vertex joined to three points of the circle, is
connected: every foot is joined to its slot of the vertex by an edge, and the three slots are
joined through the vertex. -/
theorem isConnected_circleTripod : circleTripod.IsConnected := by
  refine isConnected_of_forall_reachable (e₀ := .inner 0 0) (by simp [circleTripod])
    fun e he => ?_
  simp only [circleTripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single (.inr ⟨0, 0, 1, rfl, rfl⟩)
  · exact .single (.inr ⟨0, 0, 2, rfl, rfl⟩)
  · exact .single (.inl rfl)
  · exact .tail (.single (.inr ⟨0, 0, 1, rfl, rfl⟩)) (.inl rfl)
  · exact .tail (.single (.inr ⟨0, 0, 2, rfl, rfl⟩)) (.inl rfl)

end JacobiDiagram.VogelSanity
