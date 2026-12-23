import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.OrientedEdge
import Canon.Lemmas.Links3.NormalSurface.OneTetrahedron
import Canon.Topology.Knot.VolumeConjecture.QuantumHyperbolic
import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.Topology.Triangulation.NormalPath
import Canon.Topology.Triangulation.OrderedGluing.Sanity

/-!
# Tests for the oriented edges of a gluing of tetrahedra

The complement of the figure-eight knot has two edges, so four oriented edges, and reverses none. In
the 3-sphere given by folding a tetrahedron four edges of the tetrahedron form one edge. A single
tetrahedron whose faces are glued by exchanging two pairs of vertices reverses an edge. The oriented
edges can be read off in the glued space, and forgetting the orientation gives the library's edges.
-/

namespace Published2.OrientedEdge.Sanity

universe u

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- Link. The identifications of ordered pairs of vertices are those that the library uses for the
edges of a triangulation with an ordering of the vertices. -/
theorem glued_iff_edgeRel (x y : τ × Fin 4 × Fin 4) : Glued g x y ↔ g.EdgeRel x y := by
  constructor
  · rintro ⟨a, hb, hc, ht, hb', hc'⟩
    exact ⟨a, hb.symm, hc.symm, ht, Prod.ext hb'.symm hc'.symm⟩
  · rintro ⟨a, hb, hc, ht, h⟩
    exact ⟨a, hb.symm, hc.symm, ht, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- Link. In an ordered gluing these are the library's identifications of edges with their
ends. -/
theorem eqvGen_glued_iff_edgeGlued (K : OrderedGluing) (x y : Fin K.numTet × Fin 4 × Fin 4) :
    Relation.EqvGen (Glued (OrderedGluingSanity.toTetrahedralGluing K)) x y ↔ K.EdgeGlued x y := by
  suffices h : Glued (OrderedGluingSanity.toTetrahedralGluing K) = K.EdgeStep by
    rw [h]; rfl
  funext x y
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, hb, hc, ht, hb', hc'⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hb.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hc.symm
    rw [← hk, OrderedGluingSanity.vertexMap_succAbove K (x.1, i)] at hb'
    rw [← hl, OrderedGluingSanity.vertexMap_succAbove K (x.1, i)] at hc'
    exact ⟨i, k, l, hk.symm, hl.symm, Prod.ext ht.symm (Prod.ext hb'.symm hc'.symm)⟩
  · rintro ⟨i, k, l, hb, hc, rfl⟩
    rw [Glued, hb, hc]
    exact ⟨i, (Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm, rfl,
      OrderedGluingSanity.vertexMap_succAbove K (x.1, i) k,
      OrderedGluingSanity.vertexMap_succAbove K (x.1, i) l⟩

private theorem mk_point (t : τ) (s : unitInterval) (b : Fin 4) :
    Quot.mk g.Glued ⟨t, point s b b⟩ = g.vertex t b := by
  refine congrArg (fun x => Quot.mk g.Glued ⟨t, x⟩) (Subtype.ext ?_)
  exact Convex.combo_self (sub_add_cancel _ _) _

/-- Property. For pairs of equal vertices the identifications are those of the vertices. -/
theorem eqvGen_glued_self_iff (t t' : τ) (b b' : Fin 4) :
    Relation.EqvGen (Glued g) (t, b, b) (t', b', b') ↔ g.vertex t b = g.vertex t' b' := by
  let s : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  rw [← mk_point t s, ← mk_point t' s]
  exact eqvGen_glued_iff (s := s) (by norm_num [s]) (by norm_num [s]) (t, b, b) (t', b', b')

/-- Property. Two oriented edges of tetrahedra have the same image exactly when the points that
divide them in the ratio one to three are the same point of the space. -/
theorem of_eq_of_iff_point (t t' : τ) {b c b' c' : Fin 4} (h : b ≠ c) (h' : b' ≠ c')
    (s : unitInterval) (hs : (s : ℝ) = 1 / 4) : of g t h = of g t' h' ↔
      Quot.mk g.Glued ⟨t, point s b c⟩ = Quot.mk g.Glued ⟨t', point s b' c'⟩ :=
  (of_eq_of_iff h h').trans
    (eqvGen_glued_iff (by rw [hs]; norm_num) (by rw [hs]; norm_num) (t, b, c) (t', b', c'))

/-- Property. Every oriented edge of the space is formed by an edge of a tetrahedron. -/
theorem exists_of (e : OrientedEdge g) : ∃ t b c, ∃ h : b ≠ c, of g t h = e := by
  obtain ⟨⟨⟨t, b, c⟩, h⟩, rfl⟩ := Quot.exists_rep e
  exact ⟨t, b, c, h, rfl⟩

/-- Property. An edge of the tetrahedron `t` in the face opposite to the vertex `a` forms the same
oriented edge as its image in the partner of this face. -/
theorem of_partner (t : τ) {a b c : Fin 4} (h : b ≠ c) (hb : a ≠ b) (hc : a ≠ c) :
    of g t h = of g (g.partner (t, a)).1 ((g.vertexMap (t, a)).injective.ne h) :=
  Quot.sound ⟨a, hb, hc, rfl, rfl, rfl⟩

/-- The vertex of the space at which an oriented edge begins. -/
private def start : OrientedEdge g → g.space :=
  Quot.lift (fun x => g.vertex x.1.1 x.1.2.1) fun _ _ ⟨a, hb, _, ht, hb', _⟩ =>
    (eqvGen_glued_self_iff _ _ _ _).1 (.rel _ _ ⟨a, hb, hb, ht, hb', hb'⟩)

/-- Property. The edge of the tetrahedron `t` from its vertex `b` to its vertex `c` begins at the
image of `b` and ends at the image of `c`. -/
theorem start_of (t : τ) {b c : Fin 4} (h : b ≠ c) :
    start (of g t h) = g.vertex t b ∧ start (of g t h).reverse = g.vertex t c :=
  ⟨rfl, rfl⟩

/-- Property. Reversing exchanges the ends, so reversing an edge twice gives it back. -/
theorem reverse_of (t : τ) {b c : Fin 4} (h : b ≠ c) :
    (of g t h).reverse = of g t h.symm ∧ (of g t h).reverse.reverse = of g t h :=
  ⟨rfl, rfl⟩

private theorem edge_eq_of_mk_eq (t t' : τ) {b c b' c' : Fin 4} (h : b ≠ c) (h' : b' ≠ c')
    (H : of g t h = of g t' h') : g.edge t b c h = g.edge t' b' c' h' := by
  refine congrArg (Quot.lift (fun x : {x : τ × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2} =>
    g.edge x.1.1 x.1.2.1 x.1.2.2 x.2) ?_) H
  rintro x y ⟨a, hb, hc, ht, hb', hc'⟩
  refine Quot.sound ⟨a, fun ha => ?_, ht, ?_⟩
  · exact (Sym2.mem_iff.1 ha).elim hb hc
  · exact (congrArg₂ (fun i j => s(i, j)) hb' hc').symm

private theorem of_eq_or {u v : τ × TuraevViro.TetrahedronEdge}
    (H : Relation.EqvGen g.EdgeGlued u v) {t t' : τ} {b c b' c' : Fin 4} (h : b ≠ c)
    (h' : b' ≠ c') (hu : u = (t, TuraevViro.tetrahedronEdge b c h))
    (hv : v = (t', TuraevViro.tetrahedronEdge b' c' h')) :
    of g t h = of g t' h' ∨ of g t h = of g t' h'.symm := by
  induction H generalizing t t' b c b' c' with
  | rel u v H =>
    subst hu hv
    obtain ⟨a, ha, ht, hs⟩ := H
    have hb : a ≠ b := fun h => ha (Sym2.mem_iff.2 (.inl h))
    have hc : a ≠ c := fun h => ha (Sym2.mem_iff.2 (.inr h))
    rcases Sym2.eq_iff.1 hs.symm with ⟨hb', hc'⟩ | ⟨hb', hc'⟩
    · exact .inl (Quot.sound ⟨a, hb, hc, ht, hb', hc'⟩)
    · exact .inr (Quot.sound ⟨a, hb, hc, ht, hb', hc'⟩)
  | refl u =>
    obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 (hu.symm.trans hv)
    rcases Sym2.eq_iff.1 (congrArg Subtype.val hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl rfl, .inr rfl]
  | symm u v _ ih =>
    rcases ih h' h hv hu with H | H
    exacts [.inl H.symm, .inr (congrArg reverse H).symm]
  | trans u v w _ _ ih ih' =>
    obtain ⟨r, ⟨e, he⟩⟩ := v
    induction e with | _ i j
    have hij : i ≠ j := fun h => he (Sym2.mk_isDiag_iff.2 h)
    rcases ih h hij hu rfl with H | H <;> rcases ih' hij h' rfl hv with H' | H'
    · exact .inl (H.trans H')
    · exact .inr (H.trans H')
    · exact .inr (H.trans (congrArg reverse H'))
    · exact .inl (H.trans (congrArg reverse H'))

/-- Link. Two edges of tetrahedra give the same edge of the space, in the library's sense, exactly
when their images are equal for one of the two orientations of the second one. -/
theorem edge_eq_edge_iff (t t' : τ) {b c b' c' : Fin 4} (h : b ≠ c) (h' : b' ≠ c') :
    g.edge t b c h = g.edge t' b' c' h' ↔ of g t h = of g t' h' ∨ of g t h = of g t' h'.symm := by
  refine ⟨fun H => of_eq_or (Quot.eqvGen_exact H) h h' rfl rfl, ?_⟩
  rintro (H | H)
  · exact edge_eq_of_mk_eq t t' h h' H
  · refine (edge_eq_of_mk_eq t t' h h'.symm H).trans ?_
    exact congrArg (fun e => Quot.mk g.EdgeGlued (t', e)) (Subtype.ext Sym2.eq_swap)

/-- The images of the edges from `b` to `c` of the two tetrahedra of the figure-eight knot
complement, numbered so that `0` and `2` are one edge with its two orientations, and `1` and `3` the
other. -/
private def arrow (x : Fin 2 × Fin 4 × Fin 4) : Fin 4 :=
  (![![![0, 0, 1, 1], ![2, 0, 2, 1], ![3, 0, 0, 0], ![3, 3, 2, 0]],
    ![![0, 3, 3, 0], ![1, 0, 0, 0], ![1, 2, 0, 1], ![2, 2, 3, 0]]] x.1 x.2.1 x.2.2 : Fin 4)

private def walk : Fin 4 → Fin 6 → Fin 2 × Fin 4 × Fin 4 :=
  ![![(0, 0, 1), (1, 1, 2), (0, 2, 1), (1, 0, 3), (0, 2, 3), (1, 1, 3)],
    ![(0, 0, 2), (1, 2, 0), (0, 1, 3), (1, 2, 3), (0, 0, 3), (1, 1, 0)],
    ![(0, 1, 0), (1, 2, 1), (0, 1, 2), (1, 3, 0), (0, 3, 2), (1, 3, 1)],
    ![(0, 2, 0), (1, 0, 2), (0, 3, 1), (1, 3, 2), (0, 3, 0), (1, 0, 1)]]

private theorem arrow_eq (x y : {x : Fin 2 × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2})
    (h : Glued FigureEightKnot.gluing x y) : arrow x = arrow y := by
  obtain ⟨⟨t, b, c⟩, hbc⟩ := x
  obtain ⟨⟨t', b', c'⟩, hbc'⟩ := y
  obtain ⟨a, hb, hc, rfl, rfl, rfl⟩ := h
  revert t a b c
  decide

private theorem eqvGen_walk (k : Fin 4) (i : Fin 6) :
    Relation.EqvGen (Glued FigureEightKnot.gluing) (walk k 0) (walk k i) := by
  have h : ∀ k, ∀ i : Fin 5, Glued FigureEightKnot.gluing (walk k i.castSucc) (walk k i.succ) := by
    unfold Glued
    decide
  induction i using Fin.induction with
  | zero => exact .refl _
  | succ i ih => exact .trans _ _ _ ih (.rel _ _ (h k i))

private def number : OrientedEdge FigureEightKnot.gluing → Fin 4 :=
  Quot.lift (fun x => arrow x) arrow_eq

/-- Example. In the complement of the figure-eight knot the edge of the first tetrahedron from the
vertex `0` to the vertex `1` is glued to two edges of the second one. -/
theorem glued_figureEight (y : Fin 2 × Fin 4 × Fin 4) :
    Glued FigureEightKnot.gluing (0, 0, 1) y ↔ y = (1, 1, 2) ∨ y = (1, 1, 3) := by
  unfold Glued
  revert y
  decide

/-- Example. The complement of the figure-eight knot has four oriented edges. -/
theorem card_figureEight : Nat.card (OrientedEdge FigureEightKnot.gluing) = 4 := by
  have hne : ∀ k i, (walk k i).2.1 ≠ (walk k i).2.2 := by decide
  have hwalk : ∀ x : Fin 2 × Fin 4 × Fin 4, x.2.1 ≠ x.2.2 → ∃ i, walk (arrow x) i = x := by
    decide
  have harrow : ∀ k, arrow (walk k 0) = k := by decide
  have hrep (e : OrientedEdge FigureEightKnot.gluing) :
      e = of _ (walk (number e) 0).1 (hne (number e) 0) := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep e
    obtain ⟨i, hi⟩ := hwalk x.1 x.2
    have hx := eqvGen_walk (arrow x) i
    rw [hi] at hx
    exact (of_eq_of_iff x.2 (hne _ 0)).2 (.symm _ _ hx)
  have h : Function.Bijective number :=
    ⟨fun e e' h => by rw [hrep e, hrep e', h], fun k => ⟨of _ (walk k 0).1 (hne k 0), harrow k⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h), Nat.card_fin]

/-- Example. In the complement of the figure-eight knot no edge is reversed. -/
theorem noneReversed_figureEight : NoneReversed FigureEightKnot.gluing := by
  intro e h
  have harrow : ∀ t b c, b ≠ c → arrow (t, c, b) ≠ arrow (t, b, c) := by decide
  obtain ⟨x, rfl⟩ := Quot.exists_rep e
  exact harrow _ _ _ x.2 (congrArg number h)

open Published3.NormalSurface in
/-- Example. In the 3-sphere given by folding a tetrahedron the edges from the vertices `0` and `1`
to the vertices `2` and `3` form one oriented edge, which is different from its reverse. -/
theorem of_foldedSphere :
    (∀ b c : Fin 4, ∀ h : b ≠ c, b < 2 → 2 ≤ c →
      of foldedSphere () h = of foldedSphere () (show (0 : Fin 4) ≠ 2 by decide)) ∧
    (of foldedSphere () (show (0 : Fin 4) ≠ 2 by decide)).reverse ≠
      of foldedSphere () (show (0 : Fin 4) ≠ 2 by decide) := by
  refine ⟨fun b c h hb hc => ?_, fun H => ?_⟩
  · have h1 : of foldedSphere () (show (0 : Fin 4) ≠ 2 by decide) =
        of foldedSphere () (show (1 : Fin 4) ≠ 2 by decide) :=
      of_partner (a := 1) () _ (by decide) (by decide)
    have h2 : of foldedSphere () (show (0 : Fin 4) ≠ 2 by decide) =
        of foldedSphere () (show (0 : Fin 4) ≠ 3 by decide) :=
      of_partner (a := 3) () _ (by decide) (by decide)
    have h3 : of foldedSphere () (show (1 : Fin 4) ≠ 2 by decide) =
        of foldedSphere () (show (1 : Fin 4) ≠ 3 by decide) :=
      of_partner (a := 3) () _ (by decide) (by decide)
    fin_cases b <;> fin_cases c <;> first
      | exact absurd hb (by decide)
      | exact absurd hc (by decide)
      | exact rfl
      | exact h1.symm
      | exact h2.symm
      | exact (h1.trans h3).symm
  · have h : ∀ a i : Fin 4, foldedSphere.vertexMap ((), a) i < 2 ↔ i < 2 := by decide
    let f : OrientedEdge foldedSphere → Prop := Quot.lift (fun x => x.1.2.1 < 2) (by
      rintro x y ⟨a, -, -, -, hb, -⟩
      exact propext ((h a _).symm.trans (by rw [hb])))
    have h1 : ((2 : Fin 4) < 2) = ((0 : Fin 4) < 2) := congrArg f H
    exact absurd h1 (by decide)

/-- Non-example. The faces of a single tetrahedron can be glued in pairs by exchanging the vertices
`0` and `1` and the vertices `2` and `3`, and this reverses an edge. -/
theorem exists_reversed : ∃ g : TetrahedralGluing Unit,
    (∀ f, g.vertexMap f = Equiv.swap 0 1 * Equiv.swap 2 3) ∧ ¬ NoneReversed g := by
  let g : TetrahedralGluing Unit :=
    { partner := fun f => ((), (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) f.2)
      vertexMap := fun _ => Equiv.swap 0 1 * Equiv.swap 2 3
      partner_partner := by decide
      partner_ne := by decide
      vertexMap_self := fun _ => rfl
      vertexMap_partner := by decide }
  exact ⟨g, fun _ => rfl, fun h => h (of g () (zero_ne_one (α := Fin 4)))
    (Quot.sound ⟨2, by decide⟩)⟩

/-- Link. No edge is reversed exactly when the projection of the tetrahedra to the space is
injective on the interior of each simplex, as the library asks of ideal triangulations. -/
theorem noneReversed_iff_injectiveOnInteriors : NoneReversed g ↔ g.InjectiveOnInteriors :=
  noneReversed_iff

/-- Property. If every edge has two different ends then none is reversed. -/
theorem noneReversed_of_vertex_ne (h : ∀ t b c, b ≠ c → g.vertex t b ≠ g.vertex t c) :
    NoneReversed g := by
  refine noneReversed_iff_eqvGen.2 fun t b c hbc H => h t b c hbc ?_
  suffices ∀ x y : τ × Fin 4 × Fin 4, Relation.EqvGen (Glued g) x y →
      g.vertex x.1 x.2.1 = g.vertex y.1 y.2.1 from this _ _ H
  intro x y H
  induction H with
  | rel x y H =>
    obtain ⟨a, hb, -, ht, hb', -⟩ := H
    exact (eqvGen_glued_self_iff _ _ _ _).1 (.rel _ _ ⟨a, hb, hb, ht, hb', hb'⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Published2.OrientedEdge.Sanity
