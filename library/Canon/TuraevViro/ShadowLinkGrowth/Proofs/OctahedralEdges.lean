/-
The edges and vertices of the octahedral triangulation.
-/
import Canon.TuraevViro.Colouring
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Triangulation

/-!
# The edges and vertices of the octahedral triangulation

An edge of the octahedral triangulation is either a spoke, from the centre of an octahedron to one
of its six strands, or an edge of an octahedron at a corner, which is shared by the two layers
and with the corner at the other end of the edge of the graph.  The vertices that are not ideal are
the centres.

## Main definitions

* `TuraevViro.ShadowLink.EdgeIndex`: the spokes and the edges at the pairs of corners.
* `TuraevViro.ShadowLink.octEdgeEquiv`: they are the edges of the triangulation.
* `TuraevViro.ShadowLink.octVertexEquiv`: the centres are its vertices that are not ideal.
-/

noncomputable section

open FundamentalShadowLink

namespace TuraevViro

/-- An edge of a side and its image on the other side of the face are one edge. -/
theorem GluedTetrahedra.edge_eq_edge_perm {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (f : T.Face) {a b : Fin 4} (h : a ≠ b) (ha : a ≠ (T.side (f, false)).2)
    (hb : b ≠ (T.side (f, false)).2) :
    T.edge (T.side (f, false)).1 ⟨{a, b}, Finset.card_pair h⟩ =
      T.edge (T.side (f, true)).1
        ⟨{T.perm f a, T.perm f b}, Finset.card_pair ((T.perm f).injective.ne h)⟩ :=
  Quot.sound ⟨f, rfl, by simp [ha.symm, hb.symm], rfl, by simp [Finset.image_insert]⟩

namespace ShadowLink

/-- The place of another corner among the three. -/
def cornerPlace (i k : Fin 4) : Fin 3 :=
  ⟨min 2 (if k < i then k.1 else k.1 - 1), by omega⟩

/-- The other corner at a place has that place. -/
theorem cornerPlace_succAbove (i : Fin 4) (n : Fin 3) : cornerPlace i (i.succAbove n) = n := by
  revert i n
  decide

/-- Another corner is the one at its place. -/
theorem succAbove_cornerPlace {i k : Fin 4} (h : k ≠ i) : i.succAbove (cornerPlace i k) = k := by
  revert i k
  decide

/-- The fourth corner differs from three. -/
theorem pairSwap_ne {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairSwap a b c ≠ a ∧ pairSwap a b c ≠ b ∧ pairSwap a b c ≠ c := by
  revert a b c
  decide

/-- Only the fourth corner differs from three. -/
theorem eq_pairSwap {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : d ≠ a)
    (hb : d ≠ b) (hc : d ≠ c) : d = pairSwap a b c := by
  revert a b c d
  decide

/-- The fourth corner does not depend on the order of the first two. -/
theorem pairSwap_comm (a b : Fin 4) : pairSwap a b = pairSwap b a := by
  revert a b
  decide

/-- The exchange is its own inverse. -/
theorem pairSwap_pairSwap (a b c : Fin 4) : pairSwap a b (pairSwap a b c) = c := by
  revert a b c
  decide

/-- The ends of a strand give it back. -/
theorem strandBetween_strandEnds (j : Fin 6) :
    strandBetween (strandEnds j).1 (strandEnds j).2 = j := by
  revert j
  decide

/-- The ends of a strand differ. -/
theorem strandEnds_ne (j : Fin 6) : (strandEnds j).1 ≠ (strandEnds j).2 := by
  revert j
  decide

/-- The ends of the strand between two corners are those corners. -/
theorem strandEnds_strandBetween {i m : Fin 4} (h : i ≠ m) :
    strandEnds (strandBetween i m) = (i, m) ∨ strandEnds (strandBetween i m) = (m, i) := by
  revert i m
  decide

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The spokes, one for each octahedron and strand, and the edges at the corners, three for each
edge of the graph. -/
abbrev EdgeIndex : Type :=
  (Fin g × Bool × Fin 6) ⊕ ({e : Fin g × Fin 4 // toLex e < toLex (D.partner e)} × Fin 3)

/-- The edge at the corner `e` on the hexagon opposite to `k`. -/
def cornerEdgeIndex (e : Fin g × Fin 4) (k : Fin 4) :
    {e : Fin g × Fin 4 // toLex e < toLex (D.partner e)} × Fin 3 :=
  if he : toLex e < toLex (D.partner e) then (⟨e, he⟩, cornerPlace e.2 k)
  else (⟨D.partner e, toLex_partner_lt D he⟩, cornerPlace (D.partner e).2 (D.gluing e k))

/-- The index is that at the other end of the edge of the graph. -/
theorem cornerEdgeIndex_partner (e : Fin g × Fin 4) (k : Fin 4) :
    cornerEdgeIndex D (D.partner e) (D.gluing e k) = cornerEdgeIndex D e k := by
  by_cases he : toLex e < toLex (D.partner e)
  · have hn : ¬ toLex (D.partner e) < toLex (D.partner (D.partner e)) := by
      rw [D.partner_partner]
      exact he.not_gt
    have he' : ¬ toLex (D.partner e) < toLex e := he.not_gt
    simp only [cornerEdgeIndex, dif_pos he, D.gluing_partner, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, D.partner_partner, dif_neg he']
  · simp only [cornerEdgeIndex, dif_neg he, dif_pos (toLex_partner_lt D he)]

/-- The index of the edge of a tetrahedron through two of its vertices. -/
def pairIndex : OctTet g → Fin 4 → Fin 4 → EdgeIndex D
  | (v, s, Sum.inl i), a, c =>
    if a = i then Sum.inl (v, s, strandBetween i c)
    else if c = i then Sum.inl (v, s, strandBetween i a)
    else Sum.inr (cornerEdgeIndex D (v, i) (pairSwap a c i))
  | (v, s, Sum.inr k), a, c =>
    if a = k then Sum.inl (v, s, strandBetween k c + 3)
    else if c = k then Sum.inl (v, s, strandBetween k a + 3)
    else Sum.inr (cornerEdgeIndex D (v, pairSwap a c k) k)

/-- The index does not depend on the order of the two vertices. -/
theorem pairIndex_comm (t : OctTet g) (a c : Fin 4) : pairIndex D t a c = pairIndex D t c a := by
  obtain ⟨v, s, i | k⟩ := t <;> simp only [pairIndex, pairSwap_comm a c] <;> split_ifs <;>
    simp_all

/-- The index is kept by the gluing of a face. -/
theorem pairIndex_perm (f : OctFace D) {a c : Fin 4} (h : a ≠ c)
    (ha : a ≠ (octSide D (f, false)).2) (hc : c ≠ (octSide D (f, false)).2) :
    pairIndex D (octSide D (f, true)).1 (octPerm D f a) (octPerm D f c) =
      pairIndex D (octSide D (f, false)).1 a c := by
  obtain ⟨v, b, ⟨⟨i, k⟩, hik⟩⟩ | ⟨v, k⟩ | ⟨⟨⟨v, i⟩, he⟩, b⟩ := f
  · replace ha : a ≠ k := ha
    replace hc : c ≠ k := hc
    show pairIndex D (v, b, Sum.inr k) (pairSwap i k a) (pairSwap i k c) =
      pairIndex D (v, b, Sum.inl i) a c
    have hki : ∀ x, pairSwap i k x = k ↔ x = i := fun x =>
      (Equiv.injective _).eq_iff' (pairSwap_left i k)
    by_cases h1 : a = i
    · subst h1
      simp [pairIndex, pairSwap_left, strandBetween_pairSwap hik h.symm hc]
    by_cases h2 : c = i
    · subst h2
      simp [pairIndex, pairSwap_left, hki, h, strandBetween_pairSwap hik h ha]
    have e1 : c = pairSwap i k a := eq_pairSwap hik (Ne.symm h1) ha.symm h2 hc h.symm
    have e2 : a = pairSwap i k c := eq_pairSwap hik (Ne.symm h2) hc.symm h1 ha h
    rw [← e1, ← e2]
    simp only [pairIndex, if_neg h1, if_neg h2, if_neg ha, if_neg hc, pairSwap_comm c a,
      ← eq_pairSwap h ha hc (Ne.symm h1) (Ne.symm h2) hik,
      ← eq_pairSwap h h1 h2 ha.symm hc.symm hik.symm]
  · show pairIndex D (v, true, Sum.inr k) a c = pairIndex D (v, false, Sum.inr k) a c
    replace ha : a ≠ k := ha
    replace hc : c ≠ k := hc
    simp [pairIndex, ha, hc]
  · replace ha : a ≠ i := ha
    replace hc : c ≠ i := hc
    show pairIndex D ((D.partner (v, i)).1, D.flipLayer (v, i) b, Sum.inl (D.partner (v, i)).2)
      (D.gluing (v, i) a) (D.gluing (v, i) c) = pairIndex D (v, b, Sum.inl i) a c
    have hne : ∀ {x y}, x ≠ y → D.gluing (v, i) x ≠ D.gluing (v, i) y :=
      fun h => (D.gluing (v, i)).injective.ne h
    obtain ⟨n1, n2, n3⟩ := pairSwap_ne h ha hc
    have e : pairSwap (D.gluing (v, i) a) (D.gluing (v, i) c) (D.partner (v, i)).2 =
        D.gluing (v, i) (pairSwap a c i) := by
      rw [← D.gluing_apply (v, i)]
      exact (eq_pairSwap (hne h) (hne ha) (hne hc) (hne n1) (hne n2) (hne n3)).symm
    have ga : D.gluing (v, i) a ≠ (D.partner (v, i)).2 := D.gluing_apply (v, i) ▸ hne ha
    have gc : D.gluing (v, i) c ≠ (D.partner (v, i)).2 := D.gluing_apply (v, i) ▸ hne hc
    simp only [pairIndex, if_neg ha, if_neg hc, if_neg ga, if_neg gc, e]
    rw [show ((D.partner (v, i)).1, (D.partner (v, i)).2) = D.partner (v, i) from rfl,
      cornerEdgeIndex_partner]

/-- The index of an edge of a tetrahedron. -/
def edgeIndex (x : OctTet g × TetEdge) : EdgeIndex D :=
  pairIndex D x.1 (x.2.1.min' (Finset.card_pos.1 (by rw [x.2.2]; norm_num)))
    (x.2.1.max' (Finset.card_pos.1 (by rw [x.2.2]; norm_num)))

/-- The index of the edge through two vertices. -/
theorem edgeIndex_pair (t : OctTet g) {a c : Fin 4} (h : a ≠ c) :
    edgeIndex D (t, ⟨{a, c}, Finset.card_pair h⟩) = pairIndex D t a c := by
  simp only [edgeIndex, Finset.min'_pair, Finset.max'_pair]
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le]
  · rw [min_eq_right hl.le, max_eq_left hl.le, pairIndex_comm]

/-- The edge of the triangulation through two vertices of a tetrahedron. -/
def octEdge (t : OctTet g) (a c : Fin 4) (h : a ≠ c) : (octahedralTriangulation D).Edge :=
  (octahedralTriangulation D).edge t ⟨{a, c}, Finset.card_pair h⟩

/-- The order of the two vertices does not matter. -/
theorem octEdge_comm (t : OctTet g) {a c : Fin 4} (h : a ≠ c) :
    octEdge D t a c h = octEdge D t c a h.symm :=
  congrArg ((octahedralTriangulation D).edge t) (Subtype.ext (Finset.pair_comm a c))

/-- Equal vertices give equal edges. -/
theorem octEdge_congr (t : OctTet g) {a c a' c' : Fin 4} {h : a ≠ c} {h' : a' ≠ c'} (ha : a = a')
    (hc : c = c') : octEdge D t a c h = octEdge D t a' c' h' := by
  subst ha hc
  rfl

/-- An edge of a tetrahedron on a corner is one of that on a hexagon. -/
theorem octEdge_corner (v : Fin g) (s : Bool) {i k a c : Fin 4} (hik : i ≠ k) (h : a ≠ c)
    (ha : a ≠ k) (hc : c ≠ k) :
    octEdge D (v, s, Sum.inl i) a c h = octEdge D (v, s, Sum.inr k) (pairSwap i k a)
      (pairSwap i k c) ((pairSwap i k).injective.ne h) :=
  (octahedralTriangulation D).edge_eq_edge_perm (Sum.inl (v, s, ⟨(i, k), hik⟩)) h ha hc

/-- An edge of a hexagon is the same in the two layers. -/
theorem octEdge_layers (v : Fin g) {k a c : Fin 4} (h : a ≠ c) (ha : a ≠ k) (hc : c ≠ k) :
    octEdge D (v, false, Sum.inr k) a c h = octEdge D (v, true, Sum.inr k) a c h :=
  (octahedralTriangulation D).edge_eq_edge_perm (Sum.inr (Sum.inl (v, k))) h ha hc

/-- An edge of the triangle at a corner is one of that at the other end. -/
theorem octEdge_across (e : Fin g × Fin 4) (s : Bool) {a c : Fin 4} (h : a ≠ c) (ha : a ≠ e.2)
    (hc : c ≠ e.2) : octEdge D (e.1, s, Sum.inl e.2) a c h =
      octEdge D ((D.partner e).1, D.flipLayer e s, Sum.inl (D.partner e).2) (D.gluing e a)
        (D.gluing e c) ((D.gluing e).injective.ne h) := by
  by_cases he : toLex e < toLex (D.partner e)
  · exact (octahedralTriangulation D).edge_eq_edge_perm (Sum.inr (Sum.inr (⟨e, he⟩, s))) h ha hc
  · have hi := (D.gluing e).injective
    have h' := (octahedralTriangulation D).edge_eq_edge_perm
      (Sum.inr (Sum.inr (⟨D.partner e, toLex_partner_lt D he⟩, D.flipLayer e s))) (hi.ne h)
      (show D.gluing e a ≠ (D.partner e).2 from D.gluing_apply e ▸ hi.ne ha)
      (show D.gluing e c ≠ (D.partner e).2 from D.gluing_apply e ▸ hi.ne hc)
    refine Eq.trans ?_ h'.symm
    show _ = octEdge D ((D.partner (D.partner e)).1, D.flipLayer (D.partner e) (D.flipLayer e s),
      Sum.inl (D.partner (D.partner e)).2) (D.gluing (D.partner e) (D.gluing e a))
      (D.gluing (D.partner e) (D.gluing e c)) ((D.gluing (D.partner e)).injective.ne (hi.ne h))
    simp only [D.partner_partner, flipLayer_partner D, D.gluing_partner, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]

/-- The edge at a corner does not depend on the layer. -/
theorem octEdge_corner_layer (v : Fin g) (s s' : Bool) {i a c : Fin 4} (h : a ≠ c) (ha : a ≠ i)
    (hc : c ≠ i) : octEdge D (v, s, Sum.inl i) a c h = octEdge D (v, s', Sum.inl i) a c h := by
  obtain ⟨n1, n2, n3⟩ := pairSwap_ne h ha hc
  set k := pairSwap a c i with hk
  have ea : pairSwap i k a ≠ k :=
    fun e => ha ((Equiv.injective _).eq_iff' (pairSwap_left i k) |>.1 e)
  have ec : pairSwap i k c ≠ k :=
    fun e => hc ((Equiv.injective _).eq_iff' (pairSwap_left i k) |>.1 e)
  rw [octEdge_corner D v s n3.symm h n1.symm n2.symm,
    octEdge_corner D v s' n3.symm h n1.symm n2.symm]
  cases s <;> cases s' <;>
    first | rfl | exact octEdge_layers D v _ ea ec | exact (octEdge_layers D v _ ea ec).symm

/-- A spoke may be seen from either corner of its strand. -/
theorem octEdge_spoke_swap (v : Fin g) (s : Bool) {i m : Fin 4} (h : i ≠ m) :
    octEdge D (v, s, Sum.inl i) i m h = octEdge D (v, s, Sum.inl m) m i h.symm := by
  obtain ⟨k, hki, hkm⟩ : ∃ k, k ≠ i ∧ k ≠ m := by
    revert i m
    decide
  obtain ⟨n1, n2, n3⟩ := pairSwap_ne hki.symm h hkm
  obtain ⟨l1, l2, l3⟩ := pairSwap_ne hkm.symm h.symm hki
  rw [octEdge_corner D v s hki.symm h hki.symm hkm.symm,
    octEdge_corner D v s hkm.symm h.symm hkm.symm hki.symm]
  exact octEdge_congr D _ (by rw [pairSwap_left, pairSwap_left])
    (eq_pairSwap hkm.symm h.symm hki n3 n2 n1)

/-- The edge with a given index. -/
def edgeOfIndex : EdgeIndex D → (octahedralTriangulation D).Edge
  | Sum.inl (v, s, j) =>
    octEdge D (v, s, Sum.inl (strandEnds j).1) _ _ (strandEnds_ne j)
  | Sum.inr (e, n) =>
    octEdge D (e.1.1, false, Sum.inl e.1.2) (e.1.2.succAbove (n + 1)) (e.1.2.succAbove (n + 2))
      (Fin.succAbove_right_injective.ne (by revert n; decide))

/-- The edge with the index of a spoke at a corner. -/
theorem edgeOfIndex_spoke (v : Fin g) (s : Bool) {i m : Fin 4} (h : i ≠ m) :
    edgeOfIndex D (Sum.inl (v, s, strandBetween i m)) = octEdge D (v, s, Sum.inl i) i m h := by
  show octEdge D (v, s, Sum.inl (strandEnds (strandBetween i m)).1) _ _
    (strandEnds_ne (strandBetween i m)) = _
  rcases strandEnds_strandBetween h with e | e
  · simp only [e]
  · rw [octEdge_spoke_swap D v s h]
    simp only [e]

/-- The edge with the index of an edge at a corner. -/
theorem edgeOfIndex_cornerEdge (e : Fin g × Fin 4) (s : Bool) {a c : Fin 4} (h : a ≠ c)
    (ha : a ≠ e.2) (hc : c ≠ e.2) :
    edgeOfIndex D (Sum.inr (cornerEdgeIndex D e (pairSwap a c e.2))) =
      octEdge D (e.1, s, Sum.inl e.2) a c h := by
  have key : ∀ (e : Fin g × Fin 4) (he : toLex e < toLex (D.partner e)) (s : Bool) (a c : Fin 4)
      (h : a ≠ c), a ≠ e.2 → c ≠ e.2 →
      edgeOfIndex D (Sum.inr (⟨e, he⟩, cornerPlace e.2 (pairSwap a c e.2))) =
        octEdge D (e.1, s, Sum.inl e.2) a c h := by
    intro e he s a c h ha hc
    set n := cornerPlace e.2 (pairSwap a c e.2) with hn
    show octEdge D (e.1, false, Sum.inl e.2) (e.2.succAbove (n + 1)) (e.2.succAbove (n + 2))
      (Fin.succAbove_right_injective.ne (by generalize n = m; revert m; decide)) = _
    have hpair : ∀ (i a c : Fin 4), a ≠ c → a ≠ i → c ≠ i →
        (a = i.succAbove (cornerPlace i (pairSwap a c i) + 1) ∧
            c = i.succAbove (cornerPlace i (pairSwap a c i) + 2)) ∨
          (c = i.succAbove (cornerPlace i (pairSwap a c i) + 1) ∧
            a = i.succAbove (cornerPlace i (pairSwap a c i) + 2)) := by decide
    rcases hpair e.2 a c h ha hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [octEdge_corner_layer D e.1 s false h ha hc]
      exact octEdge_congr D _ h1.symm h2.symm
    · rw [octEdge_corner_layer D e.1 s false h ha hc, octEdge_comm D _ h]
      exact octEdge_congr D _ h1.symm h2.symm
  by_cases he : toLex e < toLex (D.partner e)
  · rw [cornerEdgeIndex, dif_pos he]
    exact key e he s a c h ha hc
  · rw [cornerEdgeIndex, dif_neg he, octEdge_across D e s h ha hc]
    have hi := (D.gluing e).injective
    have hp : D.gluing e (pairSwap a c e.2) =
        pairSwap (D.gluing e a) (D.gluing e c) (D.partner e).2 := by
      obtain ⟨n1, n2, n3⟩ := pairSwap_ne h ha hc
      rw [← D.gluing_apply e]
      exact eq_pairSwap (hi.ne h) (hi.ne ha) (hi.ne hc) (hi.ne n1) (hi.ne n2) (hi.ne n3)
    rw [hp]
    exact key _ _ _ _ _ _ (D.gluing_apply e ▸ hi.ne ha) (D.gluing_apply e ▸ hi.ne hc)

/-- An edge is that with its index. -/
theorem edgeOfIndex_pairIndex (t : OctTet g) {a c : Fin 4} (h : a ≠ c) :
    edgeOfIndex D (pairIndex D t a c) = octEdge D t a c h := by
  obtain ⟨v, s, i | k⟩ := t
  · simp only [pairIndex]
    split_ifs with h1 h2
    · subst h1
      exact edgeOfIndex_spoke D v s h
    · subst h2
      rw [edgeOfIndex_spoke D v s h.symm, ← octEdge_comm D _ h]
    · exact edgeOfIndex_cornerEdge D (v, i) s h h1 h2
  · have key : ∀ l, ∀ hl : k ≠ l, edgeOfIndex D (Sum.inl (v, s, strandBetween k l + 3)) =
        octEdge D (v, s, Sum.inr k) k l hl := by
      intro l hl
      obtain ⟨i, hik, hil⟩ : ∃ i, i ≠ k ∧ i ≠ l := by
        revert l k
        decide
      have n2 : pairSwap i k l ≠ k := (pairSwap_ne hik hil hl).2.1
      have n1 : pairSwap i k l ≠ i := (pairSwap_ne hik hil hl).1
      have e := strandBetween_pairSwap hik n1 n2
      rw [pairSwap_pairSwap] at e
      rw [e, edgeOfIndex_spoke D v s n1.symm, octEdge_corner D v s hik n1.symm hik n2]
      exact octEdge_congr D _ (pairSwap_left i k) (pairSwap_pairSwap i k l)
    simp only [pairIndex]
    split_ifs with h1 h2
    · subst h1
      exact key c h
    · subst h2
      rw [key a h.symm, ← octEdge_comm D _ h]
    · obtain ⟨n1, n2, n3⟩ := pairSwap_ne h h1 h2
      set i := pairSwap a c k with hi
      have e1 : c = pairSwap i k a := eq_pairSwap n3 n1 (Ne.symm h1) n2.symm h2 h.symm
      have e2 : a = pairSwap i k c := eq_pairSwap n3 n2 (Ne.symm h2) n1.symm h1 h
      have e3 : pairSwap a c i = k := by rw [hi, pairSwap_pairSwap]
      have := edgeOfIndex_cornerEdge D (v, i) s h n1.symm n2.symm
      simp only at this
      rw [e3] at this
      rw [this, octEdge_corner D v s n3 h h1 h2, octEdge_comm D _ ((pairSwap i k).injective.ne h)]
      exact octEdge_congr D _ e2.symm e1.symm

/-- The edges of the octahedral triangulation are the spokes and the edges at the pairs of
corners. -/
def octEdgeEquiv : (octahedralTriangulation D).Edge ≃ EdgeIndex D where
  toFun := Quot.lift (edgeIndex D) fun x y hxy => by
    obtain ⟨f, h1, h2, h3, h4⟩ := hxy
    obtain ⟨t, s, hs⟩ := x
    obtain ⟨t', s', hs'⟩ := y
    obtain ⟨a, c, h, rfl⟩ := Finset.card_eq_two.1 hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.image_insert,
      Finset.image_singleton] at h1 h2 h3 h4
    subst h1 h3 h4
    refine (edgeIndex_pair D _ h).trans (Eq.trans ?_
      (edgeIndex_pair D _ ((octPerm D f).injective.ne h)).symm)
    exact (pairIndex_perm D f h (Ne.symm h2.1) (Ne.symm h2.2)).symm
  invFun := edgeOfIndex D
  left_inv x := by
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨t, s, hs⟩ := a
    obtain ⟨a, c, h, rfl⟩ := Finset.card_eq_two.1 hs
    show edgeOfIndex D (edgeIndex D (t, ⟨{a, c}, hs⟩)) = _
    rw [show edgeIndex D (t, ⟨{a, c}, hs⟩) = pairIndex D t a c from edgeIndex_pair D t h,
      edgeOfIndex_pairIndex D t h]
    rfl
  right_inv x := by
    rcases x with ⟨v, s, j⟩ | ⟨⟨⟨v, i⟩, he⟩, n⟩
    · refine (edgeIndex_pair D _ (strandEnds_ne j)).trans ?_
      simp [pairIndex, strandBetween_strandEnds]
    · refine (edgeIndex_pair D _ (Fin.succAbove_right_injective.ne
        (show n + 1 ≠ n + 2 by revert n; decide))).trans ?_
      have e : ∀ (i : Fin 4) (n : Fin 3),
          cornerPlace i (pairSwap (i.succAbove (n + 1)) (i.succAbove (n + 2)) i) = n := by decide
      simp [pairIndex, Fin.succAbove_ne, cornerEdgeIndex, he, e]

/-- The index of an edge of a tetrahedron. -/
theorem octEdgeEquiv_edge (t : OctTet g) {a c : Fin 4} (h : a ≠ c) :
    octEdgeEquiv D ((octahedralTriangulation D).edge t ⟨{a, c}, Finset.card_pair h⟩) =
      pairIndex D t a c :=
  edgeIndex_pair D t h

/-- The centre of an octahedron as a vertex of the triangulation. -/
def centreVertex (t : OctTet g) : (octahedralTriangulation D).Vertex :=
  Quot.mk _ ⟨(t, t.centre), fun h => h rfl⟩

/-- The centres of the tetrahedra of one octahedron are one vertex. -/
theorem centreVertex_eq (v : Fin g) (s : Bool) (x : Fin 4 ⊕ Fin 4) :
    centreVertex D (v, s, Sum.inl 0) = centreVertex D (v, s, x) := by
  have step : ∀ i k, i ≠ k →
      centreVertex D (v, s, Sum.inl i) = centreVertex D (v, s, Sum.inr k) := fun i k h =>
    Quot.sound ⟨Sum.inl (v, s, ⟨(i, k), h⟩), rfl, h, Prod.ext rfl (pairSwap_left i k).symm⟩
  rcases x with i | k
  · obtain ⟨k, hk, hk'⟩ : ∃ k : Fin 4, 0 ≠ k ∧ i ≠ k := by
      revert i
      decide
    exact (step 0 k hk).trans (step i k hk').symm
  · by_cases hk : k = 0
    · subst hk
      exact ((step 0 1 (by decide)).trans (step 2 1 (by decide)).symm).trans
        (step 2 0 (by decide))
    · exact step 0 k (Ne.symm hk)

/-- The vertices that are not ideal are the centres, one in each octahedron. -/
def octVertexEquiv : (octahedralTriangulation D).Vertex ≃ Fin g × Bool where
  toFun := Quot.lift (fun x => (x.1.1.1, x.1.1.2.1)) <| by
    rintro ⟨⟨t, a⟩, ha⟩ ⟨⟨t', a'⟩, _⟩ ⟨f, h1, h2, h3⟩
    obtain rfl : a = t.centre := not_ne_iff.1 ha
    simp only [Prod.mk.injEq] at h1 h2 h3
    rcases h3 with ⟨rfl, -⟩
    subst h1
    rcases f with ⟨v, b, p⟩ | ⟨v, k⟩ | ⟨e, b⟩
    · rfl
    · exact absurd rfl h2
    · exact absurd rfl h2
  invFun p := centreVertex D (p.1, p.2, Sum.inl 0)
  left_inv x := by
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨⟨⟨v, s, x⟩, a⟩, ha⟩ := a
    obtain rfl : a = OctTet.centre (v, s, x) := not_ne_iff.1 ha
    exact centreVertex_eq D v s x
  right_inv _ := rfl

/-- The number of vertices that are not ideal. -/
theorem natCard_vertex : Nat.card (octahedralTriangulation D).Vertex = 2 * g := by
  rw [Nat.card_congr (octVertexEquiv D)]
  simp [mul_comm]

end ShadowLink

end TuraevViro

end
