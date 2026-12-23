import Canon.Tangle.ReidemeisterMove
import Canon.Tangle.DiagramMoves.Sanity

/-!
# Tests for the Reidemeister moves of plane diagrams of links and tangles

Examples of the three kinds: a curl inserted in a strand and deleted again, twisted either way
(Move I), a strand pushed over another and pulled back (Move II), a strand slid across the
crossing of two others (Move III).  Non-examples: no diagram differs from itself by a move, and
the clasp, whose two crossings have different strands on top, is not one move away from two
disjoint strands.  Properties: a move can be undone by a move; it changes the diagram only inside
a rectangle of the open strip, so the end points of the tangle stay fixed; Move I changes the set
of crossings by one point, Move II by two and Move III leaves three crossings in the rectangle,
so a move is of exactly one kind; a move does not change the isotopy class of the tangle, and two
tangles in generic position that are isotopic with fixed end points are joined by a chain of
isotopies of plane diagrams and moves.
-/

namespace TangleB

open Set

variable {m n : ℕ} {T T' : TangleB m n}

/-! ### The crossings of Move III -/

/-- Three strands of a tangle in generic position which fill a rectangle and cross pairwise
exactly once, the first over the other two and the second over the third, have exactly three
crossings in the rectangle, at three different points. -/
theorem crossings_inter_rect_of_crossOnceAt (hT : T.HasGenericProjection) {r s : ℝ × ℝ}
    {α β γ : ℝ → ℝ × ℝ × ℝ}
    (hc : T.carrier ∩ proj ⁻¹' rect r s = α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1)
    (iα : InjOn (proj ∘ α) (Icc 0 1)) (iβ : InjOn (proj ∘ β) (Icc 0 1))
    (iγ : InjOn (proj ∘ γ) (Icc 0 1)) {p p' q₁ q₂ q₃ r₃ : ℝ × ℝ × ℝ}
    (c1 : CrossOnceAt (α '' Icc 0 1) (β '' Icc 0 1) p q₁)
    (c2 : CrossOnceAt (α '' Icc 0 1) (γ '' Icc 0 1) p' q₂)
    (c3 : CrossOnceAt (β '' Icc 0 1) (γ '' Icc 0 1) q₃ r₃) :
    proj p ≠ proj p' ∧ proj p ≠ proj q₃ ∧ proj p' ≠ proj q₃ ∧
      T.crossings ∩ rect r s = {proj p, proj p', proj q₃} := by
  have hsub : α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 ⊆ T.carrier ∩ proj ⁻¹' rect r s :=
    hc.ge
  have hA : α '' Icc 0 1 ⊆ T.carrier ∩ proj ⁻¹' rect r s :=
    fun x hx => hsub (Or.inl (Or.inl hx))
  have hB : β '' Icc 0 1 ⊆ T.carrier ∩ proj ⁻¹' rect r s :=
    fun x hx => hsub (Or.inl (Or.inr hx))
  have hC : γ '' Icc 0 1 ⊆ T.carrier ∩ proj ⁻¹' rect r s := fun x hx => hsub (Or.inr hx)
  have inj : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, InjOn (proj ∘ δ) (Icc 0 1) →
      ∀ x ∈ δ '' Icc 0 1, ∀ y ∈ δ '' Icc 0 1, proj x = proj y → x = y := by
    rintro δ hδ _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
    rw [hδ ht ht' e]
  have hAB := c1.disjoint
  have hAC := c2.disjoint
  have hBC := c3.disjoint
  have triple : ∀ x ∈ α '' Icc 0 1, ∀ y ∈ β '' Icc 0 1, ∀ z ∈ γ '' Icc 0 1,
      proj x = proj y → proj y = proj z → False := by
    intro x hx y hy z hz e1 e2
    rcases hT.2.2 x (hA hx).1 y (hB hy).1 z (hC hz).1 e1 e2 with e | e | e
    · exact disjoint_left.1 hAB hx (e ▸ hy)
    · exact disjoint_left.1 hBC hy (e ▸ hz)
    · exact disjoint_left.1 hAC hx (e ▸ hz)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
  · exact c1.ne_of_hasGenericProjection hT (fun x hx => (hA hx).1) (fun x hx => (hB hx).1)
      (fun x hx => (hC hx).1) c2 c3 (inj iα p c1.1 p' c2.1 e)
  · exact triple p c1.1 q₃ c3.1 r₃ c3.2.1 e c3.2.2.1.1
  · exact triple p' c2.1 q₃ c3.1 r₃ c3.2.1 e c3.2.2.1.1
  · ext k
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hx, y, hy, hne, rfl, hxy⟩, hk⟩
      have hx' : x ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 := hc.le ⟨hx, hk⟩
      have hy' : y ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 :=
        hc.le ⟨hy, show proj y ∈ rect r s from hxy ▸ hk⟩
      rcases hx' with (hx' | hx') | hx' <;> rcases hy' with (hy' | hy') | hy'
      · exact absurd (inj iα x hx' y hy' hxy.symm) hne
      · exact Or.inl (congrArg proj (c1.2.2.2 x hx' y hy' hxy.symm).1)
      · exact Or.inr (Or.inl (congrArg proj (c2.2.2.2 x hx' y hy' hxy.symm).1))
      · exact Or.inl (hxy.symm.trans (congrArg proj (c1.2.2.2 y hy' x hx' hxy).1))
      · exact absurd (inj iβ x hx' y hy' hxy.symm) hne
      · exact Or.inr (Or.inr (congrArg proj (c3.2.2.2 x hx' y hy' hxy.symm).1))
      · exact Or.inr (Or.inl (hxy.symm.trans (congrArg proj (c2.2.2.2 y hy' x hx' hxy).1)))
      · exact Or.inr (Or.inr (hxy.symm.trans (congrArg proj (c3.2.2.2 y hy' x hx' hxy).1)))
      · exact absurd (inj iγ x hx' y hy' hxy.symm) hne
    · have key : ∀ {A B : Set (ℝ × ℝ × ℝ)} {x y : ℝ × ℝ × ℝ}, CrossOnceAt A B x y →
          A ⊆ T.carrier ∩ proj ⁻¹' rect r s → B ⊆ T.carrier ∩ proj ⁻¹' rect r s →
          proj x ∈ T.crossings ∧ proj x ∈ rect r s := by
        intro A B x y hxy hA hB
        refine ⟨⟨x, (hA hxy.1).1, y, (hB hxy.2.1).1, fun e => ?_, rfl, hxy.2.2.1.1.symm⟩,
          (hA hxy.1).2⟩
        have hlt := hxy.2.2.1.2
        rw [e] at hlt
        exact lt_irrefl _ hlt
      rintro (rfl | rfl | rfl)
      · exact key c1 hA hB
      · exact key c2 hA hC
      · exact key c3 hB hC

/-- **Move III keeps three crossings in its rectangle.**  Two diagrams related by a triple point
move have the same crossings outside a rectangle, and each of them has exactly three crossings in
the rectangle, at three different points. -/
theorem IsTriplePointMove.crossings_eq (h : T.IsTriplePointMove T') :
    ∃ r s : ℝ × ℝ, T.crossings \ rect r s = T'.crossings \ rect r s ∧
      ∃ x y z x' y' z' : ℝ × ℝ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧
        T.crossings ∩ rect r s = {x, y, z} ∧ T'.crossings ∩ rect r s = {x', y', z'} := by
  obtain ⟨a, b, hA, α, β, γ, α', β', γ', -, -, -, -, -, -, -, -, -, -, -, -, hT, hT', iα, iβ, iγ,
    iα', iβ', iγ', s, -, u, -, s', -, u', -, q₁, q₂, q₃, r₃, q₁', q₂', q₃', r₃', c1, c2, c3, c1',
    c2', c3', -⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ :=
    crossings_inter_rect_of_crossOnceAt hA.2.2.1 hT iα iβ iγ c1 c2 c3
  obtain ⟨h1', h2', h3', h4'⟩ :=
    crossings_inter_rect_of_crossOnceAt hA.2.2.2.1 hT' iα' iβ' iγ' c1' c2' c3'
  exact ⟨a, b, hA.crossings_diff_rect, _, _, _, _, _, _, h1, h2, h3, h1', h2', h3', h4, h4'⟩

/-- A triple point move neither adds nor removes a crossing: if every crossing of the first
diagram is a crossing of the second, the two diagrams have the same crossings. -/
theorem IsTriplePointMove.crossings_subset (h : T.IsTriplePointMove T')
    (hsub : T.crossings ⊆ T'.crossings) : T'.crossings ⊆ T.crossings := by
  obtain ⟨r, s, hd, x, y, z, x', y', z', hxy, hxz, hyz, -, -, -, hx, hx'⟩ := h.crossings_eq
  have h3 : ({x, y, z} : Set (ℝ × ℝ)) ⊆ {x', y', z'} := by
    rw [← hx, ← hx']
    exact inter_subset_inter_left _ hsub
  have hfin : ({x', y', z'} : Set (ℝ × ℝ)).Finite := by simp
  have hcard : ({x', y', z'} : Set (ℝ × ℝ)).ncard ≤ ({x, y, z} : Set (ℝ × ℝ)).ncard := by
    rw [ncard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
    exact (ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((ncard_insert_le _ _).trans (by rw [ncard_singleton])))
  have heq : T.crossings ∩ rect r s = T'.crossings ∩ rect r s := by
    rw [hx, hx']
    exact eq_of_subset_of_ncard_le h3 hcard hfin
  intro k hk
  by_cases hkr : k ∈ rect r s
  · exact (heq.ge ⟨hk, hkr⟩).1
  · exact (hd.ge ⟨hk, hkr⟩).1

/-! ### A move is of exactly one kind -/

/-- Move III is not a Move I: a triple point move is not a curl move of either twist. -/
theorem IsTriplePointMove.not_isCurlMove (h : T.IsTriplePointMove T') (pos : Bool) :
    ¬ T.IsCurlMove pos T' := by
  intro hc
  rcases hc.crossings_eq with ⟨k, hk, e, -⟩ | ⟨k, hk, e, -⟩
  · exact hk (h.crossings_subset (e ▸ subset_insert k _) (e ▸ mem_insert k _))
  · exact hk (h.symm.crossings_subset (e ▸ subset_insert k _) (e ▸ mem_insert k _))

/-- Move III is not a Move II: a triple point move is not a tangency move. -/
theorem IsTriplePointMove.not_isTangencyMove (h : T.IsTriplePointMove T') :
    ¬ T.IsTangencyMove T' := by
  intro ht
  rcases ht.crossings_eq with ⟨k, l, -, hk, -, e⟩ | ⟨k, l, -, hk, -, e⟩
  · exact hk (h.crossings_subset (e ▸ subset_union_left) (e ▸ Or.inr (Or.inl rfl)))
  · exact hk (h.symm.crossings_subset (e ▸ subset_union_left) (e ▸ Or.inr (Or.inl rfl)))

/-- Move I is not a Move II: a curl move changes the set of crossings by one point and a tangency
move by two. -/
theorem IsCurlMove.not_isTangencyMove {pos : Bool} (h : T.IsCurlMove pos T') :
    ¬ T.IsTangencyMove T' := by
  intro ht
  rcases h.crossings_eq with ⟨k, hk, e, -⟩ | ⟨k, hk, e, -⟩ <;>
    rcases ht.crossings_eq with ⟨k₁, k₂, hne, h1, h2, e'⟩ | ⟨k₁, k₂, hne, h1, h2, e'⟩
  · have m1 : k₁ ∈ insert k T.crossings := e ▸ e' ▸ Or.inr (Or.inl rfl)
    have m2 : k₂ ∈ insert k T.crossings := e ▸ e' ▸ Or.inr (Or.inr rfl)
    exact hne ((m1.resolve_right h1).trans (m2.resolve_right h2).symm)
  · exact hk (e' ▸ Or.inl (e ▸ mem_insert k _))
  · exact hk (e' ▸ Or.inl (e ▸ mem_insert k _))
  · have m1 : k₁ ∈ insert k T'.crossings := e ▸ e' ▸ Or.inr (Or.inl rfl)
    have m2 : k₂ ∈ insert k T'.crossings := e ▸ e' ▸ Or.inr (Or.inr rfl)
    exact hne ((m1.resolve_right h1).trans (m2.resolve_right h2).symm)

/-- **A move is of exactly one kind**: it is a Move I, a Move II or a Move III, and never two of
these at once. -/
theorem IsReidemeisterMove.kind_unique (h : T.IsReidemeisterMove T') :
    ((∃ pos, T.IsCurlMove pos T') ∧ ¬ T.IsTangencyMove T' ∧ ¬ T.IsTriplePointMove T') ∨
      ((∀ pos, ¬ T.IsCurlMove pos T') ∧ T.IsTangencyMove T' ∧ ¬ T.IsTriplePointMove T') ∨
      ((∀ pos, ¬ T.IsCurlMove pos T') ∧ ¬ T.IsTangencyMove T' ∧ T.IsTriplePointMove T') := by
  rcases h with ⟨pos, h⟩ | h | h
  · exact Or.inl ⟨⟨pos, h⟩, h.not_isTangencyMove, fun h3 => h3.not_isCurlMove pos h⟩
  · exact Or.inr (Or.inl ⟨fun pos hc => hc.not_isTangencyMove h, h,
      fun h3 => h3.not_isTangencyMove h⟩)
  · exact Or.inr (Or.inr ⟨fun pos => h.not_isCurlMove pos, h.not_isTangencyMove, h⟩)

/-! ### Examples of the three kinds -/

/-- **Move I**: a curl is inserted in a strand; the curl may be twisted either way, its crossing
being positive or negative. -/
theorem isReidemeisterMove_curlTangle (pos : Bool) :
    (curlTangle false pos).IsReidemeisterMove (curlTangle true pos) :=
  Or.inl ⟨pos, isCurlMove_curlTangle pos⟩

/-- **Move I, deleting**: the curl of the strand is deleted. -/
theorem isReidemeisterMove_curlTangle_remove (pos : Bool) :
    (curlTangle true pos).IsReidemeisterMove (curlTangle false pos) :=
  Or.inl ⟨pos, isCurlMove_curlTangle_remove pos⟩

/-- **Move II**: of two disjoint strands one is pushed across the other, in front of it at both
new crossings. -/
theorem isReidemeisterMove_bigonTangle :
    (bigonTangle false false).IsReidemeisterMove (bigonTangle true false) :=
  Or.inr (Or.inl isTangencyMove_bigon)

/-- **Move II, reversed**: the strand pushed across the other one is pulled back. -/
theorem isReidemeisterMove_bigonTangle_remove :
    (bigonTangle true false).IsReidemeisterMove (bigonTangle false false) :=
  Or.inr (Or.inl isTangencyMove_bigon_remove)

/-- **Move III**: the third strand of the triangle is slid across the crossing of the other two,
in either direction. -/
theorem isReidemeisterMove_triangleTangle (p : Bool) :
    (triangleTangle p false).IsReidemeisterMove (triangleTangle (!p) false) :=
  Or.inr (Or.inr (isTriplePointMove_triangle p))

/-! ### Non-examples -/

/-- No diagram differs from itself by a move. -/
theorem not_isReidemeisterMove_self (T : TangleB m n) : ¬ T.IsReidemeisterMove T := by
  rintro (⟨pos, h⟩ | h | h)
  · exact not_isCurlMove_self pos T h
  · exact not_isTangencyMove_self T h
  · exact not_isTriplePointMove_self T h

/-- **The clasp is not a move**: two strands which cross twice with different strands on top are
not one move away from the two disjoint strands.  It is no Move II because the same strand must
be on top at both crossings, no Move I because two crossings appear, and no Move III because the
disjoint strands have no crossing. -/
theorem not_isReidemeisterMove_clasp :
    ¬ (bigonTangle false true).IsReidemeisterMove (bigonTangle true true) := by
  rintro (⟨pos, h⟩ | h | h)
  · rcases h.crossings_eq with ⟨k, -, e, -⟩ | ⟨k, -, e, -⟩
    · rw [crossings_bigonTangle_true, crossings_bigonTangle_false] at e
      have h1 : ((2, 1 / 4) : ℝ × ℝ) ∈ insert k (∅ : Set (ℝ × ℝ)) := e ▸ Or.inl rfl
      have h2 : ((2, 3 / 4) : ℝ × ℝ) ∈ insert k (∅ : Set (ℝ × ℝ)) := e ▸ Or.inr rfl
      have h3 : ((2, 1 / 4) : ℝ × ℝ) = (2, 3 / 4) :=
        (h1.resolve_right (notMem_empty _)).trans (h2.resolve_right (notMem_empty _)).symm
      norm_num [Prod.ext_iff] at h3
    · rw [crossings_bigonTangle_false] at e
      exact notMem_empty k (e ▸ mem_insert k _)
  · exact not_isTangencyMove_clasp h
  · obtain ⟨r, s, -, x, y, z, -, -, -, -, -, -, -, -, -, hx, -⟩ := h.crossings_eq
    rw [crossings_bigonTangle_false, empty_inter] at hx
    exact notMem_empty x (hx ▸ mem_insert x _)

/-! ### Properties -/

/-- **The reverse change is a move**: the relation is symmetric. -/
theorem IsReidemeisterMove.symm (h : T.IsReidemeisterMove T') : T'.IsReidemeisterMove T := by
  rcases h with ⟨pos, h⟩ | h | h
  · exact Or.inl ⟨pos, isCurlMove_comm.1 h⟩
  · exact Or.inr (Or.inl (isTangencyMove_comm.1 h))
  · exact Or.inr (Or.inr h.symm)

/-- **A move is a local change.**  Two diagrams related by a move lie in the same box, both are
plane diagrams (the tangles are in generic position), and they coincide away from an open
rectangle whose closure lies in the open strip. -/
theorem IsReidemeisterMove.exists_rect (h : T.IsReidemeisterMove T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.HasGenericProjection ∧
      T'.HasGenericProjection ∧ ∃ r s : ℝ × ℝ, rect r s ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height ∧
        T.carrier \ proj ⁻¹' openRect r s = T'.carrier \ proj ⁻¹' openRect r s := by
  have key : ∃ r s : ℝ × ℝ, AgreeOutside r s T T' := by
    rcases h with ⟨pos, ⟨r, s, hA, -⟩ | ⟨r, s, hA, -⟩⟩ | (⟨r, s, hA, -⟩ | ⟨r, s, hA, -⟩) |
      ⟨r, s, hA, -⟩
    · exact ⟨r, s, hA⟩
    · exact ⟨r, s, hA.symm⟩
    · exact ⟨r, s, hA⟩
    · exact ⟨r, s, hA.symm⟩
    · exact ⟨r, s, hA⟩
  obtain ⟨r, s, hw, hh, hg, hg', hsub, -, hcar⟩ := key
  exact ⟨hw, hh, hg, hg', r, s, hsub, hcar⟩

/-- **The end points stay fixed**: two tangles related by a move have the same points on the
bottom face and on the top face of the box. -/
theorem IsReidemeisterMove.endPoints_eq (h : T.IsReidemeisterMove T') :
    T.carrier ∩ {p | p.2.2 = 0 ∨ p.2.2 = T.height} =
      T'.carrier ∩ {p | p.2.2 = 0 ∨ p.2.2 = T'.height} := by
  obtain ⟨-, hh, -, -, r, s, hsub, hcar⟩ := h.exists_rect
  rw [← hh]
  have hout : ∀ p : ℝ × ℝ × ℝ, p.2.2 = 0 ∨ p.2.2 = T.height → p ∉ proj ⁻¹' openRect r s := by
    intro p hp hmem
    have h1 : proj p ∈ openRect r s := hmem
    have h2 : proj p ∈ Ioo 0 T.width ×ˢ Ioo 0 T.height :=
      hsub ⟨⟨h1.1.1.le, h1.1.2.le⟩, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    have h3 : 0 < p.2.2 ∧ p.2.2 < T.height := h2.2
    rcases hp with hp | hp
    · exact lt_irrefl _ (hp ▸ h3.1)
    · exact lt_irrefl _ (hp ▸ h3.2)
  ext p
  constructor
  · rintro ⟨hp, hz⟩
    exact ⟨(hcar.le ⟨hp, hout p hz⟩).1, hz⟩
  · rintro ⟨hp, hz⟩
    exact ⟨(hcar.ge ⟨hp, hout p hz⟩).1, hz⟩

/-- **A move does not change the isotopy class**: two tangles related by a move lie in the same
box and are isotopic as unoriented tangles, the first being isotopic with fixed end points to a
tangle with the image of the second. -/
theorem IsReidemeisterMove.fixedEndIsotopic_carrier (h : T.IsReidemeisterMove T') :
    T.width = T'.width ∧ T.height = T'.height ∧
      ∃ T'' : TangleB m n, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  rcases h with ⟨pos, h⟩ | h | h
  · exact h.fixedEndIsotopic_carrier
  · exact h.fixedEndIsotopic_carrier
  · exact h.fixedEndIsotopic_carrier

/-- **The moves suffice.**  Two `(k, l)`-tangles in generic position, in one box, that are
isotopic with fixed end points have plane diagrams connected by a chain of plane diagrams of
`(k, l)`-tangles in which consecutive diagrams differ by an isotopy of plane diagrams or by a
Reidemeister move. -/
theorem eqvGen_isReidemeisterMove_of_fixedEndIsotopic {k l c : ℕ} {T T' : TangleB (l + k) c}
    (hT : T.IsEvenTangle k l) (hT' : T'.IsEvenTangle k l)
    (hg : T.HasGenericProjection) (hg' : T'.HasGenericProjection)
    (hiso : T.FixedEndIsotopic T') :
    Relation.EqvGen
      (fun D D' : TangleB (l + k) c =>
        (D.IsEvenTangle k l ∧ D.HasGenericProjection) ∧
        (D'.IsEvenTangle k l ∧ D'.HasGenericProjection) ∧
        (D.DiagramIsotopic D' ∨ D.IsReidemeisterMove D'))
      T T' := by
  refine (eqvGen_moves_of_fixedEndIsotopic hT hT' hg hg' hiso).mono ?_
  rintro D D' ⟨h1, h2, h | h | h | h | h⟩
  · exact ⟨h1, h2, Or.inl h⟩
  · exact ⟨h1, h2, Or.inr (Or.inl ⟨false, h⟩)⟩
  · exact ⟨h1, h2, Or.inr (Or.inl ⟨true, h⟩)⟩
  · exact ⟨h1, h2, Or.inr (Or.inr (Or.inl h))⟩
  · exact ⟨h1, h2, Or.inr (Or.inr (Or.inr h))⟩


/-! ### The cyclic pattern -/

/-- **The cyclic pattern admits no Move III.**  Three strands cross pairwise once, the first over
the second (at the height `1/2`), the second over the third (at the height `3/4`) and the third
over the first (at the height `1/4`).  No strand is in front of both others or behind both, so
none can be slid across the crossing of the other two: a Reidemeister move of this diagram is a
Move I or a Move II, whatever the diagram it leads to. -/
theorem isCurlMove_or_isTangencyMove_of_isReidemeisterMove_cyclic :
    (∀ t, (triangleTangle false true).arc 0 t = (1 + 2 * t, t * (1 - t) * (1 - 2 * t), t)) ∧
    (∀ t, (triangleTangle false true).arc 1 t =
      (3 - 2 * t, t * (1 - t) * (5 - 8 * t) / 2, t)) ∧
    (∀ t, (triangleTangle false true).arc 2 t = (3 / 2, 0, t)) ∧
    ∀ T' : TangleB 3 0, (triangleTangle false true).IsReidemeisterMove T' →
      (∃ pos, (triangleTangle false true).IsCurlMove pos T') ∨
        (triangleTangle false true).IsTangencyMove T' := by
  obtain ⟨h0, h1, h2, -, h⟩ := not_isTriplePointMove_cyclic
  refine ⟨h0, h1, h2, fun T' hT' => ?_⟩
  rcases hT' with hc | ht | h3
  · exact Or.inl hc
  · exact Or.inr ht
  · exact absurd h3 (h T')

end TangleB

namespace TangleB

open Set

/-! ### The cyclic pattern: the third strand pushed across -/

/-- **A cyclic triple point admits no move.**  In the first diagram the first strand passes over
the second, the second over the third and the third over the first, so no strand lies on top of
the other two.  The second diagram is obtained by pushing the third strand across the crossing of
the other two.  This is no Move III, since the three strands are not layered as a top, a middle
and a bottom strand; it is no Move I and no Move II either, since both diagrams have three
crossings and only the crossing of the first two strands is common to them. -/
theorem not_isReidemeisterMove_cyclicTriangle :
    ¬ (triangleTangle false true).IsReidemeisterMove (triangleTangle true true) := by
  have h0 : ((3 / 2, 1 / 4) : ℝ × ℝ) ∈ (triangleTangle false true).crossings :=
    (mem_crossings_triangleTangle false true).2 (Or.inr (Or.inl (by norm_num)))
  have h1 : ((5 / 2, 3 / 4) : ℝ × ℝ) ∈ (triangleTangle true true).crossings :=
    (mem_crossings_triangleTangle true true).2 (Or.inr (Or.inl (by norm_num)))
  have n0 : ((5 / 2, 3 / 4) : ℝ × ℝ) ∉ (triangleTangle false true).crossings := by
    rw [mem_crossings_triangleTangle]
    norm_num [Prod.ext_iff]
  have n1 : ((3 / 2, 1 / 4) : ℝ × ℝ) ∉ (triangleTangle true true).crossings := by
    rw [mem_crossings_triangleTangle]
    norm_num [Prod.ext_iff]
  rintro (⟨pos, h⟩ | h | h)
  · rcases h.crossings_eq with ⟨k, -, e, -⟩ | ⟨k, -, e, -⟩
    · exact n1 (e ▸ mem_insert_of_mem k h0)
    · exact n0 (e ▸ mem_insert_of_mem k h1)
  · rcases h.crossings_eq with ⟨k, l, -, -, -, e⟩ | ⟨k, l, -, -, -, e⟩
    · exact n1 (e ▸ Or.inl h0)
    · exact n0 (e ▸ Or.inl h1)
  · exact not_isTriplePointMove_cyclic.2.2.2.2 _ h

end TangleB
