/-
Tests for the patterns of vectors of disc numbers.
-/
import Canon.Published2.NormalSurface.PatternOfVector
import Canon.Published2.NormalSurface.Curve.Sanity
import Canon.Published2.NormalSurface.CornerNumber.Sanity
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface
open Export.ArcPatternTest (solid links quad octagon complexOf)

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Export.ArcPattern K}

/-- The point `z` of an edge is nearer to the end `u` than the point `x`. -/
def Nearer (u : V) (z x : Finset V × ℤ) : Prop :=
  z.1 = x.1 ∧ if ∀ a ∈ x.1, u ≤ a then z.2 < x.2 else x.2 < z.2

/-- The sides of a triangle in the order in which its rim is run through. -/
theorem rimPlace_eq {a b c : V} (hab : a < b) (hbc : b < c) (i : ℤ) :
    Export.rimPlace {a, b, c} ({a, b}, i) = toLex (0, i) ∧
    Export.rimPlace {a, b, c} ({b, c}, i) = toLex (1, i) ∧
    Export.rimPlace {a, b, c} ({a, c}, i) = toLex (2, -i) := by
  have hac := hab.trans hbc
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Export.rimPlace, hab, hbc, hac, hab.not_gt, hbc.not_gt, hac.not_gt]

/-- In a normal pattern the arcs round a corner `u` are nested: if `x` and `y` are joined round `u`,
then the points nearer to `u` than `x` are joined to points nearer to `u` than `y`. -/
theorem nearer_partner (hP : P.IsNormal) {F : Finset V} {x y z : Finset V × ℤ} (h : IsArc P F x y)
    {u : V} (hx : u ∈ x.1) (hy : u ∈ y.1) (hz : z ∈ P.points) (hzx : Nearer u z x) :
    Nearer u (P.partner F z) y := by
  obtain ⟨hzx, hn⟩ := hzx
  have hrz : Export.IsRimPoint K P.points F z := ⟨h.1.1, h.1.2.1, hz, hzx ▸ h.1.2.2.2⟩
  have hw := P.partner_mem F z hrz
  have hwz := P.partner_partner F z hrz
  have hxy := (isNormal_iff_isArc.1 hP) F x y h
  have hzw := hP F z hrz
  have hry := (isArc_symm h).1
  have hpx := h.2
  have hpy := (isArc_symm h).2
  have hrx := h.1
  have hx2 := (P.edge_mem x hrx.2.2.1).2
  have hy2 := (P.edge_mem y hry.2.2.1).2
  have hw2 := (P.edge_mem _ hw.2.2.1).2
  have hxF := hrx.2.2.2
  have hyF := hry.2.2.2
  have hwF := hw.2.2.2
  have n1 := P.not_crossing F x z hrx hrz
  have n2 := P.not_crossing F y z hry hrz
  have n3 := P.not_crossing F x _ hrx hw
  have n4 := P.not_crossing F y _ hry hw
  rw [hpx] at n1 n3
  rw [hpy] at n2 n4
  rw [hwz] at n3 n4
  generalize P.partner F z = w at *
  have hwy : w = y → z = x := fun h => by rw [← hwz, h, hpy]
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 ↪o V, univ.map f.toEmbedding = F :=
    ⟨F.orderEmbOfFin hrx.2.1, F.map_orderEmbOfFin_univ hrx.2.1⟩
  have hab : f 0 < f 1 := f.lt_iff_lt.2 (by decide)
  have hbc : f 1 < f 2 := f.lt_iff_lt.2 (by decide)
  have hF : F = {f 0, f 1, f 2} := by
    rw [← hf, show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl]
    simp
  generalize f 0 = a at *
  generalize f 1 = b at *
  generalize f 2 = c at *
  have hac := hab.trans hbc
  subst hF
  have sides : ∀ e : Finset V, e.card = 2 → e ⊆ {a, b, c} →
      e = {a, b} ∨ e = {b, c} ∨ e = {a, c} := by
    intro e he hsub
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hsub
    rcases hsub with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp_all [pair_comm]
  obtain ⟨x1, i⟩ := x
  obtain ⟨y1, j⟩ := y
  obtain ⟨z1, k⟩ := z
  obtain ⟨w1, l⟩ := w
  dsimp only at *
  subst hzx
  simp only [Nearer]
  have r1 := fun i => (rimPlace_eq hab hbc i).1
  have r2 := fun i => (rimPlace_eq hab hbc i).2.1
  have r3 := fun i => (rimPlace_eq hab hbc i).2.2
  have d1 : ({a, b} : Finset V) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Finset V) := h ▸ mem_insert_self a {b}
    simp [hab.ne, hac.ne] at this
  have d2 : ({a, c} : Finset V) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Finset V) := h ▸ mem_insert_self a {c}
    simp [hab.ne, hac.ne] at this
  have d3 : ({a, b} : Finset V) ≠ {a, c} := fun h => by
    have : b ∈ ({a, c} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    simp [hab.ne', hbc.ne] at this
  have hx1 := sides z1 hx2 hxF
  have hy1 := sides y1 hy2 hyF
  have hw1 := sides w1 hw2 hwF
  clear sides hrz hrx hry hw hpx hpy hwz hz hx2 hy2 hw2 hxF hyF hwF hf h hP
  rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | skip
  all_goals rcases hw1 with rfl | rfl | rfl <;> first | exact absurd rfl hzw | skip
  all_goals simp only [r1, r2, r3, Prod.Lex.toLex_lt_toLex] at n1 n2 n3 n4
  all_goals simp only [mem_insert, mem_singleton] at hx hy
  all_goals rcases hx with rfl | rfl <;> rcases hy with hy | hy
  all_goals first
    | exact absurd hy hab.ne
    | exact absurd hy hab.ne'
    | exact absurd hy hbc.ne
    | exact absurd hy hbc.ne'
    | exact absurd hy hac.ne
    | exact absurd hy hac.ne'
    | skip
  all_goals simp [hab.le, hbc.le, hac.le, hab.not_ge, hbc.not_ge, hac.not_ge, d1, d2, d3, d1.symm,
    d2.symm, d3.symm] at hn hwy n1 n2 n3 n4 ⊢
  all_goals omega

/-- The points of an edge that are nearer to the end `u` than `x`. -/
noncomputable def before (P : Export.ArcPattern K) (u : V) (x : Finset V × ℤ) :
    Finset (Finset V × ℤ) := by
  classical exact {z ∈ P.points | Nearer u z x}

theorem mem_before {u : V} {x z : Finset V × ℤ} :
    z ∈ before P u x ↔ z ∈ P.points ∧ Nearer u z x := by
  classical exact mem_filter

/-- The two ends of an arc round the corner `u` have the same number of points between them and
`u`. -/
theorem card_before_eq (hP : P.IsNormal) {F : Finset V} {x y : Finset V × ℤ} (h : IsArc P F x y)
    {u : V} (hx : u ∈ x.1) (hy : u ∈ y.1) : (before P u x).card = (before P u y).card := by
  have key : ∀ {x y : Finset V × ℤ}, IsArc P F x y → u ∈ x.1 → u ∈ y.1 →
      (before P u x).card ≤ (before P u y).card := by
    intro x y h hx hy
    have hrim : ∀ z ∈ before P u x, Export.IsRimPoint K P.points F z := fun z hz =>
      ⟨h.1.1, h.1.2.1, (mem_before.1 hz).1, (mem_before.1 hz).2.1 ▸ h.1.2.2.2⟩
    refine card_le_card_of_injOn (P.partner F) (fun z hz => ?_) fun z hz w hw hzw => ?_
    · exact mem_coe.2 (mem_before.2 ⟨(P.partner_mem F z (hrim z hz)).2.2.1,
        nearer_partner hP h hx hy (mem_before.1 hz).1 (mem_before.1 hz).2⟩)
    · rw [← P.partner_partner F z (hrim z hz), hzw, P.partner_partner F w (hrim w hw)]
  exact (key h hx hy).antisymm (key (isArc_symm h) hy hx)

/-- Of two different points on an edge one is nearer to the end `u`. -/
theorem nearer_or_nearer {u : V} {x y : Finset V × ℤ} (h : x.1 = y.1) (hne : x ≠ y) :
    Nearer u x y ∨ Nearer u y x := by
  have : x.2 ≠ y.2 := fun h' => hne (Prod.ext h h')
  simp only [Nearer, h, true_and]
  split_ifs <;> omega

theorem nearer_trans {u : V} {x y z : Finset V × ℤ} (h : Nearer u x y) (h' : Nearer u y z) :
    Nearer u x z := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  refine ⟨h1.trans h3, ?_⟩
  rw [h3] at h2
  split_ifs at h2 h4 ⊢ <;> omega

theorem not_nearer_self {u : V} {x : Finset V × ℤ} : ¬ Nearer u x x := fun h => by
  have := h.2
  split_ifs at this <;> omega

/-- Points nearer to `u` have fewer points before them. -/
theorem card_before_lt {u : V} {x y : Finset V × ℤ} (hx : x ∈ P.points) (h : Nearer u x y) :
    (before P u x).card < (before P u y).card := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
  · exact mem_before.2 ⟨(mem_before.1 hz).1, nearer_trans (mem_before.1 hz).2 h⟩
  · exact mem_before.2 ⟨hx, h⟩
  · exact fun hx => not_nearer_self (mem_before.1 hx).2

variable {v : Finset V → Finset V → ℤ}

/-- The number of points on an edge that is not on the boundary is its weight. -/
theorem count_eq_edgeWeight (hK : Export.IsPseudomanifold K) (h : IsPatternOf P v) {e : Finset V}
    (heK : e ∈ K) (he : e.card = 2) (h2 : ∀ F ∈ K.faces, F.card = 3 → e ⊆ F →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ F ⊆ t}.ncard = 2) : P.count e = edgeWeight K v e := by
  obtain ⟨s, hs, h4, hes⟩ := hK.exists_tetrahedron e heK
  rw [edgeWeight_eq hK h.satisfiesConditions he h2 hs h4 hes, ← h.count_eq s hs h4 e hes he,
    Int.cast_natCast]

/-- At the corner `a` of a triangle the pattern of the vector `v` has as many arcs as the discs of
`v` leave there. -/
theorem arcsBetween_eq_cornerArcs (h : IsPatternOf P v) {s : Finset V} (hs : s ∈ K)
    (h4 : s.card = 4) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hF : {a, b, c} ⊆ s) :
    arcsBetween P {a, b, c} {a, b} {a, c} = cornerArcs (v s) s {a, b, c} a := by
  have hFK : {a, b, c} ∈ K.faces := (K.isRelLowerSet_faces hs).2 hF (insert_nonempty _ _)
  have hcount : ∀ p q, p ≠ q → {p, q} ⊆ ({a, b, c} : Finset V) →
      (P.count {p, q} : ℚ) = (edgePoints (v s) s {p, q} : ℤ) := fun p q hpq hsub => by
    rw [← h.count_eq s hs h4 _ (hsub.trans hF) (card_pair hpq)]
    simp
  have h1 := cornerNumber_count P h.isNormal hab hac hbc hFK
  have h2 := cornerNumber_edgePoints (fun Q => (v s Q : ℚ)) s hab hac hbc
  have h3 : ∀ e, edgePoints (fun Q => (v s Q : ℚ)) s e = (edgePoints (v s) s e : ℤ) := fun e => by
    simp [edgePoints]
  have h4 : cornerArcs (fun Q => (v s Q : ℚ)) s {a, b, c} a =
      (cornerArcs (v s) s {a, b, c} a : ℤ) := by
    simp [cornerArcs]
  rw [cornerNumber_eq _ hab hac hbc] at h1 h2
  rw [h3, h3, h3, h4, ← hcount a b hab (by simp), ← hcount a c hac (by simp [insert_subset_iff]),
    ← hcount b c hbc (by simp), h1] at h2
  exact_mod_cast h2

/-- The arcs round a corner `a` are those at the points nearest to `a`: with `n` arcs at the corner,
a point on a side at `a` is joined to the other side at `a` when fewer than `n` points are nearer to
`a`. -/
theorem partner_side_iff (h : IsPatternOf P v) {s : Finset V} (hs : s ∈ K) (h4 : s.card = 4)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hF : {a, b, c} ⊆ s) {x : Finset V × ℤ}
    (hx : x ∈ P.points) (hxe : x.1 = {a, b}) :
    (P.partner {a, b, c} x).1 = {a, c} ↔
      (before P a x).card < cornerArcs (v s) s {a, b, c} a := by
  rw [← arcsBetween_eq_cornerArcs h hs h4 hab hac hbc hF, Nat.cast_lt, arcsBetween]
  have hFK : {a, b, c} ∈ K.faces := (K.isRelLowerSet_faces hs).2 hF (insert_nonempty _ _)
  have h3 : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have key : ∀ y ∈ P.points, y.1 = {a, b} → (P.partner {a, b, c} y).1 = {a, c} →
      ∀ z ∈ P.points, Nearer a z y → z.1 = {a, b} ∧ (P.partner {a, b, c} z).1 = {a, c} := by
    intro y hy hye hyp z hz hzy
    have harc : IsArc P {a, b, c} y (P.partner {a, b, c} y) :=
      ⟨⟨hFK, h3, hy, by rw [hye]; simp⟩, rfl⟩
    exact ⟨hzy.1.trans hye, (nearer_partner h.isNormal harc (by simp [hye]) (by simp [hyp]) hz
      hzy).1.trans hyp⟩
  constructor
  · intro hp
    refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2
      ⟨x, mem_filter.2 ⟨hx, hxe, hp⟩, fun h => not_nearer_self (mem_before.1 h).2⟩)
    obtain ⟨hz, hzx⟩ := mem_before.1 hz
    exact mem_filter.2 ⟨hz, key x hx hxe hp z hz hzx⟩
  · intro hlt
    by_contra hp
    refine absurd (card_le_card fun w hw => ?_) (not_le.2 hlt)
    obtain ⟨hw, hwe, hwp⟩ := mem_filter.1 hw
    refine mem_before.2 ⟨hw, (nearer_or_nearer (hwe.trans hxe.symm) fun hwx => ?_).resolve_right
      fun h' => ?_⟩
    · exact hp (hwx ▸ hwp)
    · exact hp (key w hw hwe hwp x hx h').2

/-- The vector determines the pattern up to the places of the points: two patterns of `v` with the
same points are equal. -/
theorem partner_eq_of_isPatternOf (hK : Export.IsPseudomanifold K) {Q : Export.ArcPattern K}
    (hP : IsPatternOf P v) (hQ : IsPatternOf Q v) (hPQ : P.points = Q.points) : P = Q := by
  have hbefore : ∀ u x, before P u x = before Q u x := fun u x => by
    ext z
    rw [mem_before, mem_before, hPQ]
  have key : ∀ F x, P.partner F x = Q.partner F x := by
    intro F x
    by_cases hx : Export.IsRimPoint K P.points F x
    swap
    · rw [P.partner_eq_self F x hx, Q.partner_eq_self F x (hPQ ▸ hx)]
    have hy := P.partner_mem F x hx
    have hne := hP.isNormal F x hx
    obtain ⟨s, hs, h4, hFs⟩ := hK.exists_tetrahedron F hx.1
    have harc : IsArc P F x (P.partner F x) := ⟨hx, rfl⟩
    have harc' : IsArc Q F x (Q.partner F x) := ⟨hPQ ▸ hx, rfl⟩
    generalize P.partner F x = y at *
    have hx2 := (P.edge_mem x hx.2.2.1).2
    have hy2 := (P.edge_mem y hy.2.2.1).2
    obtain ⟨a, b, c, hab, hac, hbc, hxe, hye, rfl⟩ : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        x.1 = {a, b} ∧ y.1 = {a, c} ∧ F = {a, b, c} := by
      have h1 := card_union_add_card_inter x.1 y.1
      have h2 : (x.1 ∪ y.1).card ≤ F.card := card_le_card (union_subset hx.2.2.2 hy.2.2.2)
      have h3 := hx.2.1
      obtain ⟨a, ha⟩ : (x.1 ∩ y.1).Nonempty := card_pos.1 (by omega)
      obtain ⟨hax, hay⟩ := mem_inter.1 ha
      have two : ∀ e : Finset V, e.card = 2 → a ∈ e → ∃ b, a ≠ b ∧ e = {a, b} := by
        intro e he hae
        obtain ⟨b, hb⟩ := card_eq_one.1 (show (e.erase a).card = 1 by
          rw [card_erase_of_mem hae, he])
        refine ⟨b, fun hab => ?_, by rw [← hb, insert_erase hae]⟩
        exact notMem_erase a e (hb ▸ hab ▸ mem_singleton_self b)
      obtain ⟨b, hab, hxe⟩ := two x.1 hx2 hax
      obtain ⟨c, hac, hye⟩ := two y.1 hy2 hay
      have hbc : b ≠ c := fun h => hne (by rw [hxe, hye, h])
      refine ⟨a, b, c, hab, hac, hbc, hxe, hye, (eq_of_subset_of_card_le ?_ ?_).symm⟩
      · have hxF := hx.2.2.2
        have hyF := hy.2.2.2
        rw [hxe] at hxF
        rw [hye] at hyF
        simp only [insert_subset_iff, singleton_subset_iff] at hxF hyF ⊢
        exact ⟨hxF.1, hxF.2, hyF.2⟩
      · rw [h3, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
    have hxa := (partner_side_iff hP hs h4 hab hac hbc hFs hx.2.2.1 hxe).1 (by rw [harc.2, hye])
    rw [hbefore] at hxa
    have hQe := (partner_side_iff hQ hs h4 hab hac hbc hFs (hPQ ▸ hx.2.2.1) hxe).2 hxa
    by_contra hyy
    have e1 := card_before_eq hP.isNormal harc (u := a) (by simp [hxe]) (by simp [hye])
    have e2 := card_before_eq hQ.isNormal harc' (u := a) (by simp [hxe]) (by simp [hQe])
    rw [hbefore, hbefore] at e1
    rcases nearer_or_nearer (u := a) (hye.trans hQe.symm) hyy with h | h
    · have := card_before_lt (P := Q) (hPQ ▸ hy.2.2.1) h
      omega
    · have := card_before_lt (P := Q) (isArc_ne harc').2.2.2.1 h
      omega
  cases P
  cases Q
  congr
  exact funext fun F => funext fun x => key F x

/-! ### Examples -/

/-- A pattern on the single tetrahedron belongs to the vector `v` if the points on its edges are
those of the discs of `v`. -/
theorem isPatternOf_solid_iff {P : Export.ArcPattern (complexOf (solid : Set (Finset (Fin 4))))}
    {v : Finset (Fin 4) → Finset (Fin 4) → ℤ} :
    IsPatternOf P v ↔
      SatisfiesConditions (complexOf (solid : Set (Finset (Fin 4)))) v ∧ P.IsNormal ∧
        ∀ e ∈ (univ : Finset (Fin 4)).powersetCard 2, P.count e = edgePoints (v univ) univ e := by
  have hu : ∀ s : Finset (Fin 4), s.card = 4 → s = univ := by decide
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun e he => h3 univ (hu {0, 1, 2, 3} rfl ▸ solid_mem) rfl e (subset_univ e)
      (mem_powersetCard.1 he).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun s _ hs e _ he => hu s hs ▸ h3 e (mem_powersetCard.2 ⟨subset_univ e, he⟩)⟩

/-- In a single tetrahedron there is nothing to match. -/
theorem satisfiesConditions_solid {x : Finset (Fin 4) → ℤ} (h0 : ∀ P, 0 ≤ x P)
    (hq : ∀ P ∈ discTypes univ, ∀ Q ∈ discTypes univ, P.card = 2 → Q.card = 2 → x P ≠ 0 → x Q ≠ 0 →
      P = Q) : SatisfiesConditions (complexOf (solid : Set (Finset (Fin 4)))) fun _ => x := by
  have hu : ∀ s : Finset (Fin 4), s.card = 4 → s = univ := by decide
  refine ⟨fun _ _ _ P _ => h0 P, fun s _ hs t _ ht F _ _ _ u _ => ?_, fun s _ hs P hP Q hQ => ?_⟩
  · rw [hu s hs, hu t ht]
  · rw [hu s hs] at hP hQ
    exact hq P hP Q hQ

/-- Two triangles of each type leave two nested copies of each vertex link. -/
theorem isPatternOf_links : IsPatternOf links fun _ P => if P.card = 1 then 2 else 0 :=
  isPatternOf_solid_iff.2 ⟨satisfiesConditions_solid (by decide) (by decide),
    Export.ArcPatternTest.isNormal_links, by decide +kernel⟩

/-- One quadrilateral leaves the curve that separates the edge `{0, 1}` from its opposite edge. -/
theorem isPatternOf_quad : IsPatternOf quad fun _ P => if P = {0, 1} then 1 else 0 :=
  isPatternOf_solid_iff.2 ⟨satisfiesConditions_solid (by decide) (by decide),
    Export.ArcPatternTest.isNormal_quad, by decide +kernel⟩

/-- The normal curve of length eight is not the trace of a normal surface. -/
theorem not_isPatternOf_octagon (v : Finset (Fin 4) → Finset (Fin 4) → ℤ) :
    ¬ IsPatternOf octagon v := by
  intro h
  obtain ⟨h1, -, h2⟩ := isPatternOf_solid_iff.1 h
  have hu : (univ : Finset (Fin 4)) ∈ complexOf (solid : Set (Finset (Fin 4))) := solid_mem
  have h0 := h1.nonneg univ hu rfl
  have hq := h1.quadrilateral univ hu rfl
  have hD : discTypes (univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}} := by
    decide
  have key : ∀ e : Finset (Fin 4), edgePoints (v univ) univ e =
      (if (({0} : Finset (Fin 4)) ∩ e).card = 1 then v univ {0} else 0) +
      ((if (({1} : Finset (Fin 4)) ∩ e).card = 1 then v univ {1} else 0) +
      ((if (({2} : Finset (Fin 4)) ∩ e).card = 1 then v univ {2} else 0) +
      ((if (({3} : Finset (Fin 4)) ∩ e).card = 1 then v univ {3} else 0) +
      ((if (({0, 1} : Finset (Fin 4)) ∩ e).card = 1 then v univ {0, 1} else 0) +
      ((if (({0, 2} : Finset (Fin 4)) ∩ e).card = 1 then v univ {0, 2} else 0) +
      (if (({0, 3} : Finset (Fin 4)) ∩ e).card = 1 then v univ {0, 3} else 0)))))) := fun e => by
    rw [edgePoints, sum_filter, hD, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp only [key] at h2
  have c01 := h2 {0, 1} (by decide)
  have c02 := h2 {0, 2} (by decide)
  have c03 := h2 {0, 3} (by decide)
  have c12 := h2 {1, 2} (by decide)
  have c13 := h2 {1, 3} (by decide)
  have c23 := h2 {2, 3} (by decide)
  rw [show octagon.count {0, 1} = 2 by decide +kernel] at c01
  rw [show octagon.count {0, 2} = 1 by decide +kernel] at c02
  rw [show octagon.count {0, 3} = 1 by decide +kernel] at c03
  rw [show octagon.count {1, 2} = 1 by decide +kernel] at c12
  rw [show octagon.count {1, 3} = 1 by decide +kernel] at c13
  rw [show octagon.count {2, 3} = 2 by decide +kernel] at c23
  simp (decide := true) only [if_true, if_false] at c01 c02 c03 c12 c13 c23
  have p0 := h0 {0} (by decide)
  have p1 := h0 {1} (by decide)
  have p2 := h0 {2} (by decide)
  have p3 := h0 {3} (by decide)
  have q1 := h0 {0, 1} (by decide)
  have q2 := h0 {0, 2} (by decide)
  have q3 := h0 {0, 3} (by decide)
  have q12 : v univ {0, 1} = 0 ∨ v univ {0, 2} = 0 := by
    by_contra! hc
    exact absurd (hq {0, 1} (by decide) {0, 2} (by decide) rfl rfl hc.1 hc.2) (by decide)
  have q13 : v univ {0, 1} = 0 ∨ v univ {0, 3} = 0 := by
    by_contra! hc
    exact absurd (hq {0, 1} (by decide) {0, 3} (by decide) rfl rfl hc.1 hc.2) (by decide)
  have q23 : v univ {0, 2} = 0 ∨ v univ {0, 3} = 0 := by
    by_contra! hc
    exact absurd (hq {0, 2} (by decide) {0, 3} (by decide) rfl rfl hc.1 hc.2) (by decide)
  omega

/-- One triangle of each type and minus one square of each type have no points on the edges, but
numbers of discs are not negative. -/
theorem not_isPatternOf_neg (P : Export.ArcPattern (⊤ : PreAbstractSimplicialComplex (Fin 4))) :
    ¬ IsPatternOf P fun _ Q => if Q.card = 1 then 1 else -1 := fun h => by
  have := h.satisfiesConditions.nonneg univ univ_nonempty rfl {0, 1} (by decide)
  revert this
  decide

/-- The empty surface leaves no points on the edges. -/
theorem not_isPatternOf_zero (P : Export.ArcPattern (⊤ : PreAbstractSimplicialComplex (Fin 4)))
    (h : P.points.Nonempty) : ¬ IsPatternOf P 0 := fun h0 => by
  obtain ⟨x, hx⟩ := h
  have h1 := h0.count_eq univ univ_nonempty rfl x.1 (subset_univ _) (P.edge_mem x hx).2
  simp only [edgePoints, Pi.zero_apply, sum_const_zero, Nat.cast_eq_zero] at h1
  exact notMem_empty x (card_eq_zero.1 h1 ▸ mem_filter.2 ⟨hx, rfl⟩)

/-- Two triangles at the vertex `0` leave no returning arcs. -/
theorem not_isPatternOf_returning
    (P : Export.ArcPattern (⊤ : PreAbstractSimplicialComplex (Fin 4)))
    (h0 : ({0, 1}, 0) ∈ P.points) (h1 : P.partner {0, 1, 2} ({0, 1}, 0) = ({0, 1}, 1)) :
    ¬ IsPatternOf P fun _ Q => if Q = {0} then 2 else 0 := fun h =>
  h.isNormal {0, 1, 2} ({0, 1}, 0) ⟨insert_nonempty _ _, rfl, h0, by decide⟩ (by rw [h1])

end Published2.NormalSurfaceTest
