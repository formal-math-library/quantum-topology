import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Canon.Jacobi.TangleDiagram
import Canon.Lemmas.StrandChord.Raw
import Canon.StrandChord.Diagram

/-!
# Tests for chord diagrams on strands

Examples and non-examples of chord sets, the count of end points, and the fact that the
structure holds one diagram for each class of diagrams up to renumbering of heights.  The diagrams
with one chord, on any family of strands, are the chord joining two strands and the chord with
both end points on one strand; the second kind shows that chords need not be horizontal.  At the
end, `StrandChord.Diagram.toTangleDiagram` makes a chord diagram on strands a Jacobi diagram on
the skeleton of strands, `Jacobi.TangleDiagram`, without trivalent vertices.
-/

namespace StrandChord

namespace Diagram

/-- The diagram on two strands with one chord joining them. -/
def joining : Diagram (Fin 2) where
  chords := {s((0, 0), (1, 0))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on one strand with one chord. -/
def arc : Diagram (Fin 1) where
  chords := {s((0, 0), (0, 1))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on one strand with two chords that cross. -/
def crossed : Diagram (Fin 1) where
  chords := {s((0, 0), (0, 2)), s((0, 1), (0, 3))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on one strand with two chords, one above the other. -/
def apart : Diagram (Fin 1) where
  chords := {s((0, 0), (0, 1)), s((0, 2), (0, 3))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on one strand with two chords, one inside the other. -/
def nested : Diagram (Fin 1) where
  chords := {s((0, 0), (0, 3)), s((0, 1), (0, 2))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- A diagram on three strands with three chords, two of them between the same two strands. -/
def threeStrands : Diagram (Fin 3) where
  chords := {s((0, 0), (1, 1)), s((1, 0), (2, 0)), s((0, 1), (1, 2))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on two strands with one chord, both of whose end points lie on the first
strand. -/
def onFirst : Diagram (Fin 2) where
  chords := {s((0, 0), (0, 1))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on two strands with one chord, both of whose end points lie on the second
strand. -/
def onSecond : Diagram (Fin 2) where
  chords := {s((1, 0), (1, 1))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on two strands with two chords joining the strands that do not cross: the lower
points are joined, and so are the upper points. -/
def ladder : Diagram (Fin 2) where
  chords := {s((0, 0), (1, 0)), s((0, 1), (1, 1))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- The diagram on two strands with two chords joining the strands that cross: the lower point of
each strand is joined to the upper point of the other. -/
def twisted : Diagram (Fin 2) where
  chords := {s((0, 0), (1, 1)), s((0, 1), (1, 0))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- There is a diagram on two strands whose only chord joins the two strands. -/
theorem exists_chords_eq_joining : ∃ D : Diagram (Fin 2), D.chords = {s((0, 0), (1, 0))} :=
  ⟨joining, rfl⟩

/-- The three diagrams with two chords on one strand are different. -/
theorem crossed_ne_apart_ne_nested : crossed ≠ apart ∧ apart ≠ nested ∧ crossed ≠ nested := by
  decide

/-- Two chords joining two strands can be placed in two ways, and the two diagrams are
different: the order of the end points along the strands is part of a diagram. -/
theorem ladder_ne_twisted : ladder ≠ twisted := by decide

/-- A chord may not join a point to itself. -/
theorem not_exists_chords_eq_loop : ¬ ∃ D : Diagram (Fin 1), D.chords = {s((0, 0), (0, 0))} := by
  rintro ⟨D, h⟩
  exact D.not_isDiag s((0, 0), (0, 0)) (by rw [h]; decide) (by decide)

/-- Two chords may not end at the same point. -/
theorem not_exists_chords_eq_fork :
    ¬ ∃ D : Diagram (Fin 2), D.chords = {s((0, 0), (1, 0)), s((0, 0), (1, 1))} := by
  rintro ⟨D, h⟩
  have h1 := D.disjoint s((0, 0), (1, 0)) (by rw [h]; decide) s((0, 0), (1, 1)) (by rw [h]; decide)
    (by decide)
  exact absurd h1 (by decide)

/-- The heights on a strand may not leave a gap. -/
theorem not_exists_chords_eq_gap : ¬ ∃ D : Diagram (Fin 2), D.chords = {s((0, 1), (1, 0))} := by
  rintro ⟨D, h⟩
  obtain ⟨c', hc', hx⟩ := D.lower s((0, 1), (1, 0)) (by rw [h]; decide) (0, 1) (by decide) 0
    (by decide)
  rw [h, Finset.mem_singleton] at hc'
  subst hc'
  exact absurd hx (by decide)

variable {ι : Type*} [DecidableEq ι]

/-- Every end point of a diagram lies on exactly one chord. -/
theorem existsUnique_chord (D : Diagram ι) {x : ι × ℕ} (hx : x ∈ Raw.points D.chords) :
    ∃! c, c ∈ D.chords ∧ x ∈ c := by
  obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hx
  refine ⟨c, ⟨hc, hxc⟩, ?_⟩
  rintro c' ⟨hc', hxc'⟩
  by_contra hne
  have h := D.disjoint c' hc' c hc hne
  rw [Finset.disjoint_left] at h
  exact h (Sym2.mem_toFinset.mpr hxc') (Sym2.mem_toFinset.mpr hxc)

/-- A diagram has twice as many end points as chords: the degree is half the number of
vertices. -/
theorem card_points (D : Diagram ι) : (Raw.points D.chords).card = 2 * D.degree := by
  unfold Raw.points degree
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun c hc => Sym2.card_toFinset_of_not_isDiag c (D.not_isDiag c hc)]
    simp [mul_comm]
  · intro c hc c' hc' hne
    exact D.disjoint c hc c' hc' hne

/-- The heights of the end points of a diagram on one strand are below their number. -/
theorem height_lt (D : Diagram ι) {x : ι × ℕ} (hx : x ∈ Raw.points D.chords) :
    x.2 < 2 * D.degree := by
  rw [← card_points]
  have hsub : (Finset.range (x.2 + 1)).image (fun h => (x.1, h)) ⊆ Raw.points D.chords := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hh) with hlt | rfl
    · obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hx
      obtain ⟨c', hc', hmem⟩ := D.lower c hc x (Sym2.mem_toFinset.mpr hxc) h hlt
      exact Raw.mem_points.mpr ⟨c', hc', hmem⟩
    · exact hx
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range]
    at hcard
  omega

/-- Diagrams that differ by a renumbering of the end points which keeps each point on its strand
and keeps the order of the points of each strand are equal: the structure holds at most one
diagram in each class of diagrams up to such renumberings. -/
theorem eq_of_image (D E : Diagram ι) (φ : ι × ℕ → ι × ℕ) (h1 : ∀ x, (φ x).1 = x.1)
    (hmono : ∀ x ∈ Raw.points D.chords, ∀ y ∈ Raw.points D.chords, x.1 = y.1 → x.2 < y.2 →
      (φ x).2 < (φ y).2)
    (hE : E.chords = D.chords.image (Sym2.map φ)) : D = E := by
  have hpts : Raw.points E.chords = (Raw.points D.chords).image φ := by
    rw [hE, Raw.points_image]
  have hElow : ∀ x ∈ Raw.points E.chords, ∀ h < x.2, (x.1, h) ∈ Raw.points E.chords := by
    intro x hx h hh
    obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hx
    obtain ⟨c', hc', hmem⟩ := E.lower c hc x (Sym2.mem_toFinset.mpr hxc) h hh
    exact Raw.mem_points.mpr ⟨c', hc', hmem⟩
  have hDlow : ∀ x ∈ Raw.points D.chords, ∀ h < x.2, (x.1, h) ∈ Raw.points D.chords := by
    intro x hx h hh
    obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hx
    obtain ⟨c', hc', hmem⟩ := D.lower c hc x (Sym2.mem_toFinset.mpr hxc) h hh
    exact Raw.mem_points.mpr ⟨c', hc', hmem⟩
  have hge : ∀ n, ∀ x ∈ Raw.points D.chords, x.2 = n → n ≤ (φ x).2 := by
    intro n
    induction n with
    | zero => intro x _ _; exact Nat.zero_le _
    | succ n ih =>
      intro x hx hxn
      have hy : (x.1, n) ∈ Raw.points D.chords := hDlow x hx n (by omega)
      have h2 := ih (x.1, n) hy rfl
      have h3 := hmono (x.1, n) hy x hx rfl (by simp only; omega)
      omega
  have hfix : ∀ n, ∀ x ∈ Raw.points D.chords, x.2 = n → (φ x).2 = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hxn
      have h2 := hge n x hx hxn
      by_contra hne
      have hlt : n < (φ x).2 := by omega
      have hmem : ((φ x).1, n) ∈ Raw.points E.chords :=
        hElow (φ x) (by rw [hpts]; exact Finset.mem_image_of_mem φ hx) n hlt
      rw [hpts] at hmem
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have hy1 : y.1 = x.1 := by
        have := congrArg Prod.fst hyx
        rw [h1 y, h1 x] at this
        exact this
      have hy2 : (φ y).2 = n := congrArg Prod.snd hyx
      rcases Nat.lt_trichotomy y.2 n with h | h | h
      · have := ih y.2 h y hy rfl
        omega
      · have : y = x := Prod.ext hy1 (h.trans hxn.symm)
        subst this
        exact hne hy2
      · have := hmono x hx y hy hy1.symm (by omega)
        omega
  have hφ : ∀ x ∈ Raw.points D.chords, φ x = x := fun x hx =>
    Prod.ext (h1 x) (hfix x.2 x hx rfl)
  apply ext_chords
  rw [hE]
  conv_lhs => rw [← Finset.image_id (s := D.chords)]
  refine Finset.image_congr fun c hc => ?_
  induction c using Sym2.ind with
  | _ x y =>
    have hx : x ∈ Raw.points D.chords := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩
    have hy : y ∈ Raw.points D.chords := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩
    simp [Sym2.map_mk, hφ x hx, hφ y hy]

/-- Chords drawn at any heights form a diagram after renumbering: if no chord joins a point to
itself and no two chords share an end point, there is a diagram whose chords are the given ones,
moved by a map that keeps the strand of each end point and the order of the end points along each
strand. -/
theorem exists_chords_eq_image (T : Finset (Sym2 (ι × ℕ))) (h1 : ∀ c ∈ T, ¬ c.IsDiag)
    (h2 : ∀ c ∈ T, ∀ c' ∈ T, ∀ x, x ∈ c → x ∈ c' → c = c') :
    ∃ (D : Diagram ι) (φ : ι × ℕ → ι × ℕ), (∀ x, (φ x).1 = x.1) ∧
      (∀ c ∈ T, ∀ x ∈ c, ∀ c' ∈ T, ∀ y ∈ c', x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) ∧
      D.chords = T.image (Sym2.map φ) := by
  have hT : Raw.IsValid T := ⟨h1, fun c hc c' hc' hne => Finset.disjoint_left.mpr fun x hx hx' =>
    hne (h2 c hc c' hc' x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx'))⟩
  exact ⟨⟨Raw.normalize T, Raw.normalize_not_isDiag hT, Raw.normalize_disjoint_toFinset hT,
    Raw.normalize_lower_toFinset T⟩, Raw.rank (Raw.points T), fun _ => rfl,
    fun c hc x hx _ _ _ _ => Raw.rank_lt_rank (Raw.mem_points.mpr ⟨c, hc, hx⟩), rfl⟩

/-- The diagram with one chord joining two strands has degree one. -/
theorem degree_joining : joining.degree = 1 := by decide

/-- The diagram with two crossing chords has degree two. -/
theorem degree_crossed : crossed.degree = 2 := by decide

/-- The diagram with three chords on three strands has degree three. -/
theorem degree_threeStrands : threeStrands.degree = 3 := by decide

/-- A diagram of degree zero has no chords. -/
theorem chords_eq_empty_of_degree_eq_zero (D : Diagram ι) (h : D.degree = 0) : D.chords = ∅ :=
  Finset.card_eq_zero.mp h

/-- On finitely many strands, the chords of a diagram of degree `m` are `m` pairs of points of
heights below `2 * m`. -/
theorem chords_mem_powersetCard [Fintype ι] (D : Diagram ι) :
    D.chords ∈ ((Finset.univ ×ˢ Finset.range (2 * D.degree)).sym2).powersetCard D.degree := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun c hc => ?_, rfl⟩
  rw [Finset.mem_sym2_iff]
  intro a ha
  rw [Finset.mem_product]
  exact ⟨Finset.mem_univ _,
    Finset.mem_range.mpr (D.height_lt (Raw.mem_points.mpr ⟨c, hc, ha⟩))⟩

/-- On one strand there is exactly one diagram with one chord. -/
theorem eq_arc_of_degree_eq_one (D : Diagram (Fin 1)) (h : D.degree = 1) : D = arc := by
  have key : ∀ T ∈ ((Finset.univ ×ˢ Finset.range 2 : Finset (Fin 1 × ℕ)).sym2).powersetCard 1,
      ((∀ c ∈ T, ¬ c.IsDiag) ∧
        (∀ c ∈ T, ∀ x ∈ c.toFinset, ∀ h < x.2, ∃ c' ∈ T, (x.1, h) ∈ c')) →
      T = arc.chords := by
    decide
  have hmem := D.chords_mem_powersetCard
  rw [h] at hmem
  exact ext_chords (key D.chords hmem ⟨D.not_isDiag, D.lower⟩)

/-- On one strand there are exactly three diagrams with two chords: the chords cross, or lie one
above the other, or one inside the other. -/
theorem eq_of_degree_eq_two (D : Diagram (Fin 1)) (h : D.degree = 2) :
    D = crossed ∨ D = apart ∨ D = nested := by
  have key : ∀ T ∈ ((Finset.univ ×ˢ Finset.range 4 : Finset (Fin 1 × ℕ)).sym2).powersetCard 2,
      ((∀ c ∈ T, ¬ c.IsDiag) ∧
        (∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → Disjoint c.toFinset c'.toFinset) ∧
        (∀ c ∈ T, ∀ x ∈ c.toFinset, ∀ h < x.2, ∃ c' ∈ T, (x.1, h) ∈ c')) →
      T = crossed.chords ∨ T = apart.chords ∨ T = nested.chords := by
    decide
  have hmem := D.chords_mem_powersetCard
  rw [h] at hmem
  rcases key D.chords hmem ⟨D.not_isDiag, D.disjoint, D.lower⟩ with h1 | h1 | h1
  · exact Or.inl (ext_chords h1)
  · exact Or.inr (Or.inl (ext_chords h1))
  · exact Or.inr (Or.inr (ext_chords h1))

/-- On two strands there are exactly three diagrams with one chord: it joins the strands, or has
both end points on the first strand, or both on the second. -/
theorem eq_of_degree_eq_one_of_two_strands (D : Diagram (Fin 2)) (h : D.degree = 1) :
    D = joining ∨ D = onFirst ∨ D = onSecond := by
  have key : ∀ T ∈ ((Finset.univ ×ˢ Finset.range 2 : Finset (Fin 2 × ℕ)).sym2).powersetCard 1,
      ((∀ c ∈ T, ¬ c.IsDiag) ∧
        (∀ c ∈ T, ∀ x ∈ c.toFinset, ∀ h < x.2, ∃ c' ∈ T, (x.1, h) ∈ c')) →
      T = joining.chords ∨ T = onFirst.chords ∨ T = onSecond.chords := by
    decide
  have hmem := D.chords_mem_powersetCard
  rw [h] at hmem
  rcases key D.chords hmem ⟨D.not_isDiag, D.lower⟩ with h1 | h1 | h1
  · exact Or.inl (ext_chords h1)
  · exact Or.inr (Or.inl (ext_chords h1))
  · exact Or.inr (Or.inr (ext_chords h1))

/-- Any two different strands are joined by a diagram with one chord. -/
theorem exists_chords_eq_pair {i j : ι} (hij : i ≠ j) :
    ∃ D : Diagram ι, D.chords = {s((i, 0), (j, 0))} ∧ D.degree = 1 := by
  refine ⟨⟨{s((i, 0), (j, 0))}, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro c hc
    rw [Finset.mem_singleton.mp hc, Sym2.mk_isDiag_iff]
    exact fun e => hij (Prod.mk.inj e).1
  · intro c hc c' hc' hne
    exact absurd ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hc').symm) hne
  · intro c hc x hx k hk
    rw [Finset.mem_singleton.mp hc, Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> exact absurd hk (Nat.not_lt_zero k)

/-- Two chords that share a strand: on three different strands `i`, `j` and `k` there is a diagram
with a chord from `i` to `j` and, above it on `j`, a chord from `j` to `k`. -/
theorem exists_chords_eq_shared {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ D : Diagram ι, D.chords = {s((i, 0), (j, 0)), s((j, 1), (k, 0))} ∧ D.degree = 2 := by
  have hne : s((i, 0), (j, 0)) ≠ s((j, 1), (k, 0)) := by simp [hij]
  refine ⟨⟨{s((i, 0), (j, 0)), s((j, 1), (k, 0))}, ?_, ?_, ?_⟩, rfl, Finset.card_pair hne⟩
  · simp [hij]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.disjoint_left, Sym2.mem_toFinset]
    rintro c (rfl | rfl) c' (rfl | rfl) h x hx hx' <;> aesop
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_toFinset]
    rintro c (rfl | rfl) x hx h hh <;> aesop

/-- The order of the two chords along the strand they share belongs to the diagram: the diagram
with the chord between `i` and `j` below is not the one with the chord between `j` and `k`
below. -/
theorem ne_of_chords_eq_shared {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) {D E : Diagram ι}
    (hD : D.chords = {s((i, 0), (j, 0)), s((j, 1), (k, 0))})
    (hE : E.chords = {s((k, 0), (j, 0)), s((j, 1), (i, 0))}) : D ≠ E := by
  rintro rfl
  have h : s((i, 0), (j, 0)) ∈ D.chords := hD ▸ Finset.mem_insert_self _ _
  rw [hE] at h
  simp [hij, hik] at h

/-- Every strand carries a diagram with one chord, both of whose end points lie on it: such a
chord is not horizontal. -/
theorem exists_chords_eq_single (i : ι) :
    ∃ D : Diagram ι, D.chords = {s((i, 0), (i, 1))} ∧ D.degree = 1 := by
  refine ⟨⟨{s((i, 0), (i, 1))}, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro c hc
    rw [Finset.mem_singleton.mp hc, Sym2.mk_isDiag_iff]
    exact fun e => absurd (Prod.mk.inj e).2 (by decide)
  · intro c hc c' hc' hne
    exact absurd ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hc').symm) hne
  · intro c hc x hx k hk
    rw [Finset.mem_singleton.mp hc, Sym2.mem_toFinset, Sym2.mem_iff] at hx
    refine ⟨c, hc, ?_⟩
    rw [Finset.mem_singleton.mp hc]
    rcases hx with rfl | rfl
    · exact absurd hk (Nat.not_lt_zero k)
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      rw [hk0]
      exact Sym2.mem_mk_left _ _

/-- Every way to join the points in pairs is a diagram: let `S` be a finite set of points that
holds with a point all lower points of its strand, and let `f` exchange the points of `S` in
pairs, no point being kept.  Then there is a diagram whose chords are the pairs `{x, f x}`. -/
theorem exists_mem_chords_iff (S : Finset (ι × ℕ)) (f : ι × ℕ → ι × ℕ)
    (hS : ∀ x ∈ S, ∀ h < x.2, (x.1, h) ∈ S) (hf : ∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ f x ≠ x) :
    ∃ D : Diagram ι, ∀ x y, s(x, y) ∈ D.chords ↔ x ∈ S ∧ y = f x := by
  have key : ∀ x y, s(x, y) ∈ S.image (fun z => s(z, f z)) ↔ x ∈ S ∧ y = f x := by
    intro x y
    simp only [Finset.mem_image, Sym2.eq_iff]
    constructor
    · rintro ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hz, rfl⟩
      · exact ⟨(hf z hz).1, (hf z hz).2.1.symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨S.image fun z => s(z, f z), ?_, ?_, ?_⟩, key⟩
  · intro c
    induction c using Sym2.ind with
    | _ x y =>
      rw [key, Sym2.mk_isDiag_iff]
      rintro ⟨hx, rfl⟩ h
      exact (hf x hx).2.2 h.symm
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, rfl⟩ := Sym2.mem_toFinset.mp hx
    obtain ⟨y', rfl⟩ := Sym2.mem_toFinset.mp hx'
    exact hne (by rw [((key x y).mp hc).2, ((key x y').mp hc').2])
  · intro c hc x hx h hh
    obtain ⟨y, rfl⟩ := Sym2.mem_toFinset.mp hx
    exact ⟨_, (key _ _).mpr ⟨hS x ((key x y).mp hc).1 h hh, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- On any family of strands, a diagram with one chord is the chord joining two different
strands, or the chord with both end points on one strand.  The diagrams of the second kind have
no horizontal chord. -/
theorem chords_eq_of_degree_eq_one (D : Diagram ι) (h : D.degree = 1) :
    (∃ i j, i ≠ j ∧ D.chords = {s((i, 0), (j, 0))}) ∨ ∃ i, D.chords = {s((i, 0), (i, 1))} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have hmem : c ∈ D.chords := by rw [hc]; exact Finset.mem_singleton_self c
  have hdiag := D.not_isDiag c hmem
  have hlow : ∀ x ∈ c, ∀ k < x.2, (x.1, k) ∈ c := by
    intro x hx k hk
    obtain ⟨c', hc', hm⟩ := D.lower c hmem x (Sym2.mem_toFinset.mpr hx) k hk
    rw [hc, Finset.mem_singleton] at hc'
    rw [← hc']
    exact hm
  induction c using Sym2.ind with
  | _ x y =>
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    have hne : (i, a) ≠ (j, b) := fun e => hdiag (Sym2.mk_isDiag_iff.mpr e)
    have hx := hlow (i, a) (Sym2.mem_mk_left _ _)
    have hy := hlow (j, b) (Sym2.mem_mk_right _ _)
    simp only [Sym2.mem_iff, Prod.mk.injEq] at hx hy
    by_cases hij : i = j
    · subst hij
      right
      refine ⟨i, ?_⟩
      have hab : a ≠ b := fun e => hne (by rw [e])
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have ha : a = 0 := by
          by_contra h0
          rcases hx 0 (Nat.pos_of_ne_zero h0) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
        have hb : b = 1 := by
          by_contra h1
          rcases hy 1 (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        rw [hc, ha, hb]
      · have hb : b = 0 := by
          by_contra h0
          rcases hy 0 (Nat.pos_of_ne_zero h0) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
        have ha : a = 1 := by
          by_contra h1
          rcases hx 1 (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        rw [hc, ha, hb, Sym2.eq_swap]
    · left
      refine ⟨i, j, hij, ?_⟩
      have ha : a = 0 := by
        by_contra h0
        rcases hx 0 (Nat.pos_of_ne_zero h0) with ⟨_, h1⟩ | ⟨h1, _⟩
        · omega
        · exact hij h1
      have hb : b = 0 := by
        by_contra h0
        rcases hy 0 (Nat.pos_of_ne_zero h0) with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact hij h1.symm
        · omega
      rw [hc, ha, hb]

/-! ### Chord diagrams on strands as Jacobi diagrams on the skeleton of strands

A chord diagram on strands is a Jacobi diagram on the skeleton of these strands without
trivalent vertices: its legs are the end points, its edges the chords, and the legs of a strand
are met in the order of increasing height.  The chords are read off this Jacobi diagram, so
different chord diagrams give different Jacobi diagrams. -/

section TangleB

variable {κ : Type} [DecidableEq κ] (D : Diagram κ)

/-- The other end point of the chord of `D` through the end point `x`. -/
def mate (x : κ × ℕ) (hx : x ∈ Raw.points D.chords) : κ × ℕ :=
  Sym2.Mem.other' (Finset.choose_property (fun c => x ∈ c) D.chords (D.existsUnique_chord hx))

/-- An end point and its mate are the two end points of a chord. -/
theorem mk_mate_mem (x : κ × ℕ) (hx : x ∈ Raw.points D.chords) :
    s(x, D.mate x hx) ∈ D.chords := by
  unfold mate
  rw [Sym2.other_spec']
  exact Finset.choose_mem _ _ _

/-- The mate of an end point of a chord is the other end point of that chord. -/
theorem mate_eq_of_mem {x y : κ × ℕ} (h : s(x, y) ∈ D.chords) (hx : x ∈ Raw.points D.chords) :
    D.mate x hx = y := by
  have h1 := D.mk_mate_mem x hx
  have h2 := (D.existsUnique_chord hx).unique ⟨h1, Sym2.mem_mk_left _ _⟩
    ⟨h, Sym2.mem_mk_left _ _⟩
  exact Sym2.congr_right.mp h2

/-- The mate of an end point is an end point. -/
theorem mate_mem_points (x : κ × ℕ) (hx : x ∈ Raw.points D.chords) :
    D.mate x hx ∈ Raw.points D.chords :=
  Raw.mem_points.mpr ⟨_, D.mk_mate_mem x hx, Sym2.mem_mk_right _ _⟩

/-- The mate of an end point is another point. -/
theorem mate_ne (x : κ × ℕ) (hx : x ∈ Raw.points D.chords) : D.mate x hx ≠ x := fun e =>
  D.not_isDiag _ (D.mk_mate_mem x hx) (Sym2.mk_isDiag_iff.mpr e.symm)

/-- The mate of the mate of an end point is that point. -/
theorem mate_mate (x : κ × ℕ) (hx : x ∈ Raw.points D.chords) :
    D.mate (D.mate x hx) (D.mate_mem_points x hx) = x :=
  D.mate_eq_of_mem (by rw [Sym2.eq_swap]; exact D.mk_mate_mem x hx) _

/-- The end points of a diagram on a strand are the heights below their number. -/
theorem mem_points_iff_lt_card (s : κ) (h : ℕ) :
    (s, h) ∈ Raw.points D.chords ↔ h < ((Raw.points D.chords).filter (fun x => x.1 = s)).card := by
  refine Raw.mem_iff_lt_card ?_ s h
  intro x hx k hk
  obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hx
  obtain ⟨c', hc', hm⟩ := D.lower c hc x (Sym2.mem_toFinset.mpr hxc) k hk
  exact Raw.mem_points.mpr ⟨c', hc', hm⟩

/-- The chords of a diagram as a graph without trivalent vertices: the legs are the end points,
and the edge at an end point leads to the other end point of its chord. -/
def chordGraph : Jacobi.Diagram Empty {x : κ × ℕ // x ∈ Raw.points D.chords} where
  pair := Equiv.sumCongr (Equiv.refl _)
    (Function.Involutive.toPerm (fun x => ⟨D.mate x.1 x.2, D.mate_mem_points x.1 x.2⟩)
      (fun x => Subtype.ext (D.mate_mate x.1 x.2)))
  pair_pair := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim
    · simp [Function.Involutive.toPerm, D.mate_mate]
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim
    · intro h
      exact D.mate_ne l.1 l.2 (congrArg Subtype.val (Sum.inr.inj h))

/-- A chord diagram on strands as a Jacobi diagram on the skeleton of these strands: no trivalent
vertices, the end points as legs, the chords as edges, and on each strand the end points in the
order of increasing height. -/
def toTangleDiagram : Jacobi.TangleDiagram κ where
  V := Empty
  L := {x : κ × ℕ // x ∈ Raw.points D.chords}
  graph := D.chordGraph
  legs s := (List.finRange ((Raw.points D.chords).filter (fun x => x.1 = s)).card).map
    (fun h => ⟨(s, h.val), (D.mem_points_iff_lt_card s h.val).mpr h.isLt⟩)
  legs_nodup s := (List.nodup_finRange _).map
    (fun a b hab => Fin.ext (congrArg (fun z => z.1.2) hab))
  legs_disjoint s t hst := by
    intro l hl hl'
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hl'
    exact hst (congrArg (fun z => z.1.1) hb).symm
  legs_cover l := ⟨l.1.1, List.mem_map.mpr
    ⟨⟨l.1.2, (D.mem_points_iff_lt_card l.1.1 l.1.2).mp l.2⟩, List.mem_finRange _, rfl⟩⟩
  linked_leg v := v.elim

/-- The Jacobi diagram of a chord diagram has no trivalent vertices. -/
theorem isEmpty_V_toTangleDiagram : IsEmpty D.toTangleDiagram.V :=
  inferInstanceAs (IsEmpty Empty)

/-- The degree of the Jacobi diagram of a chord diagram is the number of chords. -/
theorem degree_toTangleDiagram : D.toTangleDiagram.degree = D.degree := by
  show (Fintype.card Empty + Fintype.card {x : κ × ℕ // x ∈ Raw.points D.chords}) / 2 = D.degree
  rw [Fintype.card_coe, D.card_points]
  simp

/-- The legs of the Jacobi diagram of a chord diagram on a strand are the end points on that
strand. -/
theorem numLegs_toTangleDiagram (s : κ) :
    D.toTangleDiagram.numLegs s = ((Raw.points D.chords).filter (fun x => x.1 = s)).card := by
  exact (List.length_map _).trans List.length_finRange

/-- The legs on a strand are listed by increasing height: they are the points
`(s, 0), (s, 1), …` of the strand in this order. -/
theorem map_legs_toTangleDiagram (s : κ) :
    (D.toTangleDiagram.legs s).map (fun l : D.toTangleDiagram.L => (l.1 : κ × ℕ)) =
      (List.range ((Raw.points D.chords).filter (fun x => x.1 = s)).card).map
        (fun h => (s, h)) := by
  have h : ∀ k : ℕ, (List.finRange k).map (fun h : Fin k => (s, h.val)) =
      (List.range k).map (fun h => (s, h)) := by
    intro k
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  exact (List.map_map ..).trans (h _)

/-- Two legs of the Jacobi diagram of a chord diagram are joined by an edge exactly when they
are the two end points of a chord. -/
theorem pair_toTangleDiagram_iff (x y : D.toTangleDiagram.L) :
    D.toTangleDiagram.graph.pair (Sum.inr x) = Sum.inr y ↔ s(x.1, y.1) ∈ D.chords := by
  constructor
  · intro h
    have h1 : D.mate x.1 x.2 = y.1 := congrArg Subtype.val (Sum.inr.inj h)
    rw [← h1]
    exact D.mk_mate_mem x.1 x.2
  · intro h
    exact congrArg Sum.inr (Subtype.ext (D.mate_eq_of_mem h x.2))

/-- The pairs of positions that the edges between legs of a Jacobi diagram on strands join; the
position of a leg is its strand together with its place in the list of the legs of the strand. -/
def positionChords (T : Jacobi.TangleDiagram κ) : Set (Sym2 (κ × ℕ)) :=
  {c | ∃ (s t : κ) (i j : ℕ) (hi : i < (T.legs s).length) (hj : j < (T.legs t).length),
    T.graph.pair (Sum.inr ((T.legs s)[i])) = Sum.inr ((T.legs t)[j]) ∧ c = s((s, i), (t, j))}

/-- The leg in place `i` on the strand `s` is the end point `(s, i)`. -/
theorem getElem_legs_toTangleDiagram (s : κ) (i : ℕ)
    (hi : i < (D.toTangleDiagram.legs s).length) :
    ((D.toTangleDiagram.legs s)[i]).1 = (s, i) := by
  have key : ∀ (k : ℕ) (f : Fin k → {x : κ × ℕ // x ∈ Raw.points D.chords})
      (_ : ∀ h, (f h).1 = (s, h.val)) (hi : i < ((List.finRange k).map f).length),
      (((List.finRange k).map f)[i]).1 = (s, i) := by
    intro k f hf hi
    rw [List.getElem_map, hf, List.getElem_finRange]
    rfl
  exact key _ _ (fun h => rfl) hi

/-- The chords of a diagram are read off its Jacobi diagram: they are the pairs of positions
joined by an edge. -/
theorem positionChords_toTangleDiagram : positionChords D.toTangleDiagram = ↑D.chords := by
  ext c
  constructor
  · rintro ⟨s, t, i, j, hi, hj, hp, rfl⟩
    have h := (D.pair_toTangleDiagram_iff _ _).mp hp
    rw [D.getElem_legs_toTangleDiagram s i hi, D.getElem_legs_toTangleDiagram t j hj] at h
    exact h
  · intro hc
    induction c using Sym2.ind with
    | _ x y =>
      obtain ⟨s, i⟩ := x
      obtain ⟨t, j⟩ := y
      have hc' : s((s, i), (t, j)) ∈ D.chords := hc
      have hx : (s, i) ∈ Raw.points D.chords :=
        Raw.mem_points.mpr ⟨_, hc', Sym2.mem_mk_left _ _⟩
      have hy : (t, j) ∈ Raw.points D.chords :=
        Raw.mem_points.mpr ⟨_, hc', Sym2.mem_mk_right _ _⟩
      have hi : i < (D.toTangleDiagram.legs s).length := by
        have := D.numLegs_toTangleDiagram s
        unfold Jacobi.TangleDiagram.numLegs at this
        rw [this]
        exact (D.mem_points_iff_lt_card s i).mp hx
      have hj : j < (D.toTangleDiagram.legs t).length := by
        have := D.numLegs_toTangleDiagram t
        unfold Jacobi.TangleDiagram.numLegs at this
        rw [this]
        exact (D.mem_points_iff_lt_card t j).mp hy
      refine ⟨s, t, i, j, hi, hj, (D.pair_toTangleDiagram_iff _ _).mpr ?_, rfl⟩
      rw [D.getElem_legs_toTangleDiagram s i hi, D.getElem_legs_toTangleDiagram t j hj]
      exact hc'

/-- Different chord diagrams have different Jacobi diagrams. -/
theorem toTangleDiagram_injective :
    Function.Injective (toTangleDiagram : Diagram κ → Jacobi.TangleDiagram κ) := by
  intro D E h
  apply ext_chords
  apply Finset.coe_injective
  rw [← positionChords_toTangleDiagram, h, positionChords_toTangleDiagram]

end TangleB

end Diagram

end StrandChord
