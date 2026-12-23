/-
Diagrams of graphs over a rectangle and the shadows built on them.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.StarCharts
import Mathlib.Analysis.Convex.Segment

/-!
# Diagrams and their shadows

A diagram over the rectangle `[-σ, σ] × [-ρ, ρ]` is a finite set of segments in `ℝ² × ℝ`, high or
low, with heights that do not vanish at their ends, whose projections meet only in common ends;
at an end two or three of them meet inside the rectangle, or one low one on its lower side, and
where the ends of two strands lie over one point the strands are straight and on opposite sides
of the plane.  Its shadow in `ℝ⁴` is the rectangle, the walls between it and the segments and
their collars in the fourth coordinate, up to `1` over the high ones and `1 / 2` over the low.

## Main definitions and results

* `HandleCalculus.Shadow.IsDiagram`: diagrams.
* `HandleCalculus.Shadow.diagramSpace`: their shadows.
* `HandleCalculus.Shadow.IsDiagram.shape`: the shape of a diagram at any of its points.
* `HandleCalculus.Shadow.IsDiagram.eventually_mem_space_iff`: near a point the shadow consists of
  the rectangle and of pieces over stars.
-/

noncomputable section

open Set Function Topology Filter

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}

/-- The segment of an edge of a diagram. -/
def liftedEdge (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) : Set ((ℝ × ℝ) × ℝ) :=
  segment ℝ e.1.1 e.1.2

/-- The level to which the collar over a high or low edge goes. -/
def edgeTop (f : Bool) : ℝ := if f then 1 else 1 / 2

/-- The rectangle of a diagram, in `ℝ⁴`. -/
def plate (σ ρ : ℝ) : Set (Fin 4 → ℝ) :=
  {y | |y 0| ≤ σ ∧ |y 1| ≤ ρ ∧ y 2 = 0 ∧ y 3 = 0}

/-- The shadow on a diagram. -/
def diagramSpace (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) :
    Set (Fin 4 → ℝ) :=
  plate σ ρ ∪ ⋃ e ∈ S, pieceOver (liftedEdge e) (edgeTop e.2)

/-- The directions of the edges of a diagram at a point, with their kinds. -/
def dirsAt (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (p : (ℝ × ℝ) × ℝ) :
    Set (((ℝ × ℝ) × ℝ) × Bool) :=
  {d | ∃ e ∈ S, d.2 = e.2 ∧ p ∈ liftedEdge e ∧ (d.1 = e.1.1 - p ∨ d.1 = e.1.2 - p) ∧ d.1 ≠ 0}

/-- The directions project to different half lines. -/
def NotSameRay (δ δ' : (ℝ × ℝ) × ℝ) : Prop := ∀ t : ℝ, 0 < t → δ'.1 ≠ t • δ.1

/-- The point lies over the interior of the rectangle. -/
def IsInside (σ ρ : ℝ) (q : ℝ × ℝ) : Prop := |q.1| < σ ∧ |q.2| < ρ

/-- The point has one low edge, from the lower side of the rectangle inwards. -/
def IsRimPoint (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
    (p : (ℝ × ℝ) × ℝ) : Prop :=
  |p.1.1| < σ ∧ p.1.2 = -ρ ∧ ∃ δ, dirsAt S p = {(δ, false)} ∧ 0 < δ.1.2

/-- Two edges meet at the point, inside the rectangle. -/
def IsPathPoint (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
    (p : (ℝ × ℝ) × ℝ) : Prop :=
  IsInside σ ρ p.1 ∧ ∃ δ δ' f f', δ ≠ δ' ∧ dirsAt S p = {(δ, f), (δ', f')}

/-- Three high edges meet at the point, inside the rectangle. -/
def IsForkPoint (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
    (p : (ℝ × ℝ) × ℝ) : Prop :=
  IsInside σ ρ p.1 ∧ ∃ δ δ' δ'', dirsAt S p = {(δ, true), (δ', true), (δ'', true)} ∧
    δ ≠ δ' ∧ δ ≠ δ'' ∧ δ' ≠ δ''

/-- The strand through the point is straight in the plane. -/
def IsStraightPoint (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
    (p : (ℝ × ℝ) × ℝ) : Prop :=
  ∃ δ δ' f f', ∃ r : ℝ, 0 < r ∧ δ'.1 = -r • δ.1 ∧ dirsAt S p = {(δ, f), (δ', f')}

/-- A diagram over the rectangle `[-σ, σ] × [-ρ, ρ]`. -/
structure IsDiagram (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) : Prop where
  σ_pos : 0 < σ
  ρ_pos : 0 < ρ
  fst_ne : ∀ e ∈ S, e.1.1.1 ≠ e.1.2.1
  height_ne : ∀ e ∈ S, e.1.1.2 ≠ 0 ∧ e.1.2.2 ≠ 0
  not_both_rim : ∀ e ∈ S, ¬ (e.1.1.1.2 = -ρ ∧ e.1.2.1.2 = -ρ)
  meet : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → segment ℝ e.1.1.1 e.1.2.1 ∩ segment ℝ e'.1.1.1 e'.1.2.1 ⊆
    {e.1.1.1, e.1.2.1} ∩ {e'.1.1.1, e'.1.2.1}
  end_shape : ∀ e ∈ S, ∀ p ∈ ({e.1.1, e.1.2} : Set ((ℝ × ℝ) × ℝ)),
    IsRimPoint σ ρ S p ∨ IsPathPoint σ ρ S p ∨ IsForkPoint σ ρ S p
  double : ∀ e ∈ S, ∀ e' ∈ S, ∀ p ∈ ({e.1.1, e.1.2} : Set ((ℝ × ℝ) × ℝ)),
    ∀ p' ∈ ({e'.1.1, e'.1.2} : Set ((ℝ × ℝ) × ℝ)), p ≠ p' → p.1 = p'.1 →
      p.2 * p'.2 < 0 ∧ IsStraightPoint S p ∧ ∀ e'' ∈ S, ∀ p'' ∈
        ({e''.1.1, e''.1.2} : Set ((ℝ × ℝ) × ℝ)), p''.1 = p.1 → p'' = p ∨ p'' = p'

/-- The points of the segment of an edge, by their parameter. -/
theorem mem_liftedEdge_iff {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} {p : (ℝ × ℝ) × ℝ} :
    p ∈ liftedEdge e ↔ ∃ t ∈ Icc (0 : ℝ) 1, e.1.1 + t • (e.1.2 - e.1.1) = p := by
  rw [liftedEdge, segment_eq_image']
  exact Iff.rfl

/-- The shadow of a diagram, pointwise. -/
theorem mem_diagramSpace_iff {y : Fin 4 → ℝ} :
    y ∈ diagramSpace σ ρ S ↔ y ∈ plate σ ρ ∨ ∃ e ∈ S, y ∈ pieceOver (liftedEdge e) (edgeTop e.2) := by
  simp [diagramSpace]

/-- An edge projects injectively. -/
theorem IsDiagram.eq_of_fst_eq (h : IsDiagram σ ρ S)
    {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} (he : e ∈ S) {p p' : (ℝ × ℝ) × ℝ}
    (hp : p ∈ liftedEdge e) (hp' : p' ∈ liftedEdge e) (hpp : p.1 = p'.1) : p = p' := by
  obtain ⟨t, -, rfl⟩ := mem_liftedEdge_iff.1 hp
  obtain ⟨t', -, rfl⟩ := mem_liftedEdge_iff.1 hp'
  have ht : (t - t') • (e.1.2.1 - e.1.1.1) = 0 := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_right_inj] at hpp
    rw [sub_smul, hpp, sub_self]
  rcases smul_eq_zero.1 ht with h0 | h0
  · rw [sub_eq_zero.1 h0]
  · exact absurd (sub_eq_zero.1 h0).symm (h.fst_ne e he)

/-- The plane segment of an edge is the projection of its segment. -/
theorem mem_planeSegment_iff {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} {q : ℝ × ℝ} :
    q ∈ segment ℝ e.1.1.1 e.1.2.1 ↔ ∃ p ∈ liftedEdge e, p.1 = q := by
  simp only [segment_eq_image', mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, mem_liftedEdge_iff.2 ⟨t, ht, rfl⟩, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_liftedEdge_iff.1 hp
    exact ⟨t, ht, by simp⟩

/-- A point over which two edges pass is an end of each. -/
theorem IsDiagram.mem_ends (h : IsDiagram σ ρ S)
    {e e' : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e')
    {p p' : (ℝ × ℝ) × ℝ} (hp : p ∈ liftedEdge e) (hp' : p' ∈ liftedEdge e') (hpp : p.1 = p'.1) :
    p ∈ ({e.1.1, e.1.2} : Set ((ℝ × ℝ) × ℝ)) := by
  obtain ⟨h1, -⟩ := h.meet e he e' he' hne
    ⟨mem_planeSegment_iff.2 ⟨p, hp, rfl⟩, mem_planeSegment_iff.2 ⟨p', hp', hpp.symm⟩⟩
  rcases h1 with h1 | h1
  · exact Or.inl (h.eq_of_fst_eq he hp (left_mem_segment ℝ _ _) h1)
  · exact Or.inr (h.eq_of_fst_eq he hp (right_mem_segment ℝ _ _) h1)

/-- Directions are not vertical. -/
theorem IsDiagram.dir_ne (h : IsDiagram σ ρ S) {p : (ℝ × ℝ) × ℝ}
    {d : ((ℝ × ℝ) × ℝ) × Bool} (hd : d ∈ dirsAt S p) : d.1.1 ≠ 0 := by
  obtain ⟨e, he, -, hp, hd1, hd0⟩ := hd
  intro h0
  rcases hd1 with hd1 | hd1 <;> rw [hd1] at h0 hd0
  · exact hd0 (sub_eq_zero.2 (h.eq_of_fst_eq he (left_mem_segment ℝ _ _) hp
      (sub_eq_zero.1 (by simpa using h0))))
  · exact hd0 (sub_eq_zero.2 (h.eq_of_fst_eq he (right_mem_segment ℝ _ _) hp
      (sub_eq_zero.1 (by simpa using h0))))

/-- The edges from the points over one point of the plane leave in different directions. -/
theorem IsDiagram.notSameRay (h : IsDiagram σ ρ S) {p p' : (ℝ × ℝ) × ℝ} (hpp : p.1 = p'.1)
    {d d' : ((ℝ × ℝ) × ℝ) × Bool} (hd : d ∈ dirsAt S p) (hd' : d' ∈ dirsAt S p')
    (hne : p ≠ p' ∨ d ≠ d') : NotSameRay d.1 d'.1 := by
  have hd0 := h.dir_ne hd
  obtain ⟨e, he, hf, hp, hd1, -⟩ := hd
  obtain ⟨e', he', hf', hp', hd1', -⟩ := hd'
  intro t ht hray
  by_cases hee : e = e'
  · subst hee
    obtain rfl := h.eq_of_fst_eq he hp hp' hpp
    rcases hne with hne | hne
    · exact hne rfl
    have key : ∀ a b : (ℝ × ℝ) × ℝ, p ∈ segment ℝ a b → a.1 - p.1 ≠ 0 →
        b.1 - p.1 = t • (a.1 - p.1) → False := by
      intro a b hab ha hb
      rw [segment_eq_image'] at hab
      obtain ⟨s, hs, rfl⟩ := hab
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub] at ha hb
      have h2 : (1 - s + t * s) • (b.1 - a.1) = 0 := by
        linear_combination (norm := module) hb
      rcases smul_eq_zero.1 h2 with h3 | h3
      · rcases hs.1.eq_or_lt with rfl | hs0
        · simp at h3
        · nlinarith [mul_pos ht hs0, hs.2]
      · exact ha (by rw [sub_add_cancel_left, h3, smul_zero, neg_zero])
    rcases hd1 with hd1 | hd1 <;> rcases hd1' with hd1' | hd1'
    · exact hne (Prod.ext (hd1.trans hd1'.symm) (hf.trans hf'.symm))
    · exact key e.1.1 e.1.2 hp (by simpa [hd1] using hd0) (by simpa [hd1, hd1'] using hray)
    · exact key e.1.2 e.1.1 (segment_symm ℝ e.1.1 e.1.2 ▸ hp) (by simpa [hd1] using hd0)
        (by simpa [hd1, hd1'] using hray)
    · exact hne (Prod.ext (hd1.trans hd1'.symm) (hf.trans hf'.symm))
  · -- a point near `p.1` in the common direction lies over both edges
    set s := min 1 t with hs
    have hs0 : 0 < s := lt_min one_pos ht
    have mem : ∀ (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) (p : (ℝ × ℝ) × ℝ) (δ : (ℝ × ℝ) × ℝ),
        p ∈ liftedEdge e → (δ = e.1.1 - p ∨ δ = e.1.2 - p) → ∀ u ∈ Icc (0 : ℝ) 1,
          p + u • δ ∈ liftedEdge e := by
      intro e p δ hp hδ u hu
      rw [show p + u • δ = (1 - u) • p + u • (p + δ) by module]
      refine (convex_segment _ _).segment_subset hp ?_ ⟨1 - u, u, by linarith [hu.2], hu.1,
        by ring, rfl⟩
      rcases hδ with rfl | rfl
      · simpa using left_mem_segment ℝ _ _
      · simpa using right_mem_segment ℝ _ _
    have hm := mem e p d.1 hp hd1 s ⟨hs0.le, min_le_left _ _⟩
    have hm' := mem e' p' d'.1 hp' hd1' (s / t) ⟨by positivity,
      (div_le_one ht).2 (min_le_right _ _)⟩
    have hproj : (p + s • d.1).1 = (p' + (s / t) • d'.1).1 := by
      simp [hpp, hray, smul_smul, div_mul_cancel₀ _ ht.ne']
    have h0 : ∀ u : ℝ, 0 < u → (p + u • d.1).1 ≠ p.1 := fun u hu hu' => by
      simp [hu.ne', hd0] at hu'
    have hends := h.mem_ends he he' hee hm hm' hproj
    have hpend := h.mem_ends he he' hee hp hp' hpp
    -- half as far, again
    have hm2 := mem e p d.1 hp hd1 (s / 2) ⟨by positivity,
      by linarith [min_le_left 1 t]⟩
    have hm2' := mem e' p' d'.1 hp' hd1' (s / 2 / t) ⟨by positivity,
      (div_le_one ht).2 (by linarith [min_le_right 1 t])⟩
    have hends2 := h.mem_ends he he' hee hm2 hm2'
      (by simp [hpp, hray, smul_smul, div_mul_cancel₀ _ ht.ne'])
    have hinj : ∀ u v : ℝ, p + u • d.1 = p + v • d.1 → u = v := fun u v huv => by
      have := congrArg Prod.fst huv
      simp only [Prod.fst_add, Prod.smul_fst, add_right_inj] at this
      exact smul_left_injective ℝ hd0 this
    have hne0 : p ≠ p + s • d.1 := fun h' => hs0.ne' (hinj s 0 (by simpa using h'.symm))
    have hne2 : p ≠ p + (s / 2) • d.1 := fun h' =>
      (half_pos hs0).ne' (hinj (s / 2) 0 (by simpa using h'.symm))
    have hne3 : p + s • d.1 ≠ p + (s / 2) • d.1 := fun h' => by linarith [hinj _ _ h']
    simp only [mem_insert_iff, mem_singleton_iff] at hends hpend hends2
    rcases hends with a | a <;> rcases hpend with b | b <;> rcases hends2 with c | c <;>
      first
        | exact hne0 (b.trans a.symm)
        | exact hne2 (b.trans c.symm)
        | exact hne3 (a.trans c.symm)

/-- Every point of a diagram is a rim point, a path point or a fork, a path point if its height
vanishes, and straight if it is no end. -/
theorem IsDiagram.shape (h : IsDiagram σ ρ S) {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool}
    (he : e ∈ S) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ liftedEdge e) :
    (IsRimPoint σ ρ S p ∨ IsPathPoint σ ρ S p ∨ IsForkPoint σ ρ S p) ∧
      (p.2 = 0 → IsPathPoint σ ρ S p ∧ ∃ δ δ' f, ∃ r : ℝ, 0 < r ∧ δ' = -r • δ ∧
        dirsAt S p = {(δ, f), (δ', f)}) := by
  by_cases hend : p ∈ ({e.1.1, e.1.2} : Set ((ℝ × ℝ) × ℝ))
  · refine ⟨h.end_shape e he p hend, fun h0 => ?_⟩
    rcases hend with rfl | rfl
    · exact absurd h0 (h.height_ne e he).1
    · exact absurd h0 (h.height_ne e he).2
  obtain ⟨t, ht, htp⟩ := mem_liftedEdge_iff.1 hp
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hend
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hend.1 (by simpa using htp.symm))
  have ht1 : t < 1 := ht.2.lt_of_ne (by rintro rfl; exact hend.2 (by simpa using htp.symm))
  have hd1 : e.1.2 - p = (1 - t) • (e.1.2 - e.1.1) := by
    rw [← htp]; module
  have hd2 : e.1.1 - p = (-(t / (1 - t))) • (e.1.2 - p) := by
    rw [hd1, smul_smul, neg_mul, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - t ≠ 0), ← htp]
    module
  have hdirs : dirsAt S p = {(e.1.2 - p, e.2), (e.1.1 - p, e.2)} := by
    ext ⟨δ, f⟩
    constructor
    · rintro ⟨e', he', hf, hp', hδ, -⟩
      obtain rfl : e = e' := by
        by_contra hne
        rcases h.mem_ends he he' hne hp hp' rfl with h1 | h1
        · exact hend.1 h1
        · exact hend.2 h1
      rcases hδ with hδ | hδ <;> simp only at hf hδ <;> simp [hf, hδ]
    · rintro (hδ | hδ) <;> cases hδ
      · exact ⟨e, he, rfl, hp, Or.inr rfl, sub_ne_zero.2 (Ne.symm hend.2)⟩
      · exact ⟨e, he, rfl, hp, Or.inl rfl, sub_ne_zero.2 (Ne.symm hend.1)⟩
  have hin : ∀ q ∈ ({e.1.1, e.1.2} : Set ((ℝ × ℝ) × ℝ)), |q.1.1| < σ ∧ |q.1.2| ≤ ρ ∧
      (|q.1.2| < ρ ∨ q.1.2 = -ρ) := fun q hq => by
    rcases h.end_shape e he q hq with ⟨a, b, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
    · exact ⟨a, by simp [b, abs_of_pos h.ρ_pos], Or.inr b⟩
    · exact ⟨a.1, a.2.le, Or.inl a.2⟩
    · exact ⟨a.1, a.2.le, Or.inl a.2⟩
  obtain ⟨a1, a2, a3⟩ := hin e.1.1 (Or.inl rfl)
  obtain ⟨b1, b2, b3⟩ := hin e.1.2 (Or.inr rfl)
  have hq1 : p.1.1 = (1 - t) * e.1.1.1.1 + t * e.1.2.1.1 := by rw [← htp]; simp; ring
  have hq2 : p.1.2 = (1 - t) * e.1.1.1.2 + t * e.1.2.1.2 := by rw [← htp]; simp; ring
  rw [abs_lt] at a1 b1
  rw [abs_le] at a2 b2
  have hins : IsInside σ ρ p.1 := by
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩
    · rw [hq1]; nlinarith
    · rw [hq1]; nlinarith
    · rw [hq2]
      rcases a3 with a3 | a3
      · nlinarith [(abs_lt.1 a3).1, b2.1]
      rcases b3 with b3 | b3
      · nlinarith [(abs_lt.1 b3).1, a2.1]
      · exact absurd ⟨a3, b3⟩ (h.not_both_rim e he)
    · have ha : e.1.1.1.2 < ρ :=
        a3.elim (fun a3 => (abs_lt.1 a3).2) fun a3 => by linarith [h.ρ_pos]
      rw [hq2]
      nlinarith [b2.2]
  have hpath : IsPathPoint σ ρ S p := ⟨hins, _, _, _, _,
    fun h' => h.fst_ne e he (congrArg Prod.fst (sub_left_inj.1 h')).symm, hdirs⟩
  exact ⟨Or.inr (Or.inl hpath), fun _ => ⟨hpath, _, _, _, t / (1 - t),
    div_pos ht0 (by linarith), hd2, hdirs⟩⟩

/-- Near a point of an edge, the edge is the star of its directions there. -/
theorem eventually_mem_liftedEdge_iff {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool}
    (hne : e.1.1.1 ≠ e.1.2.1) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ liftedEdge e) :
    ∀ᶠ q in 𝓝 p.1, ∀ h : ℝ, (q, h) ∈ liftedEdge e ↔
      (q, h) ∈ star p ({e.1.1 - p, e.1.2 - p} \ {0}) := by
  obtain ⟨t, ht, rfl⟩ := mem_liftedEdge_iff.1 hp
  set a := e.1.1
  set d := e.1.2 - e.1.1 with hd
  have hd0 : d.1 ≠ 0 := by simpa [d, sub_eq_zero] using Ne.symm hne
  have ha : a - (a + t • d) = (-t) • d := by module
  have hb : e.1.2 - (a + t • d) = (1 - t) • d := by simp only [a, d]; module
  have hdd : d ≠ 0 := fun h0 => hd0 (by rw [h0]; rfl)
  have hpos : 0 < ‖d.1‖ := norm_pos_iff.2 hd0
  -- how far the parameter may run without leaving the segment
  obtain ⟨μ, hμ, hμ0, hμ1⟩ : ∃ μ, 0 < μ ∧ (t ≠ 0 → μ ≤ t) ∧ (t ≠ 1 → μ ≤ 1 - t) := by
    refine ⟨min (if t = 0 then 1 else t) (if t = 1 then 1 else 1 - t), lt_min ?_ ?_,
      fun h => (min_le_left _ _).trans_eq (if_neg h),
      fun h => (min_le_right _ _).trans_eq (if_neg h)⟩
    · split
      · exact one_pos
      · exact ht.1.lt_of_ne (Ne.symm ‹_›)
    · split
      · exact one_pos
      · linarith [ht.2.lt_of_ne ‹_›]
  filter_upwards [Metric.ball_mem_nhds (a + t • d).1 (mul_pos hμ hpos)] with q hq h
  rw [mem_liftedEdge_iff]
  simp only [star, mem_ofPred_eq, ha, hb]
  rw [Metric.mem_ball, dist_eq_norm] at hq
  constructor
  · rintro ⟨s, hs, he⟩
    rcases le_total t s with hts | hts
    · by_cases ht1 : t = 1
      · subst ht1
        obtain rfl : s = 1 := le_antisymm hs.2 hts
        refine ⟨(-1 : ℝ) • d, ⟨Or.inl rfl, by simpa using hdd⟩, 0, le_rfl, ?_⟩
        rw [← he]; module
      · have h1t : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
        refine ⟨(1 - t) • d, ⟨Or.inr rfl, by simpa using ⟨h1t, hdd⟩⟩, (s - t) / (1 - t),
          div_nonneg (by linarith) (by linarith [ht.2]), ?_⟩
        rw [← he, smul_smul, div_mul_cancel₀ _ h1t]; module
    · by_cases ht0 : t = 0
      · subst ht0
        obtain rfl : s = 0 := le_antisymm hts hs.1
        refine ⟨(1 - 0 : ℝ) • d, ⟨Or.inr rfl, by simpa using hdd⟩, 0, le_rfl, ?_⟩
        rw [← he]; module
      · refine ⟨(-t) • d, ⟨Or.inl rfl, by simpa using ⟨ht0, hdd⟩⟩, (t - s) / t,
          div_nonneg (by linarith) ht.1, ?_⟩
        rw [← he, smul_smul, mul_neg, div_mul_cancel₀ _ ht0]; module
  · rintro ⟨δ, ⟨hδ, hδ0⟩, u, hu, he⟩
    have key : ∀ c : ℝ, δ = c • d → c ≠ 0 → |u * c| < μ := by
      intro c hc hc0
      have h1 : q - (a + t • d).1 = (u * c) • d.1 := by
        rw [show q = ((a + t • d) + u • δ).1 from (congrArg Prod.fst he).symm, hc]
        simp [smul_smul]
      rw [h1, norm_smul, Real.norm_eq_abs] at hq
      exact lt_of_mul_lt_mul_right hq hpos.le
    simp only [mem_insert_iff, mem_singleton_iff] at hδ hδ0
    rcases hδ with hδ | hδ
    · have ht0 : t ≠ 0 := fun h0 => hδ0 (by simp [hδ, h0])
      have := abs_lt.1 (key _ hδ (neg_ne_zero.2 ht0))
      refine ⟨t - u * t, ⟨by nlinarith [hμ0 ht0], by nlinarith [ht.1, ht.2]⟩, ?_⟩
      rw [← he, hδ]; module
    · have ht1 : t ≠ 1 := fun h0 => hδ0 (by simp [hδ, h0])
      have := abs_lt.1 (key _ hδ (sub_ne_zero.2 (Ne.symm ht1)))
      refine ⟨t + u * (1 - t), ⟨by nlinarith [ht.1, ht.2], by nlinarith [hμ1 ht1]⟩, ?_⟩
      rw [← he, hδ]; module

/-- The segments of edges are closed. -/
theorem isClosed_planeSegment (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) :
    IsClosed (segment ℝ e.1.1.1 e.1.2.1) := by
  rw [← convexHull_pair]
  exact ((toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed

/-- Near a point the shadow consists of the rectangle and of the pieces over the stars of the
points of the diagram over its projection. -/
theorem IsDiagram.eventually_mem_space_iff (h : IsDiagram σ ρ S) (x : Fin 4 → ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔ y ∈ plate σ ρ ∨ ∃ p : (ℝ × ℝ) × ℝ,
      p.1 = planePos x ∧ ∃ d ∈ dirsAt S p, y ∈ pieceOver (star p {d.1}) (edgeTop d.2) := by
  have hcont : ContinuousAt planePos x :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).continuousAt
  have key : ∀ e ∈ S, ∀ᶠ y in 𝓝 x, (y ∈ pieceOver (liftedEdge e) (edgeTop e.2) ↔
      ∃ p : (ℝ × ℝ) × ℝ, p.1 = planePos x ∧ p ∈ liftedEdge e ∧
        y ∈ pieceOver (star p ({e.1.1 - p, e.1.2 - p} \ {0})) (edgeTop e.2)) := by
    intro e he
    by_cases hq : planePos x ∈ segment ℝ e.1.1.1 e.1.2.1
    · obtain ⟨p, hp, hpq⟩ := mem_planeSegment_iff.1 hq
      have hev := eventually_mem_liftedEdge_iff (h.fst_ne e he) hp
      rw [hpq] at hev
      filter_upwards [hcont.eventually hev] with y hy
      constructor
      · rintro ⟨r, hr, hy'⟩
        exact ⟨p, hpq, hp, r, (hy r).1 hr, hy'⟩
      · rintro ⟨p', hpq', hp', r, hr, hy'⟩
        obtain rfl := h.eq_of_fst_eq he hp' hp (hpq'.trans hpq.symm)
        exact ⟨r, (hy r).2 hr, hy'⟩
    · filter_upwards [hcont.eventually ((isClosed_planeSegment e).isOpen_compl.mem_nhds hq)]
        with y hy
      constructor
      · rintro ⟨r, hr, -⟩
        exact absurd (mem_planeSegment_iff.2 ⟨_, hr, rfl⟩) hy
      · rintro ⟨p', hpq', hp', -⟩
        exact absurd (mem_planeSegment_iff.2 ⟨p', hp', hpq'⟩) hq
  filter_upwards [(eventually_all_finset S).2 key] with y hy
  rw [mem_diagramSpace_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨e, he, hye⟩
    obtain ⟨p, hpq, hp, r, ⟨δ, hδ, hr⟩, hy'⟩ := (hy e he).1 hye
    refine ⟨p, hpq, (δ, e.2), ⟨e, he, rfl, hp, ?_, hδ.2⟩, r, ⟨δ, rfl, hr⟩, hy'⟩
    simpa using hδ.1
  · rintro ⟨p, hpq, ⟨δ, f⟩, ⟨e, he, hf, hp, hδ, hδ0⟩, r, ⟨δ', hδ', hr⟩, hy'⟩
    simp only at hf hδ hδ' hy'
    obtain rfl : δ' = δ := hδ'
    subst hf
    exact ⟨e, he, (hy e he).2 ⟨p, hpq, hp, r, ⟨δ', ⟨by simpa using hδ, hδ0⟩, hr⟩, hy'⟩⟩

end HandleCalculus.Shadow
