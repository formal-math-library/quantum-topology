/-
Tests for normal surfaces made of flat triangles.
-/
import Canon.Published2.NormalSurface.StraightSurface
import Canon.Published2.NormalSurface.Curve.Sanity
import Canon.NormalSurface.Gluing
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface
open Export.ArcPatternTest (solid links quad octagon complexOf)

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Export.ArcPattern K}
  {E : Type*} [AddCommGroup E] [Module ℝ E] {t F : Finset V} {C : Finset (Finset V × ℤ)}
  {p : Finset V × ℤ → E} {D : Set E}

/-! ### The places of the points -/

/-- On the edge from `0` to `1` the points approach the vertex `1` as their number grows. -/
theorem place_lt (P : Export.ArcPattern (⊤ : PreAbstractSimplicialComplex (Fin 2)))
    (p : Finset (Fin 2) × ℤ → Fin 2 → ℝ) (hp : IsPlacement P (fun a => Pi.single a 1) p) (i j : ℤ)
    (hi : ({0, 1}, i) ∈ P.points) (hj : ({0, 1}, j) ∈ P.points) (hij : i < j) :
    p ({0, 1}, i) 1 < p ({0, 1}, j) 1 := by
  obtain ⟨τ, hτ, hlt⟩ := hp
  rw [(hτ 0 1 i (by decide) hi).2.2, (hτ 0 1 j (by decide) hj).2.2]
  simpa using hlt _ _ _ hi hj hij

/-! ### The discs -/

/-- A curve with three points bounds the flat triangle with these corners. -/
theorem isStraightDisc_triangle {a b c : Finset V × ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsStraightDisc p {a, b, c} D ↔ D = convexHull ℝ {p a, p b, p c} := by
  have h3 : ({a, b, c} : Finset (Finset V × ℤ)).card = 3 :=
    card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  simp [IsStraightDisc, h3, Set.image_insert_eq]

/-- The square between two opposite edges of a tetrahedron is made of two flat triangles in one of
two ways. -/
theorem isStraightDisc_quad {p : Finset (Fin 4) × ℤ → E} {D : Set E} :
    IsStraightDisc p (curve quad {0, 1, 2, 3} ({0, 2}, 0)) D ↔
      D = convexHull ℝ {p ({0, 2}, 0), p ({0, 3}, 0), p ({1, 3}, 0)} ∪
        convexHull ℝ {p ({0, 2}, 0), p ({1, 2}, 0), p ({1, 3}, 0)} ∨
      D = convexHull ℝ {p ({0, 3}, 0), p ({0, 2}, 0), p ({1, 2}, 0)} ∪
        convexHull ℝ {p ({0, 3}, 0), p ({1, 3}, 0), p ({1, 2}, 0)} := by
  rw [curve_quad]
  let C : Finset (Finset (Fin 4) × ℤ) := {({0, 2}, 0), ({0, 3}, 0), ({1, 2}, 0), ({1, 3}, 0)}
  have key : ∀ a b c d : Finset (Fin 4) × ℤ, C.erase a = {b, c, d} →
      p '' (C.erase a : Finset _) = {p b, p c, p d} := fun a b c d h => by
    rw [h]
    simp [Set.image_insert_eq]
  have h02 := key ({0, 2}, 0) ({0, 3}, 0) ({1, 3}, 0) ({1, 2}, 0) (by decide)
  have h13 := key ({1, 3}, 0) ({0, 3}, 0) ({0, 2}, 0) ({1, 2}, 0) (by decide)
  have h03 := key ({0, 3}, 0) ({0, 2}, 0) ({1, 2}, 0) ({1, 3}, 0) (by decide)
  have h12 := key ({1, 2}, 0) ({0, 2}, 0) ({0, 3}, 0) ({1, 3}, 0) (by decide)
  rw [← h02, ← h13, ← h03, ← h12]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, b, hb, d, hd, hbd, rfl⟩)
    · exact absurd h (by decide)
    · simp only [mem_insert, mem_singleton] at hb hd
      rcases hb with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hbd (by decide)
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact Or.inl (Set.union_comm _ _)
        | exact Or.inr (Set.union_comm _ _)
  · rintro (rfl | rfl)
    · exact Or.inr ⟨by decide, ({1, 2}, 0), by simp, ({0, 3}, 0), by simp, by decide, rfl⟩
    · exact Or.inr ⟨by decide, ({1, 3}, 0), by simp, ({0, 2}, 0), by simp, by decide, rfl⟩

/-- When the four corners of the square between two opposite edges are placed in those of the unit
square, the middle of the lower side lies on each of the two discs. -/
theorem mem_of_isStraightDisc_unitSquare {D : Set (ℝ × ℝ)} (h : IsStraightDisc
    (fun x : Finset (Fin 4) × ℤ => (if 3 ∈ x.1 then (1 : ℝ) else 0, if 1 ∈ x.1 then (1 : ℝ) else 0))
    {({0, 2}, 0), ({0, 3}, 0), ({1, 2}, 0), ({1, 3}, 0)} D) : (1 / 2, 0) ∈ D := by
  let C : Finset (Finset (Fin 4) × ℤ) := {({0, 2}, 0), ({0, 3}, 0), ({1, 2}, 0), ({1, 3}, 0)}
  have key {c : Finset (Fin 4) × ℤ} (h2 : ({0, 2}, 0) ∈ C.erase c) (h3 : ({0, 3}, 0) ∈ C.erase c) :
      ((1 / 2, 0) : ℝ × ℝ) ∈ convexHull ℝ ((fun x : Finset (Fin 4) × ℤ =>
        (if 3 ∈ x.1 then (1 : ℝ) else 0, if 1 ∈ x.1 then (1 : ℝ) else 0)) '' C.erase c) := by
    refine segment_subset_convexHull (Set.mem_image_of_mem _ h2) (Set.mem_image_of_mem _ h3)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp
  rcases h with ⟨h, -⟩ | ⟨-, b, hb, d, hd, hbd, rfl⟩
  · exact absurd h (by decide)
  · simp only [mem_insert, mem_singleton] at hb hd
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hbd (by decide)
      | exact .inl (key (by decide) (by decide))
      | exact .inr (key (by decide) (by decide))

/-- The sides of the disc are the straight arcs of the curve. -/
theorem segment_subset {x a b : Finset V × ℤ} (h : IsStraightDisc p (curve P t x) D)
    (ha : a ∈ curve P t x) (hF : F ⊆ t) (hab : IsArc P F a b) : segment ℝ (p a) (p b) ⊆ D := by
  have hb := mem_curve_of_isArc ha hF hab
  have key : ∀ S : Finset (Finset V × ℤ), a ∈ S → b ∈ S →
      segment ℝ (p a) (p b) ⊆ convexHull ℝ (p '' S) := fun S ha hb =>
    segment_subset_convexHull (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
  rcases h with ⟨-, rfl⟩ | ⟨-, c, hc, d, hd, hcd, rfl⟩
  · exact key _ ha hb
  · have hne : ¬ Disjoint a.1 b.1 := fun h => by
      have ha' := isArc_ne hab
      have h1 := card_le_card (union_subset ha'.2.2.1 ha'.2.2.2.2)
      rw [card_union_of_disjoint h, (P.edge_mem a ha'.2.1).2, (P.edge_mem b ha'.2.2.2.1).2,
        hab.1.2.1] at h1
      omega
    by_cases hac : a = c
    · subst hac
      have hda : a ≠ d := fun h => by
        subst h
        exact absurd hcd (by
          rw [disjoint_self, bot_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty, ← card_pos,
            (P.edge_mem a (mem_curve.1 ha).1).2]
          norm_num)
      have hdb : b ≠ d := fun h => hne (h ▸ hcd)
      exact (key _ (mem_erase.2 ⟨hda, ha⟩) (mem_erase.2 ⟨hdb, hb⟩)).trans Set.subset_union_right
    · by_cases hbc : b = c
      · subst hbc
        have hdb : b ≠ d := fun h => by
          subst h
          exact absurd hcd (by
            rw [disjoint_self, bot_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty, ← card_pos,
              (P.edge_mem b (mem_curve.1 hb).1).2]
            norm_num)
        have hda : a ≠ d := fun h => hne (h ▸ hcd.symm)
        exact (key _ (mem_erase.2 ⟨hda, ha⟩) (mem_erase.2 ⟨hdb, hb⟩)).trans Set.subset_union_right
      · exact (key _ (mem_erase.2 ⟨hac, ha⟩) (mem_erase.2 ⟨hbc, hb⟩)).trans Set.subset_union_left

/-- In the standard tetrahedron the flat triangle near the vertex `0` is a normal disc in the sense
of `NormalSurface.IsNormalDisc`. -/
theorem isNormalDisc_of_isStraightDisc {K : PreAbstractSimplicialComplex (Fin 4)}
    {P : Export.ArcPattern K} {p : Finset (Fin 4) × ℤ → Fin 4 → ℝ} {D : Set (Fin 4 → ℝ)}
    (hp : IsPlacement P (fun a => Pi.single a 1) p) {i j k : ℤ} (hi : ({0, 1}, i) ∈ P.points)
    (hj : ({0, 2}, j) ∈ P.points) (hk : ({0, 3}, k) ∈ P.points)
    (hD : IsStraightDisc p {({0, 1}, i), ({0, 2}, j), ({0, 3}, k)} D) :
    _root_.NormalSurface.IsNormalDisc (Subtype.val ⁻¹' D) := by
  obtain ⟨τ, hτ, -⟩ := hp
  obtain ⟨i0, i1, hpi⟩ := hτ 0 1 i (by decide) hi
  obtain ⟨j0, j1, hpj⟩ := hτ 0 2 j (by decide) hj
  obtain ⟨k0, k1, hpk⟩ := hτ 0 3 k (by decide) hk
  have hne : ∀ (e f : Finset (Fin 4)) (m n : ℤ), e ≠ f → (e, m) ≠ (f, n) := fun e f m n h h' =>
    h (congrArg Prod.fst h')
  rw [isStraightDisc_triangle (hne _ _ _ _ (by decide)) (hne _ _ _ _ (by decide))
    (hne _ _ _ _ (by decide)), hpi, hpj, hpk] at hD
  generalize τ ({0, 1}, i) = a at *
  generalize τ ({0, 2}, j) = b at *
  generalize τ ({0, 3}, k) = c at *
  have ha : 0 < (1 - a) / a := div_pos (by linarith) i0
  have hb : 0 < (1 - b) / b := div_pos (by linarith) j0
  have hc : 0 < (1 - c) / c := div_pos (by linarith) k0
  refine ⟨.refl _, ![-1, (1 - a) / a, (1 - b) / b, (1 - c) / c], fun _ _ => Iff.rfl, fun i => ?_,
    ⟨0, by simp⟩, ⟨1, by simpa using ha⟩, Eq.trans ?_ (Set.image_id _).symm⟩
  · fin_cases i
    · simp
    · simpa using ha.ne'
    · simpa using hb.ne'
    · simpa using hc.ne'
  ext ⟨x, hx0, hx1⟩
  simp only [Set.mem_preimage, _root_.NormalSurface.affineValue, hD]
  change _ ↔ ∑ i, ![-1, (1 - a) / a, (1 - b) / b, (1 - c) / c] i * x i = 0
  constructor
  · intro hx
    refine convexHull_min (t := {y : Fin 4 → ℝ |
      ∑ i, ![-1, (1 - a) / a, (1 - b) / b, (1 - c) / c] i * y i = 0}) ?_ ?_ hx
    · rintro y (rfl | rfl | rfl) <;> simp [Fin.sum_univ_four] <;> field_simp <;> ring
    · intro y hy z hz s t _ _ _
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_four] at hy hz ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination s * hy + t * hz
  · intro hx
    simp [Fin.sum_univ_four] at hx hx1
    refine mem_convexHull_of_exists_fintype (ι := Fin 3) ![x 1 / a, x 2 / b, x 3 / c]
      ![(1 - a) • Pi.single 0 1 + a • Pi.single 1 1, (1 - b) • Pi.single 0 1 + b • Pi.single 2 1,
        (1 - c) • Pi.single 0 1 + c • Pi.single 3 1] (fun i => ?_) ?_ (fun i => ?_) ?_
    · fin_cases i
      · exact div_nonneg (hx0 1) i0.le
      · exact div_nonneg (hx0 2) j0.le
      · exact div_nonneg (hx0 3) k0.le
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      field_simp at hx ⊢
      linear_combination hx + a * b * c * hx1
    · fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
      all_goals field_simp at hx ⊢
      linear_combination hx

/-! ### The surfaces -/

/-- The pattern of a surface made of flat triangles and squares is reduced. -/
theorem isReduced_of_isStraightSurface {ν : V → E} {S : Set E} (h : IsStraightSurface P ν S) :
    P.IsReduced := by
  obtain ⟨hP, p, -, D, hD, -⟩ := h
  intro t ht h4 x hx y hy hxt hxy he
  have hc := (hD t ht h4).1 x hx hxt
  have h34 : (curve P t x).card = 3 ∨ (curve P t x).card = 4 := hc.imp And.left And.left
  exact (injOn_curve_iff hP ht h4 hx hxt).2 h34 (mem_coe.2 (mem_curve_self hx hxt))
    (mem_coe.2 (mem_curve.2 ⟨hy, he ▸ hxt, hxy⟩)) he

/-- The octagon bounds no such disc. -/
theorem not_isStraightSurface_octagon {ν : Fin 4 → E} {S : Set E} :
    ¬ IsStraightSurface octagon ν S := fun h =>
  Export.ArcPatternTest.not_isReduced_octagon (isReduced_of_isStraightSurface h)

/-- The midpoint of the edge of a point. -/
noncomputable def midpointPlace (x : Finset (Fin 4) × ℤ) : Fin 4 → ℝ :=
  ∑ a ∈ x.1, (2⁻¹ : ℝ) • Pi.single a 1

/-- The square through the midpoints of four edges of the standard tetrahedron, cut along either of
its diagonals, is a normal surface made of flat triangles. -/
theorem isStraightSurface_quad {S : Set (Fin 4 → ℝ)}
    (hS : IsStraightDisc midpointPlace (curve quad {0, 1, 2, 3} ({0, 2}, 0)) S) :
    IsStraightSurface quad (fun a => Pi.single a 1) S := by
  classical
  set C := curve quad {0, 1, 2, 3} ({0, 2}, 0) with hC
  have hu : ∀ t : Finset (Fin 4), t.card = 4 → t = {0, 1, 2, 3} := by decide
  have hall : ∀ x ∈ quad.points, curve quad {0, 1, 2, 3} x = C := fun x hx =>
    curve_eq_of_mem (by rw [curve_quad]; exact hx)
  have hne : C ≠ ∅ := fun h => by
    rw [hC, curve_quad] at h
    exact absurd h (by decide)
  refine ⟨Export.ArcPatternTest.isNormal_quad, midpointPlace, ⟨fun _ => 2⁻¹, ?_, ?_⟩,
    fun _ C' => if C' = ∅ then ∅ else S, ?_, ?_⟩
  · intro a b i hab _
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [midpointPlace, sum_pair hab.ne]
    norm_num
  · intro e i j hi hj hij
    have h0 : ∀ x ∈ quad.points, x.2 = 0 := by decide +kernel
    exact absurd ((h0 _ hi).trans (h0 _ hj).symm) hij.ne
  · intro t _ h4
    rw [hu t h4]
    refine ⟨fun x hx _ => by simpa only [hall x hx, if_neg hne] using hS, ?_⟩
    have key : ∀ x, curve quad {0, 1, 2, 3} x = ∅ ∨ curve quad {0, 1, 2, 3} x = C := fun x => by
      by_cases hx : x ∈ quad.points
      · exact Or.inr (hall x hx)
      · exact Or.inl (curve_eq_empty hx)
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rcases key x with h | h <;> rcases key y with h' | h' <;>
      simp [Function.onFun, h, h'] at hxy ⊢
  · ext q
    constructor
    · intro hq
      exact ⟨{0, 1, 2, 3}, solid_mem, rfl, ({0, 2}, 0), by decide +kernel, by decide, by
        simpa only [← hC, if_neg hne] using hq⟩
    · rintro ⟨t, -, h4, x, hx, -, hq⟩
      simpa only [hu t h4, hall x hx, if_neg hne] using hq

end Published2.NormalSurfaceTest
