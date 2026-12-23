import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryStrip
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.InnermostChain
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced

/-!
# A chain gives an arc parallel to the boundary

When all marked points lie on the boundary, a normal link whose colouring has a strand that turns
along the boundary from one of its ends to the other has an arc parallel to the boundary: the
innermost such strand cuts off a disc with nothing else over it. So its class vanishes in the
reduced algebra.

## Main results

* `Canon.IdealTriangulation.IsNormalWithColour.hasBoundaryParallelArc_of_hasBoundaryChain`
* `Canon.MarkedSurface.toReduced_mk_eq_zero_of_hasBoundaryChain`
-/

noncomputable section

open Set Function Fin.CommRing
open scoped Manifold ContDiff

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A path from a boundary edge to a boundary edge in a set, cut where it passes the edges: its
`j`-th part lies on one of the arcs `u` of the face `f j`. -/
private structure FacePath (T : IdealTriangulation S) (Z : Set S.carrier) {N : Fin T.numFaces → ℕ}
    (u : ∀ f, Fin (N f) → ℝ → EuclideanPlane) (γ : ℝ → S.carrier) (m : ℕ) (t : ℕ → ℝ)
    (f : ℕ → Fin T.numFaces) (w : ℕ → ℝ → EuclideanPlane) : Prop where
  pos : 0 < m
  t_zero : t 0 = 0
  t_end : t m = 1
  t_lt : ∀ j < m, t j < t (j + 1)
  t_mem : ∀ j ≤ m, t j ∈ Icc (0 : ℝ) 1
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  mapsTo : MapsTo γ (Icc 0 1) Z
  ends : γ 0 ∈ S.boundary ∧ γ 1 ∈ S.boundary
  inner : ∀ x ∈ Ioo (0 : ℝ) 1, γ x ∉ S.boundary
  piece : ∀ j < m, IsFaceArc (w j) ∧ (∃ k, w j '' Icc 0 1 = u (f j) k '' Icc 0 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, T.face (f j) (w j x) = γ (t j + x * (t (j + 1) - t j))

variable {Z : Set S.carrier} {N : Fin T.numFaces → ℕ} {u : ∀ f, Fin (N f) → ℝ → EuclideanPlane}
  {γ : ℝ → S.carrier} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → Fin T.numFaces}
  {w : ℕ → ℝ → EuclideanPlane}

private lemma FacePath.reverse (h : FacePath T Z u γ m t f w) :
    FacePath T Z u (fun x => γ (1 - x)) m (fun j => 1 - t (m - j)) (fun j => f (m - 1 - j))
      fun j x => w (m - 1 - j) (1 - x) where
  pos := h.pos
  t_zero := by simp [h.t_end]
  t_end := by simp [h.t_zero]
  t_lt j hj := by
    have := h.t_lt (m - (j + 1)) (by omega)
    rw [show m - (j + 1) + 1 = m - j by omega] at this
    linarith
  t_mem j _ := ⟨by linarith [(h.t_mem (m - j) (by omega)).2],
    by linarith [(h.t_mem (m - j) (by omega)).1]⟩
  continuousOn := h.continuousOn.comp (by fun_prop) fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  injOn x hx y hy e := by
    have := h.injOn ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ e
    linarith
  mapsTo x hx := h.mapsTo ⟨by linarith [hx.2], by linarith [hx.1]⟩
  ends := by simpa using h.ends.symm
  inner x hx := h.inner _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  piece j hj := by
    obtain ⟨hw, ⟨k, hk⟩, he⟩ := h.piece (m - 1 - j) (by omega)
    refine ⟨hw.reverse, ⟨k, ?_⟩, fun x hx => ?_⟩
    · rw [← hk, ← image_image (w (m - 1 - j)) (fun x : ℝ => 1 - x)]
      simp
    · rw [he _ ⟨by linarith [hx.2], by linarith [hx.1]⟩, show m - (j + 1) = m - 1 - j by omega,
        show m - 1 - j + 1 = m - j by omega]
      exact congrArg γ (by ring)

section Step

variable (h : FacePath T Z u γ m t f w) (hu : ∀ g k, IsFaceArc (u g k))
  (hd : ∀ g, Pairwise (Disjoint on fun k => u g k '' Icc 0 1))
  (hcov : ∀ g, stdTriangle ∩ T.face g ⁻¹' Z = ⋃ k, u g k '' Icc 0 1)

include hu hcov in
private lemma mem_iff_end {g : Fin T.numFaces} {x : ℝ} :
    T.face g (rimPeriodic x) ∈ Z ↔
      ∃ k, u g k 0 = rimPeriodic x ∨ u g k 1 = rimPeriodic x := by
  constructor
  · intro hx
    obtain ⟨k, s, hs, e⟩ := mem_iUnion.1 ((hcov g).subset ⟨(rimPeriodic_mem_boundary x).1, hx⟩)
    rcases (hu g k).eq_end_of_rimPeriodic hs e with rfl | rfl
    exacts [⟨k, .inl e⟩, ⟨k, .inr e⟩]
  · rintro ⟨k, e | e⟩ <;> rw [← e] <;>
      exact ((hcov g).superset (mem_iUnion.2 ⟨k, mem_image_of_mem _ (by simp)⟩)).2

include hu hcov in
/-- The point of `Z` on a side nearest its first end. -/
private lemma exists_nearest {g : Fin T.numFaces} {z : ℤ}
    (hne : ∃ x ∈ Ioo (z : ℝ) (z + 1), T.face g (rimPeriodic x) ∈ Z) :
    ∃ b ∈ Ioo (z : ℝ) (z + 1), T.face g (rimPeriodic b) ∈ Z ∧
      ∀ x ∈ Ioo (z : ℝ) b, T.face g (rimPeriodic x) ∉ Z := by
  set X := {x ∈ Ioo (z : ℝ) (z + 1) | T.face g (rimPeriodic x) ∈ Z}
  have hX : X.Finite := by
    refine Finite.of_finite_image ((finite_range fun p : Fin (N g) × Bool =>
      u g p.1 (if p.2 then 1 else 0)).subset ?_) fun s hs r hr e => eq_of_rimPeriodic_eq ?_ e
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, e | e⟩ := (mem_iff_end hu hcov).1 hx.2
      exacts [⟨(k, false), e⟩, ⟨(k, true), e⟩]
    · rw [abs_lt]
      constructor <;> linarith [hs.1.1, hs.1.2, hr.1.1, hr.1.2]
  obtain ⟨b, ⟨hb, hbZ⟩, hmin⟩ := Set.exists_min_image X id hX hne
  exact ⟨b, hb, hbZ, fun x hx hxZ =>
    absurd (hmin x ⟨⟨hx.1, hx.2.trans hb.2⟩, hxZ⟩) (not_le.2 hx.2)⟩

include h hu hd hcov in
/-- Entering a face nearest a vertex, the path leaves it nearest the next vertex. -/
private lemma exists_exit {j : ℕ} (hj : j < m) {A B : ℤ}
    (hAB : B = A ∨ B = A + 1 ∧ ∀ x ∈ Ioo (A : ℝ) B, T.face (f j) (rimPeriodic x) ∉ Z)
    {b : ℝ} (hb : b ∈ Ioo (B : ℝ) (B + 1)) (hw0 : w j 0 = rimPeriodic b)
    (hbn : ∀ x ∈ Ioo (B : ℝ) b, T.face (f j) (rimPeriodic x) ∉ Z)
    (hc : ∃ k, (u (f j) k 0 ∈ stdTriangleSide ((A - 1 : ℤ) : Fin 3) ∧
        u (f j) k 1 ∈ stdTriangleSide (B : Fin 3)) ∨
      (u (f j) k 0 ∈ stdTriangleSide (B : Fin 3) ∧
        u (f j) k 1 ∈ stdTriangleSide ((A - 1 : ℤ) : Fin 3))) :
    ∃ a ∈ Ioo (A - 1 : ℝ) A, w j 1 = rimPeriodic a ∧
      ∀ x ∈ Ioo a b, T.face (f j) (rimPeriodic x) ∉ Z := by
  obtain ⟨hwa, ⟨k, hk⟩, -⟩ := h.piece j hj
  obtain ⟨r, hr, er⟩ : rimPeriodic b ∈ u (f j) k '' Icc 0 1 :=
    hk.subset ⟨0, by simp, hw0⟩
  obtain ⟨k₀, hk₀⟩ := hc
  have hnone : ∀ {x : ℝ}, T.face (f j) (rimPeriodic x) ∉ Z →
      ∀ i, u (f j) i 0 ≠ rimPeriodic x ∧ u (f j) i 1 ≠ rimPeriodic x := fun hx i =>
    ⟨fun e => hx ((mem_iff_end hu hcov).2 ⟨i, .inl e⟩),
      fun e => hx ((mem_iff_end hu hcov).2 ⟨i, .inr e⟩)⟩
  obtain ⟨a, ha, i, hi, hfree⟩ := IsFaceArc.exists_hug (hu (f j)) (hd (f j))
    (hAB.imp id (And.imp id fun h x hx => hnone (h x hx))) hb
    ⟨k, by rcases (hu (f j) k).eq_end_of_rimPeriodic hr er with rfl | rfl <;> simp [er]⟩
    (fun x hx => hnone (hbn x hx)) hk₀
  obtain rfl : i = k := by_contra fun hne => (hd (f j) hne).notMem_of_mem_left
    (show rimPeriodic b ∈ u (f j) i '' Icc 0 1 from hi.elim (fun h => ⟨1, by simp, h.2⟩)
      fun h => ⟨0, by simp, h.1⟩) ⟨r, hr, er⟩
  refine ⟨a, ha, ?_, fun x hx hxZ => ?_⟩
  · obtain ⟨-, l, -, -, hl⟩ := hwa.exists_sides
    obtain ⟨x, -, hx⟩ := exists_rimPeriodic_eq 0 (stdTriangleSide_subset_boundary l hl)
    obtain ⟨s, hs, es⟩ := hk.subset (mem_image_of_mem (w j) (show (1 : ℝ) ∈ Icc 0 1 by simp))
    have hne : u (f j) i s ≠ rimPeriodic b := fun e =>
      one_ne_zero (hwa.injOn (by simp) (by simp) (es.symm.trans (e.trans hw0.symm)))
    rw [← es]
    rcases (hu (f j) i).eq_end_of_rimPeriodic hs (es.trans hx.symm) with rfl | rfl
    · exact hi.elim And.left fun h => absurd h.1 hne
    · exact hi.elim (fun h => absurd h.2 hne) And.right
  · obtain ⟨i, e | e⟩ := (mem_iff_end hu hcov).1 hxZ
    exacts [(hfree x hx i).1 e, (hfree x hx i).2 e]

include h hu hd hcov in
/-- The path goes on into the next face round the vertex. -/
private lemma exists_entry {j : ℕ} (hj : j < m) {A : ℤ} {a : ℝ} (ha : a ∈ Ioo (A - 1 : ℝ) A)
    (hw1 : w j 1 = rimPeriodic a) (hfa : ∀ x ∈ Ioo a (A : ℝ), T.face (f j) (rimPeriodic x) ∉ Z)
    {d : Fin T.numFaces × Fin 3}
    (hnext : T.gluing.NextCorner (f j, ((A - 1 : ℤ) : Fin 3)) d)
    {B : ℤ} (hB : (B : Fin 3) = d.2 + 1) :
    j + 1 < m ∧ f (j + 1) = d.1 ∧ ∃ b ∈ Ioo (B : ℝ) (B + 1), w (j + 1) 0 = rimPeriodic b ∧
      ∀ x ∈ Ioo (B : ℝ) b, T.face (f (j + 1)) (rimPeriodic x) ∉ Z := by
  obtain ⟨hwa, ⟨k, hk⟩, hwe⟩ := h.piece j hj
  have hside : rimPeriodic a ∈ stdTriangleSide ((A - 1 : ℤ) : Fin 3) :=
    rimPeriodic_mem_side_intCast (by push_cast; linarith [ha.1]) (by push_cast; linarith [ha.2])
  have hx : T.face (f j) (rimPeriodic a) = γ (t (j + 1)) := by
    rw [← hw1, hwe 1 (by simp)]
    simp
  have hxe : T.face (f j) (rimPeriodic a) ∈ (T.edge (T.side (f j) ((A - 1 : ℤ) : Fin 3))).inner :=
    (T.face_side _ _).mapsTo hside
  have hlt : j + 1 < m := by
    refine lt_of_le_of_ne hj fun e => ?_
    have hint : (T.edge (T.side (f j) ((A - 1 : ℤ) : Fin 3))).IsInterior :=
      (T.edge _).isInterior_or_isBoundary.resolve_right fun hb =>
        (not_isBoundarySide_of_nextCorner hnext).2 ((T.gluing_isBoundaryEdge_iff _).2 hb)
    have h₁ : γ (t (j + 1)) ∈ S.interior := hx ▸ hint hxe
    rw [show j + 1 = m from e, h.t_end] at h₁
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h₁ h.ends.2
  rw [show T.side (f j) ((A - 1 : ℤ) : Fin 3) = T.side d.1 (d.2 + 1) from hnext.1.symm, ← hB]
    at hxe
  obtain ⟨y, hy, hye⟩ := (T.face_side d.1 _).surjOn hxe
  obtain ⟨x₀, hx₀, rfl⟩ := exists_rimPeriodic_eq_intCast B hy
  obtain ⟨b, hb, hbZ, hbn⟩ := exists_nearest (g := d.1) hu hcov
    ⟨x₀, hx₀, hye ▸ hx ▸ h.mapsTo (h.t_mem _ hlt.le)⟩
  have he : T.face (f j) (rimPeriodic a) = T.face d.1 (rimPeriodic b) :=
    T.face_rim_eq_of_free hnext (A := A) rfl hB ha hb
      (hx ▸ h.mapsTo (h.t_mem _ hlt.le)) hbZ hfa hbn
  obtain ⟨hwa', ⟨k', hk'⟩, hwe'⟩ := h.piece (j + 1) hlt
  obtain ⟨q, -, -, hq, -⟩ := hwa'.exists_sides
  have he' : T.face (f j) (rimPeriodic a) = T.face (f (j + 1)) (w (j + 1) 0) := by
    rw [hx, hwe' 0 (by simp)]
    simp
  rcases T.eq_or_eq_of_face_eq_side hside (rimPeriodic_mem_side_intCast hb.1 hb.2) hq he he'
    with ⟨hf, e⟩ | ⟨hf, e⟩ | ⟨hf, e⟩
  · refine absurd ?_ hnext.2
    exact Prod.ext hf.symm
      (hB ▸ eq_of_mem_stdTriangleSide hside (e ▸ rimPeriodic_mem_side_intCast hb.1 hb.2)).symm
  · -- otherwise it would run back along the same arc
    exfalso
    have hkk : w (j + 1) '' Icc 0 1 = w j '' Icc 0 1 := by
      have h₀ : rimPeriodic a ∈ u (f j) k '' Icc 0 1 := hk.subset ⟨1, by simp, hw1⟩
      revert k' hk'
      rw [← hf]
      intro k' hk'
      obtain rfl : k' = k := by_contra fun hne => (hd (f j) hne).notMem_of_mem_left
        (hk'.subset ⟨0, by simp, e.symm⟩) h₀
      rw [hk', hk]
    obtain ⟨x, hx', hxx⟩ := hkk.subset (mem_image_of_mem (w (j + 1))
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num))
    have ht₀ := h.t_lt j hj
    have ht₁ := h.t_lt (j + 1) hlt
    have hm₀ := h.t_mem j hj.le
    have hm₁ := h.t_mem (j + 1 + 1) hlt
    have e' : t j + x * (t (j + 1) - t j) = t (j + 1) + 1 / 2 * (t (j + 1 + 1) - t (j + 1)) :=
      h.injOn ⟨by nlinarith [hx'.1, hm₀.1], by nlinarith [hx'.2, hm₁.2]⟩
        ⟨by linarith [hm₀.1], by linarith [hm₁.2]⟩
        (by rw [← hwe x hx', ← hwe' _ (by norm_num), hxx, hf])
    nlinarith [hx'.2]
  · exact ⟨hlt, hf.symm, b, hb, e.symm, fun x hx => hf ▸ hbn x hx⟩

include h in
/-- At a boundary side the path ends. -/
private lemma eq_of_boundary {j : ℕ} (hj : j < m) {A : ℤ} {a : ℝ}
    (ha : a ∈ Ioo (A - 1 : ℝ) A) (hw1 : w j 1 = rimPeriodic a)
    (hb : T.gluing.IsBoundarySide (f j, ((A - 1 : ℤ) : Fin 3))) : j + 1 = m := by
  have hm := h.t_mem (j + 1) hj
  by_contra hne
  refine h.inner (t (j + 1)) ⟨(h.t_mem j hj.le).1.trans_lt (h.t_lt j hj),
    (h.t_lt (j + 1) (by omega)).trans_le (h.t_mem _ (by omega)).2⟩ ?_
  have e := (h.piece j hj).2.2 1 (by simp)
  rw [hw1, one_mul, add_sub_cancel] at e
  exact e ▸ (T.gluing_isBoundaryEdge_iff _).1 hb ((T.face_side _ _).mapsTo
    (rimPeriodic_mem_side_intCast (by push_cast; linarith [ha.1]) (by push_cast; linarith [ha.2])))

end Step

/-- A side without arcs at both of its corners meets nothing. -/
private lemma notMem_of_cornerArcCount (hu : ∀ g k, IsFaceArc (u g k))
    (hcov : ∀ g, stdTriangle ∩ T.face g ⁻¹' Z = ⋃ k, u g k '' Icc 0 1)
    {c : Fin T.numFaces × Fin 3 → ℕ}
    (hcount : ∀ g n, c (g, n) = cornerArcCount (u g) n) :
    ∀ (g : Fin T.numFaces) (z : ℤ), c (g, (z : Fin 3)) = 0 → c (g, (z : Fin 3) + 2) = 0 →
      ∀ x ∈ Ioo (z : ℝ) (z + 1), T.face g (rimPeriodic x) ∉ Z := by
  intro g z h₁ h₂ x hx hxZ
  obtain ⟨i, hi⟩ := (mem_iff_end hu hcov).1 hxZ
  have hs := rimPeriodic_mem_side_intCast hx.1 hx.2
  obtain ⟨p, q, hpq, hp0, hq1⟩ := (hu g i).exists_sides
  have key : ∀ p q n : Fin 3, p ≠ q → p = n → q = n + 1 ∨ q + 1 = n := by decide
  rw [hcount, cornerArcCount, ncard_eq_zero] at h₁ h₂
  have e₂ : (z : Fin 3) + 2 + 1 = z := (show ∀ n : Fin 3, n + 2 + 1 = n by decide) _
  rcases hi with hi | hi
  · have hpz : p = z := eq_of_mem_stdTriangleSide hp0 (hi ▸ hs)
    rcases key p q _ hpq hpz with e | e
    · exact eq_empty_iff_forall_notMem.1 h₁ i (.inl ⟨hpz ▸ hp0, e ▸ hq1⟩)
    · exact eq_empty_iff_forall_notMem.1 h₂ i (.inr ⟨e₂.symm ▸ hpz ▸ hp0,
        (show q = (z : Fin 3) + 2 by rw [← e, add_assoc]; simp [show (1 : Fin 3) + 2 = 0 from rfl])
          ▸ hq1⟩)
  · have hqz : q = z := eq_of_mem_stdTriangleSide hq1 (hi ▸ hs)
    rcases key q p _ hpq.symm hqz with e | e
    · exact eq_empty_iff_forall_notMem.1 h₁ i (.inr ⟨e ▸ hp0, hqz ▸ hq1⟩)
    · exact eq_empty_iff_forall_notMem.1 h₂ i (.inl ⟨(show p = (z : Fin 3) + 2 by
        rw [← e, add_assoc]; simp [show (1 : Fin 3) + 2 = 0 from rfl]) ▸ hp0,
        e₂.symm ▸ hqz ▸ hq1⟩)

/-- An arc of a normal diagram that has an end at a given point, read as a path from it. -/
private lemma exists_facePath {α : StatedTangle S.punctured} {c : Fin T.numFaces × Fin 3 → ℕ}
    (hn : T.IsNormalWithColour α.toTangle c) (hu : ∀ g k, IsFaceArc (u g k))
    (hd : ∀ g, Pairwise (Disjoint on fun k => u g k '' Icc 0 1))
    (hcov : ∀ g, stdTriangle ∩ T.face g ⁻¹' α.toTangle.surfaceShadow = ⋃ k, u g k '' Icc 0 1)
    {P : S.carrier} (hPZ : P ∈ α.toTangle.surfaceShadow) (hP : P ∈ S.boundary) :
    ∃ i γ m t f w, FacePath T α.toTangle.surfaceShadow u γ m t f w ∧ γ 0 = P ∧
      γ '' Icc 0 1 = α.toTangle.arcShadow i '' Icc 0 1 := by
  obtain ⟨i, hi⟩ : ∃ i, α.toTangle.arcShadow i 0 = P ∨
      α.toTangle.arcShadow i 1 = P := by
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hPZ
    have hbd : (𝓡∂ 2).IsBoundaryPoint q.proj.1 :=
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (show (q.proj.1 : S.carrier) ∈ S.boundary by
        rw [show (q.proj.1 : S.carrier) = _ from e]; exact hP)
    rcases hq with hq | hq
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
      exact absurd hbd (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (α.isTangleBand.loop_interior j s))
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      exacts [⟨i, .inl e⟩, ⟨i, .inr e⟩, absurd hbd
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.arc_interior i s h))]
  refine ⟨i, ?_⟩
  obtain ⟨m, t, f, w, hm, ht0, htm, hts, htI, hw⟩ := hn.exists_arcPartition hu hd hcov i
  have hbd : ∀ b, α.toTangle.arcShadow i (endTime b) ∈ S.boundary := fun b =>
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary i b)
  have hpath : FacePath T α.toTangle.surfaceShadow u (α.toTangle.arcShadow i) m t f w := {
    pos := hm, t_zero := ht0, t_end := htm, t_lt := hts, t_mem := htI
    continuousOn := α.toTangle.continuousOn_arcShadow i
    injOn := fun s hs s' hs' e =>
      (hn.isEmbeddedDiagram.2.2.2.2 i i s hs s' hs' (Subtype.ext e)).2
    mapsTo := fun s hs => α.toTangle.arcShadow_mem i hs
    ends := ⟨hbd false, hbd true⟩
    inner := fun s hs hb' => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (α.isTangleBand.arc_interior i s hs) ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hb')
    piece := hw }
  rcases hi with hi | hi
  · exact ⟨_, m, t, f, w, hpath, hi, rfl⟩
  · refine ⟨_, _, _, _, _, hpath.reverse, by simpa using hi, ?_⟩
    rw [← image_image (α.toTangle.arcShadow i) (fun x : ℝ => 1 - x)]
    simp

namespace IdealTriangulation.IsNormalWithColour

variable {α : StatedTangle S.punctured} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- **A chain in the colour of a normal link gives an arc parallel to the boundary.** -/
theorem hasBoundaryParallelArc_of_hasBoundaryChain (hn : T.IsNormalWithColour α.toTangle c)
    (hb : S.BoundaryMarked) (hp : α.toTangle.IsPositivelyOrdered)
    (hc : T.gluing.HasBoundaryChain c) : S.HasBoundaryParallelArc α := by
  classical
  choose N u hu hd hcov hcount using hn.exists_faceArcs
  set Z := α.toTangle.surfaceShadow
  obtain ⟨r, L, k, hr, hcr, hrk, hkL, hckL, hk, -⟩ := hc.exists_innermost
  -- an arc counted at a corner
  have harc : ∀ (g : Fin T.numFaces) (n n' : Fin 3), n + 1 = n' → 0 < c (g, n) →
      ∃ i, (u g i 0 ∈ stdTriangleSide n ∧ u g i 1 ∈ stdTriangleSide n') ∨
        (u g i 0 ∈ stdTriangleSide n' ∧ u g i 1 ∈ stdTriangleSide n) := by
    rintro g n _ rfl h
    rw [hcount, cornerArcCount] at h
    exact nonempty_of_ncard_ne_zero h.ne'
  have hside := notMem_of_cornerArcCount hu hcov hcount
  -- the start
  set B₀ : ℤ := ((r.2 : ℕ) : ℤ) + 1
  have hB₀ : (B₀ : Fin 3) = r.2 + 1 := by simp [B₀]
  obtain ⟨b₀, hb₀, hb₀Z, hb₀n⟩ : ∃ b ∈ Ioo (B₀ : ℝ) (B₀ + 1), T.face r.1 (rimPeriodic b) ∈ Z ∧
      ∀ x ∈ Ioo (B₀ : ℝ) b, T.face r.1 (rimPeriodic x) ∉ Z := by
    refine exists_nearest hu hcov ?_
    obtain ⟨i, h | h⟩ := harc r.1 r.2 _ rfl hcr
    · obtain ⟨x, hx, e⟩ := exists_rimPeriodic_eq_intCast B₀ (hB₀ ▸ h.2)
      exact ⟨x, hx, (mem_iff_end hu hcov).2 ⟨i, .inr e.symm⟩⟩
    · obtain ⟨x, hx, e⟩ := exists_rimPeriodic_eq_intCast B₀ (hB₀ ▸ h.1)
      exact ⟨x, hx, (mem_iff_end hu hcov).2 ⟨i, .inl e.symm⟩⟩
  have hbside : rimPeriodic b₀ ∈ stdTriangleSide (r.2 + 1) :=
    hB₀ ▸ rimPeriodic_mem_side_intCast hb₀.1 hb₀.2
  have hP : T.face r.1 (rimPeriodic b₀) ∈ S.boundary :=
    (T.gluing_isBoundaryEdge_iff _).1 hr ((T.face_side r.1 _).mapsTo hbside)
  obtain ⟨i, γ, m, t, f, w, hpath, hγ0, hγimg⟩ := exists_facePath hn hu hd hcov hb₀Z hP
  -- the corners of the strand
  set K : ℕ → Fin T.numFaces × Fin 3 := fun j => if j = 0 then r else k (j - 1)
  set B : ℕ → ℤ := fun j => ((K j).2 : ℕ) + 1
  set pass : ℕ → Prop := fun j => (0 < j ∧ j ≤ L) ∧ T.gluing.IsBoundarySide (K j)
  set A : ℕ → ℤ := fun j => if pass j then B j - 1 else B j
  have hB : ∀ j, (B j : Fin 3) = (K j).2 + 1 := fun j => by simp [B]
  have hB' : ∀ j, ((B j - 1 : ℤ) : Fin 3) = (K j).2 := fun j => by simp [B]
  have hkK : ∀ j, K (j + 1) = k j := fun j => by simp [K]
  have hpass : ∀ j, pass j → B j = A j + 1 ∧ (A j : Fin 3) = (K j).2 ∧
      c (K j) = 0 ∧ c ((K j).1, (K j).2 + 2) = 0 ∧ 0 < c ((K j).1, (K j).2 + 1) := by
    intro j hj
    obtain ⟨⟨hj0, hjL⟩, hb'⟩ := id hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hkK] at hb'
    obtain ⟨⟨-, hcar, -⟩, hprev⟩ := hk i (by omega)
    refine ⟨by simp [A, hj], by simp [A, hj, hB'], ?_, ?_, ?_⟩ <;> rw [hkK]
    exacts [(hcar hb').1, hprev hb', (hcar hb').2]
  have hturn : ∀ j ≤ L + 1, ¬pass j → B j = A j ∧ 0 < c (K j) := by
    intro j hj hnp
    refine ⟨by simp [A, hnp], ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [K] using hcr
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hkK]
    rcases hj.eq_or_lt with e | hlt
    · rw [show i = L by omega]
      exact hckL
    · exact (hk i (by omega)).1.2.2 fun hb' => hnp ⟨⟨by omega, by omega⟩, hkK i ▸ hb'⟩
  have hnext : ∀ j ≤ L, T.gluing.NextCorner ((K j).1, ((A j - 1 : ℤ) : Fin 3)) (K (j + 1)) := by
    intro j hj
    by_cases hp' : pass j
    · obtain ⟨hBA, hA, -⟩ := hpass j hp'
      obtain ⟨⟨hj0, -⟩, hb'⟩ := hp'
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [show ((A (i + 1) - 1 : ℤ) : Fin 3) = (K (i + 1)).2 + 2 by
        push_cast; rw [hA]; generalize (K (i + 1)).2 = n; revert n; decide]
      rw [hkK] at hb' ⊢
      rw [hkK]
      rcases (hk i (by omega)).1.1.2 with h | h
      exacts [h.2, absurd hb' (not_isBoundarySide_of_nextCorner h).2]
    · obtain ⟨hAB, -⟩ := hturn j (by omega) hp'
      rw [← hAB, hB', hkK]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa [K] using hrk
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hkK]
      rcases (hk i (by omega)).1.1.2 with h | h
      exacts [absurd ⟨⟨by omega, hj⟩, hkK i ▸ h.1⟩ hp', h]
  -- the path follows the strand
  have hexit : ∀ j < m, j ≤ L + 1 → f j = (K j).1 → ∀ b ∈ Ioo (B j : ℝ) (B j + 1),
      w j 0 = rimPeriodic b → (∀ x ∈ Ioo (B j : ℝ) b, T.face (f j) (rimPeriodic x) ∉ Z) →
      ∃ a ∈ Ioo (A j - 1 : ℝ) (A j), w j 1 = rimPeriodic a ∧
        ∀ x ∈ Ioo a b, T.face (f j) (rimPeriodic x) ∉ Z := by
    intro j hjm hjL hf b hb' hw0 hbn
    refine exists_exit hpath hu hd hcov hjm ?_ hb' hw0 hbn ?_
    · by_cases hp' : pass j
      · obtain ⟨hBA, hA, h1, h2, -⟩ := hpass j hp'
        refine .inr ⟨hBA, fun x hx => hside _ _ ?_ ?_ x ⟨hx.1, by
          have := hx.2; rw [hBA] at this; push_cast at this; exact this⟩⟩
        · rw [hA, hf]; exact h1
        · rw [hA, hf]; exact h2
      · exact .inl (hturn j hjL hp').1
    · by_cases hp' : pass j
      · obtain ⟨hBA, hA, -, -, h3⟩ := hpass j hp'
        rw [show ((A j - 1 : ℤ) : Fin 3) = (K j).2 + 2 by
          push_cast; rw [hA]; generalize (K j).2 = n; revert n; decide, hB, hf]
        obtain ⟨i, hi⟩ := harc (K j).1 ((K j).2 + 1) ((K j).2 + 2) (by rw [add_assoc]; rfl) h3
        exact ⟨i, hi.symm⟩
      · obtain ⟨hAB, hcK⟩ := hturn j hjL hp'
        rw [← hAB, hB', hB, hf]
        exact harc _ _ _ rfl hcK
  have harrive : ∀ j ≤ L + 1, j < m ∧ f j = (K j).1 ∧ ∃ b ∈ Ioo (B j : ℝ) (B j + 1),
      w j 0 = rimPeriodic b ∧ ∀ x ∈ Ioo (B j : ℝ) b, T.face (f j) (rimPeriodic x) ∉ Z := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨hwa, -, hwe⟩ := hpath.piece 0 hpath.pos
      obtain ⟨q, -, -, hq, -⟩ := hwa.exists_sides
      have e : T.face r.1 (rimPeriodic b₀) = T.face (f 0) (w 0 0) := by
        rw [hwe 0 (by simp), zero_mul, add_zero, hpath.t_zero, hγ0]
      obtain ⟨hf, e'⟩ := T.eq_of_face_eq_boundarySide hr hbside hq e
      exact ⟨hpath.pos, by simpa [K] using hf.symm, b₀, by simpa [B, B₀, K] using hb₀, e'.symm,
        by simpa [B, B₀, K, ← hf] using hb₀n⟩
    | succ j ih =>
      obtain ⟨hjm, hf, b, hb', hw0, hbn⟩ := ih (by omega)
      obtain ⟨a, ha, hw1, hfree⟩ := hexit j hjm (by omega) hf b hb' hw0 hbn
      have hle : (A j : ℝ) ≤ B j := by
        simp only [A]
        split_ifs <;> push_cast <;> linarith
      obtain ⟨h1, h2, h3⟩ := exists_entry hpath hu hd hcov hjm ha hw1
        (fun x hx => hfree x ⟨hx.1, by linarith [hx.2, hb'.1]⟩)
        (hf ▸ hnext j (by omega)) (hB (j + 1))
      exact ⟨h1, h2, h3⟩
  -- it ends with it
  obtain ⟨hLm, hfL, bL, hbL, hwL, hbnL⟩ := harrive (L + 1) le_rfl
  obtain ⟨aL, haL, hwL1, -⟩ := hexit (L + 1) hLm le_rfl hfL bL hbL hwL hbnL
  have hnp : ¬pass (L + 1) := fun h => by have := h.1.2; omega
  have hlast : T.gluing.IsBoundarySide (f (L + 1), ((A (L + 1) - 1 : ℤ) : Fin 3)) := by
    rw [← (hturn (L + 1) le_rfl hnp).1, hB', hfL, hkK]
    exact hkL
  obtain rfl : L + 1 + 1 = m := eq_of_boundary hpath hLm haL hwL1 hlast
  choose hjm hfK b hb' hw0 hbn using fun j (hj : j < L + 1 + 1) => harrive j (Nat.le_of_lt_succ hj)
  choose a ha hw1 hfree using fun j (hj : j < L + 1 + 1) =>
    hexit j hj (Nat.le_of_lt_succ hj) (hfK j hj) (b j hj) (hb' j hj) (hw0 j hj) (hbn j hj)
  have hstrip : T.BoundaryStrip Z γ (L + 1 + 1) t f w
      (fun j => if hj : j < L + 1 + 1 then a j hj else 0)
      (fun j => if hj : j < L + 1 + 1 then b j hj else 0) A B := by
    have hfst : ∀ j, (hj : j < L + 1 + 1) → (f j, ((B j - 1 : ℤ) : Fin 3)) = K j :=
      fun j hj => Prod.ext (hfK j hj) (hB' j)
    constructor
    case pos => exact hpath.pos
    case t_zero => exact hpath.t_zero
    case t_end => exact hpath.t_end
    case t_lt => exact hpath.t_lt
    case continuousOn => exact hpath.continuousOn
    case injOn => exact hpath.injOn
    case mapsTo => exact hpath.mapsTo
    case isFaceArc => exact fun j hj => (hpath.piece j hj).1
    case face_eq => exact fun j hj => (hpath.piece j hj).2.2
    case a_mem => exact fun j hj => by rw [dif_pos hj]; exact ha j hj
    case b_mem => exact fun j hj => by rw [dif_pos hj]; exact hb' j hj
    case turn_or_pass =>
      intro j hj
      by_cases hp' : pass j
      · refine .inr ⟨(hpass j hp').1, ?_⟩
        rw [(hpass j hp').2.1, hfK j hj]
        exact hp'.2
      · exact .inl (hturn j (Nat.le_of_lt_succ hj) hp').1
    case w_zero => exact fun j hj => by rw [dif_pos hj]; exact hw0 j hj
    case w_one => exact fun j hj => by rw [dif_pos hj]; exact hw1 j hj
    case free => exact fun j hj => by rw [dif_pos hj, dif_pos hj]; exact hfree j hj
    case others =>
      intro j hj y hy hyZ
      obtain ⟨k', hk'⟩ := (hpath.piece j hj).2.1
      obtain ⟨l, hl⟩ := mem_iUnion.1 ((hcov (f j)).subset ⟨hy, hyZ⟩)
      rcases eq_or_ne l k' with rfl | hne
      · exact .inl (hk' ▸ hl)
      · exact .inr ⟨u (f j) l, hu _ l, hl, hk' ▸ hd _ hne.symm, fun s hs =>
          ((hcov (f j)).superset (mem_iUnion.2 ⟨l, mem_image_of_mem _ hs⟩)).2⟩
    case start =>
      have hnp0 : ¬pass 0 := fun h => absurd h.1.1 (lt_irrefl 0)
      refine ⟨(hturn 0 (by omega) hnp0).1, ?_⟩
      rw [hB, hfK 0 (by omega)]
      simpa [K, nextSide] using hr
    case last =>
      intro j hj
      obtain rfl : j = L + 1 := by omega
      exact hlast
    case next =>
      intro j hj
      rw [hfst (j + 1) hj, hfK j (by omega)]
      exact hnext j (by omega)
  obtain ⟨g, hg, hup, hlow, hrange⟩ := hstrip.exists_disc hb
  rw [hγimg] at hup hrange
  refine ⟨α.toTangle, i, g, .refl _, hp, hg, hup.symm, hlow, fun x hx _ => hb hx,
    fun s hs s' hs' e => (hn.isEmbeddedDiagram.2.2.2.2 i i s hs s' hs' (Subtype.ext e)).2,
    hn.isEmbeddedDiagram.2.1 i, fun q hq hqg => ?_⟩
  obtain ⟨s, hs, e⟩ := hrange ⟨hqg, mem_image_of_mem _ hq⟩
  exact ⟨s, hs, hn.isEmbeddedDiagram.injOn_fst
    ⟨α.toTangle.arc i s, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩), rfl⟩ hq (Subtype.ext e)⟩

end IdealTriangulation.IsNormalWithColour

/-- A normal link whose colouring has a chain is zero in the reduced algebra. -/
theorem MarkedSurface.toReduced_mk_eq_zero_of_hasBoundaryChain {R : Type*} [CommRing R] {A : Rˣ}
    {α : StatedTangle S.punctured} (h : S.IsLink α) {c : Fin T.numFaces × Fin 3 → ℕ}
    (hn : T.IsNormalWithColour α.toTangle c) (hb : S.BoundaryMarked)
    (hp : α.toTangle.IsPositivelyOrdered) (hc : T.gluing.HasBoundaryChain c) :
    S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α h) = 0 :=
  (RingQuot.mkAlgHom_rel R (s := S.reducedRelation R A)
    ⟨α, h, hn.hasBoundaryParallelArc_of_hasBoundaryChain hb hp hc, rfl, rfl⟩).trans (map_zero _)

end Canon

end
