import Canon.Other.Proofs.Lemmas.Skein.Bigon.Charts
import Canon.Other.Proofs.Lemmas.Skein.Bigon.PairTangle

/-!
# Local configurations seen in the column over a window

A window of the strip at heights between `1/4` and `3/4` left of `x = 3/4` misses the bystanders,
so whether local configurations agree with local models is a question about sets of coordinates.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

variable {c m a b d bl bt : ℝ}

/-- The coordinates of a point of the column over a window. -/
def windowPoint (c m a b d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  ((windowCoord c m a b d (planePoint p)).1, (windowCoord c m a b d (planePoint p)).2,
    1 / 2 + 1 / 4 * p 2)

lemma column_windowChart (p : EuclideanSpace ℝ (Fin 3)) :
    column (windowChart c m a b d ∘ planePoint) (1 / 2) (1 / 4) p =
      pointAt (windowPoint c m a b d p) := rfl

lemma halfPlanePoint_val {p : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ p 0) :
    (halfPlanePoint p).1 = planePoint p := by
  simp [halfPlanePoint, planePoint, max_eq_left h]

lemma column_edgeChart {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ halfBox) :
    column (edgeChart m b ∘ halfPlanePoint) (1 / 2) (1 / 4) p =
      pointAt (windowPoint 0 m 0 0 b p) := by
  simp only [column, Function.comp_apply, edgeChart, halfPlanePoint_val h.1]
  rfl

lemma edgeChart_origin : edgeChart m b (halfPlanePoint 0) = stripPoint 0 0 := by
  rw [edgeChart, windowChart, halfPlanePoint_val (by simp)]
  simp [windowCoord, planePoint, wideRamp_zero]

lemma windowPoint_apply (p : EuclideanSpace ℝ (Fin 3)) :
    windowPoint c m a b d p =
      (c + wideRamp (p 0 + a * p 1) / m, b * p 0 + d * p 1, 1 / 2 + 1 / 4 * p 2) := by
  simp [windowPoint, windowCoord, planePoint]

/-- Coordinates in the window of the column. -/
def InWindow (q : ℝ × ℝ × ℝ) : Prop :=
  q.1 ∈ Icc (0 : ℝ) (3 / 4) ∧ q.2.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)

namespace Bystanders

variable {k : ℕ} (K : Bystanders k bl bt)

/-- The coordinates of the bystanders and of further fixed curves. -/
def fixedCoords (O : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  coordSet (fun i : Fin 0 => i.elim0) K.curve ∪ O

/-- The ends of the bystanders and further fixed ends. -/
def fixedEnds (E : Set ((ℝ × ℝ × ℝ) × ℤˣ)) : Set ((ℝ × ℝ × ℝ) × ℤˣ) := endSet K.curve K.ν K.μ ∪ E

variable {π : EuclideanSpace ℝ (Fin 3) → bigon.punctured}
  {box : Set (EuclideanSpace ℝ (Fin 3))} {G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ}
  {O : Set (ℝ × ℝ × ℝ)}

lemma agreesInColumn {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
    (h : IsPairPart bl bt loop arc) {ν μ : Fin m → ℤˣ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {E : Set ((ℝ × ℝ × ℝ) × ℤˣ)}
    (hG : ∀ p ∈ box, column π (1 / 2) (1 / 4) p = pointAt (G p)) (he : ∀ q ∈ e, q.1 ∈ box)
    (ht : coordSet loop arc = O ∪ G '' (S ∩ box))
    (hE : endSet arc ν μ = E ∪ (fun q => (G q.1, q.2)) '' e) :
    AgreesInColumn π box (1 / 2) (1 / 4) (frameAt '' K.fixedCoords O)
      (Prod.map pointAt id '' K.fixedEnds E) S e (K.stated h ν μ) := by
  refine agreesInColumn_of_coordSet (K.isStripTangle_arcs h) hG he ?_ ?_
  · rw [K.coordSet_arcs, ht, fixedCoords, union_comm (O ∪ G '' (S ∩ box)), union_assoc]
  · rw [K.endSet_arcs, hE, fixedEnds,
      union_comm (E ∪ (fun q => (G q.1, q.2)) '' e), union_assoc]

lemma support_stated {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
    (h : IsPairPart bl bt loop arc) (ν μ : Fin m → ℤˣ) :
    (K.stated h ν μ).support = frameAt '' K.fixedCoords (coordSet loop arc) := by
  rw [Bystanders.stated, IsStripTangle.support_stated, K.coordSet_arcs, union_comm]
  rfl

lemma statedEnds_stated {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
    (h : IsPairPart bl bt loop arc) (ν μ : Fin m → ℤˣ) :
    (K.stated h ν μ).statedEnds = Prod.map pointAt id '' K.fixedEnds (endSet arc ν μ) := by
  rw [Bystanders.stated, IsStripTangle.statedEnds_stated, K.endSet_arcs, union_comm]
  rfl

lemma isColumn (hG : ∀ p ∈ box, column π (1 / 2) (1 / 4) p = pointAt (G p))
    (hw : ∀ p ∈ box, InWindow (G p)) (hO : ∀ q ∈ O, q.1 ∈ Icc (0 : ℝ) 1)
    (hd : ∀ p ∈ box, G p ∉ O) :
    IsColumn π box (1 / 2) (1 / 4) (frameAt '' K.fixedCoords O) := by
  refine isColumn_of_coordSet hG (fun p hp => ⟨(hw p hp).1.1, (hw p hp).1.2.trans (by norm_num)⟩)
    (fun q hq => ?_) fun p hp hq => ?_
  · rcases hq with hq | hq
    exacts [(K.mem_coordSet_curve hq).1, hO q hq]
  · rcases hq with hq | hq
    exacts [(K.mem_coordSet_curve hq).2.2 (hw p hp).1.2 (hw p hp).2, hd p hp hq]

lemma isHeightGap {y : ℝ} (hO : ∀ q ∈ O, q.1 ∈ Ioc (0 : ℝ) 1) :
    IsHeightGap (stripPoint 0 y) (1 / 2) (1 / 4) (frameAt '' K.fixedCoords O) := by
  refine isHeightGap_of_coordSet y (fun q hq => ?_) fun q hq e => ?_
  · rcases hq with hq | hq
    exacts [(K.mem_coordSet_curve hq).1, Ioc_subset_Icc_self (hO q hq)]
  · rcases hq with hq | hq
    · exact (K.mem_coordSet_curve hq).2.2 (by rw [e]; norm_num)
    · exact absurd e (hO q hq).1.ne'

end Bystanders

/-- A set is the part of a reference set outside the column and the model inside, if it meets the
column in the model and agrees with the reference set outside. -/
lemma eq_diff_union_image {X Y : Type*} {G : X → Y} {T B : Set Y} {S box : Set X}
    (h₁ : ∀ p ∈ box, G p ∈ T ↔ p ∈ S) (h₂ : ∀ q ∈ T, q ∈ B ∨ q ∈ G '' box)
    (h₃ : ∀ q ∈ B, q ∈ T ∨ q ∈ G '' box) :
    T = B \ G '' box ∪ G '' (S ∩ box) := by
  refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
  · by_cases hb : q ∈ G '' box
    · obtain ⟨p, hp, rfl⟩ := hb
      exact .inr ⟨p, ⟨(h₁ p hp).1 hq, hp⟩, rfl⟩
    · exact .inl ⟨(h₂ q hq).resolve_right hb, hb⟩
  · rintro (⟨hq, hb⟩ | ⟨p, ⟨hs, hp⟩, rfl⟩)
    exacts [(h₃ q hq).resolve_right hb, (h₁ p hp).2 hs]

lemma mem_coordSet_arcs {n : ℕ} {arc : Fin n → StripCurve} {q : ℝ × ℝ × ℝ} :
    q ∈ coordSet (fun i : Fin 0 => i.elim0) arc ↔
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, (arc i).coord t = q := by
  simp [coordSet]

lemma mem_coordSet_loop {arc : Fin 1 → StripCurve} {loop : Fin 1 → StripCurve} {q : ℝ × ℝ × ℝ} :
    q ∈ coordSet loop arc ↔ (∃ s, (loop 0).coord s = q) ∨
      ∃ t ∈ Icc (0 : ℝ) 1, (arc 0).coord t = q := by
  simp [coordSet, Fin.exists_fin_one]

lemma endSet_two {arc : Fin 2 → StripCurve} {ν μ : Fin 2 → ℤˣ} :
    endSet arc ν μ = {((arc 0).coord 0, ν 0), ((arc 0).coord 1, μ 0), ((arc 1).coord 0, ν 1),
      ((arc 1).coord 1, μ 1)} := by
  ext q
  simp only [endSet, mem_range, Prod.exists, Fin.exists_fin_two, Bool.exists_bool, endTime,
    cond_false, cond_true, mem_insert_iff, mem_singleton_iff]
  tauto

lemma endSet_one {arc : Fin 1 → StripCurve} {ν μ : Fin 1 → ℤˣ} :
    endSet arc ν μ = {((arc 0).coord 0, ν 0), ((arc 0).coord 1, μ 0)} := by
  ext q
  simp only [endSet, mem_range, Prod.exists, Fin.exists_fin_one, Bool.exists_bool, endTime,
    cond_false, cond_true, mem_insert_iff, mem_singleton_iff]
  tauto

end Canon.Skein.Bigon

end
