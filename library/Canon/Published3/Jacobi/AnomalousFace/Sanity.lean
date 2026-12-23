/-
Tests for the anomalous face.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Published3.Jacobi.AnomalousFace

/-!
# Tests for `Canon.Published3.Jacobi.AnomalousFace`

* all vertices collide, and the anchor is the first vertex on the knot;
* its open face is the set of the coordinates with distinct vectors in the screen;
* its screens are the configurations on the tangent line that the anomaly integrates over.
-/

noncomputable section

namespace Published3.AnomalousFaceSanity

open Jacobi.Diagram

variable {t s m : ℕ}

/-- The space of the free points. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Value: three points on the knot and one free point collide, the first one on the knot being at
the origin. -/
theorem total_one_three : (KnotFace.total 1 3 (by norm_num)).colliding =
      {Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2} ∧
    (KnotFace.total 1 3 (by norm_num)).anchor = Sum.inr 0 := by
  constructor <;> decide

/-- Property: a face on which all vertices collide and whose anchor is the first vertex on the knot
is this one. -/
theorem eq_total [NeZero s] (F : KnotFace t s) (h : ∀ v, v ∈ F.colliding)
    (ha : F.anchor = Sum.inr 0) (hts : 2 ≤ t + s) : F = KnotFace.total t s hts := by
  obtain ⟨A, _, a, _, _⟩ := F
  obtain rfl : A = Finset.univ := Finset.eq_univ_of_forall h
  obtain rfl : a = Sum.inr 0 := ha
  rfl

/-- Property: the open face consists of the coordinates for which the vectors of all vertices in
the screen are distinct. -/
theorem mem_domain_total [NeZero s] (h : 2 ≤ t + s) {γ : ℝ → Space}
    {c : (Fin s → ℝ) × (Fin t → Space)} : c ∈ (KnotFace.total t s h).domain γ ↔
      Function.Injective ((KnotFace.total t s h).screen γ c) := by
  constructor
  · intro hc v w hvw
    exact hc.2 (Finset.mem_coe.2 (Finset.mem_univ v)) (Finset.mem_coe.2 (Finset.mem_univ w)) hvw
  · exact fun hc => ⟨fun v w _ => Or.inr ⟨Finset.mem_univ v, Finset.mem_univ w⟩, hc.injOn⟩

/-- Property: where the knot has the tangent vector `x` with the spherical coordinates `q`, the
screens with the last point on the knot at `x` are the configurations on the line `ℝ x` over which
the anomaly is an integral. -/
theorem screen_total {γ : ℝ → Space} {u : ℝ} {q : ℝ × ℝ} (hγ : deriv γ u = lineDirection q)
    (v : Fin m → ℝ) (y : Fin t → Space) (h : 2 ≤ t + (m + 2)) :
    (KnotFace.total t (m + 2) h).screen γ (Fin.cons u (Fin.snoc v 1 : Fin (m + 1) → ℝ), y) =
      linePosition (q, v, y) := by
  funext a
  have hmem : ∀ a, a ≠ Sum.inr 0 → a ∈
      (((KnotFace.total t (m + 2) h).colliding : Set (Fin t ⊕ Fin (m + 2))) \
        {(KnotFace.total t (m + 2) h).anchor}) := fun a ha =>
    ⟨Finset.mem_coe.2 (Finset.mem_univ a), ha⟩
  rcases a with a | l
  · exact Set.indicator_of_mem (hmem _ (by simp)) _
  · refine Fin.cases ?_ (fun l => ?_) l
    · refine (Set.indicator_of_notMem (fun h => h.2 rfl) _).trans ?_
      change 0 = (0 : ℝ) • lineDirection q
      rw [zero_smul]
    · refine (Set.indicator_of_mem (hmem _ (by simp)) _).trans ?_
      change (Fin.snoc v 1 : Fin (m + 1) → ℝ) l • deriv γ u = _
      rw [hγ]
      rfl

end Published3.AnomalousFaceSanity

end
