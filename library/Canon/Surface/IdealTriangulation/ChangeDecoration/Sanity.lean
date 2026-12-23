/-
Tests for the elementary change of decoration of a decorated ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.ChangeDecoration
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Witnesses.Square

/-!
# Tests for `DecoratedIdealTriangulation.changeDecoration`

* The change keeps the underlying ideal triangulation and the distinguished corners of the
  other triangles; in the triangle `t` the corner `k` is replaced by the corner `k + 1`, which
  is the ideal vertex at which the side leaving the corner `k` in the counterclockwise reading
  of the sides arrives.
* It is not the identity, three changes in the same triangle give back the decoration, two of
  them give the remaining corner `k + 2` (the clockwise neighbour), and changes in different
  triangles commute.
* Any decoration of an ideal triangulation is obtained from any other by elementary changes:
  in each triangle at most two.
* Example: the once-punctured torus glued from two triangles, with distinguished corners
  `(0, 2)`; the change in the first triangle gives `(1, 2)` and in the second `(0, 0)`.
* Orientation: in every picture of the triangle `t` in the plane whose corners `0, 1, 2` follow
  each other counterclockwise, the old distinguished corner, the new one and the remaining one
  follow each other counterclockwise, and the neighbour across the side from the old corner to
  the new one reads this side backwards.  In the unit square cut along its diagonal, a surface
  in the plane, the two triangles are such pictures of themselves.
-/

namespace ChangeDecorationSanity

open Surface Surface.IdealTriangulation DecoratedIdealTriangulation

/-- Twice the signed area of the triangle with the vertices `p`, `q`, `r` in the plane: it is
positive exactly when `p`, `q`, `r` follow each other counterclockwise for the standard
orientation of the plane. -/
def signedArea (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

section General

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [DecidableEq F]

/-- Orientation (counterclockwise). Draw the triangle `t` in the plane, with its corners
`0, 1, 2` at points `P 0, P 1, P 2` that follow each other counterclockwise.  Then the old
distinguished corner, the new distinguished corner and the remaining corner follow each other
counterclockwise: the remaining corner lies to the left of the way from the old corner to the
new one. -/
theorem counterclockwise_changeDecoration (τ : DecoratedIdealTriangulation S F E) (t : F)
    (P : Fin 3 → ℝ × ℝ) (hP : 0 < signedArea (P 0) (P 1) (P 2)) (c : Fin 3)
    (hc : c ≠ τ.corner t) (hc' : c ≠ (τ.changeDecoration t).corner t) :
    0 < signedArea (P (τ.corner t)) (P ((τ.changeDecoration t).corner t)) (P c) := by
  have hnew : (τ.changeDecoration t).corner t = τ.corner t + 1 := Function.update_self ..
  rw [hnew] at hc' ⊢
  generalize τ.corner t = k at hc hc'
  unfold signedArea at hP ⊢
  fin_cases k <;> fin_cases c <;> simp at hc hc' ⊢ <;> linarith

/-- Orientation (the neighbours agree). The side of `t` from the old distinguished corner to
the new one is read by the triangle on its other side in the opposite direction, as it must be
when both triangles are read counterclockwise on an oriented surface: a point at the parameter
`u` of this side of `t` lies at the parameter `1 - u` of the side of the neighbour, also after
the change of decoration. -/
theorem isSidePoint_opposite_changeDecoration (τ : DecoratedIdealTriangulation S F E) (t f : F)
    (l : Fin 3) (hne : (t, τ.corner t) ≠ (f, l)) (hs : τ.side t (τ.corner t) = τ.side f l)
    {u : ℝ} {s : S} (h : τ.IsSidePoint t (τ.corner t) u s) :
    (τ.changeDecoration t).IsSidePoint f l (1 - u) s :=
  IsSidePoint.opposite hne hs h

/-- The elementary change of decoration keeps the underlying ideal triangulation. -/
theorem toIdealTriangulation_changeDecoration (τ : DecoratedIdealTriangulation S F E) (t : F) :
    (τ.changeDecoration t).toIdealTriangulation = τ.toIdealTriangulation :=
  rfl

/-- In the triangle `t` the distinguished corner `k` is replaced by the corner `k + 1`. -/
theorem corner_changeDecoration_self (τ : DecoratedIdealTriangulation S F E) (t : F) :
    (τ.changeDecoration t).corner t = τ.corner t + 1 :=
  Function.update_self ..

/-- The distinguished corners of the triangles other than `t` are kept. -/
theorem corner_changeDecoration_of_ne (τ : DecoratedIdealTriangulation S F E) {t f : F}
    (h : f ≠ t) : (τ.changeDecoration t).corner f = τ.corner f :=
  Function.update_of_ne h ..

/-- The new distinguished corner is the next one counterclockwise.  A point of the side that
leaves the old distinguished corner `k` in the counterclockwise reading of the sides of `t`,
the side `k`, has barycentric coordinates `1 - u` at the old corner and `u` at the new one:
as the parameter `u` of the side grows to `1` the point runs into the new distinguished
corner. -/
theorem coordinate_corner_changeDecoration (τ : DecoratedIdealTriangulation S F E) (t : F)
    (x : idealTriangle) (hx : (x : Fin 3 → ℝ) (τ.corner t + 2) = 0) :
    (x : Fin 3 → ℝ) (τ.corner t) = 1 - (x : Fin 3 → ℝ) ((τ.changeDecoration t).corner t) := by
  rw [corner_changeDecoration_self]
  have hsum : ∑ i, (x : Fin 3 → ℝ) i = 1 := x.2.1.2
  generalize τ.corner t = k at hx
  fin_cases k <;> simp [Fin.sum_univ_three] at hx hsum ⊢ <;> linarith

/-- The elementary change of decoration is not the identity. -/
theorem changeDecoration_ne (τ : DecoratedIdealTriangulation S F E) (t : F) :
    τ.changeDecoration t ≠ τ := by
  intro h
  have h1 := congrArg (fun σ => σ.corner t) h
  simp only [corner_changeDecoration_self] at h1
  generalize τ.corner t = k at h1
  revert k
  decide

/-- Two changes in the same triangle put the distinguished corner at the remaining corner
`k + 2`, the clockwise neighbour of `k`, which is neither `k` nor `k + 1`. -/
theorem corner_changeDecoration_changeDecoration (τ : DecoratedIdealTriangulation S F E)
    (t : F) :
    ((τ.changeDecoration t).changeDecoration t).corner t = τ.corner t + 2 ∧
      τ.corner t + 2 ≠ τ.corner t ∧ τ.corner t + 2 ≠ τ.corner t + 1 := by
  rw [corner_changeDecoration_self, corner_changeDecoration_self]
  generalize τ.corner t = k
  revert k
  decide

/-- Three changes in the same triangle give back the decorated ideal triangulation. -/
theorem changeDecoration_three (τ : DecoratedIdealTriangulation S F E) (t : F) :
    ((τ.changeDecoration t).changeDecoration t).changeDecoration t = τ := by
  have h : (((τ.changeDecoration t).changeDecoration t).changeDecoration t).corner = τ.corner := by
    funext f
    by_cases hf : f = t
    · subst hf
      rw [corner_changeDecoration_self, corner_changeDecoration_self,
        corner_changeDecoration_self]
      generalize τ.corner f = k
      revert k
      decide
    · rw [corner_changeDecoration_of_ne _ hf, corner_changeDecoration_of_ne _ hf,
        corner_changeDecoration_of_ne _ hf]
  cases τ
  simp only [changeDecoration] at h ⊢
  congr 1

/-- Changes of decoration in two triangles commute. -/
theorem changeDecoration_comm (τ : DecoratedIdealTriangulation S F E) (t t' : F) :
    (τ.changeDecoration t).changeDecoration t' = (τ.changeDecoration t').changeDecoration t := by
  have h : ((τ.changeDecoration t).changeDecoration t').corner =
      ((τ.changeDecoration t').changeDecoration t).corner := by
    funext f
    by_cases htt : t = t'
    · subst htt
      rfl
    · by_cases hf : f = t
      · subst hf
        rw [corner_changeDecoration_of_ne _ htt, corner_changeDecoration_self,
          corner_changeDecoration_self, corner_changeDecoration_of_ne _ htt]
      · by_cases hf' : f = t'
        · subst hf'
          rw [corner_changeDecoration_self, corner_changeDecoration_of_ne _ hf,
            corner_changeDecoration_of_ne _ hf, corner_changeDecoration_self]
        · rw [corner_changeDecoration_of_ne _ hf', corner_changeDecoration_of_ne _ hf,
            corner_changeDecoration_of_ne _ hf, corner_changeDecoration_of_ne _ hf']
  cases τ
  simp only [changeDecoration] at h ⊢
  congr 1

/-- In one triangle every corner is reached from the distinguished one by at most two changes:
a decorated ideal triangulation whose distinguished corners agree with those of `τ` outside the
triangle `t`, on the same ideal triangulation, is `τ`, `τ_t` or `(τ_t)_t`. -/
theorem eq_or_eq_changeDecoration (τ τ' : DecoratedIdealTriangulation S F E) (t : F)
    (hT : τ'.toIdealTriangulation = τ.toIdealTriangulation)
    (hc : ∀ f, f ≠ t → τ'.corner f = τ.corner f) :
    τ' = τ ∨ τ' = τ.changeDecoration t ∨ τ' = (τ.changeDecoration t).changeDecoration t := by
  have key : ∀ σ : DecoratedIdealTriangulation S F E,
      σ.toIdealTriangulation = τ.toIdealTriangulation → (∀ f, f ≠ t → σ.corner f = τ.corner f) →
      τ'.corner t = σ.corner t → τ' = σ := by
    intro σ hσ hσc ht
    have h : τ'.corner = σ.corner := by
      funext f
      by_cases hf : f = t
      · subst hf
        exact ht
      · rw [hc f hf, hσc f hf]
    cases τ'
    cases σ
    simp only at h hT hσ
    subst h
    rw [hT, ← hσ]
  have h3 : τ'.corner t = τ.corner t ∨ τ'.corner t = τ.corner t + 1 ∨
      τ'.corner t = τ.corner t + 2 := by
    generalize τ'.corner t = a
    generalize τ.corner t = b
    revert a b
    decide
  rcases h3 with h | h | h
  · exact Or.inl (key τ rfl (fun _ _ => rfl) h)
  · exact Or.inr (Or.inl (key _ rfl (fun f hf => corner_changeDecoration_of_ne _ hf)
      (h.trans (corner_changeDecoration_self τ t).symm)))
  · refine Or.inr (Or.inr (key _ rfl (fun f hf => ?_) ?_))
    · rw [corner_changeDecoration_of_ne _ hf, corner_changeDecoration_of_ne _ hf]
    · rw [h, (corner_changeDecoration_changeDecoration τ t).1]

end General

/-- A surface of the source's kind: on the once-punctured torus glued from two triangles, with
the distinguished corners `(0, 2)`, the change of decoration in the first triangle gives the
corners `(1, 2)` and the change in the second triangle gives `(0, 0)`, on the same ideal
triangulation. -/
theorem exists_puncturedTorus_changeDecoration :
    ∃ τ : DecoratedIdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k)
        (Fin 2) (Fin 3),
      τ.corner = ![0, 2] ∧ (τ.changeDecoration 0).corner = ![1, 2] ∧
        (τ.changeDecoration 1).corner = ![0, 0] ∧
        (τ.changeDecoration 0).toIdealTriangulation = τ.toIdealTriangulation := by
  refine ⟨⟨ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide), ![0, 2]⟩,
    rfl, ?_, ?_, rfl⟩
  · funext f
    fin_cases f <;> rfl
  · funext f
    fin_cases f <;> rfl

/-- A surface in the plane: the unit square without its corners, cut along its diagonal into
two ideal triangles.  Each triangle `t` is the triangle of the plane with its corners `0, 1, 2`
at three points `P 0, P 1, P 2`, and for the orientation of the plane the old distinguished
corner, the new one and the remaining one follow each other counterclockwise, whatever the
decoration. -/
theorem counterclockwise_changeDecoration_square
    (τ : DecoratedIdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval))
      (Fin 2) (Fin 5))
    (hτ : τ.toIdealTriangulation = square) (t : Fin 2) :
    ∃ P : Fin 3 → ℝ × ℝ,
      (∀ x : idealTriangle,
        (((τ.faceMap t x : unitInterval × unitInterval).1 : ℝ),
          ((τ.faceMap t x : unitInterval × unitInterval).2 : ℝ)) =
          ∑ i, (x : Fin 3 → ℝ) i • P i) ∧
      ∀ c, c ≠ τ.corner t → c ≠ (τ.changeDecoration t).corner t →
        0 < signedArea (P (τ.corner t)) (P ((τ.changeDecoration t).corner t)) (P c) := by
  have hcoords := fun x => square_faceMap_coords x
  rw [hτ]
  fin_cases t
  · refine ⟨![(0, 0), (1, 0), (1, 1)], fun x => ?_, fun c hc hc' =>
      counterclockwise_changeDecoration τ 0 _ (by simp [signedArea]) c hc hc'⟩
    obtain ⟨h1, h2, -, -⟩ := hcoords x
    refine Prod.ext ?_ ?_
    · simpa [Fin.sum_univ_three] using h1
    · simpa [Fin.sum_univ_three] using h2
  · refine ⟨![(0, 0), (1, 1), (0, 1)], fun x => ?_, fun c hc hc' =>
      counterclockwise_changeDecoration τ 1 _ (by simp [signedArea]) c hc hc'⟩
    obtain ⟨-, -, h1, h2⟩ := hcoords x
    refine Prod.ext ?_ ?_
    · simpa [Fin.sum_univ_three] using h1
    · simpa [Fin.sum_univ_three] using h2

end ChangeDecorationSanity
