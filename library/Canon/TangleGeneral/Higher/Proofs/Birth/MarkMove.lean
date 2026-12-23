import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkValueSet

/-!
# Sources of labels with marks moved straight to smooth ones

The straight paths from the marks of a source of labels to marks given at each parameter change
the values of the source alone and commute with maps of vertices, so graphs with labels from the
moved sources deform graphs with labels from the given source.  With the smooth marks near those at
chosen points inside the allowed marks these paths keep the data in the condition.

## Main definitions

* `TangleGeneral.Higher.lineValues b w`: the values on the way, at the times of the vertices.
* `TangleGeneral.Higher.moveSource b w ρ`: **the sources on the way.**
* `TangleGeneral.Higher.smoothMarkMap`: the smooth marks as continuous maps.

## Main results

* `TangleGeneral.Higher.moveSource_zero`, `moveSource_spatial`: start and naturality.
* `TangleGeneral.Higher.value_moveSource`, `value_moveSource_one`: the values.
* `TangleGeneral.Higher.pathStart_moveSource`: the planes stay.
* `TangleGeneral.Higher.value_moveSource_smoothMark_mem`: **the values stay allowed.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Matrix
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ}

/-- The values on the straight way to marks, at the times given by values at the vertices. -/
def lineValues (b : C(ExtSimplex l, Mark k n)) (w : Fin (l + 1) → ℝ) :
    C(ExtSimplex l × Mark k n, Mark k n) :=
  ⟨fun q ↦ lineMark q.2 (b q.1) (ExtSimplex.stepTime w q.1), continuous_lineMark continuous_snd
    (b.continuous.comp continuous_fst)
      ((isSmooth_stepTime w).continuous.comp continuous_fst)⟩

/-- **A source with its marks moved.** -/
def moveSource (b : C(ExtSimplex l, Mark k n)) (w : Fin (l + 1) → ℝ)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l :=
  changeValues (lineValues b w) ρ

variable (b : C(ExtSimplex l, Mark k n))
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)

/-- At the time zero the source stays. -/
theorem moveSource_zero : moveSource b (fun _ ↦ 0) ρ = ρ :=
  changeValues_of_fixed (fun s v ↦ lineMark_of_nonpos _ _ (by
    simp [ExtSimplex.stepTime, ExtSimplex.affine, Real.smoothTransition.zero_of_nonpos])) ρ

/-- **The value on the way.** -/
theorem value_moveSource (w : Fin (l + 1) → ℝ) (q : points (moveSource b w ρ).M) :
    ((moveSource b w ρ).label q).1.1.2 =
      lineMark (ρ.label q).1.1.2 (b q.1.2) (ExtSimplex.stepTime w q.1.2) :=
  rfl

/-- At the time one the values are the given marks. -/
theorem value_moveSource_one (q : points (moveSource b (fun _ ↦ 1) ρ).M) :
    ((moveSource b (fun _ ↦ 1) ρ).label q).1.1.2 = b q.1.2 :=
  lineMark_of_one_le _ _ (by
    simp [ExtSimplex.stepTime, ExtSimplex.affine, q.1.2.2])

/-- The planes stay. -/
theorem pathStart_moveSource (w : Fin (l + 1) → ℝ) (q : points (moveSource b w ρ).M) :
    pathStart (markProj π (Mark k n)) ((moveSource b w ρ).label q) =
      pathStart (markProj π (Mark k n)) (ρ.label q) :=
  rfl

/-- **The moved sources commute with maps of vertices.** -/
theorem moveSource_spatial (f : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (b' : C(ExtSimplex m, Mark k n)) (hb : ∀ s, b' s = b (ExtSimplex.map f s)) :
    moveSource b' (w ∘ f) (ρ.spatial f) = (moveSource b w ρ).spatial f :=
  changeValues_spatial _ f ρ _ fun s v ↦ by
    show lineMark v (b' s) _ = lineMark v (b (ExtSimplex.map f s)) _
    rw [hb, ExtSimplex.stepTime_map]

section Smooth

variable {S : SSet.{0}}
  (w₀ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, S.obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hw : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L) (s : ExtSimplex L'.unop.len),
    w₀ (S.map f x) s = w₀ x (ExtSimplex.map f.unop.toOrderHom s))
  (P : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, S.obj L → Set (ExtSimplex L.unop.len × Mark k n))
  (hP : ∀ ⦃L⦄ (x : S.obj L), IsOpen (P x))
  (hPmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L) (s : ExtSimplex L'.unop.len)
    (v : Mark k n), (s, v) ∈ P (S.map f x) ↔ (ExtSimplex.map f.unop.toOrderHom s, v) ∈ P x)
  (hmem : ∀ ⦃L⦄ (x : S.obj L) s, (s, w₀ x s) ∈ P x)

/-- The smooth marks as continuous maps. -/
def smoothMarkMap {L : SimplexCategoryᵒᵖ} (x : S.obj L) : C(ExtSimplex L.unop.len, Mark k n) :=
  ⟨smoothMark w₀ hw P hP hPmap hmem x, continuousOn_markOfVector.comp_continuous
    ((markMargins w₀ hw P hP hPmap hmem).isSmooth_choice x).continuous
      (posDef_choice_markMargins w₀ hw P hP hPmap hmem x)⟩

/-- **On the way to the smooth marks the values stay allowed** at points where they start at the
given ones. -/
theorem value_moveSource_smoothMark_mem {L : SimplexCategoryᵒᵖ} (x : S.obj L)
    {K : Fin (k + (n + 1)) → ℕ}
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K
      L.unop.len)
    (w : Fin (L.unop.len + 1) → ℝ) (q : points ρ.M) (hq : (ρ.label q).1.1.2 = w₀ x q.1.2) :
    (q.1.2, ((moveSource (smoothMarkMap w₀ hw P hP hPmap hmem x) w ρ).label q).1.1.2) ∈ P x :=
  show (q.1.2, lineMark _ (smoothMark w₀ hw P hP hPmap hmem x q.1.2) _) ∈ P x from
    hq.symm ▸ lineMark_smoothMark_mem w₀ hw P hP hPmap hmem x q.1.2 _

end Smooth

end TangleGeneral.Higher

end
