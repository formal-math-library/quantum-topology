/-
Tests for the attaching map of 2-handles and the projection onto the trace.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Published2.HandleTrace.Projection

/-!
# Tests for the projection onto the trace of a framed link

The trace is the adjunction space of the ball and the handles: the projection is a quotient map, it
identifies the points of the attaching regions with their images under the attaching map and nothing
else, and a pair of continuous maps that agree on them factors uniquely through it.  For the tube of
a link the attaching map sends the attaching circles onto the components of the link.
-/

namespace Published2.HandleTrace.ProjectionSanity

open Metric Set Topology
open scoped Manifold ContDiff

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The handles are attached to the boundary of the ball, the `i`-th one to the `i`-th solid
torus. -/
theorem image_attachingMap (i : Fin m) :
    (fun p => (attachingMap t p : EuclideanSpace ℝ (Fin 4))) '' {p | p.1 = i} =
      Subtype.val '' range (t i) := by
  ext x
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨_, mem_range_self _, rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨(i, p), rfl, rfl⟩

/-- For the tube of a link in the 3-sphere the attaching circle `∂D² × {0}` of the `i`-th handle
goes to the `i`-th component of the link, and the circle `∂D² × {1}` to its parallel. -/
theorem attachingMap_tube {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) (i : Fin n)
    (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ((b : ℂ) = 0 → (attachingMap (Kirby.attachingMap T) (i, a, b) : EuclideanSpace ℝ (Fin 4)) =
        L i (Complex.arg a)) ∧
      ((b : ℂ) = 1 → (attachingMap (Kirby.attachingMap T) (i, a, b) : EuclideanSpace ℝ (Fin 4)) =
        T.parallel i 0 (Complex.arg a)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · show ((T i (Complex.arg a, (b : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [h]
    first | rfl | exact congrArg _ (T.core i _)

/-- The projection is a quotient map. -/
theorem isQuotientMap_proj : IsQuotientMap (proj t) := by
  have h : proj t = Quot.mk (Kirby.traceRel t) := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact isQuotientMap_quot_mk

/-- A point of an attaching region becomes the point of the ball to which it is attached. -/
theorem proj_inr_eq_proj_inl (i : Fin m) (a b : closedBall (0 : ℂ) 1)
    (ha : (a : ℂ) ∈ sphere (0 : ℂ) 1) :
    proj t (Sum.inr (i, a, b)) = proj t (Sum.inl (attachingMap t (i, ⟨a, ha⟩, b))) :=
  (Quot.sound ⟨i, ⟨a, ha⟩, b, rfl, rfl⟩ : Quot.mk (Kirby.traceRel t) _ = Quot.mk _ _).symm

/-- A point of a handle becomes a point of the ball only if it lies in the attaching region and is
attached to this point. -/
theorem proj_inr_eq_proj_inl_iff (i : Fin m) (a b : closedBall (0 : ℂ) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    proj t (Sum.inr (i, a, b)) = proj t (Sum.inl x) ↔
      ∃ ha, attachingMap t (i, ⟨a, ha⟩, b) = x := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (Kirby.Trace.ball_eq_handle_iff_exists t).1 h.symm
    exact ⟨mem_sphere_zero_iff_norm.2 h1, Subtype.ext h2.symm⟩
  · rintro ⟨ha, rfl⟩
    exact proj_inr_eq_proj_inl t i a b ha

/-- Different points of the ball stay different, and for disjoint embedded solid tori so do
different points of the handles. -/
theorem injective_proj (ht : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    Function.Injective (fun x => proj t (Sum.inl x)) ∧
      Function.Injective fun q => proj t (Sum.inr q) := by
  refine ⟨Kirby.Trace.ball_injective t, fun p q h => ?_⟩
  obtain ⟨h1, h2⟩ := Kirby.Trace.handle_injective t ht h
  exact Prod.ext h1 h2

/-- **The trace is an adjunction space.**  Two continuous maps, of the ball and of the handles, that
agree along the attaching map are induced by exactly one continuous map of the trace. -/
theorem existsUnique_continuousMap {Z : Type*} [TopologicalSpace Z]
    (f : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Z))
    (g : C(Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, Z))
    (h : ∀ i (a b : closedBall (0 : ℂ) 1) ha,
      f (attachingMap t (i, ⟨a, ha⟩, b)) = g (i, a, b)) :
    ∃! F : C(Kirby.Trace t, Z), ∀ x, F (proj t x) = Sum.elim f g x := by
  have hq := isQuotientMap_proj t
  obtain ⟨F, hF⟩ : ∃ F : Kirby.Trace t → Z, F ∘ proj t = Sum.elim f g := by
    refine ⟨Quot.lift (Sum.elim f g) ?_, funext fun x => by rcases x with x | x <;> rfl⟩
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact h i ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩ b a.2
  have hc : Continuous F := hq.continuous_iff.2 (hF ▸ f.continuous.sumElim g.continuous)
  refine ⟨⟨F, hc⟩, congrFun hF, fun F' h' => ContinuousMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hq.surjective y
  exact (h' x).trans (congrFun hF x).symm

/-- Without handles the projection is a bijection of the ball with the trace. -/
theorem bijective_proj_of_fin_zero
    (t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Bijective fun x => proj t (Sum.inl x) := by
  refine ⟨Kirby.Trace.ball_injective t, fun y => ?_⟩
  obtain ⟨x | ⟨i, -⟩, rfl⟩ := (isQuotientMap_proj t).surjective y
  · exact ⟨x, rfl⟩
  · exact i.elim0

/-- With a handle the projection is not injective. -/
theorem not_injective_proj (i : Fin m) : ¬ Function.Injective (proj t) := fun h => by
  cases h (proj_inr_eq_proj_inl t i ⟨1, by simp⟩ 0 (by simp))

end Published2.HandleTrace.ProjectionSanity
