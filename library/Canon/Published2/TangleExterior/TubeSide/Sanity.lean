/-
Tests for the sides of the tubes around the components of a bottom-top tangle.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Published2.TangleExterior.TubeSide
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for the sides of tubes
-/

namespace Published2.TangleExterior.TubeSideSanity

open FiniteTypeFoundations Metric Set Topology

variable {g f : ℕ} (T : BottomTopTangle g f) (a : ArcIndex g f)

/-- The side of a tube is what the closure of the open tube adds to it. -/
theorem tubeSide_eq : tubeSide T a = closure (T.openTube a) \ T.openTube a := by
  have := T.isTopologicalManifold.t2Space
  have h1 : {p : TubeDomain | ‖(p.2 : ℂ)‖ ≤ 1} ⊆ closure {p | ‖(p.2 : ℂ)‖ < 1} := by
    intro p hp
    have h2 : {p : TubeDomain | ‖(p.2 : ℂ)‖ < 1} = univ ×ˢ (Subtype.val ⁻¹' ball (0 : ℂ) 1) := by
      ext
      simp
    rw [h2, closure_prod_eq, closure_univ]
    refine ⟨trivial, closure_subtype.2 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (ball_subset_closedBall.trans
      (closedBall_subset_closedBall one_le_two)), closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 hp
  have h2 : IsClosed {p : TubeDomain | ‖(p.2 : ℂ)‖ ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : closure (T.openTube a) = T.tube a '' {p | ‖(p.2 : ℂ)‖ ≤ 1} := by
    refine (closure_minimal (image_mono ?_)
      (h2.isCompact.image (T.tube a).continuous).isClosed).antisymm
        ((image_mono h1).trans (image_closure_subset_closure_image (T.tube a).continuous))
    exact fun p (hp : ‖(p.2 : ℂ)‖ < 1) => hp.le
  have h4 : Function.Injective (T.tube a) := fun p q h =>
    congrArg Prod.snd (T.isEmbedding_tube.injective (a₁ := (a, p)) (a₂ := (a, q)) h)
  rw [h3, BottomTopTangle.openTube, ← image_sdiff h4]
  refine congrArg (T.tube a '' ·) (ext fun p => ?_)
  exact ⟨fun h => ⟨h.le, fun h' => h'.ne h⟩, fun h => h.1.antisymm (not_lt.1 h.2)⟩

/-- The side of a tube is an annulus. -/
theorem nonempty_homeomorph_tubeSide : Nonempty (tubeSide T a ≃ₜ unitInterval × Circle) := by
  have := T.isTopologicalManifold.t2Space
  let k (p : unitInterval × Circle) : T.carrier :=
    T.tube a (p.1, ⟨p.2, mem_closedBall_zero_iff.2 (p.2.norm_coe.trans_le one_le_two)⟩)
  have hk : IsClosedEmbedding k := Continuous.isClosedEmbedding (by fun_prop) fun p q h => by
    have h1 := T.isEmbedding_tube.injective (a₁ := (a, _)) (a₂ := (a, _)) h
    simpa [Prod.ext_iff, Subtype.ext_iff, Circle.ext_iff] using h1
  refine ⟨(Homeomorph.setCongr ?_).trans hk.isEmbedding.toHomeomorph.symm⟩
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, hw, rfl⟩
    exact ⟨(t, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, p.2.norm_coe, rfl⟩

/-- The sides of different tubes are disjoint. -/
theorem disjoint_tubeSide {a b : ArcIndex g f} (h : a ≠ b) :
    Disjoint (tubeSide T a) (tubeSide T b) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, hpq⟩
  exact h (congrArg Prod.fst (T.isEmbedding_tube.injective (a₁ := (b, q)) (a₂ := (a, p)) hpq)).symm

/-- The side of a tube lies in the exterior of the tangle. -/
theorem tubeSide_subset_exterior : tubeSide T a ⊆ T.exterior := by
  rintro _ ⟨p, hp, rfl⟩ h
  obtain ⟨b, q, hq, h⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (T.isEmbedding_tube.injective (a₁ := (b, q)) (a₂ := (a, p)) h)
  exact (lt_irrefl (1 : ℝ)) (hp.symm.trans_lt hq)

/-- The side of a tube meets the boundary of the cobordism in the circles around its two ends. -/
theorem tubeSide_inter_manifoldBoundary :
    tubeSide T a ∩ TopManifold.manifoldBoundary 3 T.carrier =
      ⋃ e : Bool, (fun w => T.param (endPoint a e w)) '' sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, w⟩, hw, rfl⟩, hx⟩
    have hw : ‖(w : ℂ)‖ = 1 := hw
    rcases eq_or_ne t 0 with rfl | h0
    · exact mem_iUnion.2 ⟨false, w, mem_sphere_zero_iff_norm.2 hw, (T.tube_zero a w).symm⟩
    rcases eq_or_ne t 1 with rfl | h1
    · exact mem_iUnion.2 ⟨true, w, mem_sphere_zero_iff_norm.2 hw, (T.tube_one a w).symm⟩
    exact (T.tube_notMem a t w h0 h1 hx).elim
  · intro hx
    obtain ⟨e, w, hw, rfl⟩ := mem_iUnion.1 hx
    refine ⟨?_, T.range_param ▸ mem_range_self _⟩
    have hw := mem_sphere_zero_iff_norm.1 hw
    have hw2 : w ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 (hw.trans_le one_le_two)
    cases e
    · exact ⟨(0, ⟨w, hw2⟩), hw, T.tube_zero a _⟩
    · exact ⟨(1, ⟨w, hw2⟩), hw, T.tube_one a _⟩

end Published2.TangleExterior.TubeSideSanity
