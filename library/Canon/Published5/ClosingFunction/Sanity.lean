/-
Tests for the functions that close up a handlebody.
-/
import Canon.Models.Published5.ClosingFunction.CircleSphere
import Canon.Models.Published5.ClosingFunction.HandleOrder
import Canon.Models.Published5.ClosingFunction.ProjectivePlane
import Canon.Models.Published5.ClosingFunction.Properties
import Canon.Models.Published5.ClosingFunction.Sphere

/-!
# Tests for closing functions

* Examples: the four-sphere closes up the open ball, the complex projective plane the handlebody of
  the unknot with framing one, the product of a circle and a three-sphere that of the unknot with a
  dot.
* Non-examples: the opposite orientation, another level, the function turned upside down.
* Properties: the part below the level is the interior of the handlebody and has one critical point
  for the ball and one for each component, the level is regular, the function tends to it along the
  2-handles, the manifold is connected, and there is a single local maximum.
* Link: closing functions with distinct critical values are handle-ordered.
-/

namespace Published5.ClosingFunctionSanity

open Filter Kirby.ProjectivePlane Manifold.HandleModels Metric Set StandardDiagram Topology
open scoped Manifold ContDiff

noncomputable section

/-! ### Examples -/

/-- Example: on the four-sphere a Morse function with two critical points closes up the open ball,
the handlebody of a diagram without components. -/
theorem exists_isClosingFunction_sphere {X : StandardDiagram} (h0 : X.numHandles = 0)
    (hd : X.dotted = ∅) (v : S4) (η : Fin X.numHandles → ℂ × ℂ → S4) :
    ∃ o : Manifold.Orientation (𝓡 4) S4,
      X.IsClosingFunction o (stereo v).symm η (sphereFun v 30) 1 :=
  isClosingFunction_sphere h0 hd v η

/-- Example: the four-sphere is drawn with the orientation that the map of the ball, the inverse of
the stereographic projection, preserves everywhere. -/
theorem exists_isClosingFunction_sphere_preservesAt {X : StandardDiagram} (h0 : X.numHandles = 0)
    (hd : X.dotted = ∅) (v : S4) (η : Fin X.numHandles → ℂ × ℂ → S4) :
    ∃ o : Manifold.Orientation (𝓡 4) S4,
      (∀ p, (Manifold.Orientation.euclidean 4).PreservesAt o (stereo v).symm p) ∧
        X.IsClosingFunction o (stereo v).symm η (sphereFun v 30) 1 := by
  obtain ⟨o, ho⟩ := isClosingFunction_sphere h0 hd v η
  obtain ⟨x, hx⟩ := encard_eq_one.1 ho.encard_zero
  obtain ⟨hx, hi⟩ := hx.superset rfl
  obtain ⟨p, hp, hX, -⟩ := ho.mem_ball x hx (hi.trans_le zero_le_one)
  obtain ⟨o', ho'⟩ := exists_orientation_sphere v
  refine ⟨o, fun q => ?_, ho⟩
  exact Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun q _ => (contMDiff_stereo_symm v q).of_le (by simp))
    (fun q _ => let ⟨A, hA, _⟩ := ho' q; (funext hA : ⇑A = _) ▸ A.bijective)
    (mem_univ _) (ho.isHandlebodyEmbedding.preservesAt p hp hX) (mem_univ q)

/-- Example: on the complex projective plane a Morse function whose critical points have index zero,
two and four closes up the handlebody of a diagram with one 2-handle. -/
theorem exists_isClosingFunction_projectivePlane :
    ∃ (X : StandardDiagram) (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane)
      (g : EuclideanSpace ℝ (Fin 4) → Kirby.ProjectivePlane)
      (η : Fin X.numHandles → ℂ × ℂ → Kirby.ProjectivePlane) (f : Kirby.ProjectivePlane → ℝ)
      (b : ℝ), X.numHandles = 1 ∧ X.IsClosingFunction o g η f b ∧
        Manifold.morseIndexB (𝓡 4) f '' {x | Manifold.IsCriticalPoint (𝓡 4) f x} = {0, 2, 4} := by
  refine ⟨_, _, _, _, _, _, rfl, ClosedPlane.isClosingFunction, ext fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := isCriticalPoint_height_iff.1 hx
    rw [morseIndexB_height]
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, isCriticalPoint_height_iff.2 ⟨0, rfl⟩, morseIndexB_height 0⟩,
      ⟨_, isCriticalPoint_height_iff.2 ⟨1, rfl⟩, morseIndexB_height 1⟩,
      ⟨_, isCriticalPoint_height_iff.2 ⟨2, rfl⟩, morseIndexB_height 2⟩]

/-- Example: on the product of a circle and a three-sphere a Morse function whose critical points
have index zero, one, three and four closes up the handlebody of a diagram with one dot and no
2-handle. -/
theorem exists_isClosingFunction_circle_prod_sphere :
    ∃ (X : StandardDiagram) (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (g : EuclideanSpace ℝ (Fin 4) → Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (η : Fin X.numHandles → ℂ × ℂ → Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (b : ℝ),
      X.numHandles = 0 ∧ X.dotted.encard = 1 ∧ X.IsClosingFunction o g η f b ∧
        Manifold.morseIndexB ((𝓡 1).prod (𝓡 3)) f ''
          {x | Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 3)) f x} = {0, 1, 3, 4} := by
  obtain ⟨o, ho⟩ := CircleSphere.exists_isClosingFunction fun j => Fin.elim0 j
  refine ⟨_, o, _, _, _, _, rfl, ?_, ho, CircleSphere.image_morseIndexB⟩
  have h : (univ : Set (Fin 1)).encard = 1 := by simp [encard_univ]
  exact h

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [CompactSpace W] [BoundarylessManifold I W]
  {X : StandardDiagram} {o : Manifold.Orientation I W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W} {f : W → ℝ} {b : ℝ}

/-! ### Non-examples -/

/-- Non-example: a closing function does not close up the handlebody for the opposite
orientation. -/
theorem not_isClosingFunction_neg_orientation (h : X.IsClosingFunction o g η f b) :
    ¬ X.IsClosingFunction (-o) g η f b := by
  intro h'
  obtain ⟨x, hx⟩ := encard_eq_one.1 h.encard_zero
  obtain ⟨hx, hi⟩ := hx.superset rfl
  obtain ⟨p, hp, hX, -⟩ := h.mem_ball x hx (hi.trans_le zero_le_one)
  exact (h.isHandlebodyEmbedding.preservesAt p hp hX).not_neg
    (h'.isHandlebodyEmbedding.preservesAt p hp hX)

/-- Non-example: a closing function does not close up the handlebody above another level. -/
theorem not_isClosingFunction_of_ne (h : X.IsClosingFunction o g η f b) {b' : ℝ} (hb : b' ≠ b) :
    ¬ X.IsClosingFunction o g η f b' := fun h' => hb (h'.level_unique h)

/-- Non-example: turned upside down a closing function does not close up the handlebody. -/
theorem not_isClosingFunction_neg (h : X.IsClosingFunction o g η f b) (b' : ℝ) :
    ¬ X.IsClosingFunction o g η (fun x => -f x) b' := by
  intro h'
  obtain ⟨x, hx⟩ := encard_eq_one.1 h.encard_zero
  obtain ⟨y, hy⟩ := encard_eq_one.1 h.encard_four
  obtain ⟨hx, hi⟩ := hx.superset rfl
  obtain ⟨hy, hi'⟩ := hy.superset rfl
  have h1 := h'.setOf_lt.trans h.setOf_lt.symm
  have : Nonempty W := ⟨x⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    h.contMDiff.continuous.continuousOn
  have hxb : -f x < b' := h1.superset ((h.lt_iff hx).2 (by omega))
  have hyb : b < f y := h.lt_of_three_le y hy (by omega)
  have hmx : f x ≤ f m := hm (mem_univ x)
  have hmy : f y ≤ f m := hm (mem_univ y)
  have hmb : f m < b := h1.subset (show -f m < b' by linarith)
  linarith

/-! ### Properties -/

/-- The part of the manifold below the level is homeomorphic to the interior of the handlebody. -/
theorem nonempty_homeomorph (h : X.IsClosingFunction o g η f b) :
    Nonempty (X.openHandlebody ≃ₜ {x | f x < b}) := by
  rw [h.setOf_lt]
  exact h.isHandlebodyEmbedding.isOpenHandlebodyEmbedding.nonempty_homeomorph

/-- Below the level there is one critical point for the ball and one for each component. -/
theorem encard_isCriticalPoint_lt (h : X.IsClosingFunction o g η f b) :
    {x | Manifold.IsCriticalPoint I f x ∧ f x < b}.encard = X.numComponents + 1 :=
  h.encard_setOf_lt

/-- The level is regular. -/
theorem apply_ne_level (h : X.IsClosingFunction o g η f b) {x : W}
    (hx : Manifold.IsCriticalPoint I f x) : f x ≠ b :=
  h.apply_ne hx

/-- On a 2-handle the function tends to the level along the radii of the second factor. -/
theorem tendsto_level (h : X.IsClosingFunction o g η f b) (j : Fin X.numHandles) {u v : ℂ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    Filter.Tendsto (fun t : ℝ => f (η j (u, t * v))) (𝓝[<] 1) (𝓝 b) :=
  h.tendsto_handle j hu hv

/-- A manifold with a closing function is connected. -/
theorem connectedSpace (h : X.IsClosingFunction o g η f b) : ConnectedSpace W :=
  h.connectedSpace

end Manifold

section HandleOrder

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [T2Space W] [CompactSpace W] {f : W → ℝ}
  {ξ : ∀ x : W, TangentSpace (𝓡 4) x} {φ : ℝ → W → W} {b : ℝ} {X : StandardDiagram}
  {o : Manifold.Orientation (𝓡 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W}

/-! ### The top -/

/-- A closing function has a single local maximum, the top of the 4-handle. -/
theorem existsUnique_isLocalMax (h : X.IsClosingFunction o g η f b) : ∃! x, IsLocalMax f x := by
  have hidx : ∀ x, IsLocalMax f x →
      Manifold.IsCriticalPoint (𝓡 4) f x ∧ Manifold.morseIndexB (𝓡 4) f x = 4 := by
    intro x hx
    have hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => 0 - f y := contMDiff_const.sub h.contMDiff
    have h1 := isCriticalPoint_of_isLocalMin hc (x := x)
      (hx.mono fun y hy => sub_le_sub_left hy 0)
    have h2 := (Manifold.isCriticalPoint_const_sub_iff 0).1 h1.1
    refine ⟨h2, ?_⟩
    have h3 := Manifold.morseIndex_const_sub_add (I := 𝓡 4) (x := x)
      BoundarylessManifold.isInteriorPoint ((h.contMDiff x).of_le (by norm_cast))
      (h.nondegenerate x h2) 0
    rw [h1.2, zero_add] at h3
    simpa using h3
  obtain ⟨t, ht⟩ := encard_eq_one.1 h.encard_four
  have : Nonempty W := ⟨t⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    h.contMDiff.continuous.continuousOn
  have hm' : IsLocalMax f m := Eventually.of_forall fun y => hm (mem_univ y)
  refine ⟨m, hm', fun x hx => ?_⟩
  exact (ht.subset (hidx x hx)).trans (ht.subset (hidx m hm')).symm

/-! ### Link with handle orders -/

/-- The zeros of a field at which a function has a given Morse index. -/
def zeros (ξ : ∀ x : W, TangentSpace (𝓡 4) x) (f : W → ℝ) (k : ℕ) : Set W :=
  {q | ξ q = 0 ∧ Manifold.morseIndexB (𝓡 4) f q = k}

/-- Link: a closing function with distinct critical values is handle-ordered, with any gradient-like
field whose orbits join the handles of index one and three to the extremes alone. -/
theorem exists_isHandleOrdered (h : X.IsClosingFunction o g η f b)
    (hξ : Export.Manifold.IsPseudoGradient 4 f ξ) (hφ : ∀ x, φ 0 x = x)
    (hφξ : ∀ x, IsMIntegralCurve (fun t => φ t x) ξ)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡 4) f x})
    (hlow : ∀ x, ∀ q ∈ zeros ξ f 1, x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ p ∈ zeros ξ f 0, Tendsto (fun t => φ t x) atBot (𝓝 p))
    (hhigh : ∀ x, ∀ q ∈ zeros ξ f 3, x ≠ q → Tendsto (fun t => φ t x) atBot (𝓝 q) →
      ∃ p ∈ zeros ξ f 4, Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    ∃ a, Manifold.IsHandleOrdered f ξ φ a b :=
  h.exists_isHandleOrdered hξ hφ hφξ hinj
    (fun x q hq hi hx ht =>
      let ⟨p, hp, h'⟩ := hlow x q ⟨hq, hi⟩ hx ht
      ⟨p, hp.1, hp.2, h'⟩)
    fun x q hq hi hx ht =>
      let ⟨p, hp, h'⟩ := hhigh x q ⟨hq, hi⟩ hx ht
      ⟨p, hp.1, hp.2, h'⟩

end HandleOrder

end

end Published5.ClosingFunctionSanity
