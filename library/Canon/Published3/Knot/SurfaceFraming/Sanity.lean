/-
Tests for the surface framing.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Links3.Surface.UnitNormal
import Canon.Published3.Knot.FramedUnknot
import Canon.Published3.Knot.SurfaceFraming

/-!
# The surface framing: tests

The equator of the sphere and a link in a plane, the diagonal of the Seifert matrix, and the two
orientations of the surface.
-/

namespace Published3.SurfaceFramingSanity

open Filter Topology
open scoped ContDiff Manifold

/-- The unit circle of the plane lies on the unit sphere of `ℝ³`. -/
theorem unknot_mem_sphere (i : Fin 1) (t : ℝ) :
    Knot.unknot i t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖!₂[Real.cos t, Real.sin t, 0]‖ = 1
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]

/-- Example. The equator of the unit sphere with the framing by the outward normal of the sphere is
the unknot with framing zero. -/
theorem surfaceFraming_equator :
    surfaceFraming (unitSphereNormal _) Knot.unknot unknot_mem_sphere
      (fun i => (Knot.unknot.contMDiff i).contDiff) = framedUnknot 0 := by
  refine Knot.FramedLink.ext' (fun _ _ => rfl) fun i t => ?_
  change !₂[Real.cos t, Real.sin t, 0] = turningField 0 t
  simp [turningField]

/-- Example. For a link in the plane `z = 0` the framing by the upward normal of the plane is the
blackboard framing. -/
theorem isBlackboard_surfaceFraming {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : ∀ i t, L i t 2 = 0) :
    (surfaceFraming (flatNormal {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0}
      (EuclideanSpace.single 2 1) (by simp) (fun b hb => by
        simpa [EuclideanSpace.inner_single_left] using hb)) L hL
        (fun _ => contDiff_const)).IsBlackboard :=
  fun _ _ => rfl

/-- Property. The opposite orientation of the surface gives the opposite field. -/
theorem framing_eq_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Set V}
    {n : ℕ} {ν ν' : UnitNormalField F} (h : ∀ b, ν'.toFun b = -ν.toFun b)
    (L : Knot.Link 𝓘(ℝ, V) V n) (hL : ∀ i t, L i t ∈ F)
    (hν : ∀ i, ContDiff ℝ ∞ fun t => ν.toFun ⟨L i t, hL i t⟩)
    (hν' : ∀ i, ContDiff ℝ ∞ fun t => ν'.toFun ⟨L i t, hL i t⟩) (i : Fin n) (t : ℝ) :
    (surfaceFraming ν' L hL hν').framing i t = -(surfaceFraming ν L hL hν).framing i t :=
  h _

/-- Property. The self-linking number of a knot on an oriented surface, with the framing by the
surface, is its linking number with its push-off from the surface: the diagonal entry of the Seifert
matrix that belongs to the knot. -/
theorem isSelfLinkingNumber_iff {F : Set (EuclideanSpace ℝ (Fin 3))} (ν : UnitNormalField F)
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hN : ∀ b : F, ν.toFun b = N b)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hK : ∀ i t, K i t ∈ F)
    (hν : ∀ i, ContDiff ℝ ∞ fun t => ν.toFun ⟨K i t, hK i t⟩) {z : ℤ} :
    (surfaceFraming ν K hK hν).IsSelfLinkingNumber z ↔
      Knot.IsSeifertMatrix.OfCurves N K !![z] := by
  obtain ⟨k, ε₀, hε₀, h⟩ := (surfaceFraming ν K hK hν).exists_int_forall_linkingIntegral_pushoff
  have key : ∀ ε, 0 < ε → ε ≤ ε₀ →
      Knot.curveLinkingNumber (K 0) (Knot.IsSeifertMatrix.pushOff N ε (K 0)) = k 0 := by
    intro ε h0 h1
    have h2 : Knot.linkingIntegral (K 0) (Knot.IsSeifertMatrix.pushOff N ε (K 0)) =
        4 * Real.pi * k 0 := by
      rw [show Knot.IsSeifertMatrix.pushOff N ε (K 0) = (surfaceFraming ν K hK hν).pushoff 0 ε from
        funext fun t => congrArg (K 0 t + ε • ·) (hN ⟨K 0 t, hK 0 t⟩).symm]
      exact (h ε h0 h1 0).1
    rw [Knot.curveLinkingNumber, h2, mul_div_cancel_left₀ _ (by positivity), round_intCast]
  have hz : Knot.IsSeifertMatrix.OfCurves N K !![z] ↔ z = k 0 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ ε₀ := Ioc_mem_nhdsGT hε₀
    constructor
    · intro hz
      obtain ⟨ε, hε, h0, h1⟩ := (hz.and hev).exists
      exact (hε 0 0).trans (key ε h0 h1)
    · rintro rfl
      filter_upwards [hev] with ε hε i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact (key ε hε.1 hε.2).symm
  rw [hz]
  constructor
  · rintro ⟨ε₁, hε₁, h'⟩
    have h0 := lt_min hε₀ hε₁
    obtain ⟨P, hP0, hP1, rfl⟩ := h' (min ε₀ ε₁) h0 (min_le_right _ _)
    have h3 : Knot.IsSeifertMatrix.pushOff N (min ε₀ ε₁) (K 0) = P 1 := by
      rw [hP1]
      exact funext fun t => congrArg (K 0 t + min ε₀ ε₁ • ·) (hN ⟨K 0 t, hK 0 t⟩).symm
    rw [← key _ h0 (min_le_left _ _), h3]
    exact congrArg (Knot.curveLinkingNumber · (P 1)) hP0
  · rintro rfl
    exact (surfaceFraming ν K hK hν).exists_pos_forall_link_pushoff 0 hε₀ fun ε h0 h1 =>
      (h ε h0 h1 0).1

end Published3.SurfaceFramingSanity
