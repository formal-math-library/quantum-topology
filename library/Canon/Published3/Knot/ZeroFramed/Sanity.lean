/-
Tests for `Canon.Published3.Knot.ZeroFramed`: framed links with framing numbers zero.
-/
import Canon.Published3.Knot.ZeroFramed
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Knot.FramingRealisation

noncomputable section

namespace Published3.FramedLink.ZeroFramedSanity

open scoped Manifold
open Knot Knot.FramedLink.SelfLinkingSanity

variable {n : ℕ}

/-! ### First properties -/

/-- The components of isotopic framed links are isotopic as framed knots. -/
theorem component_isotopic {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (i : Fin n) : (L.component i).IsotopicB (L'.component i) := by
  obtain ⟨G, h1, h2, rfl, rfl⟩ := h
  exact ⟨fun u => (G u).component i, fun _ => h1 i, fun _ => h2 i, rfl, rfl⟩

/-- **Being 0-framed is an invariant of framed links.** -/
theorem isZeroFramed_of_isotopic {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL : IsZeroFramed L) : IsZeroFramed L' := fun i =>
  isSelfLinkingNumber_of_isotopic (component_isotopic h i) (hL i)

/-- **Every link has a 0-framing**, for instance the Hopf link, whose components are linked: the
linking numbers of different components play no role. -/
theorem exists_isZeroFramed (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n, K.toLink = L ∧ IsZeroFramed K := by
  obtain ⟨K, hK, -, h⟩ := Knot.FramedLink.exists_toLink_eq_isSelfLinkingNumber L 0
  exact ⟨K, hK, h⟩

/-- **A knot has one 0-framing up to isotopy**: 0-framed knots are isotopic as framed knots as
soon as the knots are isotopic. -/
theorem isotopic_iff_of_isZeroFramed {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsZeroFramed K) (h' : IsZeroFramed K') :
    K.IsotopicB K' ↔ K.toLink.IsotopicB K'.toLink := by
  have h0 := h 0
  have h0' := h' 0
  rw [Knot.FramedLink.component_zero] at h0 h0'
  rw [isotopic_iff_isSelfLinkingNumber]
  exact and_iff_left ⟨0, h0, h0'⟩

/-- A framed link one of whose components has a framing number other than `0` is not 0-framed. -/
theorem not_isZeroFramed {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {z : ℤ}
    (hz : z ≠ 0) (h : (L.component i).IsSelfLinkingNumber z) : ¬ IsZeroFramed L := fun hL =>
  hz (isSelfLinkingNumber_unique h (hL i))

/-- The empty link is 0-framed. -/
theorem isZeroFramed_of_zero (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0) :
    IsZeroFramed L := fun i => i.elim0

/-! ### Examples -/

/-- A framed link in the plane `z = 0` whose fields lie in this plane is 0-framed: its components
and their shifted copies lie in one plane.  So the trivial link of coplanar circles, each with the
field of vectors pointing away from its centre, is 0-framed. -/
theorem isZeroFramed_of_flat {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, L.toFun i t 2 = 0) (hv : ∀ i t, L.framing i t 2 = 0) : IsZeroFramed L := fun i =>
  isSelfLinkingNumber_zero_of_flat (hL i) (hv i)

/-- **The plane circle with a field that turns `k` times around it** is 0-framed for `k = 0`
only. -/
theorem isZeroFramed_unknot_twisted_iff (k : ℤ)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.toLink = unknot)
    (hv : ∀ t : ℝ, K.framing 0 t =
      !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)]) :
    IsZeroFramed K ↔ k = 0 := by
  have h := isSelfLinkingNumber_unknot_twisted k hK hv
  rw [← Knot.FramedLink.component_zero K] at h
  constructor
  · intro h0
    exact neg_eq_zero.1 (isSelfLinkingNumber_unique h (h0 0))
  · rintro rfl i
    rw [Subsingleton.elim i 0]
    simpa using h

/-- **The blackboard framing of a trefoil is not its 0-framing**: the right trefoil with the
vertical field has framing number `3`. -/
theorem not_isZeroFramed_rightTrefoil {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toLink = rightTrefoil) (hb : K.IsBlackboard) : ¬ IsZeroFramed K := by
  have h := isSelfLinkingNumber_rightTrefoil hb hK
  rw [← Knot.FramedLink.component_zero K] at h
  exact not_isZeroFramed three_ne_zero h

end Published3.FramedLink.ZeroFramedSanity

end
