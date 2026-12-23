/-
Tests for the empty framed link and the framed Hopf links.
-/
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Knot.BingBorromean
import Canon.Published2.FramedLink.Standard

/-!
# Tests for the standard framed links

The empty framed link has no point, and it is the only framed link without components, in space as
well as in the 3-sphere.  Surgery along it gives the 3-sphere and nothing else: a result of surgery
is diffeomorphic to the 3-sphere, with orientations, so that `S¹ × S²` is none.

The linking matrix of the `(a, b)`-framed Hopf link has the framings on the diagonal and the linking
number `-1` off the diagonal.  Surgery on the Hopf link with the framings `a` and `0` gives the
3-sphere for every integer `a`, and surgery with both framings `1` does not: its linking matrix is
singular.  Two framed Hopf links are isotopic only if they have the same framings, up to the order.
-/

namespace Published2.FramedLink.StandardSanity

open Metric
open scoped Manifold ContDiff

/-! ### The empty framed link -/

/-- The empty framed link has no point. -/
theorem carrier_empty : empty.toLink.carrier = ∅ :=
  Set.iUnion_of_empty _

/-- Every framed link without components in the 3-sphere is the empty framed link. -/
theorem eq_empty (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    L = empty := by
  obtain ⟨K, f⟩ := L
  have hK : K = empty.toLink := Knot.Link.ext fun i => i.elim0
  have hf : f = empty.framing := funext fun i => i.elim0
  rw [hK, hf]

/-- Every framed link without components in space, seen in the 3-sphere, is the empty framed
link. -/
theorem toSphere_eq_empty (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.toSphere = empty :=
  eq_empty _

/-- Surgery along the empty framed link gives the 3-sphere, with its orientation. -/
theorem isSurgery_empty : Kirby.IsSurgery empty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Manifold.sphereOrientation 3) :=
  Kirby.SurgerySanity.isSurgery_sphere_of_fin_zero _

/-- A smooth oriented 3-manifold is a result of surgery along the empty framed link exactly when it
is diffeomorphic to the 3-sphere, with orientations. -/
theorem isSurgery_empty_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) :
    Kirby.IsSurgery empty N o ↔ (Manifold.sphereOrientation 3).Diffeomorphic o :=
  Kirby.SurgerySanity.isSurgery_fin_zero_iff _ o

/-- The product `S¹ × S²` is no result of surgery along the empty framed link: it is the result of
surgery on the great circle with framing `0`, which is not homeomorphic to the 3-sphere. -/
theorem not_isSurgery_circle_prod_sphere (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
    (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ Kirby.IsSurgery empty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o := by
  intro h
  have hc := Knot.SphereTube.coe_greatCircle 0
  have h0 := Kirby.SurgerySanity.isSurgery_greatCircle_zero ⟨Knot.SphereTube.greatCircle, 0⟩ hc rfl o
  have h1 := (Kirby.SurgerySanity.nonempty_homeomorph_sphere_iff_of_greatCircle _ hc _ o h0).1
    (Kirby.SurgerySanity.nonempty_homeomorph_sphere_of_fin_zero _ _ o h)
  simp at h1

/-! ### Framed Hopf links -/

/-- The linking matrix of the `(a, b)`-framed Hopf link, seen in the 3-sphere. -/
theorem linkingMatrix_hopf (a b : ℤ) :
    (hopf a b).toSphere.toLink.linkingMatrix (hopf a b).toSphere.framing = !![a, -1; -1, b] := by
  have h (i j : Fin 2) (hij : i ≠ j) : Knot.hopfLink.toSphere.sphereLinkingNumber i j = -1 := by
    rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_hopfLink hij]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact h 0 1 (by decide)
  · exact h 1 0 (by decide)
  · rfl

/-- Surgery on the Hopf link with framings `a` and `0` gives the 3-sphere. -/
theorem isSurgery_hopf_zero (a : ℤ) :
    Kirby.IsSurgery (hopf a 0).toSphere (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) := by
  refine Kirby.SurgerySanity.of_isotopic ⟨Kirby.complexHopf, ![a, 0]⟩ _ _ _ ?_
    (Kirby.SurgerySanity.isSurgery_hopf_zero ⟨Kirby.complexHopf, ![a, 0]⟩
      Kirby.coe_complexHopf_zero Kirby.coe_complexHopf_one rfl)
  exact ⟨Equiv.refl _, ![false, true], Knot.BingBorromean.isotopic_toSphere_hopfLink.symm,
    fun _ => rfl⟩

/-- Surgery on the Hopf link with both framings `1` does not give the 3-sphere. -/
theorem not_isSurgery_hopf_one_one
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ Kirby.IsSurgery (hopf 1 1).toSphere (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  intro h
  have h' := h.det_linkingMatrix_eq_zero_iff (isSurgery_hopf_zero 0) (Homeomorph.refl _)
  rw [linkingMatrix_hopf, linkingMatrix_hopf, Matrix.det_fin_two_of, Matrix.det_fin_two_of] at h'
  norm_num at h'

/-- Two framed Hopf links that are isotopic have the same framings, up to the order. -/
theorem framings_eq_of_isotopic {a b c d : ℤ} (h : (hopf a b).IsotopicB (hopf c d)) :
    c = a ∧ d = b ∨ c = b ∧ d = a := by
  obtain ⟨e, -, -, he⟩ := h
  have h0 : c = ![a, b] (e 0) := he 0
  have h1 : d = ![a, b] (e 1) := he 1
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  generalize e 0 = i at *
  generalize e 1 = j at *
  fin_cases i <;> fin_cases j <;> simp_all

end Published2.FramedLink.StandardSanity
