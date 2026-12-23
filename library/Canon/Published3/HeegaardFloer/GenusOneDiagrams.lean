/-
The standard pointed Heegaard diagrams of genus one.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.Links3.HeegaardFloer.TorusCurve

/-!
# The standard Heegaard diagrams of genus one

A closed three-manifold with a Heegaard splitting of genus one is a lens space, the three-sphere
being `L(1, 0)`, or the product of the circle and the two-sphere.  Its diagrams consist of two
circles on a torus.  Here the torus is `S¹ × S¹`, with the two angles as a complex coordinate.

## Main definitions

* `Published3.lensDiagram p q`: two straight circles which meet in `p` points.
* `Published3.circleSphereDiagram`: a circle and an isotopic copy of it which meet in two points.
* `Published3.threeCrossingDiagram`: a diagram of the three-sphere whose circles meet in three
  points.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis

namespace Published3

/-- The basepoint of the diagram of a lens space lies off its circles. -/
theorem lensDiagram_basepoint {p : ℕ} (hp : p ≠ 0) (q : ℤ) :
    Circle.exp (π / (2 * p)) ^ (p : ℤ) * Circle.exp π ^ q ≠ 1 := by
  intro h
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h2 := congrArg (· ^ (2 : ℤ)) h
  simp only [mul_zpow, ← Circle.exp_zsmul, one_zpow, zsmul_eq_mul] at h2
  rw [show ((2 : ℤ) : ℝ) * (((p : ℤ) : ℝ) * (π / (2 * p))) = π by push_cast; field_simp,
    show ((2 : ℤ) : ℝ) * (q * π) = q * (2 * π) by push_cast; ring, Circle.exp_int_mul_two_pi,
    mul_one] at h2
  exact GenusOneDiagrams.exp_pi_ne_one h2

/-- The *standard pointed Heegaard diagram of genus one of a lens space*, for coprime `p > 0` and
`q`.  On the torus `S¹ × S¹` with the horizontal circle `α = S¹ × {1}` and the vertical circle
`β = {1} × S¹`, the lower circle is `α` and the upper circle is the straight circle
`u ↦ (u ^ (-q), u ^ p)`, which is homologous to `-q α + p β`.  The two circles meet in `p` points
and cut the torus into `p` squares; the basepoint lies in one of them.

For `p = 1` this is a diagram of the three-sphere.  With `q = 0` its circles are a meridian and a
longitude, which meet in one point.

See more: ozsvath-szabo-absolutely-graded-floer p.26 ; ozsvath-szabo-holomorphic-disks-three p.14
Convention: the upper circle has the homology class that the source names; the formula printed there for it has `p` and `q` exchanged. -/
noncomputable def lensDiagram (p : ℕ) (q : ℤ) (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) :
    PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := GenusOneDiagrams.riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower _ u := AngleTorus.mk u 1
  upper _ u := AngleTorus.mk (u ^ (-q)) (u ^ (p : ℤ))
  w _ := AngleTorus.mk (Circle.exp (π / (2 * p))) (Circle.exp π)
  lower_isSmoothEmbedding := TorusCircles.isSmoothEmbedding_meridianCurve 1
  upper_isSmoothEmbedding _ := TorusCurve.isSmoothEmbedding_straight hq.symm.neg_left
  lower_disjoint i j h := absurd (Subsingleton.elim i j) h
  upper_disjoint i j h := absurd (Subsingleton.elim i j) h
  transverse i _ s t _ := by
    rw [TorusCurve.velocity_straight, show velocity (fun u => AngleTorus.mk u 1) s = 1 from
      TorusCircles.velocity_meridianCurve 1 i s]
    simpa using hp
  w_injective i j _ := Subsingleton.elim i j
  w_notMem _ h := by
    rcases h with h | h
    · exact GenusOneDiagrams.exp_pi_ne_one (TorusCircles.mem_meridian.1 h)
    · rw [iUnion_const] at h
      exact lensDiagram_basepoint hp q ((TorusCurve.mem_range_straight_iff hq).1 h)
  lower_component x hx := ⟨0, TorusCircles.mem_compl_meridian
    (p := AngleTorus.mk (Circle.exp (π / (2 * p))) (Circle.exp π)) GenusOneDiagrams.exp_pi_ne_one
    fun h => hx (TorusCircles.mem_meridian.2 h), fun _ _ => Subsingleton.elim _ _⟩
  upper_component x hx := by
    rw [iUnion_const] at hx ⊢
    obtain ⟨a, b, hab⟩ := id hq
    exact ⟨0, TorusCurve.mem_connectedComponentIn (TorusCurve.range_straight hab)
      (fun h => lensDiagram_basepoint hp q ((TorusCurve.mem_range_straight_iff hq).1 h)) hx,
      fun _ _ => Subsingleton.elim _ _⟩

/-- The *standard pointed Heegaard diagram of genus one of* `S¹ × S²`: on the torus, a homotopically
non-trivial circle and an isotopic translate of it, which meet in one pair of points.  The circles
are `x = 0` and `x = sin y`, and the basepoint lies outside the two bigons between them.

See more: ozsvath-szabo-holomorphic-disks-three p.14 -/
noncomputable def circleSphereDiagram : PointedDiagram := GenusOneDiagrams.bigonDiagram

/-- The point with the angles `(π, π)` lies off the two sine waves. -/
theorem exp_pi_notMem_wave : AngleTorus.mk (Circle.exp π) (Circle.exp π) ∉
      range (fun u : Circle => AngleTorus.mk u (Circle.exp (π / 2 * (u : ℂ).im))) ∧
    AngleTorus.mk (Circle.exp π) (Circle.exp π) ∉
      range fun u : Circle => AngleTorus.mk (Circle.exp (π / 2 * (u : ℂ).im)) u := by
  have h : Circle.exp (π / 2 * (Circle.exp π : ℂ).im) ≠ Circle.exp π := by
    simpa [Circle.coe_exp] using GenusOneDiagrams.exp_pi_ne_one.symm
  constructor <;> rintro ⟨u, hu⟩
  · obtain rfl : u = Circle.exp π := congrArg Prod.fst hu
    exact h (congrArg Prod.snd hu)
  · obtain rfl : u = Circle.exp π := congrArg Prod.snd hu
    exact h (congrArg Prod.fst hu)

/-- The *pointed Heegaard diagram of genus one of the three-sphere whose circles meet in three
points*, which arises from the standard diagram, with one common point, by a finger move of one
circle across the other.  On the torus with the angles `x` and `y` the circles are
`y = (π/2) sin x` and `x = (π/2) sin y`: isotopic translates of `y = 0` and `x = 0` that meet at
`(0, 0)`, `(π/2, π/2)` and `(-π/2, -π/2)`.  The basepoint is `(π, π)`, in the octagon outside the
two bigons between neighbouring points.

See more: standard notion (the standard Heegaard diagram of genus one of the three-sphere after a finger move)
See more: ozsvath-szabo-knot-invariants p.30
Convention: the second source is cited for the two circles alone: its doubly pointed diagram of the trefoil has the two basepoints in the bigons, the diagram here has one basepoint, in the octagon. -/
noncomputable def threeCrossingDiagram : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := GenusOneDiagrams.riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower _ u := AngleTorus.mk u (Circle.exp (π / 2 * (u : ℂ).im))
  upper _ u := AngleTorus.mk (Circle.exp (π / 2 * (u : ℂ).im)) u
  w _ := AngleTorus.mk (Circle.exp π) (Circle.exp π)
  lower_isSmoothEmbedding _ := TorusCurve.isSmoothEmbedding_wave _
  upper_isSmoothEmbedding _ := TorusCurve.isSmoothEmbedding_wave_snd _
  lower_disjoint i j h := absurd (Subsingleton.elim i j) h
  upper_disjoint i j h := absurd (Subsingleton.elim i j) h
  transverse _ _ s t h := by
    have hs : s = Circle.exp (π / 2 * (t : ℂ).im) := congrArg Prod.fst h
    have ht : t = Circle.exp (π / 2 * (s : ℂ).im) := (congrArg Prod.snd h).symm
    set x := π / 2 * (t : ℂ).im with hx
    set y := π / 2 * (s : ℂ).im with hy
    rw [hs, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hy
    rw [ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hx
    have him (r r' : ℝ) : ((starRingEnd ℂ) (1 + r * Complex.I) * (r' + Complex.I)).im =
        1 - r * r' := by simp [sub_eq_add_neg]
    rw [hs, ht, TorusCurve.velocity_wave, TorusCurve.velocity_wave_snd, him]
    obtain ⟨hxy, h0⟩ := TorusCurve.eq_of_wave_eq hx hy
    rw [← hxy]
    rcases h0 with h0 | h0 | h0 <;> simp only [h0, Real.cos_zero, Real.cos_neg,
      Real.cos_pi_div_two, mul_one, mul_zero, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
    nlinarith [Real.pi_gt_three]
  w_injective i j _ := Subsingleton.elim i j
  w_notMem _ h := by
    simp only [iUnion_const] at h
    exact h.elim exp_pi_notMem_wave.1 exp_pi_notMem_wave.2
  lower_component x hx := by
    rw [iUnion_const] at hx ⊢
    exact ⟨0, TorusCurve.mem_connectedComponentIn (TorusCurve.range_wave _) exp_pi_notMem_wave.1 hx,
      fun _ _ => Subsingleton.elim _ _⟩
  upper_component x hx := by
    rw [iUnion_const] at hx ⊢
    exact ⟨0, TorusCurve.mem_connectedComponentIn (TorusCurve.range_wave_snd _)
      exp_pi_notMem_wave.2 hx, fun _ _ => Subsingleton.elim _ _⟩

end Published3
