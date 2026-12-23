/-
Tests for the mapping classes of Dehn twists along annular bands.
-/
import Canon.Published2.DehnTwist.MappingClass
import Canon.Published2.DehnTwist.Band.Sanity

/-!
# Tests for the mapping classes of Dehn twists

* On the torus the class of the twist by `n` turns along the band around `S¹ × {exp (i a)}` is that
  of the linear map `(z, w) ↦ (z wⁿ, w)`; so the class of the twist by one turn has infinite order.
* `n ↦ twistClass n` is a homomorphism from the integers.
* The class of one turn along a band that preserves the orientation is a Dehn twist about the core
  in the sense of `Surface.IsDehnTwist`.
* The diffeomorphism fixes the marked points.
-/

namespace Published2.DehnTwist.MappingClassSanity

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S} (hP : Disjoint (range b) P)

/-- The underlying homeomorphism is the twist along the band. -/
theorem coe_twistDiffeo_apply (f : Profile) (n : ℤ) (z : Circle) (t : Icc (0 : ℝ) 1) :
    (b.twistDiffeo o hP f n : S ≃ₜ S) (b (z, t)) =
      b (z * Circle.exp (2 * Real.pi * n * f t), t) :=
  BandSanity.twist_apply_mk b f n z t

/-- The diffeomorphism fixes every marked point. -/
theorem twistDiffeo_apply_of_mem (f : Profile) (n : ℤ) {x : S} (hx : x ∈ P) :
    (b.twistDiffeo o hP f n : S ≃ₜ S) x = x :=
  b.twist_apply_of_notMem f n fun h => Set.disjoint_left.1 hP h hx

/-- The twists along one band form a group: the numbers of turns add up. -/
theorem twistClass_add (m n : ℤ) :
    b.twistClass o hP (m + n) = b.twistClass o hP m * b.twistClass o hP n := by
  rw [← b.mk_twistDiffeo o hP BandSanity.standard, ← b.mk_twistDiffeo o hP BandSanity.standard,
    ← b.mk_twistDiffeo o hP BandSanity.standard, ← QuotientGroup.mk_mul]
  exact congrArg _ (Subtype.ext (BandSanity.twist_add b BandSanity.standard m n))

/-- The class of one turn along a band that preserves the orientation is a Dehn twist about the
core of the band. -/
theorem isDehnTwist_twistClass
    (ho : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b) :
    Surface.IsDehnTwist o P (range b.core) (b.twistClass o hP 1) := by
  rw [← b.mk_twistDiffeo o hP BandSanity.standard]
  exact BandSanity.isDehnTwist_twist b o hP ho BandSanity.standard

/-- The class of the twist of the torus by `n` turns, along a band round its first factor. -/
theorem twistClass_of_eq_band {b : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle)} {a : ℝ}
    (hb : ∀ p, b p = Surface.TorusShear.band a p) (n : ℤ) :
    b.twistClass Surface.torusOrientation (disjoint_empty _) n =
      Torus.modHom Surface.torusOrientation (Surface.TorusShear.shearMatrix n) := by
  rw [← AnnularBand.mk_twistDiffeo _ _ _ BandSanity.standard]
  exact AnnularBand.mk_twist_of_eq_band hb BandSanity.standard n

/-- The class of the twist of the torus by `n` turns along the band around `S¹ × {exp (i a)}`. -/
theorem twistClass_torusBand (a : ℝ) (n : ℤ) :
    (BandSanity.torusBand a).twistClass Surface.torusOrientation (disjoint_empty _) n =
      Torus.modHom Surface.torusOrientation (Surface.TorusShear.shearMatrix n) :=
  twistClass_of_eq_band (fun _ => rfl) n

/-- On the torus different numbers of turns give different mapping classes. -/
theorem injective_twistClass_torusBand (a : ℝ) : Function.Injective fun n : ℤ =>
    (BandSanity.torusBand a).twistClass Surface.torusOrientation (disjoint_empty _) n := by
  intro m n h
  simp only [twistClass_torusBand] at h
  have h2 := Torus.modHom_injective Surface.torusOrientation h
  exact congrFun (congrFun (congrArg Subtype.val h2) 0) 1

end Published2.DehnTwist.MappingClassSanity
