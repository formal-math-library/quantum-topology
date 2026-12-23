import Canon.Other.Proofs.Skein.Torus.Curves
import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Longitudes of the torus as simple diagrams

The longitude through a point bounds no disc; two longitudes at opposite heights bound an annulus.
-/

noncomputable section

namespace Canon.Skein.Torus

open scoped Manifold ContDiff
open Real Set

/-- The longitude at the meridian coordinate `c`. -/
def longitudeAt (c : Circle) : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus := curve (1, c) 1 0
    isCoprime_one_left

theorem mem_range_longitude {c : Circle} {z : Torus} : z ∈ (longitudeAt c).range ↔ z.2 = c := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [longitudeAt, curve, line]
  · intro h
    refine ⟨Complex.arg z.1 / (2 * π), Prod.ext ?_ ?_⟩
    · simp [longitudeAt, curve, line, mul_div_cancel₀, pi_ne_zero, Circle.exp_arg]
    · simp [longitudeAt, curve, line, h]

theorem longitude_not_boundsDisc (c : Circle) : ¬(longitudeAt c).BoundsDisc :=
  SimpleClosedCurve.not_boundsDisc_of_injOn (continuous_fst : Continuous fun z : Torus => z.1)
    fun _ hz _ hw e => Prod.ext e ((mem_range_longitude.1 hz).trans (mem_range_longitude.1 hw).symm)

/-- The diagram made of the longitude through the base point. -/
def singleLongitude : SimpleDiagram ((𝓡 1).prod (𝓡 1)) Torus where
  numComponents := 1
  component _ := longitudeAt 1
  disjoint i j h := absurd (Subsingleton.elim i j) h
  not_boundsDisc _ := longitude_not_boundsDisc 1

theorem singleLongitude_isPrimitive : singleLongitude.IsPrimitive :=
  fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

/-- The diagram made of two opposite longitudes. -/
def parallelLongitudes : SimpleDiagram ((𝓡 1).prod (𝓡 1)) Torus where
  numComponents := 2
  component i := longitudeAt (Circle.exp (π * (i : ℕ)))
  disjoint i j h := by
    refine disjoint_left.2 fun z hz hz' => h ?_
    have e := (mem_range_longitude.1 hz).symm.trans (mem_range_longitude.1 hz')
    fin_cases i <;> fin_cases j <;> simp at e ⊢
    · exact Circle.exp_pi_ne_one e.symm
    · exact Circle.exp_pi_ne_one e
  not_boundsDisc _ := longitude_not_boundsDisc _

theorem parallelLongitudes_coboundAnnulus :
    (parallelLongitudes.component (0 : Fin 2)).CoboundAnnulus
      (parallelLongitudes.component (1 : Fin 2)) := by
  have hc : Continuous fun p : Circle × unitInterval =>
      ((p.1, Circle.exp (π * (p.2 : ℝ))) : Torus) := by fun_prop
  refine ⟨_, (hc.isClosedEmbedding fun p q e => ?_).isEmbedding, ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e2
    have hm' : (p.2 : ℝ) = q.2 + 2 * m := mul_left_cancel₀ pi_ne_zero (by linarith)
    have hlo : (-1 : ℝ) ≤ 2 * m := by linarith [p.2.2.1, q.2.2.2]
    have hhi : (2 * m : ℝ) ≤ 1 := by linarith [p.2.2.2, q.2.2.1]
    have h0 : m = 0 := by
      have : (-1 : ℤ) ≤ 2 * m := by exact_mod_cast hlo
      have : (2 * m : ℤ) ≤ 1 := by exact_mod_cast hhi
      omega
    exact Prod.ext e1 (Subtype.ext (by simp [hm', h0]))
  all_goals
    ext z
    constructor
    · rintro ⟨⟨w, s⟩, hs, rfl⟩
      obtain rfl : s = _ := hs
      exact mem_range_longitude.2 (by simp)
    · intro hz
      exact ⟨(z.1, _), rfl, Prod.ext rfl (by simpa [parallelLongitudes] using
          (mem_range_longitude.1 hz).symm)⟩

end Canon.Skein.Torus

end
