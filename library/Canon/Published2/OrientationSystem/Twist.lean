/-
Change of a coherent system of orientations by signs of the classes of disks.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ConstantBoundary
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue

/-!
# Twisting a coherent system of orientations

Two coherent systems of orientations differ by a sign for every class of Whitney disks.  By gluing
these signs are multiplicative, and as spheres are oriented by the complex structure adding a
sphere does not change them.  This file gives the other direction: any such signs change a coherent
system to another one.  On the classes from a point to itself the signs are a homomorphism, the
difference of the two systems; it decides whether they are equivalent.

## Main definitions

* `Published2.OrientationSystem.twist ε`: the system changed by the signs `ε`.
-/

open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.OrientationSystem

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The coherent system of orientations obtained from the system `o` by a sign `ε(φ) = ± 1` for
every class `φ` of Whitney disks: its section of the determinant line over `φ` is `ε(φ)` times that
of `o`. The signs must be multiplicative, `ε(φ * φ') = ε(φ) ε(φ')`, and `1` for spheres, that is for
the classes of the disks whose boundary is sent to one point.  So adding a sphere does not change
them, `ε(φ * S) = ε(φ)`.

See more: ozsvath-szabo-holomorphic-disks p.29 ; ozsvath-szabo-holomorphic-disks p.40
Convention: the source chooses the sections over a basis of the periodic classes and over a set of paths freely, and compares two given systems; the signs are those by which two choices differ. -/
def twist (ε : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄, WhitneyClass Tα Tβ (x : X) y → ℤˣ)
    (hglue : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα Tβ (y : X) z), ε (juxtapose φ φ') = ε φ * ε φ')
    (hsphere : ∀ (x : ↥(Tα ∩ Tβ)) (w : C(Metric.closedBall (0 : ℂ) 1, X))
      (hw : IsWhitneyDisk Tα Tβ (x : X) x w),
        (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
          ε (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ (x : X) x) = 1)
    (o : CoherentOrientation 𝒥 Tα Tβ) : CoherentOrientation 𝒥 Tα Tβ where
  sign x y φ J r b := ε φ * o.sign φ J r b
  sign_eq_one_or x y φ J r b hJ hr hb := by
    rcases o.sign_eq_one_or φ J r b hJ hr hb with h | h <;>
    rcases Int.units_eq_one_or (ε φ) with hx | hx <;> simp [h, hx]
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', ← mul_assoc]
  sign_transport x y φ J r b b' s hJ hc hf hb hb' ht := by
    rw [o.sign_transport φ J r b b' s hJ hc hf hb hb' ht, mul_left_comm]
  sign_reframe x y φ J r q b hJ hr hq hm ho hb := by
    rw [o.sign_reframe φ J r q b hJ hr hq hm ho hb]
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb' := by
    obtain ⟨T₀, hT₀⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb'
    refine ⟨max T₀ |R|, fun T hT ψ hψ => ?_⟩
    have hε : ε ψ = ε φ * ε φ' := (congrArg (@ε x z) (Orientation.eq_juxtapose_of_isOver_glue x.2 y.2
      z.2 hr hr' hs hs' ((le_max_right _ _).trans hT) hψ)).trans (hglue φ φ')
    rw [hT₀ T ((le_max_left _ _).trans hT) ψ hψ, hε]
    simp only [StripRep.gluingSign]
    split_ifs <;> push_cast <;> ring
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb' := by
    obtain ⟨w, hw, hc, h⟩ := FarFloer.Signs.exists_juxtapose_of_isSphereSum x.2 y.2 hr hr' hs
    have hε : ε φ' = ε φ := (congrArg (@ε x y) h.symm).trans ((hglue (x := x) (y := x) (z := y) _ φ).trans
      ((congrArg (· * ε φ) (hsphere x w hw hc)).trans (one_mul _)))
    rw [o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb', hε]

end Published2.OrientationSystem
