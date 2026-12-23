import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Mathlib.Analysis.Complex.Basic

/-!
# Wedges of Moore spectra

The Moore space of a cyclic group `ℤ/m` is a disc with a map of degree `m` on its boundary circle,
and for `m = 0` this quotient is the sphere of dimension two. A finite wedge of suspensions of
these spaces, with a shift, is a wedge of Moore spectra.
-/

noncomputable section

namespace Canon

namespace LinkHomology

/-- Identifies two points of the boundary circle with the same `m`-th power. -/
def MooreRel (m : ℕ) (z w : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ‖(z : ℂ)‖ = 1 ∧ ‖(w : ℂ)‖ = 1 ∧ (z : ℂ) ^ m = (w : ℂ) ^ m

/-- The Moore space of the cyclic group `ℤ/m`: the unit disc with two points of the boundary
circle identified when their `m`-th powers agree. For `m ≥ 1` its only reduced homology is `ℤ/m`
in degree one; for `m = 0` it is the two-sphere, with `ℤ` in degree two.


-/
def mooreSpace (m : ℕ) : TopCat.{0} :=
  TopCat.of (Quot (MooreRel m))

/-- The base point of a Moore space: the class of `1`. -/
def mooreSpaceBase (m : ℕ) : mooreSpace m :=
  Quot.mk _ ⟨1, by simp⟩

/-- Identifies the base points of the summands with the base point of the wedge. -/
def WedgeRel {ι : Type} (X : ι → TopCat.{0}) (x₀ : ∀ a, X a) (p q : (Σ a, X a) ⊕ PUnit.{1}) :
    Prop :=
  ∃ a, p = .inl ⟨a, x₀ a⟩ ∧ q = .inr PUnit.unit

/-- The wedge sum of based spaces: their disjoint union and a base point, with all their base
points identified with it.

-/
def basedWedge {ι : Type} (X : ι → TopCat.{0}) (x₀ : ∀ a, X a) : TopCat.{0} :=
  TopCat.of (Quot (WedgeRel X x₀))

/-- The base point of a wedge sum. -/
def basedWedgeBase {ι : Type} (X : ι → TopCat.{0}) (x₀ : ∀ a, X a) : basedWedge X x₀ :=
  Quot.mk _ (.inr PUnit.unit)

/-- The formal desuspension by `d` of a finite wedge of iterated suspensions of Moore spaces of
cyclic groups, the `a`-th summand being `Σ^(N a) M(ℤ/m a)`. -/
def mooreWedge {s : ℕ} (m N : Fin s → ℕ) (d : ℤ) : DesuspendedSpace where
  space := basedWedge (fun a => iteratedSuspension (N a) (mooreSpace (m a)) (mooreSpaceBase (m a)))
    fun a => IteratedSuspension.base (N a) (mooreSpace (m a)) (mooreSpaceBase (m a))
  topologicalSpace := inferInstance
  base := basedWedgeBase _ _
  shift := d

/-- A formal desuspension is a wedge of Moore spectra: it is stably equivalent to a desuspension
of a finite wedge of suspensions of Moore spaces of cyclic groups.


-/
def IsWedgeOfMooreSpectra (P : DesuspendedSpace) : Prop :=
  ∃ (s : ℕ) (m N : Fin s → ℕ) (d : ℤ), AreStablyEquivalent P (mooreWedge m N d)

end LinkHomology

end Canon

end
