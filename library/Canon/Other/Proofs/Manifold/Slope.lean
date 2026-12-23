import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas

/-!
# Slopes

A slope on a torus is an isotopy class of unoriented non-trivial simple closed curves. On the
standard torus `S¹ × S¹`, seen as the boundary of the solid torus, the curve `p μ + q λ` has
slope `p / q ∈ ℚ ∪ {∞}`.
-/

noncomputable section

open Topology OnePoint

namespace Canon

variable {T : Type*} [TopologicalSpace T]

/-- A non-trivial simple closed curve: a subset which is the image of an embedded circle that is
not null-homotopic.

-/
def IsNontrivialSimpleClosedCurve (C : Set T) : Prop :=
  ∃ c : C(Circle, T), IsEmbedding c ∧ Set.range c = C ∧ ¬ c.Nullhomotopic

/-- Isotopy of non-trivial simple closed curves on the torus, as a setoid. -/
def slopeSetoid :
    Setoid {C : Set Torus // IsNontrivialSimpleClosedCurve C} where
  r C C' := AreAmbientIsotopic C.1 C'.1
  iseqv := ⟨fun C => .refl C.1, .symm, .trans⟩

/-- A slope on the torus: an isotopy class of unoriented non-trivial simple closed curves.

-/
def Slope : Type := Quotient slopeSetoid

/-- A subset represents a slope when it is a non-trivial simple closed curve of that class.
-/
def Slope.IsRepresentedBy (s : Slope) (C : Set Torus) : Prop :=
  ∃ h : IsNontrivialSimpleClosedCurve C, Quotient.mk slopeSetoid ⟨C, h⟩ = s

/-- The closed curve `p μ + q λ` on the standard torus, `z ↦ (z ^ q, z ^ p)`.

-/
def torusCurve (p q : ℤ) : C(Circle, Torus) :=
  ⟨fun z => (z ^ q, z ^ p), by fun_prop⟩

lemma torusCurve_injective {p q : ℤ} (h : IsCoprime p q) :
    Function.Injective (torusCurve p q) := by
  intro z w hzw
  simp only [torusCurve, ContinuousMap.coe_mk, Prod.mk.injEq] at hzw
  obtain ⟨a, b, hab⟩ := h
  have key : ∀ u : Circle, u = (u ^ p) ^ a * (u ^ q) ^ b := fun u => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add,
      show p * a + q * b = 1 by rw [← hab]; ring, zpow_one]
  rw [key z, key w, hzw.1, hzw.2]

lemma isNontrivialSimpleClosedCurve_range_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    IsNontrivialSimpleClosedCurve (Set.range (torusCurve p q)) := by
  refine ⟨torusCurve p q, ((torusCurve p q).continuous.isClosedEmbedding
    (torusCurve_injective h)).isEmbedding, rfl, fun hn => ?_⟩
  have hq := Circle.eq_zero_of_nullhomotopic_zpow (n := q) (fun _ => rfl)
    (hn.comp_right ContinuousMap.fst)
  have hp := Circle.eq_zero_of_nullhomotopic_zpow (n := p) (fun _ => rfl)
    (hn.comp_right ContinuousMap.snd)
  subst hp hq
  simp [IsCoprime] at h

namespace Slope

/-- The slope of the curve `p μ + q λ` on the standard torus, for coprime `p` and `q`.
-/
def ofCoprime (p q : ℤ) (h : IsCoprime p q) : Slope :=
  Quotient.mk _ ⟨_, isNontrivialSimpleClosedCurve_range_torusCurve h⟩

/-- The slope `r = p / q ∈ ℚ ∪ {∞}` on the standard torus, that of `p μ + q λ`.

-/
def ofRat : OnePoint ℚ → Slope
  | ∞ => ofCoprime 1 0 isCoprime_one_left
  | (r : ℚ) => ofCoprime r.num r.den (Rat.isCoprime_num_den r)

/-- The slope of the meridian, which bounds a disc in the solid torus.
-/
def meridian : Slope := ofRat ∞

end Slope

end Canon
