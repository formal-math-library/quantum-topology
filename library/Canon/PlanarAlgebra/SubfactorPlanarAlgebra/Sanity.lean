/-
Tests for subfactor planar algebras.
-/
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra
import Canon.PlanarAlgebra.Star.Sanity
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Form
import Canon.Lemmas.PlanarAlgebra.ChargeCStar
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Subfactor
import Canon.Lemmas.PlanarAlgebra.SubfactorNonExamples
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for subfactor planar algebras

The planar algebra of tensors on `n` colours is a subfactor planar algebra with loop parameter
`n`.  The planar algebra on the scalars presented by a unit raised to the charge is none when the
unit is minus one, where it is planar and spherical but not positive, and none when the unit is a
positive number other than one, where it is a C*-planar algebra with two different loop values
and with unequal left and right traces.  In every subfactor planar algebra the levels are
finite-dimensional, the two spaces without marked points are lines, the forms are positive
definite, the two closures agree and the two loops have one value, a real number at least one.
Every subfactor planar algebra on shaded spaces gives one in this sense.
-/

namespace PlanarAlgebraB

universe u v

namespace SubfactorSanity

open BasicSanity StarSanity

section Examples

variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

/-- Tensors on the colours `I` are a subfactor planar algebra. -/
theorem tensor_isSubfactorPlanarAlgebra : (tensor ℂ I).IsSubfactorPlanarAlgebra :=
  ⟨⟨(tensor_isCStar ℂ I).1.1, (tensor_isCStar ℂ I).1.2.1⟩, tensor_isCStar ℂ I,
    tensor_isSpherical ℂ I⟩

/-- Their loop parameter, for either shading, is the number of colours. -/
theorem tensor_loopParameter (s : Bool) : (tensor ℂ I).loopParameter s = (Fintype.card I : ℂ) :=
  tensor_partitionFunction_loop ℂ I s

end Examples

section Charged

variable {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)]

/-- A C*-planar algebra that is not spherical is no subfactor planar algebra: here the two loops
have the values `r` and `r⁻¹`. -/
theorem ofCharge_not_isSubfactorPlanarAlgebra (c : ℂˣ) {r : ℝ} (hr : 0 < r)
    (hc : (c : ℂ) = (r : ℂ)) (h1 : r ≠ 1) :
    (Presentation.ofCharge L c).IsCStar ∧
      ¬ (Presentation.ofCharge L c).IsSubfactorPlanarAlgebra :=
  ⟨Presentation.ofCharge_isCStar L c hr hc, fun h =>
    (charged_isCStar_not_isSpherical L c hr hc h1).2.1 h.isSpherical⟩

/-- A spherical planar algebra whose loops are minus one is no subfactor planar algebra. -/
theorem ofCharge_neg_one_not_isSubfactorPlanarAlgebra :
    (Presentation.ofCharge (K := ℂ) L (-1)).IsSpherical ∧
      ¬ (Presentation.ofCharge (K := ℂ) L (-1)).IsSubfactorPlanarAlgebra :=
  ⟨Presentation.ofCharge_isSpherical L _ inv_neg_one.symm,
    fun h => charged_neg_one_not_isCStar L h.isCStar⟩

end Charged

section OnePropertyShort

open StarModels

/-- The zero algebras, spherical and non-degenerate with a form that is nowhere negative, are no
subfactor planar algebra: the levels without marked points are not lines. -/
theorem zeroModel_not_isSubfactorPlanarAlgebra :
    zeroModel.IsSpherical ∧ zeroModel.IsNondegenerate ∧ ¬ zeroModel.IsSubfactorPlanarAlgebra :=
  ⟨zeroModel_spec.1, zeroModel_spec.2.2.1, fun h => zeroModel_spec.2.2.2.2.2 h.isCStar.1⟩

/-- A spherical non-degenerate planar algebra with a positive form whose maps do not respect the
adjoints of the levels is no subfactor planar algebra. -/
theorem swapped_not_isSubfactorPlanarAlgebra :
    swapped.IsPlanar ∧ swapped.IsSpherical ∧ swapped.IsNondegenerate ∧
      ¬ swapped.IsSubfactorPlanarAlgebra :=
  ⟨swapped_spec.2.1, swapped_spec.1, swapped_spec.2.2.2.1,
    fun h => swapped_spec.2.2.2.2.2 h.isCStar.2.2.2.1⟩

/-- A spherical planar star algebra whose form is positive semidefinite and not definite is no
subfactor planar algebra: tensors over the complex dual numbers have a box all of whose closures
vanish. -/
theorem dualC_not_isSubfactorPlanarAlgebra :
    dualC.IsPlanar ∧ dualC.IsSpherical ∧
      (∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB DualLabel false k k)), ∃ r : ℝ, 0 ≤ r ∧
        dualC.partitionFunction (shade false k)
          (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
            (r : ℂ)) ∧
      ¬ dualC.IsSubfactorPlanarAlgebra :=
  ⟨dualC_spec.2.1, dualC_spec.1, dualC_spec.2.2.2.2.1,
    fun h => dualC_spec.2.2.2.2.2 h.isCStar.2.2.1⟩

end OnePropertyShort

section Properties

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)]
  [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)] [∀ k, StarModule ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-- The levels are finite-dimensional and the two spaces without marked points are lines. -/
theorem finite_and_finrank_eq_one (h : Φ.IsSubfactorPlanarAlgebra) :
    (∀ k, Module.Finite ℂ (P k)) ∧ Module.finrank ℂ (P 0) = 1 ∧
      Module.finrank ℂ (Φ.straight 1 1) = 1 :=
  ⟨h.isCStar.2.1, h.finrank_eq_one.1, h.finrank_eq_one.2⟩

/-- The form `⟨x, y⟩ = Z(y* x closed up)` is Hermitian and positive definite at every boundary,
with the marked region of either shading when there are no marked points. -/
theorem levelForm_pos (h : Φ.IsSubfactorPlanarAlgebra) (a : AnnularTL.ShadedObj)
    (x y : Φ.levelSpace a) : Φ.levelForm y x = star (Φ.levelForm x y) ∧
      (x ≠ 0 → ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : ℂ)) :=
  ⟨Presentation.IsCStar.levelForm_conj h.isCStar x y,
    Presentation.IsCStar.levelForm_pos h.isCStar x⟩

/-- The closures around the left and around the right have the same partition function. -/
theorem partitionFunction_closure_eq (h : Φ.IsSubfactorPlanarAlgebra) (k : ℕ) (s : Bool)
    (T : TangleB L s k k) :
    Φ.partitionFunction s (MonoidAlgebra.of ℂ _ (TangleB.closure k T)) =
      Φ.partitionFunction (shade s k) (MonoidAlgebra.of ℂ _ (TangleB.closureLeft k T)) :=
  IsSpherical.partitionFunction_closure_eq_closureLeft h.isSpherical k s T

/-- Every level is semisimple. -/
theorem isSemisimpleRing (h : Φ.IsSubfactorPlanarAlgebra) (k : ℕ) : IsSemisimpleRing (P k) :=
  StarSanity.IsCStar.isSemisimpleRing h.isCStar k

/-- Closed up around either side, `y* y` has a positive value unless `y` presents zero. -/
theorem partitionFunction_star_mul_self_pos (h : Φ.IsSubfactorPlanarAlgebra) (k : ℕ)
    (y : MonoidAlgebra ℂ (TangleB L false k k)) (hy : Φ.toFun k y ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ Φ.partitionFunction false
      (MonoidAlgebra.mapDomain (TangleB.closure k) (TangleB.starCombination y * y)) = (r : ℂ)) ∧
      ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
          (r : ℂ) :=
  ⟨StarSanity.IsCStar.partitionFunction_closure_star_mul_self_pos h.isCStar k y hy,
    StarSanity.IsCStar.partitionFunction_closureLeft_star_mul_self_pos h.isCStar k y hy⟩

/-- Positive definiteness contains non-degeneracy and positivity: a spherical planar star algebra
with finite-dimensional levels is a subfactor planar algebra once its closures of `y* y` are
positive for every `y` that does not present zero. -/
theorem isSubfactorPlanarAlgebra_of_pos (hp : Φ.IsPlanar) (hs : Φ.IsSpherical)
    (hf : ∀ k, Module.Finite ℂ (P k))
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    (hpos : ∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB L false k k)), Φ.toFun k y ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction false
        (MonoidAlgebra.mapDomain (TangleB.closure k) (TangleB.starCombination y * y)) = (r : ℂ)) :
    Φ.IsSubfactorPlanarAlgebra := by
  refine ⟨⟨hp.1, hp.2.1⟩, (StarSanity.isCStar_iff_closure Φ).2
    ⟨hp, hf, StarSanity.isNondegenerate_of_closure_pos Φ hp hpos, hstar, fun k y => ?_⟩, hs⟩
  by_cases hy : Φ.toFun k y = 0
  · refine ⟨0, le_rfl, Eq.trans ?_ Complex.ofReal_zero.symm⟩
    exact Presentation.IsPlanar.closureValue_eq_zero hp k _
      (Φ.toFun_mapDomain_closure_eq_zero k _ (by rw [map_mul, hy, mul_zero]))
  · obtain ⟨r, hr, e⟩ := hpos k y hy
    exact ⟨r, hr.le, e⟩

/-- The two loops have one value, a real number that is at least one. -/
theorem exists_loopParameter_eq (h : Φ.IsSubfactorPlanarAlgebra) :
    ∃ δ : ℝ, 1 ≤ δ ∧ ∀ s, Φ.loopParameter s = (δ : ℂ) := by
  obtain ⟨δ, hδ, e⟩ := Presentation.IsCStar.exists_one_le_loopParameter h.isCStar h.isSpherical
  refine ⟨δ, hδ, fun s => ?_⟩
  cases s
  · exact e
  · exact (Presentation.IsSpherical.loopParameter_eq h.isSpherical).symm.trans e

end Properties

/-- A subfactor planar algebra on shaded spaces gives one in this sense: its levels are the
spaces `P (+, n)` with their products, units, adjoints, inclusions and traces, a box labelled by
an element is that element, and the loop parameter is the loop value. -/
theorem exists_of_shaded {P : ShadedPlanar.Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : ShadedPlanar.Operations P} {δ : ℝ}
    (h : ShadedPlanar.IsSubfactor O δ) :
    ∃ (Q : ℕ → Type u) (_ : ∀ n, Ring (Q n)) (_ : ∀ n, StarRing (Q n))
      (_ : ∀ n, Algebra ℂ (Q n)) (_ : ∀ n, StarModule ℂ (Q n))
      (incl : ∀ n, Q n →ₐ[ℂ] Q (n + 1)) (e : ∀ n, P (false, n) ≃ₗ[ℂ] Q n)
      (Φ : Presentation ℂ Q Q incl),
      Φ.IsSubfactorPlanarAlgebra ∧ (∀ s, Φ.loopParameter s = δ) ∧
      (∀ n, e n (O.unit false n) = 1) ∧
      (∀ n a b, e n (O.mul a b) = e n a * e n b) ∧
      (∀ n a, e n (O.star a) = star (e n a)) ∧
      (∀ n a, e (n + 1) (O.incl a) = incl n (e n a)) ∧
      (∀ n a, Φ.toFun n (MonoidAlgebra.of ℂ _ (TangleB.box (e n a))) = e n a) ∧
      ∀ n a, Φ.partitionFunction false
        (MonoidAlgebra.of ℂ _ (TangleB.closure n (TangleB.box (e n a)))) = O.rightTrace a :=
  PlanarEmbedding.exists_presentation_of_isSubfactor h

end SubfactorSanity

end PlanarAlgebraB
