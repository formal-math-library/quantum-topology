import Canon.Lemmas.Links3.HeegaardFloer.SymBigonClass
import Canon.Models.FloerAnalysis.SineBigonDifferential
import Canon.Published3.HeegaardFloer.HatCountedClass

/-!
# Tests for `Canon.Published3.HeegaardFloer.HatCountedClass`

* The coefficients of the hat differential are the numbers of disks in the counted classes.
* For a pointed diagram a class is counted when one is a Maslov index of it and zero a multiplicity
  at every basepoint.  The juxtaposition of two counted classes is not counted.
* The class of the half disc between the real axis and the unit circle is counted exactly when no
  basepoint lies in this half disc.  A class of disks from a point to itself is not counted.
* On the torus, the class of the bigon between a meridian and a sine wave is counted.
-/

namespace Published3.HatCountedClassSanity

open HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis FloerTheory.StripExamples Set
open scoped Manifold

variable (D : PointedDiagram) {x y : D.Generator}

/-- On a pointed diagram the index and the multiplicities are single valued. -/
theorem isHatCounted_iff (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y) :
    IsHatCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ 0 := by
  refine ⟨fun h => ⟨(h.1 1).2 rfl, fun i => (h.2 i 0).2 rfl⟩, fun h => ⟨fun μ =>
    ⟨fun hμ => isMaslovIndex_unique hμ h.1, fun hμ => hμ ▸ h.1⟩, fun i n =>
    ⟨fun hn => ?_, fun hn => hn ▸ h.2 i⟩⟩⟩
  exact DiagramClasses.hasClassMultiplicity_unique
    (fun k hk => D.w_notMem i (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => D.w_notMem i (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) hn (h.2 i)

/-- The coefficients of the hat differential count the disks of the counted classes. -/
theorem hatDifferential_single_apply (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    D.hatDifferential J (Finsupp.single x 1) y =
      ∑ᶠ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y)
        (_ : IsHatCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ),
        ((unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ).ncard : ZMod 2) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  refine (HatDifferential.single_apply x y).trans (finsum_congr fun φ => ?_)
  classical
  by_cases h : IsHatCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ
  · rw [finsum_eq_if, if_pos h]
    exact if_pos ⟨(h.1 1).2 rfl, fun μ hμ => (h.1 μ).1 hμ, h.2⟩
  · rw [finsum_eq_if, if_neg h]
    exact if_neg fun h' => h ⟨fun μ => ⟨h'.2.1 μ, fun hμ => hμ ▸ h'.1⟩, h'.2.2⟩

/-- The juxtaposition of two counted classes has index two, so that it is not counted. -/
theorem not_isHatCounted_juxtapose {z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1}
    (hφ : IsHatCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hψ : IsHatCounted (range ∘ D.lower) (range ∘ D.upper) D.w ψ) :
    ¬ IsHatCounted (range ∘ D.lower) (range ∘ D.upper) D.w (juxtapose φ ψ) := fun h =>
  absurd ((h.1 2).1 (juxtapose_wFree_index_two hφ.2 ((hφ.1 1).2 rfl) hψ.2 ((hψ.1 1).2 rfl)).2)
    (by decide)

/-! ### Examples -/

/-- The class of the upper half of the unit disc is counted when no basepoint lies in it. -/
theorem isHatCounted_symBigonClass_iff {k : ℕ} (w : Fin k → ℂ)
    (hw : ∀ i, ‖w i‖ ≠ 1 ∧ (w i).im ≠ 0) :
    IsHatCounted axis arc w symBigonClass ↔ ∀ i, ¬ (‖w i‖ < 1 ∧ 0 < (w i).im) := by
  classical
  refine ⟨fun h i hi => ?_, fun h => ⟨isMaslovIndex_symBigonClass_iff, fun i n => ?_⟩⟩
  · have h1 := (isClassMultiplicity_symBigonClass_iff_ite (hw i).1 (hw i).2 0).1 ((h.2 i 0).2 rfl)
    exact zero_ne_one (h1.trans (if_pos hi))
  · rw [isClassMultiplicity_symBigonClass_iff_ite (hw i).1 (hw i).2, if_neg (h i)]

/-- A class of disks from a point to itself has index zero, so that it is not counted. -/
theorem not_isHatCounted_self {k : ℕ} (w : Fin k → ℂ) {x : ℂ}
    (φ : WhitneyClass (torus axis) (torus arc) (symPlane fun _ => x) (symPlane fun _ => x)) :
    ¬ IsHatCounted axis arc w φ := fun h =>
  one_ne_zero ((isMaslovIndex_self_iff φ 1).1 ((h.1 1).2 rfl))

/-- On a torus with the basepoint below it, the bigon between a meridian and a sine wave is
counted. -/
theorem isHatCounted_bigonClass :
    IsHatCounted (range ∘ SineBigon.diagram.lower) (range ∘ SineBigon.diagram.upper)
      SineBigon.diagram.w SineBigon.bigonClass :=
  ⟨SineBigon.isMaslovIndex_bigonClass_iff, fun _ => SineBigon.hasClassMultiplicity_bigonClass_iff⟩

end Published3.HatCountedClassSanity
