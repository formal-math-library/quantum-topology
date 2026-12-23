import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Sign
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Published2.OrientationSystem

/-!
# Tests of the change of a coherent system of orientations by signs

The changed system is equivalent to the old one in the sense of Ozsváth and Szabó, as nothing
changes over periodic classes; the signs of the disks from `x` to `y` are multiplied by
`σ(x) σ(y)`, and multiplying the generators by their signs carries one complex to the other.  On
the twisted bigon in the plane `ℂ²` the two systems are different.
-/

namespace Published2.OrientationSystemTest

open HeegaardFloer OrientationSystem Finsupp
open scoped Manifold ContDiff

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ) (σ τ : ↥(Tα ∩ Tβ) → ℤˣ)

/-- Two systems with the same signs are equal. -/
theorem ext_sign {o o' : CoherentOrientation 𝒥 Tα Tβ}
    (h : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) J r b,
      o.sign φ J r b = o'.sign φ J r b) : o = o' := by
  cases o
  cases o'
  simp only [CoherentOrientation.mk.injEq]
  funext x y φ J r b
  exact h x y φ J r b

/-- Trivial signs change nothing, and signs are multiplied when one changes twice. -/
theorem rescale_one_and_mul :
    rescale 1 o = o ∧ rescale σ (rescale τ o) = rescale (σ * τ) o := by
  refine ⟨ext_sign fun x y φ J r b => ?_, ext_sign fun x y φ J r b => ?_⟩
  · simp [rescale]
  · simp only [rescale, Pi.mul_apply, Units.val_mul]
    ring

/-- Reversing all generators at once changes nothing. -/
theorem rescale_neg_one : rescale (-1) o = o :=
  ext_sign fun x y φ J r b => by simp [rescale]

/-- Over a class from `x` to `y` the orientation is multiplied by the signs of both points. -/
theorem sign_rescale {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) :
    (σ x = σ y → (rescale σ o).sign φ J r b = o.sign φ J r b) ∧
      (σ x = -σ y → (rescale σ o).sign φ J r b = -o.sign φ J r b) := by
  constructor <;> intro h <;> rcases Int.units_eq_one_or (σ y) with hy | hy <;>
    simp [rescale, h, hy]

/-- The signs of the disks from `x` to `y` change by the signs of both points. -/
theorem diskSign_rescale {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (rescale σ o).diskSign J φ O = σ x * σ y * o.diskSign J φ O := by
  have key : ∀ (o : CoherentOrientation 𝒥 Tα Tβ) (σ : ↥(Tα ∩ Tβ) → ℤˣ) (ε : ℤ),
      o.HasDiskSign J φ O ε → (rescale σ o).HasDiskSign J φ O (σ x * σ y * ε) := by
    rintro o σ ε ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩
    exact ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩
  by_cases h : ∃ ε, o.HasDiskSign J φ O ε
  · obtain ⟨ε, hε⟩ := h
    rw [FloerAnalysis.Orientation.diskSign_eq _ hε,
      FloerAnalysis.Orientation.diskSign_eq _ (key o σ ε hε)]
  · have h' : ∀ ε, ¬ (rescale σ o).HasDiskSign J φ O ε := fun ε hε => h ⟨_, by
      have := key _ σ ε hε
      rwa [(rescale_one_and_mul o σ σ).2, show σ * σ = 1 from funext fun z =>
        Int.units_mul_self (σ z), (rescale_one_and_mul o σ σ).1] at this⟩
    push Not at h
    simp [CoherentOrientation.diskSign, h, h']

/-- The signed number of disks from `x` to `y` changes by the signs of both points. -/
theorem signedCount_rescale (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : ↥(Tα ∩ Tβ))
    (P : WhitneyClass Tα Tβ (x : X) y → Prop) :
    (rescale σ o).signedCount J x y P = σ x * σ y * o.signedCount J x y P := by
  rw [CoherentOrientation.signedCount, CoherentOrientation.signedCount, mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs
  · simp only [diskSign_rescale, mul_finsum_mem]
  · exact (mul_zero _).symm

/-- The map `x ↦ σ(x) x` of the free group on the generators in `G`, which is its own inverse. -/
noncomputable def signMap (G : Set ↥(Tα ∩ Tβ)) : (↥G →₀ ℤ) ≃ₗ[ℤ] (↥G →₀ ℤ) :=
  LinearEquiv.ofInvolutive (linearCombination ℤ fun x : ↥G => single x (σ x : ℤ)) fun c => by
    rw [← LinearMap.comp_apply]
    refine DFunLike.congr_fun (g := LinearMap.id) (lhom_ext' fun x => LinearMap.ext_ring ?_) c
    simp

omit [TopologicalSpace X] in
theorem signMap_single (G : Set ↥(Tα ∩ Tβ)) (x : ↥G) (n : ℤ) :
    signMap σ G (single x n) = single x (n * σ x) :=
  (linearCombination_single ℤ n x).trans (smul_single' n x _)

/-- **Equivalent systems have isomorphic complexes**: the map `x ↦ σ(x) x` carries the differential
of one to that of the other. -/
theorem signedDifferential_rescale (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ))
    (c : ↥G →₀ ℤ) :
    (rescale σ o).signedDifferential J P G (signMap σ G c) =
      signMap σ G (o.signedDifferential J P G c) := by
  rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
  refine DFunLike.congr_fun (lhom_ext' fun x => LinearMap.ext_ring ?_) c
  have hx : (σ x : ℤ) * σ x = 1 := Int.units_coe_mul_self (σ x)
  simp only [CoherentOrientation.signedDifferential, LinearMap.comp_apply, lsingle_apply,
    LinearEquiv.coe_coe, signMap_single, linearCombination_single, one_mul, one_smul]
  rw [AddEquivClass.map_finsum, smul_finsum]
  refine finsum_congr fun y => ?_
  rw [signMap_single, smul_single', signedCount_rescale, ← mul_assoc, ← mul_assoc, hx, one_mul,
    mul_comm]

/-- The changed system of a Heegaard diagram is equivalent to the old one, and their difference
in `Hom(H¹(Y; ℤ), ℤ/2)` vanishes. -/
theorem areEquivalent_rescale {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {m : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram m} (o : D.Orientations)
    (σ : D.Generator → ℤˣ) (G : Set D.Generator) :
    D.AreEquivalent o (rescale σ o) G ∧
      AnalyticDiagram.HasOrientationDifference o (rescale σ o) G 1 := by
  have key : ∀ (x : D.Generator) (n : ℤ), (σ x : ℤ) * σ x * n = n := fun x n => by
    rw [Int.units_coe_mul_self, one_mul]
  refine ⟨fun x _ φ J r b _ _ _ _ => (key x _).symm, ?_⟩
  intro x _ φ _ _ _ _ _ J _ r _ b _
  exact (key x _).trans (one_mul _).symm

open FloerTheory.ContactIndependence.TwistedBigon in
/-- A system that really changes: the twisted bigon of the plane `ℂ²` has a system, and reversing
one of the two corners of the bigon gives a different one. -/
theorem exists_rescale_ne :
    ∃ (o : CoherentOrientation {standardPath} realPlane twistedCylinder)
      (σ : ↥(realPlane ∩ twistedCylinder) → ℤˣ), rescale σ o ≠ o := by
  classical
  obtain ⟨o⟩ := nonempty_coherentOrientation_standardPath
  refine ⟨o, fun z => if z = startPoint then -1 else 1, fun h => ?_⟩
  have hs := o.sign_eq_one_or (x := startPoint) (y := endPoint) discClass standardPath linearRep _
    rfl isOver_linearRep (operator_standardPath ▸ isFraming_emptyBorder)
  have hr := (sign_rescale o (fun z => if z = startPoint then -1 else 1) (x := startPoint)
    (y := endPoint) discClass standardPath linearRep
    (FarFloer.ContactIndependence.emptyBorder 2)).2 (by simp [startPoint_ne_endPoint.symm])
  rw [h] at hr
  omega

end Published2.OrientationSystemTest
