import Canon.Lemmas.Links2.HatFloer.PlaneOrientation
import Canon.Lemmas.Links2.HatFloer.Twist
import Canon.Published2.HatFloer.ClassCount
import Canon.Published2.HatFloer.Differential

/-!
# Tests for the signed number of holomorphic disks in a class

* In the plane, between the real axis and the unit circle, the class of the bigon has the number `1`
  or `-1`, and the other classes from `-1` to `1`, and all those from `1` to `-1`, have none.
* Signs of the generators change the system of orientations, and the numbers by the signs of the two
  ends. So the bigon has both numbers, for two systems.
* The numbers of the single classes add up to the coefficients of the hat differential.
* Modulo two the number is that of the disks.
-/

namespace Published2.HatFloer.ClassCountTests

open HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation Set
open scoped Manifold ContDiff

section Plane

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
  (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)

/-- The bigon is one disk, with a sign. -/
theorem isUnit_classCount_bigonClass
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    IsUnit (classCount o standardStructure (x := genMinus) (y := genPlus) bigonClass) := by
  obtain ⟨ε, hε, -⟩ := existsUnique_sign_bigon o hJ
  have h : IsUnit ε := by
    obtain ⟨hJ, -, -, -, r, b, hr, -, -, -, -, hb, -, rfl⟩ := id hε
    exact Int.isUnit_iff.2 (o.sign_eq_one_or _ _ r b hJ hr.1 hb)
  unfold classCount
  rw [unparametrizedModuli_bigonClass, finsum_mem_singleton]
  exact (diskSign_eq o hε).symm ▸ h

/-- There is no disk in the other classes. -/
theorem classCount_of_ne_bigonClass
    {φ : WhitneyClass realAxisTorus puncturedCircleTorus (genMinus : Fin 1 → ℂ) genPlus}
    (hφ : φ ≠ bigonClass) :
    classCount o standardStructure (x := genMinus) (y := genPlus) φ = 0 := by
  unfold classCount
  rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ, finsum_mem_empty]

/-- There is no disk in the opposite direction. -/
theorem classCount_reversed
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (genPlus : Fin 1 → ℂ) genMinus) :
    classCount o standardStructure (x := genPlus) (y := genMinus) φ = 0 := by
  unfold classCount
  rw [unparametrizedModuli_reversed_eq_empty φ, finsum_mem_empty]

end Plane

section Count

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : ↥(Tα ∩ Tβ)}

/-- Signs `c` of the generators change the system of orientations, and the number of disks in a
class by the signs of the two ends. -/
theorem classCount_twist (c : ↥(Tα ∩ Tβ) → ℤˣ) (φ : WhitneyClass Tα Tβ (x : X) y) :
    classCount (twist o c) J φ = ((c x * c y : ℤˣ) : ℤ) * classCount o J φ := by
  simp only [classCount, diskSign_twist]
  exact (mul_finsum_mem _ _).symm

/-- Both numbers of the bigon occur: for each sign there is a coherent system of orientations for
which the bigon counts with this sign. -/
theorem exists_classCount_bigonClass (ε : ℤˣ) :
    ∃ o : CoherentOrientation
      ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)))
      realAxisTorus puncturedCircleTorus,
      classCount o standardStructure (x := genMinus) (y := genPlus) bigonClass = ε := by
  classical
  obtain ⟨o⟩ := nonempty_coherentOrientation_plane
  obtain ⟨δ, hδ⟩ := isUnit_classCount_bigonClass o rfl
  refine ⟨twist o fun z => if z = genMinus then ε * δ else 1,
    (classCount_twist o _ (x := genMinus) (y := genPlus) _ bigonClass).trans ?_⟩
  rw [if_pos rfl, if_neg genMinus_ne_genPlus.symm, ← hδ, ← Units.val_mul, mul_one, mul_assoc,
    Int.units_mul_self, mul_one]

/-- Finitely many disks that all have signs are counted modulo two by their number. -/
theorem classCount_mod_two {φ : WhitneyClass Tα Tβ (x : X) y}
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ).Finite)
    (h : ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      o.HasDiskSign J φ O 1 ∨ o.HasDiskSign J φ O (-1)) :
    (classCount o J φ : ZMod 2) =
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ).ncard := by
  rw [classCount, finsum_mem_eq_finite_toFinset_sum _ hfin, Int.cast_sum,
    Set.ncard_eq_toFinset_card _ hfin, Finset.cast_card]
  refine Finset.sum_congr rfl fun O hO => ?_
  rcases h O (hfin.mem_toFinset.1 hO) with h' | h' <;> rw [diskSign_eq o h'] <;> rfl

/-- A coefficient of a differential of the library is the sum of the numbers of disks in the classes
that the differential counts. -/
theorem signedDifferential_single_apply
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) {G : Set ↥(Tα ∩ Tβ)}
    (hG : G.Finite) (x y : G) : o.signedDifferential J P G (Finsupp.single x 1) y =
      ∑ᶠ (φ : WhitneyClass Tα Tβ (x.1 : X) y.1) (_ : P x y φ), classCount o J φ := by
  classical
  have := hG.fintype
  rw [CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finset.sum_eq_single y
    (fun z _ h => Finsupp.single_eq_of_ne' h) (fun h => absurd (Finset.mem_univ y) h),
    Finsupp.single_eq_same]
  exact finsum_congr fun φ => finsum_eq_if.symm

end Count

/-- A coefficient of the hat differential is the sum of the numbers of disks in the classes of index
one that avoid the basepoints. -/
theorem hatDifferential_single_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} {a b : Fin d → Set S}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b)) (w : Fin k → S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    {G : Set ↥(torus a ∩ torus b)} (hG : G.Finite) (x y : G) :
    hatDifferential a b w o J G (Finsupp.single x 1) y =
      ∑ᶠ (φ : WhitneyClass (torus a) (torus b) (x.1 : SymmetricProductSpace S d) y.1)
        (_ : (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0),
        classCount o J φ :=
  signedDifferential_single_apply o J
    (fun _ _ φ => (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) ∧
      ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0) hG x y

end Published2.HatFloer.ClassCountTests
