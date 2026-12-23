/-
Tests for `Canon.Published2.HatRegular`.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Lemmas.Links2.PlaneBigon
import Canon.Lemmas.Links2.SpikedBigon
import Canon.Published2.HatRegular
import Canon.Published2.RegularDisk.Sanity

/-!
# Tests for paths that are regular for the hat complex

* A path whose moduli spaces are all cut out transversally, in the sense of the library, is regular
  for the hat complex, whatever the basepoints.  For a regular path the library's condition holds at
  every class between two different points that avoids the basepoints.
* More basepoints ask for less.
* The complex structure is regular for a meridian and a longitude of the torus, the diagram of
  genus one of the three-sphere, and for the real axis and the unit circle in the plane, where the
  bigon in the upper half disc is one of the disks asked about.
* When the real axis has a second branch through the origin, the bigon is not regular and the
  complex structure fails the condition; it satisfies it again when a basepoint lies in the bigon.
* For the real axis met by itself the complex structure is regular, as all its disks are constant,
  though the constant disks are not regular.
-/

namespace Published2.HatRegularSanity

open HeegaardFloer FloerAnalysis FloerTheory.StripExamples Set Metric
open scoped Manifold ContDiff

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k l : ℕ} {a b : Fin d → Set S} {w : Fin l → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A path with transversally cut out moduli spaces is regular for the hat complex. -/
theorem isHatRegular_of_isTransverseStripFamily
    (h : IsTransverseStripFamily (fun s _ => J s) (torus a) (torus b)) : IsHatRegular a b w J :=
  fun x hx y hy φ _ u hu _ => RegularDiskSanity.isTransverseStripFamily_iff.1 h x hx y hy φ u
    ((ContinuationSanity.continuationModuli_const J φ).superset hu)

/-- The moduli spaces of the disks between two different points that avoid the basepoints are cut
out transversally. -/
theorem isTransverseClass (h : IsHatRegular a b w J) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) (hxy : x ≠ y)
    (φ : WhitneyClass (torus a) (torus b) x y) (hφ : IsWFree a b w φ) :
    IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk a b J φ := by
  intro u hu
  obtain ⟨ψ, hψ, hr⟩ := h x hx y hy φ hφ u hu ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, by
    obtain ⟨-, hW, -⟩ := hu
    rw [hW.1 _ rfl, hW.2.1 _ rfl]
    exact hxy⟩
  obtain rfl := RegularDiskSanity.eq_of_mem_continuationModuli hψ
    ((ContinuationSanity.continuationModuli_const J φ).superset hu)
  exact hr

/-- A path that is regular for some of the basepoints is regular for all of them. -/
theorem isHatRegular_of_comp (f : Fin k → Fin l) (h : IsHatRegular a b (w ∘ f) J) :
    IsHatRegular a b w J :=
  fun x hx y hy φ hφ => h x hx y hy φ fun i => hφ (f i)

end General

/-- The complex structure is regular for the diagram of genus one of the three-sphere, a meridian
and a longitude of the torus. -/
theorem isHatRegular_torus {l : ℕ} (x₀ y₀ : ℝ) (w : Fin l → AngleTorus) :
    IsHatRegular (TorusModel.meridian (Circle.exp y₀)) (TorusModel.longitude (Circle.exp x₀)) w
      fun _ => complexStructure (SymmetricProductSpace AngleTorus 1) := by
  rintro x - y - φ - u ⟨-, hW, -, hu⟩ ⟨z, z', hz⟩
  rw [TorusDiscs.eq_const x₀ y₀ hW hu] at hz
  exact absurd rfl hz

/-- The complex structure is regular for the real axis and the unit circle of the plane. -/
theorem isHatRegular_bigon {l : ℕ} (w : Fin l → ℂ) : IsHatRegular axis arc w (symFamily 0) :=
  isHatRegular_of_isTransverseStripFamily isTransverseStripFamily_symBigon

/-- There the bigon in the upper half disc is a disk that avoids a basepoint in the lower half. -/
theorem exists_disk : ∃ x ∈ torus axis ∩ torus arc, ∃ y ∈ torus axis ∩ torus arc,
    ∃ φ : WhitneyClass (torus axis) (torus arc) x y,
      IsWFree axis arc (fun _ : Fin 1 => -Complex.I / 2) φ ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (symFamily 0) (torus axis) (torus arc) x y φ,
          ∃ z z', u z ≠ u z' := by
  obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 PlaneBigon.ncard_unparametrizedModuli_bigon
  obtain ⟨u, hu, -⟩ := hO.ge rfl
  refine ⟨_, PlaneBigon.point_mem (Or.inl rfl), _, PlaneBigon.point_mem (Or.inr rfl),
    PlaneBigon.bigon, fun _ n => PlaneBigon.isClassMultiplicity_bigon_iff_of_im_neg (by norm_num)
      (by norm_num) n, u, hu, ⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, fun h => ?_⟩
  obtain ⟨-, hW, -⟩ := hu
  rw [hW.1 _ rfl, hW.2.1 _ rfl] at h
  have := congrFun ((CoefficientDiffeomorph.plane ω).injective h) 0
  norm_num at this

/-- When the real axis has a second branch through the origin, the complex structure is not regular:
the bigon has no frame there. -/
theorem not_isHatRegular_spiked : ¬ IsHatRegular spikedAxis arc Fin.elim0 (symFamily 0) := by
  intro h
  obtain ⟨x, hx, y, hy, φ, u, hu, hne, hno⟩ := SpikedBigon.exists_not_isOver
  obtain ⟨ψ, hψ, r, hr, hmap, -⟩ := h x hx y hy φ (fun i => i.elim0) u hu hne
  obtain rfl := RegularDiskSanity.eq_of_mem_continuationModuli hψ
    ((ContinuationSanity.continuationModuli_const _ φ).superset hu)
  exact hno r hr hmap

/-- With a basepoint in the bigon it is regular, as no disk but the constant ones avoids it. -/
theorem isHatRegular_spiked :
    IsHatRegular spikedAxis arc (fun _ : Fin 1 => 3 / 4 * Complex.I) (symFamily 0) := by
  rintro x hx y hy φ hφ u ⟨-, hW, -, hu⟩ ⟨z, z', hz⟩
  obtain rfl := SpikedBigon.eq_of_isWFree hx hy hφ
  exact absurd (SpikedBigon.eq_of_spiked hW hu z z') hz

/-- For the real axis met by itself the complex structure is regular, although its constant disks
are not. -/
theorem isHatRegular_axis : IsHatRegular axis axis Fin.elim0 (symFamily 0) ∧
    ¬ IsTransverseStripFamily symFamily (torus axis) (torus axis) := by
  refine ⟨?_, SpikedBigon.not_isTransverseStripFamily_axis⟩
  rintro x - y - φ - u ⟨-, hW, -, hu⟩ ⟨z, z', hz⟩
  exact absurd (SpikedBigon.eq_of_axis hW hu z z') hz

end Published2.HatRegularSanity
