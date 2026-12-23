import Canon.Lemmas.ThreeDIndex.ConedFigureEight
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Published2.CuspWeights
import Canon.ThreeDIndex.CuspTriangulation.Sanity

/-!
# Tests for the corner weights of cycles on the cusps
-/

namespace Published2.CuspWeightsTests

open CuspWeights Equiv TuraevViro TuraevViro.GluedTetrahedra
open IdealExamples IndexExamples

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The signed numbers of arcs of a normal multicurve. -/
theorem cornerTurning_mem (γ : T.NormalMulticurve) : γ.cornerTurning ∈ closedWeights T :=
  ⟨fun t a => by simp [NormalMulticurve.cornerTurning, γ.arcs_self, signedCount], fun t a c h => by
    simp [NormalMulticurve.cornerTurning, γ.arcs_ideal t a c h, signedCount],
      γ.sideFlux_mem_peripheralCycles⟩

/-- The circles that link the vertices of the cusp triangulation. -/
theorem vertexWeight_mem (hT : T.IsOrientedIdeal) (u : T.CuspVertex → ℤ) :
    T.vertexWeight u ∈ closedWeights T :=
  ⟨fun t a => by simp [vertexWeight], fun t a _ h => absurd (hT.1 t a) h,
    CuspTriangulationSanity.peripheralBoundaries_le hT ⟨u, rfl⟩⟩

/-- Every cycle on the cusps comes from corner weights. -/
theorem exists_sideFlux_eq {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles) :
    ∃ w ∈ closedWeights T, T.sideFlux w = φ := by
  let σ : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
  let w : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a c =>
    if c = σ a 3 then φ t a (σ a 2) else if c = σ a 2 then -φ t a (σ a 3) else 0
  have hσ : ∀ a, σ a 0 = a ∧ a ≠ σ a 2 ∧ a ≠ σ a 3 ∧ σ a 1 ≠ σ a 2 ∧ σ a 1 ≠ σ a 3 ∧
    σ a 2 ≠ σ a 3 := by
    decide
  have key : ∀ π : Perm (Fin 4), Perm.sign π = 1 →
      π 1 = σ (π 0) 1 ∧ π 2 = σ (π 0) 2 ∧ π 3 = σ (π 0) 3 ∨
        π 1 = σ (π 0) 2 ∧ π 2 = σ (π 0) 3 ∧ π 3 = σ (π 0) 1 ∨
          π 1 = σ (π 0) 3 ∧ π 2 = σ (π 0) 1 ∧ π 3 = σ (π 0) 2 := by
    decide +kernel
  have hs : ∀ f : Fin 4 → ℤ, ∀ a, ∑ b, f b = f (σ a 0) + f (σ a 1) + f (σ a 2) + f (σ a 3) := by
    intro f a
    rw [Fin.sum_univ_four]
    fin_cases a <;> simp [σ] <;> ring
  have hw : T.sideFlux w = φ := by
    funext t a b
    have h := hφ.2.1 t a
    rw [hs, (hσ a).1, hφ.1] at h
    rcases eq_or_ne a b with rfl | hab
    · rw [hφ.1]
      refine Finset.sum_eq_zero fun π hπ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
    obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    rw [sideFlux_eq _ _ _ hπ]
    obtain ⟨-, -, -, h₁₂, h₁₃, h₂₃⟩ := hσ (π 0)
    rcases key π hπ with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> rw [h₁, h₂, h₃] <;>
      simp [w, h₁₂, h₁₃, h₂₃]
    omega
  refine ⟨w, ⟨fun t a => ?_, fun t a c h => ?_, hw ▸ hφ⟩, hw⟩
  · simp [w, (hσ a).2.1, (hσ a).2.2.1]
  · simp [w, hφ.2.2.2 t a _ h]

/-- Example. The meridian and the longitude of the figure-eight knot. -/
theorem meridianWeight_mem :
    meridianWeight ∈ closedWeights figureEight ∧ longitudeWeight ∈ closedWeights figureEight :=
  ⟨⟨by decide, fun _ _ _ h => absurd trivial h, meridianFlux_mem.1⟩,
    by decide, fun _ _ _ h => absurd trivial h, meridianFlux_mem.2⟩

/-- Non-example. A single arc is no cycle. -/
theorem single_notMem :
    (fun t a c => if t = false ∧ a = 0 ∧ c = 1 then 1 else 0) ∉
      closedWeights figureEight := fun h => by
  have h₁ := h.2.2.2.2.1
  revert h₁
  unfold sideFlux
  decide +kernel

/-- Without ideal vertices there are no cusps, and no arcs. -/
theorem closedWeights_conedFigureEight : closedWeights conedFigureEight = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hw => funext fun t => funext fun a => funext fun c =>
    hw.2.1 t a c id

end Published2.CuspWeightsTests
