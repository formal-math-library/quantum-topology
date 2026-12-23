import Canon.Knot.Ambient
import Canon.Knot.OrderedLinkAmbient
import Canon.Lemmas.Links3.Topology.AmbientIsotopy
import Canon.Published2.AmbientIsotopy.Basic.Sanity
import Canon.Published2.AmbientIsotopy.Operations.Sanity
import Canon.Published2.AmbientIsotopy.Supported
import Canon.Published3.Topology.OrderedAmbientIsotopy

/-!
# Tests for `Published3.OrderedAmbientIsotopic`

Ambient isotopy of ordered links is an equivalence relation. It gives ambient isotopy of the unions
of the components, and for families of points it is smooth ambient isotopy of maps. Two subsets that
are isotopic with compact support are ambient isotopic as links with one component. When it carries
closed curves to each other with their directions, the curves are isotopic as ordered oriented
links, by homeomorphisms. A translation of `ℝ³` moves every link to an isotopic one. On the line no
ambient isotopy exchanges two points, although the set of both is not changed, and none moves a
point past another one.
-/

namespace Published3

open Published2 (AmbientIsotopy)
open scoped Manifold ContDiff

namespace OrderedAmbientIsotopySanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

/-- Ambient isotopy of ordered links is an equivalence relation. -/
theorem equivalence :
    Equivalence (OrderedAmbientIsotopic I : (ι → Set M) → (ι → Set M) → Prop) where
  refl A := ⟨.refl I M, fun i => Set.image_id _⟩
  symm := fun ⟨φ, h⟩ => ⟨φ.symm, fun i => by
    rw [← h i, ← Set.image_comp]
    exact (Set.image_congr fun x _ => (φ.stage 1).symm_apply_apply x).trans (Set.image_id' _)⟩
  trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, fun i => by
    rw [← h' i, ← h i, ← Set.image_comp]
    exact Set.image_congr fun x _ =>
      Published2.AmbientIsotopyOperationsSanity.trans_stage φ ψ 1 x⟩

/-- Two subsets that are isotopic with compact support are ambient isotopic as links with one
component. -/
theorem of_setIsotopicIn {U S T : Set M} (h : AmbientIsotopy.SetIsotopicIn I U S T) :
    OrderedAmbientIsotopic I (fun _ : Fin 1 => S) fun _ => T :=
  let ⟨φ, _, hφ⟩ := h
  ⟨φ, fun _ => hφ⟩

/-- When the components of two links are ambient isotopic in order, the unions of the components
are ambient isotopic. -/
theorem ambientIsotopic_iUnion {A B : ι → Set M} (h : OrderedAmbientIsotopic I A B) :
    Knot.AmbientIsotopic (⋃ i, A i) (⋃ i, B i) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun t => (φ.stage t).toHomeomorph, φ.contMDiff_stage.continuous.comp
    (continuous_subtype_val.prodMap continuous_id), ?_, ?_⟩
  · ext x
    exact congrArg (fun f => f x) φ.stage_zero
  · rw [Set.image_iUnion]
    exact Set.iUnion_congr h

/-- For two families of points it is the smooth ambient isotopy of maps. -/
theorem singleton_iff [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    {f g : ι → M} : OrderedAmbientIsotopic I (fun x => {f x}) (fun x => {g x}) ↔
      Knot.SmoothAmbientIsotopic I f g := by
  simp only [OrderedAmbientIsotopic, Set.image_singleton, Set.singleton_eq_singleton_iff]
  exact (exists_congr fun φ => funext_iff.symm).trans
    (Published2.AmbientIsotopySanity.smoothAmbientIsotopic_iff f g).symm

/-- A smooth ambient isotopy that carries closed curves to each other with their directions gives
both relations: the curves, as subsets, are ambient isotopic as ordered links, and the curves with
their directions are so by homeomorphisms. -/
theorem of_directed {m : ℕ} {γ γ' : Fin m → ℝ → M} (φ : AmbientIsotopy I M) (θ : Fin m → ℝ ≃o ℝ)
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi)
    (h : ∀ i t, φ.stage 1 (γ i t) = γ' i (θ i t)) :
    OrderedAmbientIsotopic I (fun i => Set.range (γ i)) (fun i => Set.range (γ' i)) ∧
      Knot.OrderedLinkAmbientIsotopic γ γ' := by
  refine ⟨⟨φ, fun i => ?_⟩, (φ.stage 1).toHomeomorph, θ, ⟨⟨⟨⟨fun p => φ.stage p.1 p.2,
    φ.contMDiff_stage.continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩,
    fun x => ?_, fun x => rfl⟩, fun t => (φ.stage t).toHomeomorph.isHomeomorph⟩⟩, hθ, h⟩
  · rw [← Set.range_comp]
    exact (congrArg Set.range (funext (h i))).trans ((θ i).surjective.range_comp (γ' i))
  · exact congrArg (fun f => f x) φ.stage_zero

/-- An ambient isotopy moves the points of a line without exchanging them. -/
theorem stage_lt_stage (φ : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ) (t : ℝ) {x y : ℝ} (h : x < y) :
    φ.stage t x < φ.stage t y := by
  have hc (x : ℝ) : Continuous fun s => φ.stage s x :=
    φ.contMDiff_stage.continuous.comp (continuous_id.prodMk continuous_const)
  have h₀ (x : ℝ) : φ.stage 0 x = x := by rw [φ.stage_zero]; rfl
  by_contra ht
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge ((hc y).sub (hc x)) (c := 0)
    ⟨t, by simpa using ht⟩ ⟨0, by simpa [h₀] using h.le⟩
  exact h.ne' ((φ.stage s).injective (sub_eq_zero.1 hs))

end General

/-- A translation of `ℝ³` carries every link to an ambient isotopic one. -/
theorem translation (v : EuclideanSpace ℝ (Fin 3)) (A : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))) :
    OrderedAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) A fun i => (· + v) '' A i :=
  ⟨.translation id contDiff_id rfl v, fun i => Set.image_congr fun x _ => by
    simp [AmbientIsotopy.translation_stage_apply]⟩

/-- On the line two points cannot be exchanged. -/
theorem not_exchange :
    ¬ OrderedAmbientIsotopic 𝓘(ℝ, ℝ) ![({0} : Set ℝ), {1}] ![{1}, {0}] := by
  rintro ⟨φ, h⟩
  have h₀ : φ.stage 1 0 = 1 := by simpa using h 0
  have h₁ : φ.stage 1 1 = 0 := by simpa using h 1
  have := stage_lt_stage φ 1 (zero_lt_one (α := ℝ))
  rw [h₀, h₁] at this
  exact absurd this (by norm_num)

/-- On the line a point cannot be moved from one side of a fixed point to the other. -/
theorem not_move_past :
    ¬ OrderedAmbientIsotopic 𝓘(ℝ, ℝ) ![({1} : Set ℝ), {0}] ![{1}, {2}] := by
  rintro ⟨φ, h⟩
  have h₀ : φ.stage 1 1 = 1 := by simpa using h 0
  have h₁ : φ.stage 1 0 = 2 := by simpa using h 1
  have := stage_lt_stage φ 1 (zero_lt_one (α := ℝ))
  rw [h₀, h₁] at this
  exact absurd this (by norm_num)

end OrderedAmbientIsotopySanity

end Published3
