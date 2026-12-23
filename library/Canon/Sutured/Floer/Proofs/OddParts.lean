/-
Two odd parts of the generators give homology modulo two of rank at least two.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismParity
import Canon.Sutured.Floer.Proofs.DetectionModTwo

/-!
# Odd parts of generators

A part is a set of generators with no non-negative domain other than zero across its edge, so no
disc is counted across it.  Two disjoint parts of an odd number of generators on an admissible
diagram give the group modulo two rank at least two.

## Main definitions

* `FarFloer.Sutured.IsClosedPart`: nothing crosses the edge of the part.

## Main results

* `FarFloer.Sutured.exists_hasGroupModTwo_two_le_finrank`: two odd parts.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

variable (D) in
/-- A non-negative domain of a class between a member of the set and a generator outside it is
zero. -/
def IsClosedPart (C : Set D.Generator) : Prop :=
  ∀ a ∈ C, ∀ b ∉ C, ∀ (f : D.Surface → ℤ) (μ : ℤ),
    D.IsClassDomain a b f μ ∨ D.IsClassDomain b a f μ →
      (∀ p ∉ circleSet D.lower ∪ circleSet D.upper, 0 ≤ f p) →
        ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, f p = 0

variable {C₁ C₂ : Set D.Generator}

/-- No disc is counted across the edge of a part. -/
theorem IsClosedPart.mem_iff_of_differential_ne_zero {C : Set D.Generator} (hC : IsClosedPart D C)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {J : T.Path} {x y : D.Generator}
    (h : Based.differentialModTwo D T J (Finsupp.single x 1) y ≠ 0) : x ∈ C ↔ y ∈ C := by
  have := finite_generator (D := D)
  have : Fintype D.Generator := Fintype.ofFinite _
  rw [Finsupp.linearCombination_single, one_smul, finsum_single_apply] at h
  by_contra hne
  refine h (diskCount_eq_zero_of_domains (fun f μ hf hpos => ?_) J)
  have hxy := not_iff.1 hne
  by_cases hx : x ∈ C
  · exact hC x hx y (fun hy => (hxy.2 hy) hx) f μ (.inl hf) hpos
  · exact hC y (hxy.1 hx) x hx f μ (.inr hf) hpos

/-- **Two disjoint closed parts of an odd number of generators give rank at least two.** -/
theorem exists_hasGroupModTwo_two_le_finrank (hD : D.IsAdmissible) (hdisj : Disjoint C₁ C₂)
    (h₁ : Odd C₁.ncard) (h₂ : Odd C₂.ncard) (hC₁ : IsClosedPart D C₁) (hC₂ : IsClosedPart D C₂) :
    ∃ G : ModuleCat.{0} (ZMod 2), 2 ≤ Module.finrank (ZMod 2) G ∧ HasGroupModTwo G D := by
  obtain ⟨G, hG⟩ := Based.exists_homologyModTwo_group hD
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨J, ⟨e⟩, -, hd⟩ := (hG T).exists_and (Based.holdsForGenericPath_finite_counted hD T)
  have := finite_generator (D := D)
  refine ⟨G, e.finrank_eq ▸ ?_, fun T => hG T⟩
  exact two_le_finrank_cyclesModBoundaries (Based.differentialModTwo D T J)
    (fun v => LinearMap.congr_fun hd v) hdisj h₁ h₂
    (fun _ _ => hC₁.mem_iff_of_differential_ne_zero)
    fun _ _ => hC₂.mem_iff_of_differential_ne_zero

end FarFloer.Sutured

end
