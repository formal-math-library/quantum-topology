/-
The Seiberg-Witten count of a suitable perturbation, for the equations in their standard form.
-/
import Canon.SeibergWitten.Count

/-!
# Suitable perturbations and their Seiberg-Witten count

On a closed three-manifold `M` with a frame `e` and a nowhere vanishing vector field `u`, the
Seiberg-Witten equations perturbed by a real closed two-form `η` are here taken in the form
`D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η`.  In the convention of `SeibergWitten.IsMonopole`, where
the perturbation enters as `∗(F_A + i η) = (1/2) q(ψ)`, these are the equations of the form `-η`.
A perturbation is suitable when the moduli space of its solutions modulo gauge equivalence
consists of finitely many points, all irreducible and non-degenerate, and the solutions are then
counted with their signs.

## Main definitions

* `SeibergWitten.IsSuitableCount he u k η n`: the manifold is compact, the perturbation `η` is
  suitable and the integer `n` is its Seiberg-Witten count `sw_η (σ; g)`.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The configuration `c = (ψ, A)` solves the Seiberg-Witten equations perturbed by the real
two-form `η`, in their standard form `D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η`.  In the convention
of `SeibergWitten.IsMonopole`, whose curvature equation reads `∗(F_A + i η') = (1/2) q(ψ)`,
these are the monopoles of the form `η' = -η`. -/
def IsStandardSolution (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) : Prop :=
  IsMonopole he u (-η) c

/-- The finite set `R` of configurations lists the points of the moduli space of the equations
perturbed by `η`, the set of solutions modulo gauge equivalence: every element of `R` is a
solution, and every solution is gauge equivalent (`SeibergWitten.GaugeEquivalent`) to exactly
one element of `R`. -/
def IsModuliList (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (R : Finset (Configuration he)) : Prop :=
  (∀ r ∈ R, IsStandardSolution he u η r) ∧
    ∀ c : Configuration he, IsStandardSolution he u η c →
      ∃! r, r ∈ R ∧ GaugeEquivalent he u c r

/-- On the closed manifold `M`, the real two-form `η` is a suitable perturbation of the
Seiberg-Witten equations `D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η`, for the metric of the frame `e`
and the spin-c structure `σ` of the vector field `u`, and the integer `n` is its Seiberg-Witten
count `sw_η (σ; g)`.

The manifold `M`, which has no boundary, is compact; the field `u` is smooth without zeros and
`η` is a closed two-form of Sobolev class `L²_k` (`SeibergWitten.closedTwoForms`); for a smooth
form this is `d η = 0`, whatever `k`.  Suitability is three conditions on the moduli space of
the solutions (`SeibergWitten.IsStandardSolution`) modulo gauge equivalence: it is finite, some
finite set of solutions containing exactly one configuration gauge equivalent to any given
solution (`SeibergWitten.IsModuliList`); all its points are irreducible
(`SeibergWitten.IsIrreducible`) and non-degenerate (`SeibergWitten.IsNondegenerate`, for `-η`).
The count `n` is the sum of the signs `ε (ψ, A)` (`SeibergWitten.monopoleSign`) over every
finite set which lists the points.  On a manifold which is not compact, outside the source, no
form has a count.

See more: standard textbooks
Convention: the equations read `∗F_A = (1/2) q(ψ) + i ∗η`, with `SeibergWitten.quadratic` halved: the monopoles of `-η` for `SeibergWitten.IsMonopole`; `η` of Sobolev class `L²_k`; a relation between `η` and `n`: if `M` is not compact (the source's is closed) or `η` is not suitable, no integer is a count. -/
def IsSuitableCount (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) : Prop :=
  CompactSpace M ∧
    (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
    η ∈ closedTwoForms he k ∧
    (∃ R : Finset (Configuration he), IsModuliList he u η R) ∧
    (∀ c : Configuration he, IsStandardSolution he u η c →
      IsIrreducible he u c ∧ IsNondegenerate he u (-η) c) ∧
    ∀ R : Finset (Configuration he), IsModuliList he u η R → n = ∑ r ∈ R, monopoleSign he u r

end SeibergWitten
