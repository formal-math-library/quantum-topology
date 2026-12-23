/-
Perturbations of the Seiberg-Witten equations and the signed count of monopoles.
-/
import Canon.SeibergWitten.Gauge
import Canon.SeibergWitten.Linearization

/-!
# The Seiberg-Witten count of a three-manifold

On a three-manifold `M` with a frame `e` and a nowhere vanishing vector field `u`, the
Seiberg-Witten equations are perturbed by closed two-forms.  For a suitable perturbation there are
finitely many monopoles up to gauge equivalence, all irreducible and non-degenerate, and they are
counted with the signs `SeibergWitten.monopoleSign`.

Perturbations are real two-forms `η` on `M`, given pointwise as alternating forms on the tangent
spaces; they stand for the imaginary valued forms `i η`.

## Main definitions

* `SeibergWitten.closedTwoForms he k`: the closed two-forms of Sobolev class `L²_k`.
* `SeibergWitten.restrictedPerturbations he u k`: those whose class is not the one forced by a
  reducible monopole.
* `SeibergWitten.IsSuitable he u k η`: the perturbation `η` is suitable.
* `SeibergWitten.IsMonopoleCount he u η n`: the integer `n` is the signed number of monopoles
  modulo gauge equivalence.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The space of closed two-forms of Sobolev class `L²_k` on the three-manifold `M` with frame
`e`: the real two-forms `η` whose components `η (e i, e j)` in the frame are functions of class
`L²_k` (`Manifold.MemFrameL2Sobolev`) and which are closed in the weak sense, that is, `d w ∧ η`
is integrable with integral zero for every smooth function `w` with compact support; on the frame
`(d w ∧ η) (e 0, e 1, e 2)` is the sum over `i` of `(e i w) * η (e (i+1), e (i+2))`, indices
modulo three.  These real forms `η` stand for the imaginary valued closed forms `i η`.

See more: bohn-intro-sw-3-manifolds p.65
Convention: an imaginary valued form is written `i η` with `η` real and the set consists of the real forms `η`; forms are given pointwise, and closed means closed as a distribution, with integrability of the pairing with test functions part of the condition. -/
def closedTwoForms (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    Set ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  {η | (∀ i j, MemFrameL2Sobolev he k fun x => η x ![e i x, e j x]) ∧
    ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
      Integrable (fun x => ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x])
          (frameVolume e) ∧
        ∫ x, ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] ∂frameVolume e = 0}

/-- The restricted perturbation space `P_k (σ)` for the spin-c structure `σ` of the vector field
`u`: the closed two-forms `η` of class `L²_k` (`SeibergWitten.closedTwoForms`) for which there is
no gauge field `A₀ + i a` with `a` of class `L²_1` such that `F_A + i η = 0` almost everywhere.
On a closed manifold, the setting of the source, this is the condition that the class of `i η`
in de Rham cohomology is not `2 π i c(σ)`, with `c(σ)` the first Chern class of the determinant
line bundle: `2 π i c(σ)` is the class of `-F_A` for every gauge field `A`, so that the
condition on the classes says that `F_A + i η` is not exact.  On a non-compact manifold, outside
the domain of the source, the set is defined by the same analytic condition, and nothing is
claimed about classes.

See more: bohn-intro-sw-3-manifolds p.70
Convention: `c(σ)` is the class of `(i / 2π) F_A`; defined by: no gauge field of class `L²_1` has `F_A + i η = 0`; on closed `M` this is the class condition; on other `M`, outside the source's domain, a default; `η` real, for `i η`; `σ` from nowhere zero `u` (direction `0` at zeros, derivative `0` if none). -/
def restrictedPerturbations (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ) :
    Set ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  {η | η ∈ closedTwoForms he k ∧
    ¬ ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0}

/-- The perturbation `η` of the restricted perturbation space `P_k (σ)` is suitable for the
metric of the frame `e` and the spin-c structure `σ` of the vector field `u`: the moduli space
of `η`-monopoles modulo gauge equivalence consists of finitely many points, all of them
irreducible and non-degenerate.  Finiteness is expressed by a finite set of configurations to
one of which every monopole is gauge equivalent.  The field `u` is smooth and has no zeros, as a
field which defines a spin-c structure.

See more: bohn-intro-sw-3-manifolds p.71
Convention: frame model: the metric makes `e` orthonormal, and `σ` is the spin-c structure of the smooth field `u` without zeros: no perturbation is suitable for other fields; membership of `η` in `P_k (σ)` is part of the predicate, and `η` is real, standing for `i η`. -/
def IsSuitable (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  η ∈ restrictedPerturbations he u k ∧
    (∀ c : Configuration he, IsMonopole he u η c →
      IsIrreducible he u c ∧ IsNondegenerate he u η c) ∧
    (∃ R : Finset (Configuration he), ∀ c : Configuration he, IsMonopole he u η c →
      ∃ r ∈ R, GaugeEquivalent he u c r) ∧
    ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0

/-- The integer `n` is the Seiberg-Witten count `sw_η (σ; g)` of the frame `e` (metric `g`), the
spin-c structure `σ` of the vector field `u` and the perturbation `η`.  The field `u` is smooth
and has no zeros, as a field which defines a spin-c structure, and `n` is the sum of the signs
`ε (ψ, A)` (`SeibergWitten.monopoleSign`) over the points of the moduli space of `η`-monopoles
modulo gauge equivalence.  The points of the moduli space are listed by a finite set `R` of
monopoles which contains exactly one configuration gauge equivalent to any given monopole: such
a set is asked to exist, and `n` is the sum of the signs of the elements of every such set.

See more: bohn-intro-sw-3-manifolds p.71
Convention: a relation: `σ` is the spin-c structure of the smooth field `u` without zeros, and no integer is a count for other fields; the sum is over a finite set of representatives, one for each gauge equivalence class of monopoles, and is `n` for every such set; it is meant for suitable perturbations. -/
def IsMonopoleCount (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) : Prop :=
  (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
  (∃ R : Finset (Configuration he), (∀ r ∈ R, IsMonopole he u η r) ∧
    ∀ c : Configuration he, IsMonopole he u η c → ∃! r, r ∈ R ∧ GaugeEquivalent he u c r) ∧
  ∀ R : Finset (Configuration he), (∀ r ∈ R, IsMonopole he u η r) →
    (∀ c : Configuration he, IsMonopole he u η c → ∃! r, r ∈ R ∧ GaugeEquivalent he u c r) →
    n = ∑ r ∈ R, monopoleSign he u r

end SeibergWitten
