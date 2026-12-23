/-
The linearised Seiberg-Witten operator between Sobolev spaces, non-degenerate monopoles and the
sign of a configuration.
-/
import Mathlib.Order.Filter.Germ.Basic
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SeibergWitten.LinearizationSymbol
import Canon.SeibergWitten.Gauge

/-!
# The linearised operator on Sobolev spaces and the sign of a monopole

On a three-manifold `M` with a frame `e` and a nowhere vanishing vector field `u`, the
linearised Seiberg-Witten operator with gauge fixing `T_(ψ,A)` of a configuration of class `L²_1`
is a first-order operator with coefficients that are only square integrable.  It is defined here
on the space `L²_1` of triples `(φ, b, f)` (a spinor, a real one-form, a real function, with
their weak derivatives) and takes values in classes of functions modulo equality almost
everywhere for the volume of the frame; these are germs at the filter of sets of full measure.
Square integrable classes form a subspace of the germs.

## Main definitions

* `SeibergWitten.linearization he u ψ a`: the operator `T_(ψ,A)`, `A = A₀ + i a`, as a linear
  map from `L²_1` to classes of functions.
* `SeibergWitten.linearizationOperator he u ψ a`: the same as a partially defined operator in
  the space of classes, with domain `L²_1`.
* `SeibergWitten.IsNondegenerate he u η c`: `c = (ψ, A)` is an irreducible monopole for the
  perturbation `i η` and `T_(ψ,A)` is a bijection from `L²_1` to `L²`.
* `SeibergWitten.linearizationPath he u c`: the path of operators `T_(tψ,A)` of `c = (ψ, A)`.
* `SeibergWitten.monopoleSign he u c`: the sign `ε (ψ, A)`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The operator induced on square integrable classes by a field `L` of linear maps: the class
`f` goes to the class, modulo equality almost everywhere for `μ`, of the function
`x ↦ L x (f x)`.  No measurability or boundedness of `L` is asked, so the value is a germ of
functions at the filter of sets of full measure. -/
def germOperator {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (μ : Measure M) (L : M → V₁ →ₗ[ℝ] V₂) :
    Lp V₁ 2 μ →ₗ[ℝ] (ae μ).Germ V₂ where
  toFun f := ((fun x => L x (f x) : M → V₂) : (ae μ).Germ V₂)
  map_add' f g := by
    rw [← Germ.coe_add]
    apply Germ.coe_eq.mpr
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, map_add, Pi.add_apply]
  map_smul' c f := by
    rw [← Germ.coe_smul]
    apply Germ.coe_eq.mpr
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, map_smul, RingHom.id_apply, Pi.smul_apply]

/-- The subspace of square integrable classes among all classes of `V`-valued functions modulo
equality almost everywhere for `μ`. -/
def squareIntegrableGerms (μ : Measure M) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ ((ae μ).Germ V) :=
  LinearMap.range (germOperator μ fun _ => (LinearMap.id : V →ₗ[ℝ] V))

/-- The inclusion of the Sobolev space `L²_1` of `V`-valued functions into the classes of
functions: a function with its weak derivatives goes to the class of the function. -/
def sobolevInclusion (he : IsLocalFrameOn I E ∞ e univ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] :
    ↥(frameSobolevJets V he) →ₗ[ℝ] (ae (frameVolume e)).Germ V :=
  (germOperator (frameVolume e) fun _ => LinearMap.fst ℝ V (Fin 3 → V)).comp
    (frameSobolevJets V he).subtype

/-- The pointwise linearised operator `SeibergWitten.linearizationSymbol` at `x`, as a linear
map. -/
def linearizationAt (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →ₗ[ℝ]
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ where
  toFun := linearizationSymbol he u x ψ a
  map_add' := linearizationSymbol_add he u x ψ a
  map_smul' := linearizationSymbol_smul he u x ψ a

/-- The linearised Seiberg-Witten operator with gauge fixing `T_(ψ,A)` of the configuration with
spinor `ψ : M → ℍ[ℝ]` and gauge field `A₀ + i a`, `a : M → Fin 3 → ℝ`, as a linear map from the
Sobolev space `L²_1` of triples `(φ, b, f)` of a spinor, a real one-form and a real function to
classes of such triples modulo equality almost everywhere: it applies the pointwise expression
`SeibergWitten.linearizationSymbol` to the triple and its weak derivatives along the frame.  On
a closed manifold, for `ψ` and `a` of class `L²_1` its values are square integrable by the
Sobolev multiplication `L²_1 × L²_1 → L²` (proved in this library on the flat three-torus), and
this is then the operator from `L²_1` to `L²`.

See more: bohn-intro-sw-3-manifolds p.51
See more: bohn-intro-sw-3-manifolds p.23
Convention: frame model: metric with `e` orthonormal, spin-c structure of the nowhere zero field `u` (direction `0` where `u` vanishes, its derivative `0` where there is none); the source's `a`, `f` are `i b`, `i f` with `b`, `f` real; components 2, 3 are divided by `i`; values are classes modulo null sets. -/
def linearization (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) :
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →ₗ[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  (germOperator (frameVolume e) fun x => linearizationAt he u x (ψ x) (a x)).comp
    (frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he).subtype

/-- The operator `T_(ψ,A)` as a partially defined operator in the space of classes of triples
`(φ, b, f)`, with domain the classes of functions of class `L²_1`: the operator whose graph is
the set of pairs of the class of an element of `L²_1` and its image under
`SeibergWitten.linearization`. -/
def linearizationOperator (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) :
    (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ.[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  (LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
    (linearization he u ψ a))).toLinearPMap

/-- The configuration `c = (ψ, A)` is a non-degenerate irreducible monopole for the
perturbation `i η`: it is a monopole for `i η` (`SeibergWitten.IsMonopole`), it is irreducible
(`SeibergWitten.IsIrreducible`), and the linearised operator with gauge fixing `T_(ψ,A)` is
invertible from `L²_1` to `L²`, that is, it is injective on `L²_1` and its range is the space
of all square integrable classes.

The source defines the notion for the unperturbed equations, the case `η = 0`, by the Hessian
of the Chern-Simons-Dirac functional on the slice of the gauge action, and shows that an
irreducible monopole is non-degenerate if and only if `T_(ψ,A)` is invertible (Lemma
(II, 4.4)); the notion is given here in this second form.  For the perturbed equations of its
third chapter the source keeps the word for the `η`-monopoles: the gradient of the perturbed
functional differs from the unperturbed one by a term which is constant in the configuration,
so the Hessian is the same operator, and a suitable perturbation is one whose moduli space
consists of finitely many non-degenerate irreducible points.  Accordingly the operator does not
involve `η`, which enters through the equations only.

See more: bohn-intro-sw-3-manifolds p.51
See more: bohn-intro-sw-3-manifolds p.66
See more: bohn-intro-sw-3-manifolds p.71
Convention: said of the monopoles of the equations perturbed by `i η`, as in the source's third chapter (the Hessian is the same for every `η`); `η = 0` is Definition (II, 4.2); in the form of Lemma (II, 4.4): `T_(ψ,A)` bijective from `L²_1` onto `L²`; no other configuration is non-degenerate. -/
def IsNondegenerate (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) : Prop :=
  IsMonopole he u η c ∧ IsIrreducible he u c ∧
    Function.Injective
      (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) ∧
    LinearMap.range (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) =
      squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)

/-- The path of operators of the configuration `c = (ψ, A)`: the operator `T_(tψ,A)` at the
real parameter `t`, attached to the straight line of configurations through `(0, A)` at
`t = 0` and `(ψ, A)` at `t = 1`, each operator being taken in the space of classes of functions
with domain `L²_1`. -/
def linearizationPath (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) (t : ℝ) :
    (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ.[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  linearizationOperator he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)

open Classical in
/-- The sign `ε (ψ, A)` of the configuration `c = (ψ, A)`, on a compact manifold and for the
spin-c structure of a smooth vector field `u` without zeros: the orientation transport along
the family of operators `T_(tψ,A)`, `0 ≤ t ≤ 1` (`SeibergWitten.linearizationPath`), attached
to the straight path of configurations from `(0, A)` to `(ψ, A)`.  The orientation transport is
`(-1)` to the power of the spectral flow of the family (`SpectralFlow.IsSpectralFlow`), the
number of eigenvalues that pass through zero upwards minus the number of those that pass
through it downwards, an eigenvalue zero at an end point counting as non-negative (the
convention of Definition (C, 1.9) of the source).  So the sign is `1` when the family has an
even spectral flow over `[0, 1]` and `-1` when it has an odd one.  It is `-1` as well when the
family has no spectral flow, when the manifold is not compact and when `u` is not smooth or has
a zero.

See more: bohn-intro-sw-3-manifolds p.55
Convention: the orientation transport of the path `T_(tψ,A)` is taken as `(-1)^SF` (Theorem (C, 2.5)); a zero eigenvalue at an end point counts as non-negative; operators act on classes modulo null sets, by their graphs; `-1` if `M` is not compact, `u` is not smooth or has a zero, or there is no even flow. -/
def monopoleSign (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) : ℤ :=
  if CompactSpace M ∧ (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
      ∀ x, u x ≠ 0) ∧ ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n ∧
      Even n then 1
  else -1

end SeibergWitten
