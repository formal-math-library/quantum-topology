/-
The quantum invariant of a knot in `ℝ³`, for a highest weight module of a quantum group.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.RootSystem.Highest

/-!
# The quantum invariant of a knot

The quantum invariant of a framed knot coloured by a highest weight module `V_λ` of a quantum
group depends on the framing: one more positive kink in the diagram multiplies it by
`q ^ (c / 2)`, where `c = (λ, λ + 2ρ)` is the quadratic Casimir number of the module.  Dividing
this dependence out gives an invariant `θ` of knots without framing.

As in `Canon.QuantumInvariant.LinkValue`, the quantum group has the parameter `v = s ^ D`, where
`D` is the determinant of the Cartan matrix and `s` a unit of a field, and `q = v ^ 2`; so
`q ^ (c / 2) = s ^ (D c)`, and `D c` is an integer.

## Main definitions

* `QuantumInvariant.IsKnotValue.scaledCasimir C wt`: the integer `D c` for the module of highest
  weight `wt`.
* `QuantumInvariant.IsKnotValue.deframe C s wt w y`: the deframing `q ^ (-c w / 2) y` of a value
  `y` of the framed invariant on a diagram of writhe `w`.
* `QuantumInvariant.IsKnotValue C s wt κ x`: `x` is a value of the quantum invariant `θ` of the
  knot `κ` in `ℝ³` for the module of highest weight `wt`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- The integer `D c`, where `c = (λ, λ + 2ρ)` is the quadratic Casimir number of the highest
weight module of highest weight `λ = wt`, the scalar by which the Casimir element acts on it,
and `D` is the determinant of the Cartan matrix.  The form is the invariant form with
`(α_i, α_j) = d i * a i j` and `ρ` is the Weyl vector, the sum of the fundamental weights. -/
def IsKnotValue.scaledCasimir {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (wt : I → ℤ) : ℤ :=
  C.scaledWeightForm wt (wt + 2 • C.rho)

/-- The deframing of the source: a value `y` of the framed quantum invariant, computed on a
framed knot of framing `w` (the writhe of its diagram) coloured by the module of highest weight
`wt`, is turned into `q ^ (-c w / 2) y`.  Here `c` is the quadratic Casimir number of the module
and `q = v ^ 2` with `v = s ^ D`, so the factor is `s ^ (-(w * D c))` with the integer
`D c = IsKnotValue.scaledCasimir C wt`: each positive kink of the diagram, which multiplies the
framed invariant by `q ^ (c / 2)`, is divided out. -/
def IsKnotValue.deframe {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ) (w : ℤ) (y : K) : K :=
  ((s ^ (-(w * IsKnotValue.scaledCasimir C wt)) : Kˣ) : K) * y

/-- The element `x` of the field `K` is a value of the quantum invariant `θ(κ)` of the knot `κ`
in `ℝ³`, for the highest weight module `V_wt` of the quantum group of the Cartan datum `C` with
parameter `v = s ^ D`: the invariant of framed knots with its dependence on the framing divided
out.  There are a framed knot `L` in the 3-sphere, whose underlying knot is isotopic to the image
of `κ` and whose framing is an integer `w`, and a value `y` of the quantum invariant of `L`
coloured by `V_wt`, such that `x = q ^ (-c w / 2) y`, the deframing
`IsKnotValue.deframe C s wt w y` of `y`.  Here `c` is the quadratic Casimir number of `V_wt` and
`q = v ^ 2`, so that `q ^ (c / 2) = s ^ (D c)` with the integer
`D c = IsKnotValue.scaledCasimir C wt`.  A knot has at most one value, whatever framed knot,
closed braid and module it is computed from. Every diagram of the knot gives this value, by
`QuantumInvariant.isKnotValue_iff_eq_linkValue`.

See more: cdm-vassiliev-book p.57
Convention: a relation, like IsLinkValue: a knot has at most one value, and none unless C is of finite type, wt dominant and s not a root of unity; the framed knot lies in the 3-sphere, up to isotopy, framed by the writhe of its closed braid diagram; q = v ^ 2, v = s ^ D, so q ^ (c / 2) = s ^ (D c). -/
def IsKnotValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K) : Prop :=
  ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (y : K),
    L.toLink.IsotopicB κ.toSphere ∧ IsLinkValue C s L (fun _ => wt) y ∧
      x = IsKnotValue.deframe C s wt (L.framing 0) y

end QuantumInvariant
