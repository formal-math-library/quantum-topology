/-
The push-offs of a component of a framed link along its field.
-/
import Canon.Knot.Framed

/-!
# Push-offs of the components of a framed link

Moving every point of a component of a framed link by a small multiple of the vector of the field
at this point gives a parallel of the component.  The linking number of the component with its
parallel is its framing number.

## Main definitions

* `Published3.FramedLink.pushOff L i ε`: the `i`-th component of the framed link `L`, moved by `ε`
  times its field.
-/

namespace Published3.FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The push-off by `ε` of the `i`-th component of the framed link `L` in the real normed space
`F`: the curve `t ↦ γ t + ε v t`, where `γ` is the component and `v` is the field along it.

For `ε = 0` it is the component itself.  For small `ε > 0` it is a parallel of the component on the
side to which the field points, and for small `ε < 0` one on the other side; for a larger `ε` the
curve may meet the link.

See more: altschuler-freidel-vassiliev-knot-invariants p.12
See more: cdm-vassiliev-book p.44
Convention: the first source adds the whole field to the knot and the second one shifts the knot a little along it; here the field is multiplied by any real number, and its vectors keep their lengths, where `Knot.FramedLink.IsPushoff` moves every point by the same distance. -/
def pushOff {n : ℕ} (L : Knot.FramedLink F n) (i : Fin n) (ε t : ℝ) : F :=
  L.toFun i t + ε • L.framing i t

end Published3.FramedLink
