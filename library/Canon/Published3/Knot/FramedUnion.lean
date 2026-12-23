/-
The union of two disjoint framed links.
-/
import Canon.Knot.Framed
import Canon.Published3.Knot.LinkUnion

/-!
# Unions of framed links

Two framed links that do not meet form one framed link, which has the components of both, each
with its own field.  On isotopy classes of framed links in a ball, and in skein modules in which
crossings can be changed, the union is a product.

## Main definition

* `Published3.framedUnion L L' h`: the union of the disjoint framed links `L` and `L'`.
-/

namespace Published3

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- The *union* of two framed links `L` and `L'` that do not meet: the framed link whose first
components are those of `L` and whose last components are those of `L'`.  Every component keeps its
parametrisation and its field.

See more: abdiel-frohman-frobenius p.5
Convention: components are numbered, those of `L` before those of `L'`; the ambient space is any real normed space, such as `ℝ³`. -/
noncomputable def framedUnion (L : Knot.FramedLink F m) (L' : Knot.FramedLink F n)
    (h : Disjoint L.carrier L'.carrier) : Knot.FramedLink F (m + n) where
  toLink := linkUnion L.toLink L'.toLink h
  framing := Fin.append L.framing L'.framing
  contDiff_framing' := Fin.addCases (fun i => by simpa using L.contDiff_framing' i)
    fun i => by simpa using L'.contDiff_framing' i
  periodic_framing' := Fin.addCases (fun i => by simpa using L.periodic_framing' i)
    fun i => by simpa using L'.periodic_framing' i
  not_tangent' := Fin.addCases (fun i => by simpa [linkUnion] using L.not_tangent' i)
    fun i => by simpa [linkUnion] using L'.not_tangent' i

end Published3
