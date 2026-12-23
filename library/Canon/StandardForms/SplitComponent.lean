/-
Split components of a link.
-/
import Canon.Knot.SplitLink
import Canon.StandardForms.SplitAlong

/-!
# Split components

Splitting a link as often as possible leaves non-split sublinks, its split components.

## Main definition

* `StandardForms.IsSplitComponent L f`: the components listed by `f` form a split component of
  the link `L` of `ℝ³`.
-/

open scoped Manifold

namespace StandardForms

/-- The components of the link `L` of `ℝ³` listed by `f` form a split component of `L`: they are
at least one, their sublink is no split link, and they make up one class of a map of the
components along which `L` is split.  So a non-split link is its own only split component.

See more: cdm-vassiliev-book p.64
See more: standard textbooks
Convention: a split component is given with a numbering, any injection with the same image giving the same one; links are smooth links in `ℝ³` up to isotopy; as at most `n` classes occur, a splitting is recorded by a map into `Fin n`. -/
def IsSplitComponent {m n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) : Prop :=
  0 < m ∧ ¬(L.sublink f).IsSplitLink ∧
    ∃ (c : Fin n → Fin n) (a : Fin n), IsSplitAlong L c ∧ Set.range f = c ⁻¹' {a}

end StandardForms
