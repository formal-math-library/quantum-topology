/-
Smooth isotopies of generalized framed links.
-/
import Canon.Skein.RogerYang.Link

/-!
# Isotopies of generalized framed links

Two generalized framed links of a punctured surface are isotopic when an isotopy leads from one to
the other.  This file names the isotopies themselves, as families of parametrised links.

## Main definitions

* `Published2.RogerYang.IsLinkIsotopy V c a`: the family of framed knots `c` and framed arcs `a` is
  an isotopy in the surface punctured at `V`.
-/

open scoped Manifold ContDiff

namespace Published2.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- The framed knots `c u i` and framed arcs `a u j`, which depend on the time `u`, are an *isotopy*
of generalized framed links of the surface `Sbar` punctured at the points of `V`: they are smooth in
the time and in the variables of the bands together, and at every time of `[0, 1]` they parametrise
a generalized framed link.

See more: roger-yang-skein-algebra-arcs p.5
Convention: the family is given for all real times, and nothing but smoothness is asked outside `[0, 1]`; the ends may slide along the lines over the punctures, without passing each other. -/
def IsLinkIsotopy (V : Set Sbar) {n m : ℕ} (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  Skein.IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, Skein.RogerYang.IsLinkParam V (c u) (a u)

end Published2.RogerYang
