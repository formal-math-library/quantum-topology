import Canon.Knot.Transverse.BraidAxis

/-!
# Braid isotopy

Two closed braids about one axis can be isotopic as links without being isotopic as closed braids:
on two strands, the closure of the generator and that of its inverse are both trivial knots. Braid
isotopy is the finer relation, which lets a closed braid move only through closed braids.

## Main definitions

* `Published3.IsBraidIsotopic`: isotopy of links through closed braids about the `z`-axis.
-/

open scoped Manifold ContDiff

namespace Published3

/-- Two links `L` and `L'` of `ℝ³` with `m` components are **braid isotopic**: after a renumbering
of the components of `L` they are the stages `F 0` and `F 1` of a smooth family of links `F u`
every stage of which is a closed braid about the `z`-axis. So the link never meets the axis during
the isotopy and always turns around it in the same direction; in particular `L` and `L'` themselves
are closed braids.

See more: birman-brendle-braids-survey p.18
Convention: the braid axis is the `z`-axis and closed braids turn counterclockwise around it; the components of a closed braid carry no numbers of their own, so any renumbering is allowed. -/
def IsBraidIsotopic {m : ℕ} (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L.reindex σ ∧ F 1 = L' ∧ ∀ u, (F u).IsClosedBraidAboutAxis

end Published3
