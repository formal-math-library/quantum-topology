/-
Blowing up and blowing down framed links, up to isotopy.
-/
import Canon.Kirby.BlowUp
import Canon.Kirby.FennRourke

/-!
# Blow-ups and blow-downs

Surgery on a framed link does not see an unknotted component with framing `±1` that is split from
the rest of the link, so such a component may be added: this is a blow-up, the first Kirby move.
An unknotted component with framing `±1` that is linked with others may be deleted too, but the
strands that run through it are then twisted once: this is a blow-down.

## Main definitions

* `Published2.KirbyMoves.IsBlowUp L L'`: the framed link `L'` arises from `L` by a blow-up.
* `Published2.KirbyMoves.IsBlowDown L L'`: the framed link `L'` arises from `L` by a blow-down.
-/

open scoped Manifold

namespace Published2.KirbyMoves

variable {m n : ℕ}

/-- The framed link `L'` arises from the framed link `L` by a **blow-up**, the first Kirby move:
up to isotopy, `L'` is `L` together with one more component, which is a small unknot with framing
`1` or `-1` that is not linked with the components of `L`.

See more: ggp-calculus-clovers-finite p.6
Convention: the new component is small and unlinked in the sense that it bounds an embedded disc that misses `L`; framed links are taken up to isotopy, without numbers or orientations of their components, and lie in the 3-sphere or in `ℝ³`. -/
def IsBlowUp {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [Fact (Knot.IsSphereOrSpace (𝓡 3) M)] (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) : Prop :=
  ∃ N : Knot.IntFramedLink (𝓡 3) M n, Kirby.IsBlowUp L N ∧ N.IsotopicB L'

/-- The framed link `L'` in the 3-sphere arises from the framed link `L` by a **blow-down**: up to
isotopy, `L'` is `L` without one of its components `K`, where `K` is an unknot with framing
`ε = ±1`, and the strands of the other components that run through a disc spanned by `K` have
received a full twist, left-handed for `ε = 1` and right-handed for `ε = -1`.  This is surgery on
the component `K`.

See more: ggp-calculus-clovers-finite p.6
See more: habiro-unified-wrt p.35
Convention: the twist is `-ε` full twists of the sphere about `K`, and a component with framing `a` gets the framing `a - ε lk²`, `lk` being its linking number with `K`; framed links are taken up to isotopy, without numbers or orientations of their components. -/
def IsBlowDown
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ N : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
    Kirby.IsFennRourkeBlowDown L N ∧ N.IsotopicB L'

end Published2.KirbyMoves
