/-
Moves of the β-curves of a pointed Heegaard diagram.
-/
import Canon.FloerAnalysis.Moves

/-!
# Moves of the β-curves

An isotopy or a handleslide of a pointed Heegaard diagram may change the curves of one colour only.
Such moves of the `β`-curves leave the torus of the `α`-curves in the symmetric product unchanged.

## Main definitions

* `Published3.HeegaardDiagram.IsBetaMove w a b a' b'`: the diagram with the curves `a'`, `b'` is
  obtained from the one with the curves `a`, `b` by a `β`-move.
-/

open Set FloerAnalysis

namespace Published3.HeegaardDiagram

/-- The pointed Heegaard diagram with the `α`-curves `a'` and the `β`-curves `b'` is obtained from
the one with the curves `a` and `b`, on the same surface and with the same basepoints `w`, by a
*`β`-move*: an isotopy or a handleslide of the `β`-curves that does not cross the basepoints, while
the `α`-curves stay the same.

See more: hendricks-manolescu-involutive-heegaard-floer p.40 ; ozsvath-szabo-holomorphic-disks p.7
Convention: one isotopy or one handleslide; curves are compared as sets of unparametrised circles; any number of basepoints; that the curves form Heegaard diagrams is not part of the condition. -/
def IsBetaMove {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d d' k : ℕ} (w : Fin k → S)
    (a b : Fin d → Circle → S) (a' b' : Fin d' → Circle → S) : Prop :=
  range (range ∘ a') = range (range ∘ a) ∧
    (IsSmoothCircleIsotopy (range w) b b' ∨ IsSmoothHandleslide (range w) b b')

end Published3.HeegaardDiagram
