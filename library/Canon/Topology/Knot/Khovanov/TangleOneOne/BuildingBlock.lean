/-
The elementary surfaces on an interval and circles, and their disjoint unions.
-/
import Canon.BarNatan.DisjointUnion
import Canon.BarNatan.ElementaryCobordism
import Canon.Lemmas.BarNatan.LoopIso

/-!
# The building blocks of the category of cobordisms with one interval

An interval beside finitely many circles is a smoothing with two boundary points, `0` and `1`.
Surfaces between two of them are the cobordisms of `BarNatan.Cobordism`: their vertical lines
over the two boundary points are the side intervals.

## Main definitions

* `Khovanov.interval`: the interval alone.
* `Khovanov.saddleSplit`, `Khovanov.saddleMerge`: the saddles `T1` and `T2`.
* `Khovanov.IsBuildingBlock`: disjoint unions of elementary surfaces with one of them on the
  interval.
-/

namespace BarNatan

/-- The cobordism from `O` to `O'` with all ports on one component, of genus `g`, and without
components without boundary. -/
def Cobordism.connected {k : ℕ} (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair _ := trivial
  rel_pair' _ := trivial
  genus _ := g
  genus_congr _ _ _ := rfl
  closed := 0

end BarNatan

namespace Khovanov

open BarNatan

/-- The interval `I` alone: two boundary points joined by an arc, and no circle. -/
def interval : Smoothing 2 :=
  ⟨Fin.rev, by decide, by decide, by decide, Fin 0⟩

/-- The object `C ⊔ I` made of one circle and the interval. -/
def circleInterval : Smoothing 2 := (Smoothing.circles 1).union interval

/-- The elementary surface `T1 : I → C ⊔ I`, an annulus: one of its boundary circles is `C`, the
other is made of the source interval, the target interval and the two side intervals. It is the
saddle that splits a circle off the interval.

See more: standard textbooks
Convention: `T1` is the splitting saddle `I → C ⊔ I`, as on this page and as the value `Δ_M` of entries p.5263 requires; entries p.7237 prints the two names the other way round. -/
def saddleSplit : Cobordism interval circleInterval :=
  Cobordism.connected interval circleInterval 0

/-- The elementary surface `T2 : C ⊔ I → I`, the same annulus read in the opposite direction: the
saddle that merges the circle into the interval.

See more: standard textbooks
Convention: `T2` is the merging saddle `C ⊔ I → I`, the reverse of `T1`. -/
def saddleMerge : Cobordism circleInterval interval :=
  Cobordism.connected circleInterval interval 0

/-- The six elementary surfaces between circles: the merge of two circles, the split of one, the
cup, the cap, the exchange of two circles and the cylinder. -/
inductive IsCirclePiece : ∀ {A A' : Smoothing 0}, Cobordism A A' → Prop
  | merge : IsCirclePiece (Cobordism.elementary 1 2)
  | split : IsCirclePiece (Cobordism.elementary 2 1)
  | cup : IsCirclePiece (Cobordism.elementary 1 0)
  | cap : IsCirclePiece (Cobordism.elementary 0 1)
  | swap : IsCirclePiece (Cobordism.ofIso (O₁ := Smoothing.circles 2) (O₁' := Smoothing.circles 2)
      ⟨fun _ => rfl, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2)⟩)
  | cylinder : IsCirclePiece (Cobordism.id (Smoothing.circles 1))

/-- A **building block**: a disjoint union of pieces drawn from the nine surfaces merge, split,
cup, cap, exchange, cylinder, `id_I`, `T1` and `T2`, of which exactly one is `id_I`, `T1` or
`T2`.  The order of the pieces is immaterial: a surface that differs from such a union by a
renaming of the circles at its two ends is one as well. -/
inductive IsBuildingBlock : ∀ {O O' : Smoothing 2}, Cobordism O O' → Prop
  | idInterval : IsBuildingBlock (Cobordism.id interval)
  | split : IsBuildingBlock saddleSplit
  | merge : IsBuildingBlock saddleMerge
  | disjointUnion {A A' : Smoothing 0} {O O' : Smoothing 2} {P : Cobordism A A'}
      {B : Cobordism O O'} (hP : IsCirclePiece P) (hB : IsBuildingBlock B) :
      IsBuildingBlock (P.disjointUnion B)
  | rename {O O' Q Q' : Smoothing 2} {B : Cobordism O O'} (a : O.Iso Q) (b : O'.Iso Q')
      (hB : IsBuildingBlock B) : IsBuildingBlock (B.transport a b)

/-- A surface between intervals with circles that is a composite of building blocks. -/
inductive IsGenerated : ∀ {O O' : Smoothing 2}, Cobordism O O' → Prop
  | block {O O' : Smoothing 2} {B : Cobordism O O'} (hB : IsBuildingBlock B) : IsGenerated B
  | comp {O O' O'' : Smoothing 2} {C : Cobordism O O'} {C' : Cobordism O' O''}
      (hC : IsGenerated C) (hC' : IsGenerated C') : IsGenerated (C.comp C')

end Khovanov
