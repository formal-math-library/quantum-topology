import Canon.Skein.Surface.Pants

open Set unitInterval Topology

namespace HeegaardMove

variable {S : Type*} [TopologicalSpace S] {n k : ℕ}

/-- An isotopy of a family of curves in `Σ ∖ w`: the curves `γ i` move to the curves `γ' i` in a
one-parameter family `H i : S¹ × [0, 1] → S`, each slice `θ ↦ H i (θ, t)` a topological
embedding of the circle (the family moves by isotopy), no point of the family on a basepoint
`w`, and for each time `t` the curves `H i (·, t)` pairwise disjoint; `H i (·, 0)` traces
`γ i` and `H i (·, 1)` traces `γ' i`. The print moves the α and the β curves of a pointed
Heegaard diagram `(Σ, α, β, w)` in two such families; the surface here is any space, and the
print's smooth curves are topological. Two such families, one of α and one of β curves, make
the isotopy of diagrams of Ozsváth–Szabó's Definition 2.1 (`IsDiagramIsotopy`, `k = 0`).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram;
qt-def-heegaard-moves (at k = 0). -/
def IsCurveIsotopy (w : Fin k → S) (γ γ' : Fin n → Set S) : Prop :=
  ∃ H : Fin n → C(Circle × I, S),
    (∀ i t, IsEmbedding fun θ => H i (θ, t)) ∧
    (∀ i p, H i p ∉ range w) ∧
    (∀ t, Pairwise fun i j =>
      Disjoint (range fun θ => H i (θ, t)) (range fun θ => H j (θ, t))) ∧
    (∀ i, range (fun θ => H i (θ, 0)) = γ i) ∧
    (∀ i, range (fun θ => H i (θ, 1)) = γ' i)

/-- A handleslide in `Σ ∖ w` of a family of curves. For two indices `i ≠ j`, the curve `γ j` is
replaced by `γ' j` and every other curve is kept. The three curves `γ i`, `γ j` and `γ' j`
bound a pair of pants in the surface that avoids the basepoints and the other curves `γ l`.

Concretely, there is a topological embedding `e` of the model pair of pants `standardPants`
into `S`. Its image misses the basepoints and the curves `γ l` with `l ≠ i, j`, and it carries
the three boundary circles of the model onto `γ i`, `γ j`, `γ' j` in some order.

This is the source's handleslide of α (and likewise of β) on a pointed Heegaard diagram; here
the surface is any space. At `k = 0` it is also the single handleslide of Ozsváth–Szabó
(§2.1, pdf p. 5), and `IsHandleslides` takes finite sequences of these. Ozsváth–Szabó assert
that the new curves are again attaching circles when the old ones are. That is not part of
this definition and is not stated here.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram;
qt-def-heegaard-moves (at k = 0). -/
def IsHandleslide (w : Fin k → S) (γ γ' : Fin n → Set S) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ (∀ l, l ≠ j → γ' l = γ l) ∧
    ∃ e : standardPants → S, IsEmbedding e ∧ range e ⊆ (range w)ᶜ ∧
      (∀ l, l ≠ i → l ≠ j → Disjoint (range e) (γ l)) ∧
      ∃ τ : Equiv.Perm (Fin 3), ∀ m : Fin 3,
        ![γ i, γ j, γ' j] m = e '' (Subtype.val ⁻¹' range (standardPantsBoundary (τ m)))

/-- One isotopy or handleslide of the data `(Σ, α, β, w)` of a pointed Heegaard diagram, taking
the α curves `α` and β curves `β` to `α'` and `β'`: an isotopy (the α curves and the β curves
each move by `IsCurveIsotopy` in `Σ ∖ w`), or a handleslide of α (β kept), or a handleslide of
β (α kept). Stabilization, the third Heegaard move of the print, is not included: Sarkar and
Wang do not use it. That the data form a pointed Heegaard diagram is not asked here.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def IsIsotopyOrHandleslide (w : Fin k → S) (α β α' β' : Fin n → Set S) : Prop :=
  (IsCurveIsotopy w α α' ∧ IsCurveIsotopy w β β') ∨
    (IsHandleslide w α α' ∧ β' = β) ∨ (α' = α ∧ IsHandleslide w β β')

/-- The data `(Σ, α′, β′)` is isotopic to `(Σ, α, β)`: on the same surface, two one-parameter
families `α_t` and `β_t` move by isotopies so that for each `t` the α curves are embedded and
pairwise disjoint, and so are the β curves: the α curves move to `α′` and the β curves to `β′`,
each by `IsCurveIsotopy`. Without basepoints (`k = 0`) this is the unpointed notion of the
print; with basepoints `w` the curves never cross them.
The print's curves are smooth, here topological; that the data form Heegaard diagrams is not
asked here.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
def IsDiagramIsotopy (w : Fin k → S) (α β α' β' : Fin n → Set S) : Prop :=
  IsCurveIsotopy w α α' ∧ IsCurveIsotopy w β β'

/-- The family `γ'` is obtained by handleslides amongst the curves `γ`: a finite sequence of
handleslides (`IsHandleslide`) leads from `γ` to `γ'`, the empty sequence included. Under the
source's definition of a handleslide of diagrams, one family may stay as it is while the other
moves, so a family is obtained from itself by no handleslide. Without basepoints (`k = 0`) this
is the unpointed notion of the source; with basepoints `w`, each pair of pants misses them.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
def IsHandleslides (w : Fin k → S) (γ γ' : Fin n → Set S) : Prop :=
  Relation.ReflTransGen (IsHandleslide w) γ γ'

/-- The data `(Σ, α′, β′)` is obtained from `(Σ, α, β)` by handleslides: on the same surface,
`α′` is obtained by handleslides amongst the `α` and `β′` by handleslides amongst the `β`
(`IsHandleslides`). That the data form Heegaard diagrams is not asked here.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
def IsDiagramHandleslides (w : Fin k → S) (α β α' β' : Fin n → Set S) : Prop :=
  IsHandleslides w α α' ∧ IsHandleslides w β β'

/-- The pair `(α′, β′)` is reached from `(α, β)` by isotopies and handleslides in `Σ ∖ w`: a
finite sequence of moves `IsIsotopyOrHandleslide`, the empty sequence included. That the
data form pointed Heegaard diagrams is not asked here.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def IsIsotopiesAndHandleslides (w : Fin k → S) (α β α' β' : Fin n → Set S) : Prop :=
  Relation.ReflTransGen
    (fun p q : (Fin n → Set S) × (Fin n → Set S) => IsIsotopyOrHandleslide w p.1 p.2 q.1 q.2)
    (α, β) (α', β')

end HeegaardMove
