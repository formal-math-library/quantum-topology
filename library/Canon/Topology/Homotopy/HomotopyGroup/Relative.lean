import Canon.Topology.CWComplex.Classical.Skeleton
import Canon.Topology.Homotopy.HomotopyGroup.Action

universe u

noncomputable section

open Metric ContinuousMap

namespace RelHomotopyGroup

variable {X : Type u} [TopologicalSpace X]

/-- `f : Dⁿ → X` is a map of triples `(Dⁿ, Sⁿ⁻¹, p) → (X, A, a)`: it sends the basepoint
`p = (1, 0, …, 0)` to `a` and the boundary sphere `Sⁿ⁻¹` (points of norm `1`) into `A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.52.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §111.4, Convention after Lemma 111.6;
Cohen, Bundles, Manifolds, and Homotopy, Definition 4.2; Cohen, Bundles, Homotopy, and Manifolds,
Definition 7.2.
See more: Friedl, Algebraic Topology I–VI, §111.4, Convention after Lemma 111.6.
See more: May, A concise course in algebraic topology, §1, unnumbered (p. 65).
See more: May, A concise course in algebraic topology, §2, unnumbered (pp. 65–66).
Catalogue: ht-def-relative-homotopy-group. -/
def IsPairMap (n : ℕ) [NeZero n] (A : Set X) (a : A)
    (f : C(EuclideanSpace.closedUnitDisk n, X)) : Prop :=
  f ⟨EuclideanSpace.single 0 1, by
      simp only [EuclideanSpace.closedUnitDisk, mem_closedBall_zero_iff, PiLp.norm_single,
        norm_one, le_refl]⟩ = a ∧
    ∀ z : EuclideanSpace.closedUnitDisk n, ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 → f z ∈ A

end RelHomotopyGroup

/-- The relative homotopy group `πₙ(X, A, a) = [Dⁿ, Sⁿ⁻¹, p; X, A, a]` (`n ≥ 1`): maps of triples
`(Dⁿ, Sⁿ⁻¹, p) → (X, A, a)` modulo homotopy through maps of triples. A pointed set for `n = 1`, a
group for `n = 2`, abelian for `n ≥ 3` (catalogued separately).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.52.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §111.4, Convention after Lemma 111.6;
Cohen, Bundles, Manifolds, and Homotopy, Definition 4.2; Cohen, Bundles, Homotopy, and Manifolds,
Definition 7.2.
See more: Friedl, Algebraic Topology I–VI, §111.4, Convention after Lemma 111.6.
See more: May, A concise course in algebraic topology, §1, unnumbered (p. 65).
See more: May, A concise course in algebraic topology, §2, unnumbered (pp. 65–66).
Catalogue: ht-def-relative-homotopy-group. -/
def RelHomotopyGroup (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] (A : Set X) (a : A) :
    Type u :=
  Quot fun f g : {f // RelHomotopyGroup.IsPairMap n A a f} =>
    HomotopicWith f.1 g.1 (RelHomotopyGroup.IsPairMap n A a)

namespace RelHomotopyGroup

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- The action of `π₁(A, a)` on `πₙ(X, A, a)`, given by its graph: `SMulRel α c d` says
`α · c = d`, i.e. `c = [f]`, `d = [g]` and there is a homotopy from `g` to `f` through maps sending
`Sⁿ⁻¹` into `A` along which the basepoint `p` traces a loop in `A` of class `α`.
Davis–Kirk's u·[f] is u⁻¹·[f] here: their `F` runs from `f` to `F(−, 1)` while `p` traces a loop
`l` of class `u`, so `SMulRel u [F(−, 1)] [f]` holds, and reversing `F` and `l`,
`SMulRel u⁻¹ [f] [F(−, 1)]`. The graph is read as a left action of the field's `π₁` (first `α`,
then `β`), in the direction of `HomotopyGroup.SMulRel`; an equivariance statement for the long
exact sequence of the pair must use that same direction. Not claimed here: that the graph is total
and single-valued (Davis–Kirk obtain `F`, hence totality, from the homotopy extension property;
their proof of 6.63 does not argue independence of the choices).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Miller, Lectures on Algebraic Topology, Lecture 47; Maxim, Lecture Notes on Homotopy Theory
and Applications, §1.2, Remark 1.2.9.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
def SMulRel (α : FundamentalGroup.Concat A a) (c d : RelHomotopyGroup n A a) : Prop :=
  ∃ f g : {f // IsPairMap n A a f}, Quot.mk _ f = c ∧ Quot.mk _ g = d ∧
    ∃ (H : HomotopyWith g.1 f.1 fun h => ∀ z : EuclideanSpace.closedUnitDisk n,
        ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 → h z ∈ A) (l : Path a a),
      FundamentalGroup.Concat.mk l = α ∧
        ∀ t, H (t, ⟨EuclideanSpace.single 0 1, by
          simp only [EuclideanSpace.closedUnitDisk, mem_closedBall_zero_iff, PiLp.norm_single,
            norm_one, le_refl]⟩) = l t

end RelHomotopyGroup

/-- A pair `(X, A)` with basepoint `a ∈ A` is `n`-simple if `π₁(A, a)` acts trivially on
`πₙ(X, A, a)`. The direction of `RelHomotopyGroup.SMulRel` does not matter here: every `α` fixes
every class iff every `α⁻¹` does, so Davis–Kirk's `u · [f] = [f]` reads the same.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.64.
See more: Miller, Lectures on Algebraic Topology, Lecture 47; Maxim, Lecture Notes on Homotopy Theory
and Applications, §1.2, Remark 1.2.9.
Catalogue: ht-def-n-simple-pair. -/
def IsNSimplePair (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] (A : Set X) (a : A) :
    Prop :=
  ∀ (α : FundamentalGroup.Concat A a) (c : RelHomotopyGroup n A a), RelHomotopyGroup.SMulRel α c c

/-- A based space `(Y, y)` is `n`-simple if `π₁(Y, y)` acts trivially on `πₙ(Y, y)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.61.
See more: Miller, Lectures on Algebraic Topology, Definition 46.2; Maxim, Lecture Notes on Homotopy
Theory and Applications, Definition 1.1.8.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Eilenberg–MacLane G-spaces and
Postnikov towers, unnumbered.
See more: May, A concise course in algebraic topology, Definition, §5, unnumbered (p. 142).
See more: May, A concise course in algebraic topology, §4, unnumbered (p. 182).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 1.4.4.
See more: Miller, Lectures on Algebraic Topology, Definition 46.2; Ranicki, Algebraic and Geometric
Surgery, Remark 3.3.
Original citation: Hatcher, Algebraic Topology, §4.1.
See more: Ranicki, Algebraic and Geometric Surgery, Remark 3.3 (n-simple).
See more: Miller, Lectures on Algebraic Topology, Definition 46.2 (simple, abelian).
Catalogue: ht-def-simple-space. -/
def IsNSimpleSpace (n : ℕ) (Y : Type u) [TopologicalSpace Y] (y : Y) : Prop :=
  ∀ (α : FundamentalGroup.Concat Y y) (c : HomotopyGroup (Fin n) Y y), HomotopyGroup.SMulRel α c c

/-- A based space `(Y, y)` is simple (Hatcher: abelian) if it is `n`-simple for every `n`; in
particular `π₁(Y, y)` is abelian.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.61.
See more: Miller, Lectures on Algebraic Topology, Definition 46.2; Maxim, Lecture Notes on Homotopy
Theory and Applications, Definition 1.1.8.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Eilenberg–MacLane G-spaces and
Postnikov towers, unnumbered.
See more: May, A concise course in algebraic topology, Definition, §5, unnumbered (p. 142).
See more: May, A concise course in algebraic topology, §4, unnumbered (p. 182).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 1.4.4.
See more: Miller, Lectures on Algebraic Topology, Definition 46.2; May, A Concise Course in Algebraic
Topology, §5.
Original citation: Hatcher, Algebraic Topology, §4.1.
See more: Ranicki, Algebraic and Geometric Surgery, Remark 3.3 (n-simple).
See more: Miller, Lectures on Algebraic Topology, Definition 46.2 (simple, abelian).
Catalogue: ht-def-simple-space. -/
def IsSimpleSpace (Y : Type u) [TopologicalSpace Y] (y : Y) : Prop :=
  ∀ n, IsNSimpleSpace n Y y

end
