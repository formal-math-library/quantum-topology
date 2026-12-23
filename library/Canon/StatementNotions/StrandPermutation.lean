/-
The permutations of the parallels of a cable, acting on its homology.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.StatementNotions.StrandExchange

/-!
# The permutations of the parallels of a cable

On the `gl₂` Khovanov–Rozansky homology of a cable the braid group on all parallels of a component
acts through the symmetric group, whatever the directions of the parallels.  A permutation that
keeps the directions acts by the cobordism of any braid with this permutation.  A braid of two
parallels of opposite directions would turn the directions round; the two are exchanged by the map
`id - ⌣ ∘ ⌢`.  The other permutations act by composites.

## Main definitions

* `StatementNotions.IsStrandPermutation K T σ f`: the permutation `σ` of the parallels acts by `f`.
-/

open scoped Manifold DirectSum
open Lasagna Metric

noncomputable section

namespace StatementNotions

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The transposition of the last two parallels of opposite directions of the `i`-th component. -/
def lastExchange (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∀ j, Equiv.Perm (Fin ((addPair c i).1 j) ⊕ Fin ((addPair c i).2 j)) :=
  Pi.mulSingle i (Equiv.swap (.inl ⟨c.1 i, by simp [addPair]⟩) (.inr ⟨c.2 i, by simp [addPair]⟩))

section Theory

variable {R : Type w} [CommRing R] {N : ℕ}

/-- The cobordism `E` of a link to itself acts on the module of the link by the maps `f`, one for
every bidegree. -/
def ActsBy (A : Theory.{v} R N) {S : SphereLink} (E : Diagram (fun _ : Unit => S) S)
    (f : ∀ d : ℤ × ℤ, Module.End R (A.space S d)) : Prop :=
  ∀ d (v : A.space S d),
    DirectSum.of (fun p => A.space S p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => A.space S p) d (f d v)

/-- The permutation `σ` of the parallels acts by the maps `f`, for any lasagna algebra `A`: the
pair `(σ, f)` is a product of pairs of the following two kinds.

* A permutation that keeps the directions, and the maps of the cobordism `S¹ × b` of a geometric
  braid `b` with this permutation.
* The transposition of the last two parallels of opposite directions, and the maps `id - ⌣ ∘ ⌢`. -/
def IsStrandPermutation.InTheory (A : Theory.{v} R N) (T : Knot.Tube L)
    {c : (Fin m → ℕ) × (Fin m → ℕ)} (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)))
    (f : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)) : Prop :=
  ∀ S : ∀ c : (Fin m → ℕ) × (Fin m → ℕ), Subsemigroup
      ((∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) ×
        ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)),
    (∀ c (b : CableBraid c) (E : Diagram (fun _ : Unit => cable T c) (cable T c)) f,
      E.IsBraid T b → ActsBy A E f →
        (fun i => Equiv.sumCongr (b.perm i).1 (b.perm i).2, f) ∈ S c) →
    (∀ c i (E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))) f,
      IsCapCup T i E → ActsBy A E f → (lastExchange c i, 1 - f) ∈ S (addPair c i)) →
    (σ, f) ∈ S c

end Theory

variable {k : Type} [Field k] [CharZero k]

/-- The permutation `σ` of the parallels in the cable `L(k⁺, k⁻)` **acts on the `gl₂`
Khovanov–Rozansky homology of the cable by the maps `f`**, one for every bidegree.  Here `σ`
permutes, for every component by itself, all its parallels, whatever their directions.

* A permutation that keeps the directions acts by the cobordism `S¹ × b` of every geometric braid
  `b` with this permutation.
* The transposition of the last two parallels of opposite directions acts by `id - ⌣ ∘ ⌢`, where
  `⌣ ∘ ⌢` caps the two off by an annulus and bears them anew by another one.
* A product acts by the composite.

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: sullivan-zhang-kirby-belts-categorified p.27
Convention: `KhR₂` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; a diagram keeps directions, so for opposite parallels the page's `Σᵢ` is given by its value `id - ⌣ ∘ ⌢`, p.27; that every `σ` acts by exactly one `f` is a theorem. -/
def IsStrandPermutation (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})
    (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)))
    (f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d)) : Prop :=
  IsStrandPermutation.InTheory K.1 T σ f

end StatementNotions

end
