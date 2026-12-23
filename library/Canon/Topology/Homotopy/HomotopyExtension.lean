import Canon.Topology.Homotopy.Equiv

universe u v w

open unitInterval

namespace Set

variable {X : Type u} [TopologicalSpace X]

/-- The pair `(X, A)` has the homotopy extension property if, for every map `f₀ : X → Y` and
every homotopy `f_t : A → Y` of `f₀|A`, there is a homotopy `f_t : X → Y` of `f₀` extending it.
Equivalently, every pair of maps `X × {0} → Y` and `A × I → Y` agreeing on `A × {0}` extends to
`X × I → Y`. Test spaces `Y` live in the universe of `X`.

See more: Friedl, Algebraic Topology I–VI, §39.1, Definition (1) (The Homotopy Extension Property);
Cohen, Bundles, Manifolds, and Homotopy, Definition 4.6.
Catalogue: ht-def-homotopy-extension-property. -/
def HasHomotopyExtensionProperty (A : Set X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (f₀ : C(X, Y)) (f₁ : C(A, Y))
    (F : (f₀.restrict A).Homotopy f₁),
    ∃ (g₁ : C(X, Y)) (G : f₀.Homotopy g₁), ∀ (t : I) (a : A), G (t, a) = F (t, a)

/-- The subspace `A` is *contractible in `X`* if the inclusion `A ↪ X` is homotopic to a constant
map.

See more: Friedl, Algebraic Topology I–VI, §85.1, Definition (3).
Catalogue: ht-def-a-is-contractible-in-x. -/
def IsContractibleIn (A : Set X) : Prop :=
  ((ContinuousMap.id X).restrict A).Nullhomotopic

/-- The *free mapping cylinder* `Mi = X × {0} ∪ A × I` of the inclusion `i : A → X`, a subspace
of the cylinder `X × I`; its inclusion `j : Mi → X × I` is `Subtype.val`.

Original citation: May, Ponto, More Concise Algebraic Topology, Lemma 1.3.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, Proposition 1; Dugger,
A primer on homotopy colimits, Example 8.1.
Catalogue: ht-con-mapping-cylinder-2. -/
def freeMappingCylinder (A : Set X) : Set (X × I) :=
  univ ×ˢ {0} ∪ A ×ˢ univ

/-- The *cofiber* `X/A` of `A ↪ X`: the quotient of `X ⊔ {∗}` collapsing `A ∪ {∗}` to the point
`∗`, with the quotient topology. For a cofibration this is the topological cokernel; for
`A = ∅` it is `X₊`.

See more: Friedl, Algebraic Topology I–VI, §3.6, definition of X/A, (a)–(b); Cohen, Bundles, Homotopy,
and Manifolds, Definition 7.7; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-cofiber. -/
abbrev Cofiber (A : Set X) : Type u :=
  Quot fun (p q : X ⊕ PUnit.{u + 1}) ↦ ∃ a ∈ A, p = .inl a ∧ q = .inr PUnit.unit

/-- The quotient map `X → X/A`.

See more: Friedl, Algebraic Topology I–VI, §3.6, definition of X/A, (a)–(b); Cohen, Bundles, Homotopy,
and Manifolds, Definition 7.7; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-cofiber. -/
def Cofiber.proj (A : Set X) : C(X, A.Cofiber) :=
  ⟨fun x ↦ Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The basepoint `∗ = A/A` of the cofiber `X/A`.

See more: Friedl, Algebraic Topology I–VI, §3.6, definition of X/A, (a)–(b); Cohen, Bundles, Homotopy,
and Manifolds, Definition 7.7; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-cofiber. -/
def Cofiber.pt (A : Set X) : A.Cofiber :=
  Quot.mk _ (.inr PUnit.unit)

end Set

namespace ContinuousMap

variable {X : Type u} [TopologicalSpace X]

/-- A homotopy `h : X × I → X` is a *deformation* if `h₀`, its restriction at time `0`, is the
identity map of `X`.

Original citation: May, Ponto, More Concise Algebraic Topology, §1.3.
See more: Powell, Algebraic Topology IV lecture notes, Definition 4.11.
Catalogue: ht-def-deformation. -/
def IsDeformation (h : C(X × I, X)) : Prop :=
  ∀ x, h (x, 0) = x

/-- A *homotopy equivalence rel `Y`* `W ≃ Z rel Y` of spaces `W`, `Z` containing `Y` (via
`iW : Y → W`, `iZ : Y → Z`): maps `φ : W → Z` and `ψ : Z → W` that restrict to the identity
on `Y`, with `ψφ ≃ 1` and `φψ ≃ 1` via homotopies restricting to the identity on `Y` at all times.

See more: May, A Concise Course in Algebraic Topology, Ch. 6 §5.
Catalogue: ht-def-homotopy-equivalence-rel-y. -/
structure HomotopyEquivRel {Y : Type w} {W : Type u} {Z : Type v} [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] (iW : C(Y, W)) (iZ : C(Y, Z)) where
  /-- The map `φ : W → Z`. -/
  toFun : C(W, Z)
  /-- The map `ψ : Z → W`. -/
  invFun : C(Z, W)
  /-- `φ` is the identity on `Y`. -/
  toFun_comp : toFun.comp iW = iZ
  /-- `ψ` is the identity on `Y`. -/
  invFun_comp : invFun.comp iZ = iW
  /-- `ψφ ≃ 1` rel `Y`. -/
  left_inv : (invFun.comp toFun).HomotopicRel (.id W) (Set.range iW)
  /-- `φψ ≃ 1` rel `Y`. -/
  right_inv : (toFun.comp invFun).HomotopicRel (.id Z) (Set.range iZ)

end ContinuousMap
