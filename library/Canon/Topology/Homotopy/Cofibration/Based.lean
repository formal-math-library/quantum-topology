import Canon.Topology.Homotopy.HCofibration
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.Topology.CWComplex.Classical.Basic

universe u v

open CategoryTheory unitInterval

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The *reduced cylinder* `X ∧ I₊` of a based space `(X, x₀)`: the quotient of `X × I` by the
line `{x₀} × I` through the basepoint. It is the domain of based homotopies.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.3.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 and §5; Malkiewich, Spectra and stable
homotopy theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 58).
Catalogue: ht-def-reduced-cylinder. -/
abbrev ReducedCylinder (x₀ : X) : Type u :=
  Quot fun a b : X × I ↦ a.1 = x₀ ∧ b.1 = x₀

namespace ReducedCylinder

/-- The basepoint of `X ∧ I₊`: the image of the line `{x₀} × I`.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.3.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 and §5; Malkiewich, Spectra and stable
homotopy theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 58).
Catalogue: ht-def-reduced-cylinder. -/
def pt (x₀ : X) : ReducedCylinder x₀ :=
  Quot.mk _ (x₀, 0)

/-- The inclusion `i_t : X → X ∧ I₊`, `x ↦ [x, t]`, at time `t`.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.3.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 and §5; Malkiewich, Spectra and stable
homotopy theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 58).
Catalogue: ht-def-reduced-cylinder. -/
def incl (x₀ : X) (t : I) : C(X, ReducedCylinder x₀) :=
  ⟨fun x ↦ Quot.mk _ (x, t),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩

end ReducedCylinder

/-- The *reduced cocylinder* `F(I₊, Y)` of a based space `(Y, y₀)`: the space `C(I, Y)` of
unbased maps `I → Y` with the compact-open topology, based at the constant map at `y₀`.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.3.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 and §5; Malkiewich, Spectra and stable
homotopy theory.
Catalogue: ht-def-reduced-cocylinder. -/
def reducedCocylinder (y₀ : Y) : PointedTopCat.{v} :=
  PointedTopCat.of C(I, Y) (.const I y₀)

namespace ContinuousMap

/-- A based map `i : (A, a₀) → (X, x₀)` is a *based cofibration* if it has the lifting
property against `p₀ : F(I₊, Y) → Y` for every based space `(Y, y₀)`: for based `φ : X → Y` and
`h : A → F(I₊, Y)` with `p₀ ∘ h = φ ∘ i` there is a based `λ : X → F(I₊, Y)` with `λ ∘ i = h` and
`p₀ ∘ λ = φ`; equivalently `i` has the based homotopy extension property.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 4.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 and §5; Malkiewich, Spectra and stable
homotopy theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 58).
See more: Nikolaus–Scholze, On topological cyclic homology, Remark C.9.
Catalogue: ht-def-cofibration-3. -/
def IsBasedCofibration {A : Type v} [TopologicalSpace A] {a₀ : A} {x₀ : X}
    (i : BasedMap a₀ x₀) : Prop :=
  ∀ (Z : Type (max u v)) [TopologicalSpace Z] (z₀ : Z) (φ : BasedMap x₀ z₀)
    (h : BasedMap a₀ (reducedCocylinder z₀).pt),
    (∀ a, (show C(I, Z) from h.1 a) 0 = φ.1 (i.1 a)) →
      ∃ l : BasedMap x₀ (reducedCocylinder z₀).pt,
        (∀ a, l.1 (i.1 a) = h.1 a) ∧ ∀ x, (show C(I, Z) from l.1 x) 0 = φ.1 x

/-- A based map `p : (E, e₀) → (B, b₀)` is a *based fibration* if it has the right lifting
property against `i₀ : Y → Y ∧ I₊` for every based space `(Y, y₀)`: for based `e : Y → E` and
`h : Y ∧ I₊ → B` with `h ∘ i₀ = p ∘ e` there is a based `λ : Y ∧ I₊ → E` with `λ ∘ i₀ = e` and
`p ∘ λ = h` (the based covering homotopy property).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 4.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 and §5; Malkiewich, Spectra and stable
homotopy theory.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (p. 61).
Catalogue: ht-def-based-fibration. -/
def IsBasedFibration {E : Type u} [TopologicalSpace E] {e₀ : E} {b₀ : Y}
    (p : BasedMap e₀ b₀) : Prop :=
  ∀ (Z : Type (max u v)) [TopologicalSpace Z] (z₀ : Z) (e : BasedMap z₀ e₀)
    (h : BasedMap (ReducedCylinder.pt z₀) b₀),
    (∀ z, h.1 (ReducedCylinder.incl z₀ 0 z) = p.1 (e.1 z)) →
      ∃ l : BasedMap (ReducedCylinder.pt z₀) e₀,
        (∀ z, l.1 (ReducedCylinder.incl z₀ 0 z) = e.1 z) ∧ ∀ w, p.1 (l.1 w) = h.1 w

/-- A map `p : E → B` is a *free fibration* (Hurewicz fibration) if it has the covering homotopy
property for every space `Y`: for `e : Y → E` and a homotopy `h : Y × I → B` with
`h(y, 0) = p(e y)` there is `λ : Y × I → E` with `λ(y, 0) = e y` and `p ∘ λ = h`. No basepoint
enters. The free cofibration is `ContinuousMap.IsHCofibration`.
Original citation: May, Ponto, More Concise Algebraic Topology, §1.3.
See more: Miller, Lectures on Algebraic Topology, Definition 43.1; Lurie, Kerodon, Remark 3.6.6.9;
Rognes, Spectral Sequences.
Catalogue: ht-def-free-cofibration-and-free-fibration. -/
def IsHFibration {E : Type u} [TopologicalSpace E] (p : C(E, Y)) : Prop :=
  ∀ (Z : Type (max u v)) [TopologicalSpace Z] (e : C(Z, E)) (h : C(Z × I, Y)),
    (∀ z, h (z, 0) = p (e z)) →
      ∃ l : C(Z × I, E), (∀ z, l (z, 0) = e z) ∧ ∀ w, p (l w) = h w

end ContinuousMap

namespace PointedTopCat

/-- The objects of `HoT` inside `hT`: based spaces `(X, x₀)` that are compactly generated, weak
Hausdorff and nondegenerately based, and based homotopy equivalent to a (Hausdorff) CW complex
`(Z, z₀)`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5.
Catalogue: ht-def-based-homotopy-category. -/
def hasCWHomotopyType : ObjectProperty HomotopyCat.{u} := fun X ↦
  UCompactlyGeneratedSpace.{u} X.as.right ∧ WeakHausdorffSpace.{u} X.as.right ∧
    IsWellPointed X.as.pt ∧
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z)
      (_ : Topology.CWComplex (Set.univ : Set Z)) (z₀ : Z),
      Nonempty (ContinuousMap.BasedHomotopyEquiv X.as.pt z₀)

/-- The *based homotopy category* `HoT`: the full subcategory of nondegenerately based compactly
generated spaces having the homotopy type of a CW complex, with based homotopy classes of based
maps.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5.
Catalogue: ht-def-based-homotopy-category. -/
abbrev HoT : Type (u + 1) :=
  hasCWHomotopyType.{u}.FullSubcategory

end PointedTopCat
