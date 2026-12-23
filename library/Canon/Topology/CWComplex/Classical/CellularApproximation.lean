import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Homotopy.Fibration.Transport
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open Set Topology

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Postcomposition with a map of pairs `f : (X, A) → (Y, B)`, from the space of maps of pairs
`(K, L) → (X, A)` to that of maps of pairs `(K, L) → (Y, B)`; on fibers of the evaluation at
`e₀ ∈ Sᵠ⁻¹` it induces `f_* : πq(X, A, a) → πq(Y, B, f a)`.
See more: May, A Concise Course in Algebraic Topology, Definition, §1, unnumbered (p. 83).
Catalogue: ht-def-n-equivalence-2. -/
def mapsOfPairsComp {K : Type*} [TopologicalSpace K] {L : Set K} {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : MapsTo f A B) : C(mapsOfPairs L A, mapsOfPairs L B) where
  toFun g := ⟨f.comp g.1, hf.comp g.2⟩
  continuous_toFun := ((continuous_postcomp f).comp continuous_subtype_val).subtype_mk _

end ContinuousMap

/-- A pair `(X, A)` is *`n`-connected* if `π₀(A) → π₀(X)` is surjective (every point of `X` is
joined by a path to a point of `A`) and `πq(X, A, a) = 0` for `1 ≤ q ≤ n` and all `a ∈ A`: the
space of maps of triples `(Dᵠ, Sᵠ⁻¹, e₀) → (X, A, a)` is path connected.
See more: May, A Concise Course in Algebraic Topology, Definition, §4, unnumbered (p. 76).
See more: May, A Concise Course in Algebraic Topology, Ch. 10 §4, Definition.
Catalogue: ht-def-n-connected-pair. -/
def IsNConnectedPair {X : Type*} [TopologicalSpace X] (n : ℕ) (A : Set X) : Prop :=
  (∀ x : X, ∃ a ∈ A, Joined x a) ∧
    ∀ k < n, ∀ a : A, IsPathConnected (ContinuousMap.diskEvalOfPairsFiber k A a)

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map of pairs `f : (X, A) → (Y, B)` is an *`n`-equivalence* if a point `x ∈ X` lies in a path
component meeting `A` iff `f x` lies in one meeting `B` (May's
`(f_*)⁻¹(im(π₀B → π₀Y)) = im(π₀A → π₀X)`), and for every `a ∈ A`,
`f_* : πq(X, A, a) → πq(Y, B, f a)` is surjective for `1 ≤ q ≤ n` and injective for `1 ≤ q < n`.
Here `πq` is `π₀` of the space of maps of triples `(Dᵠ, Sᵠ⁻¹, e₀) → (X, A, a)`, `q = k + 1`.
See more: May, A Concise Course in Algebraic Topology, Definition, §1, unnumbered (p. 83).
Catalogue: ht-def-n-equivalence-2. -/
def IsNEquivalenceOfPairs (n : ℕ) (f : C(X, Y)) (A : Set X) (B : Set Y) : Prop :=
  ∃ hf : MapsTo f A B,
    (∀ x : X, (∃ b ∈ B, Joined (f x) b) ↔ ∃ a ∈ A, Joined x a) ∧
    ∀ k < n, ∀ a : A,
      (∀ h ∈ diskEvalOfPairsFiber k B ⟨f a, hf a.2⟩, ∃ g ∈ diskEvalOfPairsFiber k A a,
        JoinedIn (diskEvalOfPairsFiber k B ⟨f a, hf a.2⟩) (mapsOfPairsComp f hf g) h) ∧
      (k + 1 < n → ∀ g ∈ diskEvalOfPairsFiber k A a, ∀ g' ∈ diskEvalOfPairsFiber k A a,
        JoinedIn (diskEvalOfPairsFiber k B ⟨f a, hf a.2⟩) (mapsOfPairsComp f hf g)
          (mapsOfPairsComp f hf g') → JoinedIn (diskEvalOfPairsFiber k A a) g g')

variable [T2Space X] [T2Space Y]

/-- A map of pairs `f : (X, A) → (Y, B)` of relative CW complexes (`C` over the base `D`, `E` over
`F`) is *cellular* if `f(A) ⊆ B` and `f(Xⁿ) ⊆ Yⁿ` for every `n`, `Xⁿ` the `n`-skeleton.
See more: May, A Concise Course in Algebraic Topology, Definition, §1(iv), unnumbered (p. 73).
Catalogue: ht-def-cellular-map-2. -/
def IsCellular (C : Set X) {D : Set X} [RelCWComplex C D] (E : Set Y) {F : Set Y}
    [RelCWComplex E F] (f : C(X, Y)) : Prop :=
  MapsTo f D F ∧
    ∀ n : ℕ, MapsTo f (RelCWComplex.skeleton C n : Set X) (RelCWComplex.skeleton E n : Set Y)

/-- A homotopy `H : f ≃ g` between maps of CW complexes is *cellular* if it is a cellular map
`X × I → Y` for the product cell structure on `X × I` (cells `e × 0`, `e × 1`, `e × (0, 1)`):
`H((Xⁿ × ∂I) ∪ (Xⁿ⁻¹ × I)) ⊆ Yⁿ` for every `n`, with `X⁻¹ = ∅`. Mathlib's homotopies take the
time coordinate first. Then `f` and `g` are cellular.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (p. 75).
Catalogue: ht-def-cellular-homotopy. -/
def Homotopy.IsCellular (C : Set X) [CWComplex C] (E : Set Y) [CWComplex E] {f g : C(X, Y)}
    (H : f.Homotopy g) : Prop :=
  ∀ n : ℕ, MapsTo H (({0, 1} : Set unitInterval) ×ˢ (RelCWComplex.skeleton C n : Set X) ∪
    univ ×ˢ (RelCWComplex.skeletonLT C n : Set X)) (RelCWComplex.skeleton E n : Set Y)

end ContinuousMap

namespace Topology

/-- A *CW approximation* `γ : ΓX → X` of a space `X`: a CW complex `ΓX` (`CWSpace`) with a weak
homotopy equivalence `γ`, a bijection on path components and on `πₙ(ΓX, z) → πₙ(X, γ z)` for all
`n` and `z`. May builds `ΓX` as the colimit of cellular inclusions `X₁ → X₂ → ⋯`, `X₁` a wedge of
spheres and `Xₙ₊₁` obtained from `Xₙ` by attaching reduced cylinders `Sⁿ ∧ I₊`.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered construction (pp. 77-78).
Catalogue: ht-con-cw-approximation. -/
structure CWApproximation (X : Type u) [TopologicalSpace X] where
  /-- The approximating CW complex `ΓX`. -/
  space : Type u
  /-- The topology of `ΓX`. -/
  [topologicalSpace : TopologicalSpace space]
  /-- The CW structure of `ΓX`. -/
  [cwSpace : CWSpace space]
  /-- The map `γ : ΓX → X`. -/
  map : C(space, X)
  /-- `γ` is a bijection on path components. -/
  bijective_zerothHomotopy : Function.Bijective (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ map)
    fun _ _ p => ZerothHomotopy.sound (p.map map.continuous))
  /-- `γ_* : πₙ(ΓX, z) → πₙ(X, γ z)` is a bijection for all `n` and `z`. -/
  bijective_homotopyGroup : ∀ (n : ℕ) (z : space), Function.Bijective
    (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) z)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) (map z))
      (fun p => (⟨map.comp p.1, fun t ht => congrArg map (p.2 t ht)⟩ : GenLoop (Fin n) X (map z)))
      (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap map⟩) :
      HomotopyGroup (Fin n) space z → HomotopyGroup (Fin n) X (map z))

attribute [instance] CWApproximation.topologicalSpace CWApproximation.cwSpace

end Topology
