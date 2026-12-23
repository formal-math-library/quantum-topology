import Canon.AlgebraicTopology.HomotopyLimit.Pullback

universe u v

open Topology Topology.Homotopy unitInterval

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The equivalence relation on `π₀(X)` that identifies any two path components meeting `A` and
nothing else.
Original citation: Hatcher, Algebraic Topology, p. 476.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, near the end
(definition of π0(X,A)).
Catalogue: ht-def-relative-0-x-a-x0. -/
def RelZerothHomotopy.setoid (A : Set X) : Setoid (ZerothHomotopy X) where
  r c d := c = d ∨ (c ∈ ZerothHomotopy.mk '' A ∧ d ∈ ZerothHomotopy.mk '' A)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro c d (rfl | ⟨hc, hd⟩)
        exacts [Or.inl rfl, Or.inr ⟨hd, hc⟩]
      trans := by
        rintro c d e (rfl | ⟨hc, hd⟩) h
        · exact h
        · rcases h with rfl | ⟨-, he⟩
          exacts [Or.inr ⟨hc, hd⟩, Or.inr ⟨hc, he⟩] }

variable (X) in
/-- The *relative `π₀`* `π₀(X, A, x₀) = π₀(X, x₀)/π₀(A, x₀)` of a pair `(X, A)`: the path
components of `X`, with the components coming from `A` identified to a single class.
Original citation: Hatcher, Algebraic Topology, p. 476.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, near the end
(definition of π0(X,A)).
Catalogue: ht-def-relative-0-x-a-x0. -/
def RelZerothHomotopy (A : Set X) : Type u :=
  Quotient (RelZerothHomotopy.setoid A)

namespace RelZerothHomotopy

variable {A : Set X} {B : Set Y}

/-- The quotient map `π₀(X, x₀) → π₀(X, A, x₀)`, sending a path component to its class.
Original citation: Hatcher, Algebraic Topology, p. 476.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, near the end
(definition of π0(X,A)).
Catalogue: ht-def-relative-0-x-a-x0. -/
def mk (c : ZerothHomotopy X) : RelZerothHomotopy X A :=
  Quotient.mk _ c

/-- The basepoint of `π₀(X, A, x₀)`: the class of `x₀ ∈ A`, i.e. of every component meeting `A`.
Original citation: Hatcher, Algebraic Topology, p. 476.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, near the end
(definition of π0(X,A)).
Catalogue: ht-def-relative-0-x-a-x0. -/
def basepoint {x₀ : X} (_ : x₀ ∈ A) : RelZerothHomotopy X A :=
  mk (ZerothHomotopy.mk x₀)

/-- The map `f_* : π₀(X, A, x₀) → π₀(Y, B, f x₀)` induced by a map of pairs `f : (X, A) → (Y, B)`.
Original citation: Hatcher, Algebraic Topology, p. 476.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, near the end
(definition of π0(X,A)).
Catalogue: ht-def-relative-0-x-a-x0. -/
def map (f : C(X, Y)) (hf : Set.MapsTo f A B) : RelZerothHomotopy X A → RelZerothHomotopy Y B :=
  Quotient.map
    (ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.mk (f x))
      fun _ _ γ ↦ ZerothHomotopy.sound (γ.map f.continuous))
    (by
      intro c d h
      rcases h with rfl | ⟨⟨a, ha, rfl⟩, ⟨a', ha', rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨f a, hf ha, rfl⟩, ⟨f a', hf ha', rfl⟩⟩)

/-- `map f hf` sends the class of `[x]` to the class of `[f x]`.
Original citation: Hatcher, Algebraic Topology, p. 476.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, near the end
(definition of π0(X,A)).
Catalogue: ht-def-relative-0-x-a-x0. -/
@[simp]
lemma map_mk (f : C(X, Y)) (hf : Set.MapsTo f A B) (x : X) :
    map f hf (mk (ZerothHomotopy.mk x)) = mk (ZerothHomotopy.mk (f x)) :=
  rfl

end RelZerothHomotopy

namespace ContinuousMap

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- `p : E → B` is a *quasifibration* in Hatcher's sense: `B` is path-connected, `p` is onto, and
for every `b ∈ B`, every `x₀ ∈ p⁻¹(b)` and every `i ≥ 0` the map
`p_* : πᵢ(E, p⁻¹(b), x₀) → πᵢ(B, b)` is a bijection. At `i = 0` this is the bijectivity of the
induced map of relative `π₀`; at `i = n + 1` it is surjectivity up to homotopy and injectivity on
homotopy classes of the cube representatives `RelGenLoop`.
Original citation: Hatcher, Algebraic Topology, §4.K.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §4, definition before Prop
31.
Catalogue: ht-def-quasifibration. -/
def IsQuasifibrationOverPathConnected (p : C(E, B)) : Prop :=
  PathConnectedSpace B ∧ Function.Surjective p ∧
  (∀ e : E, Function.Bijective
    (RelZerothHomotopy.map p (Set.mapsTo_preimage p {p e}) :
      RelZerothHomotopy E (p ⁻¹' {p e}) → RelZerothHomotopy B {p e})) ∧
  ∀ (e : E) (n : ℕ),
    (∀ γ : Ω^ (Fin (n + 1)) B (p e), ∃ f : RelGenLoop n E (p ⁻¹' {p e}) e,
      GenLoop.Homotopic (RelGenLoop.map p f) γ) ∧
    ∀ f g : RelGenLoop n E (p ⁻¹' {p e}) e,
      GenLoop.Homotopic (RelGenLoop.map p f) (RelGenLoop.map p g) → RelGenLoop.Homotopic f g

end ContinuousMap
