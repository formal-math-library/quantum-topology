import Canon.Published2.JacobiDiagram.Strut
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.Jacobi.OpenDiagram.Strutless

/-!
# Tests for struts and strutless graphs

The edges of the struts, their class as a product, the components of a strutless graph, and the
strutless open diagrams of the library.
-/

namespace Published2.JacobiDiagram.StrutSanity

open Jacobi FiniteTypeFoundations

variable {V L : Type*}

/-- The two legs of a strut are joined. -/
theorem struts_pair (I : Type*) [Finite I] (i : I) :
    (struts I).pair (Sum.inr (i, 0)) = Sum.inr (i, 1) := by
  simp [struts]

/-- Each strut is a component: two legs lie in the same component exactly when they are the legs of
the same strut. -/
theorem linked_struts_iff (I : Type*) [Finite I] (x y : I × Fin 2) :
    (struts I).Linked (Sum.inr x) (Sum.inr y) ↔ x.1 = y.1 := by
  constructor
  · intro h
    have key : ∀ a, (struts I).Linked (Sum.inr x) a → ∃ k, a = Sum.inr (x.1, k) := fun a ha => by
      induction ha with
      | refl => exact ⟨x.2, rfl⟩
      | tail _ hab ih =>
        obtain ⟨k, rfl⟩ := ih
        obtain ⟨b, hb, rfl⟩ := hab
        rcases b with ⟨v, _⟩ | l
        · exact v.elim
        · obtain rfl : l = (x.1, k) := Sum.inr_injective hb
          exact ⟨Equiv.swap 0 1 k, rfl⟩
    obtain ⟨k, hk⟩ := key _ h
    exact (congrArg Prod.fst (Sum.inr_injective hk)).symm
  · obtain ⟨i, k⟩ := x
    obtain ⟨j, l⟩ := y
    rintro (rfl : i = j)
    have h : (struts I).Linked (Sum.inr (i, k)) (Sum.inr (i, Equiv.swap 0 1 k)) :=
      Relation.ReflTransGen.single ⟨Sum.inr (i, k), rfl, rfl⟩
    fin_cases k <;> fin_cases l <;> first | exact Relation.ReflTransGen.refl | exact h

/-- One strut, with the legs `0` and `1`. -/
def edge : Diagram Empty (Fin 2) := SmallDiagram.strut.graph

/-- The class of one strut is the strut of the library. -/
theorem of_edge (R : Type) [CommRing R] {C : Type} (c : Fin 2 → C) :
    DiagramSpace.of R edge c = DiagramSpace.strut R (c 0) (c 1) :=
  congrArg (DiagramSpace.of R edge) (funext fun k => by fin_cases k <;> rfl)

/-- The legs of `n + 1` struts are those of the first strut and those of the others. -/
def legsEquiv (n : ℕ) : Fin 2 ⊕ Fin n × Fin 2 ≃ Fin (n + 1) × Fin 2 where
  toFun := Sum.elim (fun k => (0, k)) fun x => (x.1.succ, x.2)
  invFun x := Fin.cases (motive := fun _ => Fin 2 ⊕ Fin n × Fin 2) (Sum.inl x.2)
    (fun i => Sum.inr (i, x.2)) x.1
  left_inv := by rintro (k | ⟨i, k⟩) <;> simp
  right_inv := by
    rintro ⟨i, k⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- In the algebra of coloured diagrams the disjoint union of struts is the product of the struts
with the colours of their legs. -/
theorem of_struts (R : Type) [CommRing R] {C : Type} (n : ℕ) (c : Fin n × Fin 2 → C) :
    DiagramSpace.of R (struts (Fin n)) c =
      ∏ i, DiagramSpace.strut R (c (i, 0)) (c (i, 1)) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, DiagramSpace.one_def]
    refine (DiagramSpace.of_map (struts (Fin 0)) (Equiv.equivOfIsEmpty Empty (Fin 0))
      (Equiv.equivOfIsEmpty (Fin 0 × Fin 2) (Fin 0)) c Fin.elim0 fun l => l.1.elim0).symm.trans ?_
    exact congrArg (fun D => DiagramSpace.of R D Fin.elim0)
      (Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim0])
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih fun x => c (x.1.succ, x.2), ← of_edge R fun k => c (0, k),
      DiagramSpace.of_mul_of]
    refine Eq.trans (congrArg (fun D => DiagramSpace.of R D c) (Diagram.ext fun x => ?_))
      (DiagramSpace.of_map (edge.sum (struts (Fin n)))
        (Equiv.equivOfIsEmpty (Empty ⊕ Empty) Empty) (legsEquiv n) _ c ?_)
    · rcases x with ⟨v, _⟩ | l
      · exact v.elim
      · obtain ⟨l, rfl⟩ := (legsEquiv n).surjective l
        rw [Diagram.map_pair]
        rcases l with k | ⟨i, k⟩ <;> fin_cases k <;> rfl
    · rintro (k | ⟨i, k⟩) <;> rfl

/-- The powers of a quadratic: the `n`-th power of the combination of struts with the coefficients
`A` is the sum, over all ways of colouring the ends of `n` struts, of the disjoint unions of these
struts times the product of their coefficients. -/
theorem quadratic_pow (R : Type) [CommRing R] {C : Type} [Fintype C] (A : C → C → R) (n : ℕ) :
    (∑ x, ∑ y, A x y • DiagramSpace.strut R x y) ^ n =
      ∑ c : Fin n → C × C, (∏ i, A (c i).1 (c i).2) •
        DiagramSpace.of R (struts (Fin n)) fun l => if l.2 = 0 then (c l.1).1 else (c l.1).2 := by
  classical
  rw [← Fintype.sum_prod_type', ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [of_struts, Finset.prod_smul]
  rfl

/-- A graph is strutless when every leg lies in a component with a trivalent vertex. -/
theorem isStrutless_iff_linked (D : Diagram V L) :
    IsStrutless D ↔ ∀ l : L, ∃ v : V, D.Linked (Sum.inr l) (Sum.inl v) := by
  constructor
  · intro h l
    rcases hl : D.pair (Sum.inr l) with ⟨v, i⟩ | l'
    · exact ⟨v, Relation.ReflTransGen.single ⟨Sum.inr l, rfl, by rw [hl]; rfl⟩⟩
    · exact absurd hl (h l l')
  · intro h l l' hl
    obtain ⟨v, hv⟩ := h l
    have key : ∀ a, D.Linked (Sum.inr l) a → a = Sum.inr l ∨ a = Sum.inr l' := by
      intro a ha
      induction ha with
      | refl => exact Or.inl rfl
      | tail _ hab ih =>
        obtain ⟨x, hx, rfl⟩ := hab
        have hl' : D.pair (Sum.inr l') = Sum.inr l := (D.pair_eq_iff.mp hl).symm
        rcases ih with rfl | rfl <;> rcases x with ⟨v, i⟩ | m <;> simp [Diagram.vertexOf] at hx
        · subst hx; rw [hl]; exact Or.inr rfl
        · subst hx; rw [hl']; exact Or.inl rfl
    rcases key _ hv with h | h <;> cases h

/-- For an open diagram, in which each component has a leg, this is the condition of the
library. -/
theorem isStrutless_toDiagram (D : OpenDiagram V L) : IsStrutless D.toDiagram ↔ D.IsStrutless :=
  Iff.rfl

/-- The tripod is strutless. -/
theorem isStrutless_tripod : IsStrutless SmallDiagram.tripod.graph := by
  intro l l' h
  cases h

/-- A strut is not strutless. -/
theorem not_isStrutless_struts : ¬ IsStrutless (struts Unit) := fun h =>
  h ((), 0) ((), 1) (struts_pair Unit ())

end Published2.JacobiDiagram.StrutSanity
