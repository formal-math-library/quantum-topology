import Canon.Published2.Paragroup.BiunitaryConnection.Sanity
import Canon.Published2.Paragroup.ProductConnection

/-!
# Tests of conjugates and products of connections

The identity connection is neutral for products, up to the names of the vertical edges, products are
associative, and the conjugate of the conjugate of a connection is the connection.
-/

namespace Published2.Paragroup.BiunitaryConnection.ProductSanity

open scoped ComplexConjugate

variable {U V W X : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype X] [DecidableEq U]
  [DecidableEq V] [DecidableEq W] [DecidableEq X] {K : WeightedGraph U} {L : WeightedGraph V}
  {M : WeightedGraph W} {N : WeightedGraph X}

/-! ### The identity connection -/

/-- The identity connection has one vertical edge at every vertex. -/
theorem card_edge_one (K : WeightedGraph U) (u v : U) :
    Fintype.card ((one K).Edge u v) = if u = v then 1 else 0 :=
  card_plift_eq u v

/-- The identity connection is neutral on the left. -/
theorem one_product_value (α : BiunitaryConnection K L) {a b : U} {c d : V}
    (k : Fin (K.graph.adj a b)) (m : α.Edge a c) (n : α.Edge b d) (l : Fin (L.graph.adj c d)) :
    ((one K).product α).value k ⟨a, ⟨rfl⟩, m⟩ ⟨b, ⟨rfl⟩, n⟩ l = α.value k m n l := by
  change ∑ i : Fin (K.graph.adj a b), (if k = i then 1 else 0) * α.value i m n l = _
  simp

/-- The identity connection is neutral on the right. -/
theorem product_one_value (α : BiunitaryConnection K L) {a b : U} {c d : V}
    (k : Fin (K.graph.adj a b)) (m : α.Edge a c) (n : α.Edge b d) (l : Fin (L.graph.adj c d)) :
    (α.product (one L)).value k ⟨c, m, ⟨rfl⟩⟩ ⟨d, n, ⟨rfl⟩⟩ l = α.value k m n l := by
  change ∑ i : Fin (L.graph.adj c d), α.value k m n i * (if i = l then 1 else 0) = _
  simp

/-! ### Conjugates -/

/-- The conjugate of the conjugate of a connection is the connection. -/
theorem conjugate_conjugate (α : BiunitaryConnection K L) : α.conjugate.conjugate = α :=
  rfl

/-- The value of the conjugate at a cell turned upside down. -/
theorem conjugate_value (α : BiunitaryConnection K L) {a b : U} {c d : V}
    (k : Fin (K.graph.adj a b)) (m : α.Edge a c) (n : α.Edge b d) (l : Fin (L.graph.adj c d)) :
    α.conjugate.value l m n k =
      (√(K.weight a * L.weight d / (K.weight b * L.weight c)) : ℝ) * conj (α.value k m n l) :=
  α.isBiunitary.renormalization k m n l

/-! ### Products -/

/-- Products of three connections do not depend on the brackets. -/
theorem product_assoc_value (α : BiunitaryConnection K L) (β : BiunitaryConnection L M)
    (γ : BiunitaryConnection M N) {a b : U} {c d : V} {e f : W} {g h : X}
    (k : Fin (K.graph.adj a b)) (m : α.Edge a c) (n : α.Edge b d) (m' : β.Edge c e)
    (n' : β.Edge d f) (m'' : γ.Edge e g) (n'' : γ.Edge f h) (l : Fin (N.graph.adj g h)) :
    ((α.product β).product γ).value k ⟨e, ⟨c, m, m'⟩, m''⟩ ⟨f, ⟨d, n, n'⟩, n''⟩ l =
      (α.product (β.product γ)).value k ⟨c, m, ⟨e, m', m''⟩⟩ ⟨d, n, ⟨f, n', n''⟩⟩ l := by
  change ∑ j, (∑ i, α.value k m n i * β.value i m' n' j) * γ.value j m'' n'' l =
    ∑ i, α.value k m n i * ∑ j, β.value i m' n' j * γ.value j m'' n'' l
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The product of the connection of the Dynkin diagram `A₃` and its conjugate joins the two end
points to themselves and to each other, and the middle vertex to itself by two edges. -/
theorem card_edge_three_product (u v : Fin 3) :
    Fintype.card ((Sanity.three.product Sanity.three.conjugate).Edge u v) =
      !![1, 0, 1; 0, 2, 0; 1, 0, 1] u v := by
  have h : Fintype.card ((Sanity.three.product Sanity.three.conjugate).Edge u v) =
      ∑ w : Fin 3, (if (u = 1) ≠ (w = 1) then 1 else 0) * (if (v = 1) ≠ (w = 1) then 1 else 0) := by
    refine (Fintype.card_sigma).trans (Finset.sum_congr rfl fun w _ => (Fintype.card_prod _ _).trans ?_)
    exact congrArg₂ _ (Fintype.card_fin _) (Fintype.card_fin _)
  rw [h]
  fin_cases u <;> fin_cases v <;> rfl

theorem dim_product (α : BiunitaryConnection K L) (β : BiunitaryConnection L M) :
    (α.product β).dim = α.dim * β.dim :=
  rfl

end Published2.Paragroup.BiunitaryConnection.ProductSanity
