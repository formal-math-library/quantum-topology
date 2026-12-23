import Canon.Lemmas.Links5.Connection.FlatTensor
import Canon.Lemmas.Published5.UnitaryConnection
import Canon.Published5.Connection

/-!
# Tests for operations with connections

* The product: the number of its vertical edges, its numbers if only one edge is possible in the
  middle, the product of the connections of two unitary matrices, and the laws of a unit and of
  associativity up to the names of the vertical edges.
* The contragredient connection: renormalisation, the contragredient of the contragredient
  connection and of a product.
-/

namespace Published5.ConnectionProdSanity

open Connection

variable {K L M N : PointedGraph}

/-- A vertical edge of the product is a pair of consecutive vertical edges. -/
theorem card_edge_prod (α : Connection K L) (β : Connection L M) (x : K.Vertex) (z : M.Vertex) :
    Fintype.card ((α.prod β).Edge x z) =
      ∑ y, Fintype.card (α.Edge x y) * Fintype.card (β.Edge y z) := by
  refine (Fintype.card_congr (Equiv.refl (Prolong (α.Edge x) β.Edge z))).trans ?_
  simp only [Fintype.card_sigma, Fintype.card_prod]

/-- Value. If a cell can be cut by one edge `h` only, its number is the product of the numbers of
the two parts. -/
theorem prod_val (α : Connection K L) (β : Connection L M) {x y z w u v} (k : K.Edge x y)
    (m : α.Edge x u) (n : β.Edge u z) (m' : α.Edge y v) (n' : β.Edge v w) (l : M.Edge z w)
    (h : L.Edge u v) (h1 : ∀ h', h' = h) :
    (α.prod β).val k ⟨u, m, n⟩ ⟨v, m', n'⟩ l = α.val k m m' h * β.val h n n' l :=
  Fintype.sum_eq_single h fun h' h2 => absurd (h1 h') h2

/-- Value. The product of the connections of two unitary matrices is the connection of their
product. -/
theorem exists_unitaryConnection_prod {n : ℕ} [NeZero n] (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ σ : ∀ x z, ((unitaryConnection U).prod (unitaryConnection V)).Edge x z ≃
      (unitaryConnection (U * V)).Edge x z, ∀ {x y z w} (k : (parallelGraph n).Edge x y)
        (m : ((unitaryConnection U).prod (unitaryConnection V)).Edge x z)
        (m' : ((unitaryConnection U).prod (unitaryConnection V)).Edge y w)
        (l : (parallelGraph n).Edge z w),
        (unitaryConnection (U * V)).val k (σ x z m) (σ y w m') l =
          ((unitaryConnection U).prod (unitaryConnection V)).val k m m' l := by
  refine ⟨fun x z => reflProlong (fun x z => PLift (x = z)) x z, ?_⟩
  rintro x y _ _ k ⟨_, ⟨rfl⟩, ⟨rfl⟩⟩ ⟨_, ⟨rfl⟩, ⟨rfl⟩⟩ l
  let e : (parallelGraph n).Edge x y ≃ Fin n := ⟨fun h => h.1, fun i => ⟨i, k.2⟩, fun _ => rfl,
    fun _ => rfl⟩
  refine Eq.trans ?_ (e.symm.sum_comp _)
  cases x
  · exact Matrix.mul_apply (M := U.1) (N := V.1)
  · refine (congrArg star (Matrix.mul_apply (M := U.1) (N := V.1))).trans ?_
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => star_mul' _ _

/-- The trivial connection is a unit from the left. -/
theorem exists_one_prod (α : Connection K L) : ∃ σ : ∀ x z, ((one K).prod α).Edge x z ≃ α.Edge x z,
    ∀ {x y z w} (k : K.Edge x y) (m : ((one K).prod α).Edge x z) (m' : ((one K).prod α).Edge y w)
      (l : L.Edge z w), α.val k (σ x z m) (σ y w m') l = ((one K).prod α).val k m m' l :=
  ⟨fun x z => reflProlong α.Edge x z, Links5.unit_left_val α⟩

/-- The trivial connection is a unit from the right. -/
theorem exists_prod_one (α : Connection K L) : ∃ σ : ∀ x z, (α.prod (one L)).Edge x z ≃ α.Edge x z,
    ∀ {x y z w} (k : K.Edge x y) (m : (α.prod (one L)).Edge x z) (m' : (α.prod (one L)).Edge y w)
      (l : L.Edge z w), α.val k (σ x z m) (σ y w m') l = (α.prod (one L)).val k m m' l :=
  ⟨fun x z => prolongRefl (α.Edge x) z, Links5.unit_right_val α⟩

/-- The product is associative. -/
theorem exists_prod_prod (α : Connection K L) (β : Connection L M) (γ : Connection M N) :
    ∃ σ : ∀ x z, ((α.prod β).prod γ).Edge x z ≃ (α.prod (β.prod γ)).Edge x z,
      ∀ {x y z w} (k : K.Edge x y) (m : ((α.prod β).prod γ).Edge x z)
        (m' : ((α.prod β).prod γ).Edge y w) (l : N.Edge z w),
        (α.prod (β.prod γ)).val k (σ x z m) (σ y w m') l = ((α.prod β).prod γ).val k m m' l :=
  ⟨fun _ _ => prolongAssoc, Links5.assoc_val α β γ⟩

/-- Value. The numbers of the contragredient connection are the renormalised ones. -/
theorem contragredient_val (α : Connection K L) {x y z w} (k : K.Edge x y) (m : α.Edge x z)
    (m' : α.Edge y w) (l : L.Edge z w) : α.contragredient.val l m m' k =
      √(K.weight x * L.weight w / (K.weight y * L.weight z)) * star (α.val k m m' l) :=
  α.val_rev k m m' l

/-- The contragredient connection of the contragredient connection is the connection itself. -/
theorem contragredient_contragredient_val (α : Connection K L) {x y z w} (k : K.Edge x y)
    (m : α.Edge x z) (m' : α.Edge y w) (l : L.Edge z w) :
    α.contragredient.contragredient.val k m m' l = α.val k m m' l := by
  show α.val (K.rev (K.rev k)) m m' (L.rev (L.rev l)) = α.val k m m' l
  rw [K.rev_rev, L.rev_rev]

/-- The contragredient connection of a product is the product in the other order. -/
theorem exists_contragredient_prod (α : Connection K L) (β : Connection L M) :
    ∃ σ : ∀ z x, (α.prod β).contragredient.Edge z x ≃ (β.contragredient.prod α.contragredient).Edge
    z x,
      ∀ {z w x y} (l : M.Edge z w) (m : (α.prod β).contragredient.Edge z x)
        (m' : (α.prod β).contragredient.Edge w y) (k : K.Edge x y),
        (β.contragredient.prod α.contragredient).val l (σ z x m) (σ w y m') k =
          (α.prod β).contragredient.val l m m' k := by
  refine ⟨fun z x => Equiv.sigmaCongrRight fun _ => Equiv.prodComm _ _, fun l m m' k => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun h _ => mul_comm _ _)
    ((PointedGraph.revEquiv m.1 m'.1).sum_comp
    fun h => α.val (K.rev k) m'.2.1 m.2.1 h * β.val h m'.2.2 m.2.2 (M.rev l))

end Published5.ConnectionProdSanity
