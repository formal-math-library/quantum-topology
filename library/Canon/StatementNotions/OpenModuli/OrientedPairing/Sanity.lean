/-
Tests for products of chains with coefficients in local systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CrossLaws

/-!
# Tests for pairings of spaces with local systems

* The trivial lines on two simplicial sets and on their product.
* No pairing exists when the degrees do not add up, or when a symmetry that changes the sign over a
  factor has nowhere to go.
* The product of two vertices is a vertex, that of two edges is a square.
* The boundary of a square, with the sign of moving an odd line past an edge.
-/

noncomputable section

namespace StatementNotions.OpenModuli.OrientedPairingSanity

universe u

open CategoryTheory Simplicial OrientedSimplicialSet

section Examples

/-- The trivial line in degree `e` on a simplicial set. -/
def trivial (X : SSet.{u}) (e : ℤ) : OrientedSimplicialSet.{u} where
  simplices :=
    { obj := fun m => X.obj m × ℤˣ
      map := fun θ => ↾fun σ => (X.map θ σ.1, σ.2)
      map_id := fun m => by ext σ <;> simp
      map_comp := fun θ θ' => by ext σ <;> simp }
  reverse σ := (σ.1, -σ.2)
  degree _ := e
  reverse_reverse σ := Prod.ext rfl (neg_neg σ.2)
  map_reverse _ _ := rfl
  degree_reverse _ := rfl
  degree_map _ _ := rfl

variable {X Y Z : SSet.{u}} {e f : ℤ}

/-- Trivial lines over a map from a product of two simplicial sets. -/
def trivialPairing (μ : ∀ n : ℕ, X _⦋n⦌ → Y _⦋n⦌ → Z _⦋n⦌)
    (h : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : X _⦋n⦌) (b : Y _⦋n⦌),
      Z.map θ.op (μ n a b) = μ m (X.map θ.op a) (Y.map θ.op b)) :
    OrientedPairing (trivial X e) (trivial Y f) (trivial Z (e + f)) where
  toFun n a b := (μ n a.1 b.1, a.2 * b.2)
  map_toFun θ a b := Prod.ext (h θ a.1 b.1) rfl
  reverse_left _ a b := Prod.ext rfl (neg_mul a.2 b.2)
  reverse_right _ a b := Prod.ext rfl (mul_neg a.2 b.2)
  degree_toFun _ _ _ := rfl

variable {X Y Z : OrientedSimplicialSet.{u}}

/-- Degrees add up. -/
theorem isEmpty_of_degree_ne {n : ℕ} (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌)
    (h : ∀ c : Z.simplices _⦋n⦌, Z.degree c ≠ X.degree a + Y.degree b) :
    IsEmpty (OrientedPairing X Y Z) :=
  ⟨fun P => h _ (P.degree_toFun n a b)⟩

/-- A simplex with a symmetry that changes the sign of its line has no product with a value in a
genuine line. -/
theorem isEmpty_of_reverse_eq {n : ℕ} (a : X.simplices _⦋n⦌) (ha : X.reverse a = a)
    (b : Y.simplices _⦋n⦌) (h : ∀ c : Z.simplices _⦋n⦌, Z.reverse c ≠ c) :
    IsEmpty (OrientedPairing X Y Z) :=
  ⟨fun P => h (P.toFun n a b) (by rw [← P.reverse_left, ha])⟩

end Examples

section Products

open StatementNotions.ChainPairing FieldTheoryResults.BlobAction ChainFactorization.EilenbergZilber

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}
  (P : OrientedPairing X Y Z)

/-- The product of two vertices. -/
theorem cross_vertex_vertex (a : X.simplices _⦋0⦌) (b : Y.simplices _⦋0⦌) :
    P.cross K d (chain K d a) (chain K d b) = chain K d (P.toFun 0 a b) := by
  rw [P.cross_chain, OrientedPairing.shuffle, Nat.cast_zero, mul_zero, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, one_smul, Nat.zero_add, Finset.powersetCard_zero,
    Finset.sum_singleton, show EZ.sgn 0 ∅ = 1 from rfl, Int.cast_one, one_smul,
    OrientedPairing.term, Subsingleton.elim (gop 0 0 _ _) (𝟙 _),
    Subsingleton.elim (gop 0 0 _ _) (𝟙 _)]
  simp

/-- The product of two edges is the square over them, cut along its diagonal. -/
theorem cross_edge_edge (a : X.simplices _⦋1⦌) (b : Y.simplices _⦋1⦌) :
    P.cross K d (chain K d a) (chain K d b) = (((d * X.degree a).negOnePow : ℤ) : K) •
      (chain K d (P.toFun 2 (X.simplices.σ 1 a) (Y.simplices.σ 0 b)) -
        chain K d (P.toFun 2 (X.simplices.σ 0 a) (Y.simplices.σ 1 b))) := by
  have h : (Finset.range (1 + 1)).powersetCard 1 = {{0}, {1}} := by decide
  have h0 : ∀ hm, gop 2 1 (EZ.lv {0}) hm = SimplexCategory.σ 1 := fun _ =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  have h1 : ∀ hm, gop 2 1 (EZ.lv {1}) hm = SimplexCategory.σ 0 := fun _ =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  have h2 : ∀ hm, gop 2 1 (fun x => x - EZ.lv {0} x) hm = SimplexCategory.σ 0 := fun _ =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  have h3 : ∀ hm, gop 2 1 (fun x => x - EZ.lv {1} x) hm = SimplexCategory.σ 1 := fun _ =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  rw [P.cross_chain, OrientedPairing.shuffle, h, Finset.sum_pair (by decide), Nat.cast_one, mul_one,
    OrientedPairing.term, OrientedPairing.term, h0, h1, h2, h3, show EZ.sgn 1 {0} = 1 from rfl,
    show EZ.sgn 1 {1} = -1 from rfl, Int.cast_one, one_smul, Int.cast_neg, Int.cast_one,
    neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- The boundary of a square has four sides.  The second factor of the product is behind the line
over the first edge and behind that edge, hence the signs. -/
theorem boundary_square (a : X.simplices _⦋1⦌) (b : Y.simplices _⦋1⦌) :
    boundary K d Z (P.cross K d (chain K d a) (chain K d b)) =
      P.cross K d (chain K d (X.simplices.δ 0 a) - chain K d (X.simplices.δ 1 a)) (chain K d b) -
        (((d * X.degree a).negOnePow : ℤ) : K) • P.cross K d (chain K d a)
          (chain K d (Y.simplices.δ 0 b) - chain K d (Y.simplices.δ 1 b)) := by
  rw [P.boundary_cross_chain, boundary_chain, boundary_chain, faceSum, faceSum, Fin.sum_univ_two,
    Fin.sum_univ_two, Nat.cast_one, Int.negOnePow_add, Int.negOnePow_one]
  simp only [sub_eq_add_neg, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.one_mod,
    pow_one, neg_smul, neg_mul, one_mul, Units.val_neg, Int.cast_neg]

end Products

end StatementNotions.OpenModuli.OrientedPairingSanity

end
