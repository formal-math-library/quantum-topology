import Canon.Cluster.QuantumDouble
import Canon.Cluster.QuantumSeed
import Canon.Lemmas.Cluster.FeedExamples
import Canon.Lemmas.Links2.QuantumCluster.Lattice
import Canon.Lemmas.Links2.QuantumCluster.MutatedFeed
import Canon.Published2.QuantumCluster.Lattice
import Canon.Skein.Cluster.FockGoncharov.Mutation

/-!
# Tests for the lattices of a feed

* The mutation of a basis is a basis, the one of the seeds of the library, and two mutations in one
  direction need not give the first basis back.
* The form of a feed is alternating, is that of the library on integral vectors, and has the
  entries of `ε` and `d`.
* The form of the symplectic double is non-degenerate, and is the form of the feed of the quantum
  double of the library; the vectors `x̃ p` are orthogonal to the `x q` and span the opposite form.
* The monomial part of a mutation carries the forms of the mutated feed to those of the feed, and
  commutes with the vectors `x̃ p`.
-/

namespace Published2.QuantumCluster.LatticeSanity

open Cluster Module

section Basis

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]

/-- **Mutation of seeds.** The basis of a mutated seed is the mutated basis of the seed. -/
theorem mutate_basis [Fintype I] {Λ : Type} [AddCommGroup Λ] (s : ClusterEnsemble.LatticeSeed I Λ)
    (k : I) (hk : k ∉ s.frozen) {ε : Matrix I I ℤ} (hε : ∀ i, s.toSeed.ε i k = ε i k) :
    ⇑(s.mutate k hk).basis = mutatedBasis ε k s.basis := by
  funext i
  have h : (s.mutate k hk).basis i = s.mutationAut k (s.basis i) := Basis.map_apply _ _ _
  rw [h, s.mutationAut_basis, mutatedBasis, hε, Int.floor_intCast]

/-- **A basis** of a lattice mutates to a basis. -/
theorem exists_basis (b : Basis I ℤ Λ) (ε : Matrix I I ℤ) (k : I) :
    ∃ b' : Basis I ℤ Λ, ⇑b' = mutatedBasis ε k b := by
  let τ : Λ →ₗ[ℤ] Λ := b.constr ℤ (mutatedBasis ε k b)
  have hτ : Function.Involutive τ := LinearMap.congr_fun (f := τ ∘ₗ τ) (g := .id) <|
    b.ext fun i => by
      simp only [τ, LinearMap.comp_apply, Basis.constr_basis, map_mutatedBasis, LinearMap.id_apply]
      exact congrFun (mutatedBasis_mutatedBasis ε k b) i
  exact ⟨b.map (LinearEquiv.ofInvolutive τ hτ), funext fun i =>
    (b.map_apply _ i).trans (b.constr_basis ℤ _ i)⟩

/-- **The matrix of a mutation.** The vectors of the mutated standard basis are the rows of the
matrix `E` of Berenstein and Zelevinsky. -/
theorem mutationE_eq [Fintype I] {ex : Finset I} (B : Matrix I ex ℤ) (k : ex) {ε : Matrix I I ℤ}
    (hε : ∀ i, ε i k = B i k) :
    QuantumSeed.mutationE B k = Matrix.of (mutatedBasis ε k fun j => (Pi.single j 1 : I → ℤ)) := by
  ext i l
  rw [Matrix.of_apply, mutatedBasis]
  by_cases hi : i = k <;> by_cases hl : l = k <;>
    simp [QuantumSeed.mutationE, hi, hl, hε, Pi.single_apply, eq_comm]

/-- **Two mutations in one direction.** In a lattice of rank two with `(e 0, e 1) = 1` the mutations
in the direction `1` lead from `e 0, e 1` to `e 0 + e 1, -e 1` and then to `e 0 + e 1, e 1`. -/
theorem mutatedBasis_twice (e : Fin 2 → Λ) :
    mutatedBasis !![0, 1; -1, 0] 1 e = ![e 0 + e 1, -e 1] ∧
      mutatedBasis !![0, -1; 1, 0] 1 ![e 0 + e 1, -e 1] = ![e 0 + e 1, e 1] := by
  constructor <;> funext i <;> fin_cases i <;> simp [mutatedBasis]

end Basis

variable {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [CommRing R] [Algebra ℚ R]

section Form

/-- **Skew symmetry** of the form of a feed. -/
theorem latticeForm_swap (f : RationalFeed I) (u v : I → R) :
    latticeForm R f u v = -latticeForm R f v u := by
  rw [latticeForm_apply, latticeForm_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f.skew i j, map_neg]
  ring

/-- **The lattice of a feed.** On integral vectors the form is that of the lattice of the feed in
the library. -/
theorem latticeForm_toFeedLattice (i : ClusterAlgebra.Feed I) (f : RationalFeed I) (hε : f.ε = i.ε)
    (hd : ∀ a, f.d a = i.d a) (v w : I → ℤ) :
    latticeForm ℚ f (fun a => v a) (fun a => w a) = i.toFeedLattice.form v w := by
  rw [latticeForm_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hε, hd, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **Type `B₂`.** For `ε = (0, 1; -2, 0)` and `d = (2, 1)` the form is the standard symplectic form
of the plane. -/
theorem latticeForm_typeB2 (u v : Fin 2 → ℝ) :
    latticeForm ℝ RationalFeed.typeB2 u v = u 0 * v 1 - u 1 * v 0 := by
  simp [latticeForm_apply, Fin.sum_univ_two, RationalFeed.typeB2]
  ring

/-- **The exchange matrix** is recovered from the form: `ε i j = d j (e i, e j)`. -/
theorem latticeForm_mul_multiplier (f : RationalFeed I) (i j : I) :
    latticeForm ℚ f (Pi.single i 1) (Pi.single j 1) * f.d j = f.ε i j := by
  rw [latticeForm_single, Algebra.algebraMap_self, RingHom.id_apply,
    div_mul_cancel₀ _ (f.d_pos j).ne']

end Form

section Double

/-- **Values of the form** at the vectors of the two bases. -/
theorem doubleForm_basis (f : RationalFeed I) (i j : I) :
    doubleForm R f (Pi.single i 1, 0) (Pi.single j 1, 0) = algebraMap ℚ R (f.ε i j / f.d j) ∧
      doubleForm R f (Pi.single i 1, 0) (0, Pi.single j 1) =
        algebraMap ℚ R (if i = j then (f.d i)⁻¹ else 0) ∧
      doubleForm R f (0, Pi.single i 1) (0, Pi.single j 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [doubleForm_apply]
  · simp [latticeForm_single]
  · split_ifs with h
    · simp [h, Pi.single_apply]
    · simp [Pi.single_apply, Ne.symm h]
  · simp

/-- **The form of the symplectic double is non-degenerate.** -/
theorem eq_zero_of_doubleForm_eq_zero (f : RationalFeed I) (x : (I → R) × (I → R))
    (hx : ∀ y, doubleForm R f x y = 0) : x = 0 :=
  (Submodule.eq_bot_iff _).1 (ker_doubleForm f) x (LinearMap.ext hx)

/-- **The quantum double.** The form is that of the feed on two copies of `I` whose quantum torus is
that of the quantum double of the library. -/
theorem doubleForm_doubleFeed (f : Feed I) (x y : (I → R) × (I → R)) :
    doubleForm R f.toRationalFeed x y =
      latticeForm R (IsQuantumDouble.doubleFeed f).toRationalFeed (Sum.elim x.2 x.1)
        (Sum.elim y.2 y.1) := by
  let g := (IsQuantumDouble.doubleFeed f).toRationalFeed
  have h0 : ∀ i j, (g.ε (.inl i) (.inl j) : ℚ) / g.d (.inl j) = 0 := fun i j => by
    simp [g, Feed.toRationalFeed, IsQuantumDouble.doubleFeed]
  have h1 : ∀ i j, (g.ε (.inl i) (.inr j) : ℚ) / g.d (.inr j) =
      if i = j then -(f.toRationalFeed.d j)⁻¹ else 0 := fun i j => by
    by_cases h : i = j <;>
      simp [g, h, Feed.toRationalFeed, IsQuantumDouble.doubleFeed, neg_div]
  have h2 : ∀ i j, (g.ε (.inr i) (.inl j) : ℚ) / g.d (.inl j) =
      if i = j then (f.toRationalFeed.d j)⁻¹ else 0 := fun i j => by
    by_cases h : i = j <;>
      simp [g, h, Feed.toRationalFeed, IsQuantumDouble.doubleFeed]
  have h3 : ∀ i j, (g.ε (.inr i) (.inr j) : ℚ) / g.d (.inr j) =
      f.toRationalFeed.ε i j / f.toRationalFeed.d j := fun i j => rfl
  rw [doubleForm_apply, latticeForm_apply, latticeForm_apply]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, g, h0, h1, h2, h3,
    apply_ite (algebraMap ℚ R), map_zero, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_neg,
    Finset.sum_add_distrib]
  rw [← add_assoc, add_comm]
  refine congrArg (· + _) (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_add_distrib)
  ring

/-- The form at the vector of `x̃ p` is the pairing of the basis vector `e p` with the second
component. -/
theorem doubleForm_oppositeVector_apply (f : RationalFeed I) (p : I) (y : (I → R) × (I → R)) :
    doubleForm R f (oppositeVector R f p) y = algebraMap ℚ R (f.d p)⁻¹ * y.2 p := by
  rw [doubleForm_apply, latticeForm_apply]
  simp only [oppositeVector, mul_sub, Finset.sum_sub_distrib]
  simp [Pi.single_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- **The generators `x̃ p`** are orthogonal to the `x q`, the opposite form is that of their
vectors, and their values at the `b q` are those of the `x q`. -/
theorem doubleForm_oppositeVector (f : RationalFeed I) (p q : I) :
    doubleForm R f (oppositeVector R f p) (Pi.single q 1, 0) = 0 ∧
      doubleForm R f (oppositeVector R f p) (oppositeVector R f q) =
        -latticeForm R f (Pi.single p 1) (Pi.single q 1) ∧
      doubleForm R f (oppositeVector R f p) (0, Pi.single q 1) =
        doubleForm R f (Pi.single p 1, 0) (0, Pi.single q 1) := by
  simp only [doubleForm_oppositeVector_apply, (doubleForm_basis f p q).2.1, latticeForm_single]
  refine ⟨by simp, ?_, ?_⟩
  · rw [f.skew p q]
    simp [oppositeVector, div_eq_mul_inv, mul_comm]
  · by_cases h : p = q <;> simp [h]

end Double

section Mutation

/-- **The monomial part of a mutation** is the automorphism of the lattice in the library, in the
coordinates of the basis. -/
theorem monomialMap_mutationAut {Λ : Type*} [AddCommGroup Λ] (L : ClusterAlgebra.FeedLattice I Λ)
    (k : I) (v : Λ) : L.basis.equivFun (L.mutationAut k v) =
      monomialMap ℤ L.toFeed.ε k (L.basis.equivFun v) := by
  have hb : ∀ i, L.basis.equivFun (L.basis i) = Pi.single i 1 := fun i => by
    ext j
    simp [Pi.single_apply, eq_comm]
  refine LinearMap.congr_fun (f := L.basis.equivFun.toLinearMap ∘ₗ (L.mutationAut k).toLinearMap)
    (g := monomialMap ℤ L.toFeed.ε k ∘ₗ L.basis.equivFun.toLinearMap) (L.basis.ext fun i => ?_) v
  have h : L.mutationAut k (L.basis i) = mutatedBasis L.toFeed.ε k L.basis i :=
    L.basis.constr_basis ℤ _ i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, map_mutatedBasis, hb,
    monomialMap_single]

/-- **Mutated feeds.** If `g` is a mutation of `f` in the direction `k`, then the monomial part of
the mutation carries the forms of `g` to those of `f`. -/
theorem form_of_isMutation {f g : RationalFeed I} {k : I} (h : f.IsMutation g k (Equiv.refl I)) :
    (∀ u v, latticeForm R f (monomialMap R f.ε k u) (monomialMap R f.ε k v) =
      latticeForm R g u v) ∧
      ∀ x y, doubleForm R f (doubleMonomialMap R f.ε k x) (doubleMonomialMap R f.ε k y) =
        doubleForm R g x y := by
  rw [eq_mutation_of_isMutation h]
  exact ⟨latticeForm_monomialMap f k, doubleForm_doubleMonomialMap f k⟩

/-- **The vectors `x̃ i`** of the mutated feed go to the mutation of those of the feed: `x̃ k` to
`-x̃ k`, and `x̃ i` to `x̃ i + [ε i k]₊ x̃ k` for `i ≠ k`. -/
theorem doubleMonomialMap_oppositeVector {f g : RationalFeed I} {k : I}
    (h : f.IsMutation g k (Equiv.refl I)) (i : I) :
    doubleMonomialMap R f.ε k (oppositeVector R g i) =
      mutatedBasis f.ε k (oppositeVector R f) i := by
  let P : LinearMap.BilinForm R (I → R) :=
    Matrix.toBilin' (Matrix.diagonal fun i => algebraMap ℚ R (f.d i)⁻¹)
  have hP : ∀ p b, P (Pi.single p 1) b = algebraMap ℚ R (f.d p)⁻¹ * b p := fun p b => by
    simp [P, Matrix.toBilin'_apply', Matrix.mulVec_diagonal]
  refine sub_eq_zero.1 (eq_zero_of_doubleForm_eq_zero f _ fun y => ?_)
  obtain ⟨y, rfl⟩ := (doubleMonomialMap_involutive (R := R) f k).surjective y
  have h1 := map_mutatedBasis (LinearMap.flip (doubleForm R f) (doubleMonomialMap R f.ε k y)) f.ε k
    (oppositeVector R f) i
  have h2 := map_mutatedBasis (LinearMap.flip P (doubleMonomialMap R f.ε k y).2) f.ε k
    (fun i => Pi.single i 1) i
  simp only [LinearMap.flip_apply, hP, doubleForm_oppositeVector_apply] at h1 h2
  rw [map_sub, LinearMap.sub_apply, (form_of_isMutation h).2, h1, ← h2, ← monomialMap_single,
    doubleForm_oppositeVector_apply]
  have h3 : P (monomialMap R f.ε k (Pi.single i 1)) (doubleMonomialMap R f.ε k y).2 =
      P (Pi.single i 1) y.2 := pairing_mutation f k (Pi.single i 1) y.2
  rw [h3, hP, show g.d i = f.d i from h.1 i, sub_self]

end Mutation

section TypeB2

/-! The feed of type `B₂` with `ε 0 1 = 1`, `ε 1 0 = -2` and the multipliers `2`, `1`. -/

/-- **The mutated basis** in the direction `1`: `e 0 + e 1` and `-e 1`. -/
theorem mutatedBasis_typeB2 :
    mutatedBasis RationalFeed.typeB2.ε 1 (fun i => (Pi.single i 1 : Fin 2 → ℤ)) =
      ![![1, 1], ![0, -1]] := by
  decide

/-- **The form of the double** has `(e 0, f 0) = 1 / 2` and `(e 1, f 1) = 1`. -/
theorem doubleForm_typeB2 (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    doubleForm ℝ RationalFeed.typeB2 x y = x.1 0 * y.1 1 - x.1 1 * y.1 0 +
      (x.1 0 * y.2 0 - x.2 0 * y.1 0) / 2 + (x.1 1 * y.2 1 - x.2 1 * y.1 1) := by
  rw [doubleForm_apply, latticeForm_typeB2]
  simp [Fin.sum_univ_two, RationalFeed.typeB2]
  ring

/-- **The vectors `x̃`** are `e 0 + f 1` and `e 1 - 2 f 0`. -/
theorem oppositeVector_typeB2 :
    oppositeVector ℤ RationalFeed.typeB2 0 = (![1, 0], ![0, 1]) ∧
      oppositeVector ℤ RationalFeed.typeB2 1 = (![0, 1], ![-2, 0]) := by
  decide

/-- **The monomial part** of the mutation in the direction `1` takes `a e 0 + b e 1` to
`a e 0 + (a - b) e 1`. -/
theorem monomialMap_typeB2 (v : Fin 2 → ℤ) :
    monomialMap ℤ RationalFeed.typeB2.ε 1 v = ![v 0, v 0 - v 1] := by
  ext i
  fin_cases i <;> simp [monomialMap, Fintype.linearCombination_apply, Fin.sum_univ_two,
    mutatedBasis, RationalFeed.typeB2, sub_eq_add_neg]

/-- **The monomial part for the double** takes `f 1` to `2 f 0 - f 1` and fixes `f 0`. -/
theorem doubleMonomialMap_typeB2 (b : Fin 2 → ℤ) :
    doubleMonomialMap ℤ RationalFeed.typeB2.ε 1 (0, b) = (0, ![b 0 + 2 * b 1, -b 1]) := by
  refine Prod.ext (map_zero (monomialMap ℤ _ 1)) (funext fun i => ?_)
  fin_cases i <;> simp [doubleMonomialMap, Fintype.linearCombination_apply, Fin.sum_univ_two,
    RationalFeed.typeB2, mul_comm]

end TypeB2

end Published2.QuantumCluster.LatticeSanity
