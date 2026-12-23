/-
Tests for `Skein.slCharacter`, the character of a representation in a special linear group, for
the classes of relative graphs in the relative graph algebra and the relative skein algebra, for
`Skein.GraphAlgebra.of`, the class of a graph in the algebra of graphs in a space, and for the
families of skein related graphs `Skein.SkeinFamily` and `Skein.RelSkeinFamily`.
-/
import Canon.Skein.Graph.SkeinAlgebra
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Skein.BasePointSkein
import Canon.Lemmas.Skein.GraphFamily
import Canon.Lemmas.Skein.GraphEvaluation
import Canon.Lemmas.Skein.GraphFork
import Canon.Lemmas.Skein.GraphNumbering
import Canon.Lemmas.Skein.GraphResolution.BasedGraph
import Canon.Lemmas.Skein.GraphResolution.CouponRegluing
import Canon.Lemmas.Skein.GraphScalarEvaluation
import Canon.Lemmas.Skein.GraphSum
import Canon.Lemmas.Skein.GraphThetaCoupon
import Canon.Lemmas.Skein.GraphUnion
import Canon.Lemmas.Skein.SLnWeb.TraceHom
import Canon.Lemmas.Skein.StackingMonoid
import Canon.Lemmas.Skein.ThroughStrand
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the character of a representation

`Skein.slCharacter ρ g` is the trace of the matrix `ρ g`, for a homomorphism `ρ` from a group to
`SL(m, A)`.  The source takes the fundamental group of a compact orientable 3-manifold, `m = 2` and
`A = ℂ`.

* The source's case: for a representation of a fundamental group in `SL(2, ℂ)` the value is the
  sum of the two diagonal entries.
* Values: the representation `n ↦ diag(2, 1/2) ^ n` of the integers has character
  `n ↦ 2 ^ n + 2 ^ (-n)`; a unipotent representation has the character of the trivial one; a
  diagonal matrix of `SL(3, ℚ)` whose inverse has another trace.
* A 3-manifold: the group of the complement of the great circle of the 3-sphere is infinite
  cyclic, and the representation that sends a loop winding once around the circle to
  `diag(2, 1/2)` has character `5/2` at that loop and `2` at the constant loop.
* Properties: the value at `1` is the size `m`; a character is a class function and does not
  change when the representation is conjugated; for `m = 2` it takes the same value at `g` and
  `g⁻¹` and satisfies `χ(gh) + χ(gh⁻¹) = χ(g) χ(h)`.
-/

noncomputable section

namespace Skein.SlCharacterSanity

open Matrix

open scoped MatrixGroups

variable {G A : Type*} [Group G] [CommRing A]

/-! ### The source's case -/

/-- The source's case.  For a representation `ρ` of the fundamental group of a space `M` in
`SL(2, ℂ)`, the character sends the class `γ` to the sum of the two diagonal entries of `ρ γ`. -/
theorem slCharacter_fundamentalGroup {M : Type*} [TopologicalSpace M] (x : M)
    (ρ : FundamentalGroup M x →* SL(2, ℂ)) (γ : FundamentalGroup M x) :
    slCharacter ρ γ = (ρ γ) 0 0 + (ρ γ) 1 1 :=
  trace_fin_two _

/-- The character of the trivial representation of a fundamental group in `SL(2, ℂ)` is the
constant `2`. -/
theorem slCharacter_one_fundamentalGroup {M : Type*} [TopologicalSpace M] (x : M)
    (γ : FundamentalGroup M x) :
    slCharacter (1 : FundamentalGroup M x →* SL(2, ℂ)) γ = 2 := by
  rw [slCharacter_fundamentalGroup]
  simp only [MonoidHom.one_apply, SpecialLinearGroup.coe_one, one_apply_eq]
  norm_num

/-! ### General properties -/

/-- The character takes the value `m` at the neutral element. -/
theorem slCharacter_one {m : ℕ} (ρ : G →* SL(m, A)) : slCharacter ρ 1 = (m : A) := by
  rw [slCharacter, map_one, SpecialLinearGroup.coe_one, trace_one, Fintype.card_fin]

/-- The character takes the same value at `g * h` and at `h * g`. -/
theorem slCharacter_mul_comm {m : ℕ} (ρ : G →* SL(m, A)) (g h : G) :
    slCharacter ρ (g * h) = slCharacter ρ (h * g) := by
  rw [slCharacter, slCharacter, map_mul, map_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, trace_mul_comm]

/-- The character is a class function. -/
theorem slCharacter_conj {m : ℕ} (ρ : G →* SL(m, A)) (g h : G) :
    slCharacter ρ (h * g * h⁻¹) = slCharacter ρ g := by
  rw [slCharacter_mul_comm, inv_mul_cancel_left]

/-- Conjugate representations have the same character. -/
theorem slCharacter_conj_rep {m : ℕ} (ρ : G →* SL(m, A)) (B : SL(m, A)) (g : G) :
    slCharacter ((MulAut.conj B).toMonoidHom.comp ρ) g = slCharacter ρ g := by
  have key : ((B * ρ g * B⁻¹ : SL(m, A)) : Matrix (Fin m) (Fin m) A).trace =
      (ρ g : Matrix (Fin m) (Fin m) A).trace := by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left]
  simpa [slCharacter] using key

/-- For `m = 2` the character takes the same value at an element and at its inverse. -/
theorem slCharacter_inv (ρ : G →* SL(2, A)) (g : G) : slCharacter ρ g⁻¹ = slCharacter ρ g := by
  rw [slCharacter, slCharacter, map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    trace_fin_two, trace_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
  ring

/-- The trace identity for `m = 2`: `χ(gh) + χ(gh⁻¹) = χ(g) χ(h)`. -/
theorem slCharacter_mul_add_mul_inv (ρ : G →* SL(2, A)) (g h : G) :
    slCharacter ρ (g * h) + slCharacter ρ (g * h⁻¹) = slCharacter ρ g * slCharacter ρ h := by
  rw [slCharacter, slCharacter, slCharacter, slCharacter, map_mul, map_mul, map_inv,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, trace_fin_two, trace_fin_two, trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, cons_val_one, mul_neg]
  ring

/-! ### A diagonal representation of the integers -/

/-- The matrix `diag(2, 1/2)` of `SL(2, ℂ)`. -/
def diagTwo : SL(2, ℂ) := ⟨!![2, 0; 0, 1 / 2], by rw [det_fin_two_of]; norm_num⟩

/-- The representation `n ↦ diag(2, 1/2) ^ n` of the integers in `SL(2, ℂ)`. -/
def diagRep : Multiplicative ℤ →* SL(2, ℂ) := zpowersHom _ diagTwo

theorem diagRep_ofAdd_one : diagRep (Multiplicative.ofAdd 1) = diagTwo := by
  rw [diagRep, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The character of `n ↦ diag(2, 1/2) ^ n` takes the value `2 + 1/2 = 5/2` at the generator. -/
theorem slCharacter_diagRep_one : slCharacter diagRep (Multiplicative.ofAdd 1) = 5 / 2 := by
  rw [slCharacter, diagRep_ofAdd_one]
  simp only [diagTwo, trace_fin_two_of]
  norm_num

/-- The character of `n ↦ diag(2, 1/2) ^ n` takes the value `4 + 1/4 = 17/4` at twice the
generator. -/
theorem slCharacter_diagRep_two : slCharacter diagRep (Multiplicative.ofAdd 2) = 17 / 4 := by
  have h : (Multiplicative.ofAdd (2 : ℤ)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := rfl
  rw [slCharacter, h, map_mul, diagRep_ofAdd_one, SpecialLinearGroup.coe_mul]
  simp only [diagTwo, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_fin_one, cons_val_one]
  norm_num

/-- The character of `n ↦ diag(2, 1/2) ^ n` is not constant: its values at the neutral element and
at the generator differ. -/
theorem slCharacter_diagRep_ne :
    slCharacter diagRep (Multiplicative.ofAdd 1) ≠ slCharacter diagRep 1 := by
  rw [slCharacter_diagRep_one, slCharacter_one]
  norm_num

/-! ### The complement of the great circle of the 3-sphere -/

/-- The representation of the group of the complement of the great circle of the 3-sphere in
`SL(2, ℂ)` that sends a class of winding number `n` to `diag(2, 1/2) ^ n`. -/
def unknotRep (x : Knot.SphereTube.greatCircle.complement) :
    FundamentalGroup Knot.SphereTube.greatCircle.complement x →* SL(2, ℂ) :=
  diagRep.comp (Knot.SphereTube.groupEquiv x).toMonoidHom

/-- A representation of a 3-manifold group with a character that is not constant.  On the
complement of the great circle of the 3-sphere, the character of `unknotRep` takes the value
`5/2` at every class of winding number one, and the value `2` at the class of the constant
loop. -/
theorem slCharacter_unknotRep (x : Knot.SphereTube.greatCircle.complement)
    (γ : FundamentalGroup Knot.SphereTube.greatCircle.complement x)
    (hγ : Knot.SphereTube.groupEquiv x γ = Multiplicative.ofAdd 1) :
    slCharacter (unknotRep x) γ = 5 / 2 ∧ slCharacter (unknotRep x) 1 = 2 := by
  refine ⟨?_, ?_⟩
  · have h : unknotRep x γ = diagRep (Multiplicative.ofAdd 1) := by
      rw [← hγ]
      rfl
    rw [← slCharacter_diagRep_one, slCharacter, slCharacter, h]
  · rw [slCharacter_one]
    norm_num

/-! ### A unipotent representation of the integers -/

/-- The matrix with rows `(1, 1)` and `(0, 1)` of `SL(2, ℂ)`. -/
def shear : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; norm_num⟩

/-- The representation `n ↦ shear ^ n` of the integers in `SL(2, ℂ)`. -/
def shearRep : Multiplicative ℤ →* SL(2, ℂ) := zpowersHom _ shear

/-- The character of the unipotent representation takes the value `2` at the generator, as the
character of the trivial representation does. -/
theorem slCharacter_shearRep_one : slCharacter shearRep (Multiplicative.ofAdd 1) = 2 := by
  rw [slCharacter, shearRep, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  simp only [shear, trace_fin_two_of]
  norm_num

/-- The unipotent representation is not trivial, so a character does not determine its
representation. -/
theorem shearRep_ne_one : shearRep ≠ 1 := by
  intro h
  have h1 : shearRep (Multiplicative.ofAdd 1) = 1 := by rw [h]; rfl
  rw [shearRep, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  have h2 := congrArg (fun B : SL(2, ℂ) => (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
  simp [shear] at h2

/-! ### A matrix of size three -/

/-- The matrix `diag(2, 3, 1/6)` of `SL(3, ℚ)`. -/
def diagThree : SL(3, ℚ) :=
  ⟨!![2, 0, 0; 0, 3, 0; 0, 0, 1 / 6], by rw [det_fin_three]; simp; norm_num⟩

/-- The representation `n ↦ diag(2, 3, 1/6) ^ n` of the integers in `SL(3, ℚ)`. -/
def diagThreeRep : Multiplicative ℤ →* SL(3, ℚ) := zpowersHom _ diagThree

/-- The character of `n ↦ diag(2, 3, 1/6) ^ n` takes the value `2 + 3 + 1/6 = 31/6` at the
generator.  At the inverse of the generator the value is `1/2 + 1/3 + 6 = 41/6`. -/
theorem slCharacter_diagThreeRep_one :
    slCharacter diagThreeRep (Multiplicative.ofAdd 1) = 31 / 6 := by
  rw [slCharacter, diagThreeRep, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  simp only [diagThree, trace_fin_three_of]
  norm_num

end Skein.SlCharacterSanity

/-!
# Tests for the relative graph algebra and the relative skein algebra

`Skein.RelGraphAlgebra.of` is the class of a relative graph in the relative graph algebra, whose
multiplication is the stacking product; `Skein.RelGraphSkeinAlgebra.of` is its class in the
relative skein algebra.

* Real stackings: the edge along a loop `p` below the edge along a loop `q` is the edge along
  `p` followed by `q` (the first edge fills the heights `[0, 1/2]`, the second `[1/2, 1]`), so
  that `E_γ E_γ' = E_γγ'` in both algebras; in particular the straight edge, the single edge
  mapped onto `{x₀} × [0, 1]`, stacked on itself is the straight edge.
* Every two relative graphs have a stacking product, so the product of two classes is a class
  and the classes of the relative graphs span the relative graph algebra.  The stacking product is
  an operation on classes: two stacking products of the same two relative graphs have the same
  class, which depends only on the classes of the two graphs.
* The relative graphs form a basis: the stacking product of classes is associative and the edge
  along the constant loop is its unit on both sides, so that the relative graph algebra is the
  monoid algebra of the classes of relative graphs.  Their classes are a basis of the algebra
  over the ground ring, different relative graphs have different classes over a nontrivial ring,
  the class of `h` is the product of the classes of `f` and `g` only if `h` has the class of a
  stacking product of `f` and `g`, and the only relative graph whose class is the identity
  element is the edge along the constant loop.
* A graph which is not a stacking: the straight edge with a loop is not a stacking of the
  straight edge on itself.
* The map to `X × [0, 1]` matters: the class of the edge along a loop determines the homotopy
  class of the loop, the classes of the edges along the elements of the fundamental group are
  linearly independent, so that its group algebra embeds in the relative graph algebra, and in
  the complement of the great circle of the 3-sphere there is an edge whose class is not the
  identity element; the class of a zigzag is the class of no edge.
* The product is not commutative and its order matters: the two zigzags, relative graphs with
  three edges whose first edges have the numbers `1` and `2` at their ends, have different
  classes, none of them the identity element, and their classes do not commute; so there is a
  stacking of `f` below `g` whose class is not the product of the classes of `g` and `f`.
* Values and properties: the class of a stacking is the product of the classes; the class of an
  edge depends only on the homotopy class of its loop; the edge along the constant loop is the
  straight edge, and its class is the identity element of both algebras; over a nontrivial ring
  no class of the relative graph algebra is zero (the augmentation sends every class to `1`); in
  the relative skein algebra the edge with a loop along the constant loop is `n`, and the base of
  a family of skein related graphs is the signed sum of its members; for `n = 1` the relative
  skein algebra has an augmentation too, so that over a nontrivial ring none of its classes is
  zero.
* The relative skein algebra is not zero for any `n ≥ 1`: the evaluation at the trivial
  representation is an algebra map to the matrices of size `n` which sends every edge along a
  loop to the identity matrix and every edge with a loop to `n`; so over a nontrivial ring the
  class of an edge is not zero, and for `n ≥ 2` over the integers an edge with a loop is no edge.
* The loops matter in the relative skein algebra: for a path connected space and a character
  `ζ` of the fundamental group with values `n`-th roots of `1`, the evaluation at the scalar
  representation `γ ↦ ζ γ` is an algebra map to the matrices of size `n` which sends the edge
  along `γ` to the scalar matrix `ζ γ` and the edge with a loop along `γ` to its trace `n ζ γ`;
  so edges along loops at which such a character differs have different classes, and in the
  complement of the great circle of the 3-sphere, for `n = 2` over the integers, there is a loop
  `γ` for which the edge with a loop along `γ` is not `2` and the edge along `γ` is not the
  identity element.
* Independence of the base point: a path from `x₁` to `x₀` carries every relative graph with base
  point `x₀` to one with base point `x₁` (the path is added at the height `0` to the edge at the
  source and at the height `1` to the edge at the sink); this is a bijection of the sets of
  classes of relative graphs which respects the stacking product, the families of skein related
  graphs and the edges along the constant loop, with and without a loop.  So for a path
  connected `X` the relative skein algebras at any two base points are isomorphic, by an
  isomorphism that carries the classes of the relative graphs onto each other.
-/

namespace Skein.RelGraphSanity

universe u v

open SikoraGraph CellMap unitInterval

variable {X : Type u} [TopologicalSpace X]

/-- The graph with one edge has one 1-valent source, one 1-valent sink and no other vertex. -/
theorem isGnPrime_interval (n : ℕ) : interval.IsGnPrime n false true := by
  constructor <;> (try intro v) <;> (try cases v) <;>
    simp only [IsSource, IsSink, interval, ofSubsingleton, Set.ofPred_true, Set.ofPred_false,
      Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card, Fintype.card_unique, ne_eq,
      Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
      implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true, and_false,
      or_false, false_or, IsEmpty.forall_iff]

/-- The map of the graph with one edge onto the segment `{x₀} × [0, 1]`, the point `t` of the
edge going to `(x₀, t)`. -/
def straightMap (x₀ : X) : C(interval.Realization, X × I) :=
  liftCells (D := interval) ⟨Sum.elim (fun v ↦ (x₀, bif v then 1 else 0))
    (Sum.elim (fun a ↦ (x₀, a.2)) fun a ↦ a.1.elim), continuous_of_discreteTopology.sumElim
      ((continuous_const.prodMk continuous_snd).sumElim
        (continuous_of_discreteTopology.comp continuous_fst))⟩ fun _ _ h ↦ by
    cases h with
    | src e => rfl
    | tgt e => rfl
    | loop l => exact l.elim

/-- The straight edge: the relative graph with one edge, mapped onto `{x₀} × [0, 1]`. -/
def straightEdge (x₀ : X) (n : ℕ) : RelGraphRep X x₀ n :=
  ⟨interval, false, true, isGnPrime_interval n, straightMap x₀, rfl, rfl⟩

/-- The vertices kept when two edges are stacked: the source of the first and the sink of the
second. -/
def stackVert : Bool ≃
    {u : Bool ⊕ Bool // u ∉ ({Sum.inl true, Sum.inr false} : Set (Bool ⊕ Bool))} where
  toFun b := ⟨bif b then Sum.inr true else Sum.inl false, by cases b <;> simp⟩
  invFun u := u.1.isRight
  left_inv b := by cases b <;> rfl
  right_inv := by
    rintro ⟨b | b, hu⟩ <;> cases b <;> simp at hu ⊢

/-- The map of the graph with one edge along the loop `p` at `x₀`: the point `t` of the edge goes
to `(p t, t)`. -/
def edgeMap {x₀ : X} (p : Path x₀ x₀) : C(interval.Realization, X × I) :=
  liftCells (D := interval) ⟨Sum.elim (fun v ↦ (x₀, bif v then 1 else 0))
    (Sum.elim (fun a ↦ (p a.2, a.2)) fun a ↦ a.1.elim), continuous_of_discreteTopology.sumElim
      (((p.continuous.comp continuous_snd).prodMk continuous_snd).sumElim
        (continuous_of_discreteTopology.comp continuous_fst))⟩ fun _ _ h ↦ by
    cases h with
    | src e => exact Prod.ext p.source rfl
    | tgt e => exact Prod.ext p.target rfl
    | loop l => exact l.elim

/-- The edge along the loop `p` at `x₀`: the relative graph with one edge, the point `t` of the
edge going to `(p t, t)`. -/
def edgeRep {x₀ : X} (n : ℕ) (p : Path x₀ x₀) : RelGraphRep X x₀ n :=
  ⟨interval, false, true, isGnPrime_interval n, edgeMap p, rfl, rfl⟩

/-- **The edge along `p` below the edge along `q` is the edge along `p` followed by `q`.** -/
theorem isStackingOf_edgeRep {x₀ : X} (n : ℕ) (p q : Path x₀ x₀) :
    IsStackingOf (edgeRep n p) (edgeRep n q) (edgeRep n (p.trans q)) := by
  refine ⟨stackVert, fun _ => Sum.inl (), fun e t => Sum.elim (fun _ => lowerHalf t)
    (fun _ => upperHalf t) e, fun l => Sum.elim Empty.elim Empty.elim l, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the parameters are strictly increasing and continuous
    rintro (e | e)
    · exact ⟨strictMono_lowerHalf, continuous_lowerHalf⟩
    · exact ⟨strictMono_upperHalf, continuous_upperHalf⟩
  · -- there are no loops
    rintro (l | l) <;> exact l.elim
  · rintro e (l | l) <;> exact l.elim
  · -- the two halves cover the edge
    rintro (a | a) s
    · left
      rcases le_total (s : ℝ) (1 / 2) with hs | hs
      · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hs
        exact ⟨Sum.inl (), t, rfl, rfl⟩
      · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hs
        exact ⟨Sum.inr (), t, rfl, rfl⟩
    · exact a.elim
  · -- the two halves meet only at their ends
    rintro (e | e) (e' | e') t t' - h h0 h1
    · exact ⟨rfl, strictMono_lowerHalf.injective h⟩
    · exact absurd (lowerHalf_eq_upperHalf h).1 h1.ne
    · exact absurd (lowerHalf_eq_upperHalf h.symm).2 h0.ne'
    · exact ⟨rfl, strictMono_upperHalf.injective h⟩
  · -- the two edges are joined
    have hJ : (fun e e' : Unit ⊕ Unit ↦ Sum.map (edgeRep n p).graph.tgt
        (edgeRep n q).graph.tgt e = Sum.inl (edgeRep n p).t ∧
        Sum.map (edgeRep n p).graph.src (edgeRep n q).graph.src e' =
          Sum.inr (edgeRep n q).s) (Sum.inl ()) (Sum.inr ()) := ⟨rfl, rfl⟩
    rintro (e | e) (e' | e') -
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hJ
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hJ)
    · exact Relation.EqvGen.refl _
  · -- at the joint the parameters agree
    rintro (e | e) (e' | e') ⟨h1, h2⟩
    · exact (Sum.inl_ne_inr (h2 : Sum.inl _ = Sum.inr _)).elim
    · exact ⟨rfl, Or.inl lowerHalf_one⟩
    · exact (Sum.inr_ne_inl (h1 : Sum.inr _ = Sum.inl _)).elim
    · exact (Sum.inr_ne_inl (h1 : Sum.inr _ = Sum.inl _)).elim
  · -- the source of the first edge
    rintro (e | e) he
    · exact ⟨(), rfl, lowerHalf_zero, rfl, rfl⟩
    · exact absurd (Or.inr rfl) he
  · -- the sink of the second edge
    rintro (e | e) he
    · exact absurd (Or.inl rfl) he
    · exact ⟨(), rfl, upperHalf_one, rfl, rfl⟩
  · -- the vertices
    rintro (_ | _)
    · exact Prod.ext rfl lowerHalf_zero.symm
    · exact Prod.ext rfl upperHalf_one.symm
  · -- the points of the edges
    rintro (e | e) t
    · exact Prod.ext (trans_lowerHalf p q t) rfl
    · exact Prod.ext (trans_upperHalf p q t) rfl
  · rintro (l | l) <;> exact l.elim

/-- **The straight edge stacked on itself is the straight edge.** -/
theorem isStackingOf_straightEdge (x₀ : X) (n : ℕ) :
    IsStackingOf (straightEdge x₀ n) (straightEdge x₀ n) (straightEdge x₀ n) := by
  have h := isStackingOf_edgeRep n (Path.refl x₀) (Path.refl x₀)
  rw [Path.refl_trans_refl] at h
  exact h

/-- **Every two relative graphs have a stacking product.** -/
theorem exists_isStackingOf {n : ℕ} {x₀ : X} (f g : RelGraphRep X x₀ n) :
    ∃ h : RelGraphRep X x₀ n, IsStackingOf f g h :=
  ⟨f.stack g, f.isStackingOf_stack g⟩

/-! ### A graph which is not the stacking of two straight edges -/

/-- The graph with one edge and one loop has one 1-valent source, one 1-valent sink and no other
vertex. -/
theorem isGnPrime_intervalCircle (n : ℕ) : intervalCircle.IsGnPrime n false true := by
  constructor <;> (try intro v) <;> (try cases v) <;>
    simp only [IsSource, IsSink, intervalCircle, ofSubsingleton, Set.ofPred_true,
      Set.ofPred_false, Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card,
      Fintype.card_unique, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
      not_true_eq_false, implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true,
      and_false, or_false, false_or, IsEmpty.forall_iff]

/-- The straight edge with a constant loop at its middle point `(x₀, 1/2)`. -/
def loopEdge (x₀ : X) (n : ℕ) : RelGraphRep X x₀ n :=
  ⟨intervalCircle, false, true, isGnPrime_intervalCircle n,
    liftCells (D := intervalCircle) ⟨Sum.elim (fun v ↦ (x₀, bif v then 1 else 0))
      (Sum.elim (fun a ↦ (x₀, a.2)) fun _ ↦ (x₀, lowerHalf 1)),
        continuous_of_discreteTopology.sumElim
          ((continuous_const.prodMk continuous_snd).sumElim continuous_const)⟩ fun _ _ h ↦ by
      cases h with
      | src e => rfl
      | tgt e => rfl
      | loop l => rfl, rfl, rfl⟩

/-- Stacking creates no loop: the straight edge with a loop is not a stacking of the straight
edge on itself. -/
theorem not_isStackingOf_straightEdge_loopEdge (x₀ : X) (n : ℕ) :
    ¬ IsStackingOf (straightEdge x₀ n) (straightEdge x₀ n) (loopEdge x₀ n) := by
  rintro ⟨vert, strand, param, loop, -, -, -, h4, -, -, -, h8, h9, -, -, -⟩
  rcases h4 (Sum.inr ()) 0 with ⟨e | e, t, he, -⟩ | ⟨l | l, -⟩
  · obtain ⟨a, ha, -⟩ := h8 (Sum.inl e) (fun h => by
      rcases h with h | h
      · exact Bool.false_ne_true (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h)
    rw [ha] at he
    exact Sum.inl_ne_inr he
  · obtain ⟨a, ha, -⟩ := h9 (Sum.inr e) (fun h => by
      rcases h with h | h
      · exact Sum.inr_ne_inl h
      · exact Bool.false_ne_true (Sum.inr.inj h).symm)
    rw [ha] at he
    exact Sum.inl_ne_inr he
  · exact l.elim
  · exact l.elim

/-! ### The edge along a loop and its homotopy class -/

/-- The class of the edge along a loop depends only on the homotopy class of the loop: a homotopy
of loops moves the edge inside `X × [0, 1]` with its two ends fixed. -/
theorem edgeRep_eq_of_homotopic {x₀ : X} (n : ℕ) {p q : Path x₀ x₀} (h : p.Homotopic q) :
    (Quot.mk _ (edgeRep n p) : RelGraphIn X x₀ n) = Quot.mk _ (edgeRep n q) := by
  obtain ⟨F⟩ := h.symm
  let G : C(I, C(I, X × I)) := ContinuousMap.curry
    ⟨fun ts : I × I ↦ (F (ts.2, ts.1), ts.1),
      (F.continuous.comp continuous_swap).prodMk continuous_fst⟩
  let K : C(interval.Realization, C(I, X × I)) := liftCells (D := interval)
    ⟨Sum.elim (fun v ↦ ContinuousMap.const I (x₀, bif v then 1 else 0))
        (Sum.elim (fun a ↦ G a.2) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim ((G.continuous.comp continuous_snd).sumElim
        (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact ContinuousMap.ext fun s ↦ Prod.ext (F.source s) rfl
      | tgt e => exact ContinuousMap.ext fun s ↦ Prod.ext (F.target s) rfl
      | loop l => exact l.elim
  let φ : Iso interval interval := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Quot.sound ⟨φ, ⟨⟨⟨K.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · rfl
      · exact Prod.ext (F.apply_zero t) rfl
      · exact l.elim
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · rfl
      · exact Prod.ext (F.apply_one t) rfl
      · exact l.elim
  · rintro t x (rfl | rfl) <;> rfl

/-- The single edge along the class of a loop `p` is the edge along `p`. -/
theorem edgeGraph_mk {x₀ : X} (n : ℕ) (p : Path x₀ x₀) :
    edgeGraph n (FundamentalGroup.Concat.mk p) = Quot.mk _ (edgeRep n p) :=
  edgeRep_eq_of_homotopic n (Quotient.mk_out (s := Path.Homotopic.setoid x₀ x₀) p)

/-- The single edge along the constant loop is the straight edge: the chosen loop in the class of
the constant loop is homotopic to it, and the homotopy moves the edge inside `X × [0, 1]` with
its two ends fixed. -/
theorem edgeGraph_one_eq_straightEdge (n : ℕ) (x₀ : X) :
    edgeGraph n (1 : FundamentalGroup.Concat X x₀) = Quot.mk _ (straightEdge x₀ n) :=
  edgeGraph_mk n (Path.refl x₀)

/-- Every element of the fundamental group is the class of a loop. -/
theorem concat_mk_surjective {x₀ : X} (γ : FundamentalGroup.Concat X x₀) :
    ∃ p : Path x₀ x₀, FundamentalGroup.Concat.mk p = γ :=
  ⟨Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop),
    congrArg (fun c ↦ MulOpposite.op (FundamentalGroup.fromPath c)) (Quotient.out_eq _)⟩

/-! ### The stacking product -/

section Algebra

variable (R : Type v) [CommRing R]

/-- The stacking product is the multiplication of the relative graph algebra: the class of a
stacking of `f` on `g` is the product of the classes of `f` and `g`. -/
theorem relGraphAlgebra_of_stacking {n : ℕ} {x₀ : X} {f g h : RelGraphRep X x₀ n}
    (hst : IsStackingOf f g h) :
    RelGraphAlgebra.of X R n x₀ (Quot.mk _ h) =
      RelGraphAlgebra.of X R n x₀ (Quot.mk _ f) * RelGraphAlgebra.of X R n x₀ (Quot.mk _ g) := by
  exact (RingQuot.mkAlgHom_rel R (s := stackRel X R n x₀)
    (Or.inl ⟨f, g, h, hst, rfl, rfl⟩)).trans (map_mul _ _ _)

/-- The identity element of the relative graph algebra is the class of the single edge along the
constant loop. -/
theorem relGraphAlgebra_of_edgeGraph_one (n : ℕ) (x₀ : X) :
    RelGraphAlgebra.of X R n x₀ (edgeGraph n 1) = 1 := by
  exact (RingQuot.mkAlgHom_rel R (s := stackRel X R n x₀) (Or.inr ⟨rfl, rfl⟩)).trans
    (map_one _)

/-- The class of the straight edge is the identity element of the relative graph algebra. -/
theorem relGraphAlgebra_of_straightEdge (n : ℕ) (x₀ : X) :
    RelGraphAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) = 1 :=
  (congrArg _ (edgeGraph_one_eq_straightEdge n x₀).symm).trans
    (relGraphAlgebra_of_edgeGraph_one R n x₀)

/-- A real stacking: the straight edge stacked on itself is the straight edge, so its class in
the relative graph algebra is an idempotent. -/
theorem relGraphAlgebra_of_straightEdge_mul_self (n : ℕ) (x₀ : X) :
    IsStackingOf (straightEdge x₀ n) (straightEdge x₀ n) (straightEdge x₀ n) ∧
      RelGraphAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) *
        RelGraphAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) =
          RelGraphAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) :=
  ⟨isStackingOf_straightEdge x₀ n,
    (relGraphAlgebra_of_stacking R (isStackingOf_straightEdge x₀ n)).symm⟩

/-- **The stacking product of edges.**  The class of the edge along `γ` times the class of the
edge along `γ'` is the class of the edge along `γ * γ'`, the loop `γ` followed by the loop `γ'`:
the first factor of a product lies below the second. -/
theorem relGraphAlgebra_of_edgeGraph_mul (n : ℕ) {x₀ : X} (γ γ' : FundamentalGroup.Concat X x₀) :
    RelGraphAlgebra.of X R n x₀ (edgeGraph n γ) * RelGraphAlgebra.of X R n x₀ (edgeGraph n γ') =
      RelGraphAlgebra.of X R n x₀ (edgeGraph n (γ * γ')) := by
  obtain ⟨p, rfl⟩ := concat_mk_surjective γ
  obtain ⟨q, rfl⟩ := concat_mk_surjective γ'
  rw [FundamentalGroup.Concat.mk_mul_mk, edgeGraph_mk, edgeGraph_mk, edgeGraph_mk]
  exact (relGraphAlgebra_of_stacking R (isStackingOf_edgeRep n p q)).symm

/-- The product of the classes of two relative graphs is the class of a relative graph, a
stacking product of the two. -/
theorem exists_relGraphAlgebra_of_eq_mul {n : ℕ} {x₀ : X} (f g : RelGraphRep X x₀ n) :
    ∃ h : RelGraphRep X x₀ n, IsStackingOf f g h ∧ RelGraphAlgebra.of X R n x₀ (Quot.mk _ h) =
      RelGraphAlgebra.of X R n x₀ (Quot.mk _ f) * RelGraphAlgebra.of X R n x₀ (Quot.mk _ g) :=
  ⟨f.stack g, f.isStackingOf_stack g, relGraphAlgebra_of_stacking R (f.isStackingOf_stack g)⟩

/-- **The stacking product is unique.**  Two stacking products of the same two relative graphs
have the same class: they differ by an isomorphism of graphs and a reparametrisation of the edges,
which a homotopy fixing the ends undoes. -/
theorem mk_eq_of_isStackingOf {n : ℕ} {x₀ : X} {f g h h' : RelGraphRep X x₀ n}
    (hh : IsStackingOf f g h) (hh' : IsStackingOf f g h') :
    (Quot.mk _ h : RelGraphIn X x₀ n) = Quot.mk _ h' :=
  (RelGraphRep.mk_stack_eq_of_isStackingOf hh).symm.trans
    (RelGraphRep.mk_stack_eq_of_isStackingOf hh')

/-- **The stacking product is an operation on classes.**  The class of a stacking product of `f`
and `g` depends only on the classes of `f` and `g`. -/
theorem mk_eq_of_isStackingOf_of_mk_eq {n : ℕ} {x₀ : X} {f f' g g' h h' : RelGraphRep X x₀ n}
    (hf : (Quot.mk _ f : RelGraphIn X x₀ n) = Quot.mk _ f')
    (hg : (Quot.mk _ g : RelGraphIn X x₀ n) = Quot.mk _ g')
    (hh : IsStackingOf f g h) (hh' : IsStackingOf f' g' h') :
    (Quot.mk _ h : RelGraphIn X x₀ n) = Quot.mk _ h' := by
  rw [RelGraphIn.mk_eq_stack_of_isStackingOf hh, RelGraphIn.mk_eq_stack_of_isStackingOf hh', hf, hg]

/-- The product of the classes of two relative graphs in the relative graph algebra is the class
of their stacking product, an operation on the classes of relative graphs. -/
theorem relGraphAlgebra_of_stack (n : ℕ) (x₀ : X) (c d : RelGraphIn X x₀ n) :
    RelGraphAlgebra.of X R n x₀ (c.stack d) =
      RelGraphAlgebra.of X R n x₀ c * RelGraphAlgebra.of X R n x₀ d := by
  induction c using Quot.ind with
  | mk f =>
    induction d using Quot.ind with
    | mk g => exact relGraphAlgebra_of_stacking R (f.isStackingOf_stack g)

/-- The classes of the relative graphs span the relative graph algebra over the ground ring: a
product of classes is the class of a stacking product, and the identity element is the class of
the straight edge. -/
theorem span_range_relGraphAlgebra_of (n : ℕ) (x₀ : X) :
    Submodule.span R (Set.range (RelGraphAlgebra.of X R n x₀)) = ⊤ := by
  set S := Submodule.span R (Set.range (RelGraphAlgebra.of X R n x₀)) with hS
  have hof : ∀ c, RelGraphAlgebra.of X R n x₀ c ∈ S := fun c ↦ Submodule.subset_span ⟨c, rfl⟩
  have h1 : (1 : RelGraphAlgebra X R n x₀) ∈ S := by
    rw [← relGraphAlgebra_of_edgeGraph_one R n x₀]
    exact hof _
  have hmul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    have h : x * y ∈ S * S := Submodule.mul_mem_mul hx hy
    rw [hS, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨c, rfl⟩, _, ⟨c', rfl⟩, rfl⟩
    induction c using Quot.ind with
    | mk f =>
      induction c' using Quot.ind with
      | mk g =>
        obtain ⟨h, -, hh⟩ := exists_relGraphAlgebra_of_eq_mul R f g
        exact ⟨Quot.mk _ h, hh⟩
  have hadj : Algebra.adjoin R (Set.range (RelGraphAlgebra.of X R n x₀)) = ⊤ := by
    have hrange : Set.range (RelGraphAlgebra.of X R n x₀) =
        RingQuot.mkAlgHom R (stackRel X R n x₀) '' Set.range (FreeAlgebra.ι R) := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
      AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective R _
  have hle : Algebra.adjoin R (Set.range (RelGraphAlgebra.of X R n x₀)) ≤
      S.toSubalgebra h1 hmul := Algebra.adjoin_le (by
    rintro _ ⟨c, rfl⟩
    exact hof c)
  rw [hadj] at hle
  exact top_unique fun x _ ↦ hle (Algebra.mem_top (R := R) (x := x))

/-! ### The relative graphs form a basis -/

section Basis

attribute [local instance] RelGraphIn.monoid

/-- **The classes of the relative graphs form a basis of the relative graph algebra** over the
ground ring: the algebra `R𝒢_n(X, x₀)` is the free module on the set of relative graphs.  The
stacking product of classes of relative graphs is associative and the edge along the constant
loop is its unit on both sides, so that the relative graph algebra is the monoid algebra of the
relative graphs. -/
theorem exists_basis_relGraphAlgebra_of (n : ℕ) (x₀ : X) :
    ∃ b : Module.Basis (RelGraphIn X x₀ n) R (RelGraphAlgebra X R n x₀),
      ∀ c, b c = RelGraphAlgebra.of X R n x₀ c := by
  refine ⟨(MonoidAlgebra.basis (RelGraphIn X x₀ n) R).map
    (relGraphEquivMonoidAlgebra x₀ n R).symm.toLinearEquiv, fun c ↦ ?_⟩
  rw [Module.Basis.map_apply, MonoidAlgebra.basis_apply]
  apply (relGraphEquivMonoidAlgebra x₀ n R).injective
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply, relGraphEquivMonoidAlgebra_of]
  rfl

end Basis

/-- The classes of the relative graphs are linearly independent over the ground ring. -/
theorem linearIndependent_relGraphAlgebra_of (n : ℕ) (x₀ : X) :
    LinearIndependent R (RelGraphAlgebra.of X R n x₀) := by
  obtain ⟨b, hb⟩ := exists_basis_relGraphAlgebra_of (X := X) R n x₀
  have h : ⇑b = RelGraphAlgebra.of X R n x₀ := funext hb
  rw [← h]
  exact b.linearIndependent

/-- Over a ring that is not zero, different relative graphs have different classes in the
relative graph algebra. -/
theorem relGraphAlgebra_of_injective [Nontrivial R] (n : ℕ) (x₀ : X) :
    Function.Injective (RelGraphAlgebra.of X R n x₀) :=
  (linearIndependent_relGraphAlgebra_of R n x₀).injective

/-- **Only stacking products are products.**  Over a ring that is not zero, the class of `h` is
the product of the classes of `f` and `g` exactly if `h` has the class of a stacking product of
`f` and `g`. -/
theorem relGraphAlgebra_of_eq_mul_iff [Nontrivial R] {n : ℕ} {x₀ : X}
    (f g h : RelGraphRep X x₀ n) :
    RelGraphAlgebra.of X R n x₀ (Quot.mk _ h) =
        RelGraphAlgebra.of X R n x₀ (Quot.mk _ f) * RelGraphAlgebra.of X R n x₀ (Quot.mk _ g) ↔
      ∃ h' : RelGraphRep X x₀ n, IsStackingOf f g h' ∧
        (Quot.mk _ h' : RelGraphIn X x₀ n) = Quot.mk _ h := by
  constructor
  · intro H
    refine ⟨f.stack g, f.isStackingOf_stack g, relGraphAlgebra_of_injective R n x₀ ?_⟩
    exact (relGraphAlgebra_of_stacking R (f.isStackingOf_stack g)).trans H.symm
  · rintro ⟨h', hst, hh⟩
    rw [← hh]
    exact relGraphAlgebra_of_stacking R hst

/-- Over a ring that is not zero, the only relative graph whose class is the identity element of
the relative graph algebra is the edge along the constant loop. -/
theorem relGraphAlgebra_of_eq_one_iff [Nontrivial R] (n : ℕ) (x₀ : X) (c : RelGraphIn X x₀ n) :
    RelGraphAlgebra.of X R n x₀ c = 1 ↔ c = edgeGraph n 1 := by
  rw [← relGraphAlgebra_of_edgeGraph_one R n x₀]
  exact (relGraphAlgebra_of_injective R n x₀).eq_iff

/-- Different relative graphs have different classes: the two zigzags, whose first edges have the
numbers `1` and `2` at their ends, have different classes over a nontrivial ring. -/
theorem relGraphAlgebra_of_zigzag_ne [Nontrivial R] (x₀ : X) :
    RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ true)) ≠
      RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ false)) := by
  intro h
  have h' := congrArg (firstMatrixHom R) h
  rw [firstMatrixHom_of_zigzag, firstMatrixHom_of_zigzag] at h'
  have h10 := congrFun (congrFun h' 1) 0
  simp [firstMatrix] at h10

/-- The class of a zigzag is not the identity element, over a nontrivial ring. -/
theorem relGraphAlgebra_of_zigzag_ne_one [Nontrivial R] (x₀ : X) (b : Bool) :
    RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ b)) ≠ 1 := by
  intro h
  have h' := congrArg (firstMatrixHom R) h
  rw [firstMatrixHom_of_zigzag, map_one] at h'
  have h11 := congrFun (congrFun h' 1) 1
  cases b <;> simp [firstMatrix] at h11

/-- **The stacking product is not commutative**: the classes of the two zigzags do not commute,
over a nontrivial ring. -/
theorem relGraphAlgebra_of_zigzag_mul_ne [Nontrivial R] (x₀ : X) :
    RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ true)) *
        RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ false)) ≠
      RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ false)) *
        RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ true)) := by
  intro h
  have h' := congrArg (firstMatrixHom R) h
  rw [map_mul, map_mul, firstMatrixHom_of_zigzag, firstMatrixHom_of_zigzag,
    firstMatrix_some_mul, firstMatrix_some_mul] at h'
  have h10 := congrFun (congrFun h' 1) 0
  simp [firstMatrix] at h10

/-- **The order of the stacking product**: there are relative graphs `f`, `g` and a stacking
product `h` of `f` below `g` whose class is not the product of the classes of `g` and `f`. -/
theorem exists_isStackingOf_of_ne_mul [Nontrivial R] (x₀ : X) :
    ∃ f g h : RelGraphRep X x₀ 2, IsStackingOf f g h ∧
      RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ h) ≠
        RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ g) * RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ f) := by
  refine ⟨RelGraphRep.zigzag x₀ true, RelGraphRep.zigzag x₀ false, _,
    RelGraphRep.isStackingOf_stack _ _, ?_⟩
  rw [relGraphAlgebra_of_stacking R (RelGraphRep.isStackingOf_stack _ _)]
  exact relGraphAlgebra_of_zigzag_mul_ne R x₀

/-! ### The map to `X × [0, 1]` matters: the loop under an edge -/

/-- The algebra map that reads the loop under the strand from the source to the sink sends the
class of the edge along `γ` to `γ`, as an element of the monoid algebra of the fundamental group
with a zero adjoined. -/
theorem throughHom_of_edgeGraph (n : ℕ) {x₀ : X} (γ : FundamentalGroup.Concat X x₀) :
    throughHom R n x₀ (RelGraphAlgebra.of X R n x₀ (edgeGraph n γ)) =
      MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀))
        (γ : WithZero (FundamentalGroup.Concat X x₀)) :=
  (throughHom_of R n x₀ _).trans (congrArg _ (RelGraphIn.throughClass_edgeGraph γ))

/-- **The class of an edge determines the homotopy class of its loop.**  Over a ring that is not
zero, the edges along two different elements of the fundamental group have different classes in
the relative graph algebra: the relative graphs are taken with their maps to `X × [0, 1]`. -/
theorem relGraphAlgebra_of_edgeGraph_injective [Nontrivial R] (n : ℕ) (x₀ : X) :
    Function.Injective fun γ : FundamentalGroup.Concat X x₀ ↦
      RelGraphAlgebra.of X R n x₀ (edgeGraph n γ) := by
  intro γ γ' h
  have h' := congrArg (throughHom R n x₀) h
  rw [throughHom_of_edgeGraph, throughHom_of_edgeGraph] at h'
  exact WithZero.coe_injective (MonoidAlgebra.of_injective h')

/-- The classes of the edges along the elements of the fundamental group are linearly independent
in the relative graph algebra: with `E_γ E_γ' = E_γγ'`, the group algebra of the fundamental
group embeds in the relative graph algebra. -/
theorem linearIndependent_relGraphAlgebra_of_edgeGraph (n : ℕ) (x₀ : X) :
    LinearIndependent R fun γ : FundamentalGroup.Concat X x₀ ↦
      RelGraphAlgebra.of X R n x₀ (edgeGraph n γ) := by
  refine LinearIndependent.of_comp (throughHom R n x₀).toLinearMap ?_
  have h : ((throughHom R n x₀).toLinearMap ∘ fun γ : FundamentalGroup.Concat X x₀ ↦
      RelGraphAlgebra.of X R n x₀ (edgeGraph n γ)) =
      MonoidAlgebra.basis (WithZero (FundamentalGroup.Concat X x₀)) R ∘ WithZero.coe := by
    funext γ
    refine (throughHom_of_edgeGraph R n γ).trans ?_
    rw [Function.comp_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
  rw [h]
  exact (MonoidAlgebra.basis (WithZero (FundamentalGroup.Concat X x₀)) R).linearIndependent.comp _
    WithZero.coe_injective

/-- A path connected space in which the loop under an edge matters: in the complement of the
great circle of the 3-sphere, at every base point there is an edge whose class in the relative
graph algebra over the integers is not the identity element, the class of the straight edge. -/
theorem exists_relGraphAlgebra_of_edgeGraph_ne_one (n : ℕ)
    (x : Knot.SphereTube.greatCircle.complement) :
    ∃ γ : FundamentalGroup.Concat Knot.SphereTube.greatCircle.complement x,
      RelGraphAlgebra.of Knot.SphereTube.greatCircle.complement ℤ n x (edgeGraph n γ) ≠ 1 := by
  obtain ⟨γ, hγ⟩ := (Knot.SphereTube.groupEquiv x).surjective (Multiplicative.ofAdd 1)
  refine ⟨MulOpposite.op γ, fun h ↦ ?_⟩
  have h1 : MulOpposite.op γ = 1 := relGraphAlgebra_of_edgeGraph_injective ℤ n x
    (h.trans (relGraphAlgebra_of_edgeGraph_one ℤ n x).symm)
  rw [(MulOpposite.op_eq_one_iff γ).1 h1, map_one] at hγ
  exact absurd (Multiplicative.ofAdd.symm.congr_arg hγ) (by decide)

/-- A relative graph which is not an edge: the class of a zigzag, whose first edge ends at a
vertex and not at the sink, is the class of no edge along a loop. -/
theorem relGraphAlgebra_of_zigzag_ne_of_edgeGraph [Nontrivial R] {x₀ : X} (b : Bool)
    (γ : FundamentalGroup.Concat X x₀) :
    RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ b)) ≠
      RelGraphAlgebra.of X R 2 x₀ (edgeGraph 2 γ) := by
  intro h
  have h0 : MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀))
      (RelGraphRep.zigzag x₀ b).throughClass = MonoidAlgebra.of R _ 0 :=
    congrArg _ (RelGraphRep.throughClass_eq_zero_of_firstIndex
      (RelGraphRep.firstIndex_zigzag x₀ b))
  have h' : MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀)) 0 =
      MonoidAlgebra.of R _ (γ : WithZero (FundamentalGroup.Concat X x₀)) :=
    (h0.symm.trans (throughHom_of R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ b))).symm).trans
      ((congrArg (throughHom R 2 x₀) h).trans (throughHom_of_edgeGraph R 2 γ))
  exact WithZero.zero_ne_coe (MonoidAlgebra.of_injective h')

/-- The augmentation of the relative graph algebra: the algebra map to the coefficient ring which
sends the class of every relative graph to `1`. -/
def relGraphAugmentation (n : ℕ) (x₀ : X) : RelGraphAlgebra X R n x₀ →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ : RelGraphIn X x₀ n => (1 : R), by
    have hι : ∀ c : RelGraphIn X x₀ n,
        FreeAlgebra.lift R (fun _ : RelGraphIn X x₀ n => (1 : R)) (FreeAlgebra.ι R c) = 1 :=
      fun c => FreeAlgebra.lift_ι_apply _ _
    rintro p q (⟨f, g, h, -, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hι _).trans
        (((map_mul (FreeAlgebra.lift R fun _ : RelGraphIn X x₀ n => (1 : R)) _ _).trans
          ((congrArg₂ (· * ·) (hι _) (hι _)).trans (mul_one 1))).symm)
    · exact (hι _).trans (map_one _).symm⟩

theorem relGraphAugmentation_of (n : ℕ) (x₀ : X) (c : RelGraphIn X x₀ n) :
    relGraphAugmentation R n x₀ (RelGraphAlgebra.of X R n x₀ c) = 1 := by
  rw [relGraphAugmentation, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- Over a nontrivial ring the class of a relative graph is not zero. -/
theorem relGraphAlgebra_of_ne_zero [Nontrivial R] (n : ℕ) (x₀ : X) (c : RelGraphIn X x₀ n) :
    RelGraphAlgebra.of X R n x₀ c ≠ 0 := fun h => by
  have key := relGraphAugmentation_of R n x₀ c
  rw [h, map_zero] at key
  exact zero_ne_one key

/-! ### The relative skein algebra -/

/-- The second relation of the relative skein algebra: the edge with a loop along the constant
loop is `n`. -/
theorem relGraphSkeinAlgebra_of_edgeLoopGraph_one (n : ℕ) (x₀ : X) :
    RelGraphSkeinAlgebra.of X R n x₀ (edgeLoopGraph n 1) = n := by
  exact (RingQuot.mkAlgHom_rel R (s := relSkeinRel X R n x₀) (Or.inr ⟨rfl, rfl⟩)).trans
    (map_natCast _ n)

/-- The first relation of the relative skein algebra: the base of a family of skein related
graphs is the signed sum of the graphs of the family. -/
theorem relGraphSkeinAlgebra_of_family {n : ℕ} {x₀ : X} (F : RelSkeinFamily X x₀ n) :
    RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ F.base) =
      ∑ τ, (Equiv.Perm.sign τ : ℤ) • RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ (F.term τ)) := by
  refine (RingQuot.mkAlgHom_rel R (s := relSkeinRel X R n x₀) (Or.inl ⟨F, rfl, rfl⟩)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun τ _ =>
      map_zsmul (RingQuot.mkAlgHom R (relSkeinRel X R n x₀)) _ _))

/-- The multiplication of the relative skein algebra is induced by the stacking product. -/
theorem relGraphSkeinAlgebra_of_stacking {n : ℕ} {x₀ : X} {f g h : RelGraphRep X x₀ n}
    (hst : IsStackingOf f g h) :
    RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ h) =
      RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ f) *
        RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ g) := by
  exact (congrArg _ (relGraphAlgebra_of_stacking R hst)).trans (map_mul _ _ _)

/-- The identity element of the relative skein algebra is the class of the single edge along the
constant loop. -/
theorem relGraphSkeinAlgebra_of_edgeGraph_one (n : ℕ) (x₀ : X) :
    RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n 1) = 1 := by
  exact (congrArg _ (relGraphAlgebra_of_edgeGraph_one R n x₀)).trans (map_one _)

/-- The class of the straight edge is the identity element of the relative skein algebra. -/
theorem relGraphSkeinAlgebra_of_straightEdge (n : ℕ) (x₀ : X) :
    RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) = 1 :=
  (congrArg _ (edgeGraph_one_eq_straightEdge n x₀).symm).trans
    (relGraphSkeinAlgebra_of_edgeGraph_one R n x₀)

/-- In the relative skein algebra the edge with a loop along the constant loop is `n` times the
edge along the constant loop. -/
theorem relGraphSkeinAlgebra_of_edgeLoopGraph_eq (n : ℕ) (x₀ : X) :
    RelGraphSkeinAlgebra.of X R n x₀ (edgeLoopGraph n 1) =
      n * RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n 1) := by
  rw [relGraphSkeinAlgebra_of_edgeLoopGraph_one, relGraphSkeinAlgebra_of_edgeGraph_one, mul_one]

/-- A real stacking in the relative skein algebra: the class of the straight edge is an
idempotent. -/
theorem relGraphSkeinAlgebra_of_straightEdge_mul_self (n : ℕ) (x₀ : X) :
    IsStackingOf (straightEdge x₀ n) (straightEdge x₀ n) (straightEdge x₀ n) ∧
      RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) *
        RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) =
          RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ (straightEdge x₀ n)) :=
  ⟨isStackingOf_straightEdge x₀ n,
    (relGraphSkeinAlgebra_of_stacking R (isStackingOf_straightEdge x₀ n)).symm⟩

/-- The product of edges in the relative skein algebra: the class of the edge along `γ` times the
class of the edge along `γ'` is the class of the edge along `γ * γ'`. -/
theorem relGraphSkeinAlgebra_of_edgeGraph_mul (n : ℕ) {x₀ : X}
    (γ γ' : FundamentalGroup.Concat X x₀) :
    RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ) *
        RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ') =
      RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n (γ * γ')) :=
  (map_mul _ _ _).symm.trans (congrArg _ (relGraphAlgebra_of_edgeGraph_mul R n γ γ'))

/-- For `n = 1` the relative skein algebra has an augmentation: an algebra map to the coefficient
ring which sends the class of every relative graph to `1`. -/
theorem exists_relGraphSkeinAlgebra_augmentation (x₀ : X) :
    ∃ φ : RelGraphSkeinAlgebra X R 1 x₀ →ₐ[R] R,
      ∀ c, φ (RelGraphSkeinAlgebra.of X R 1 x₀ c) = 1 := by
  have hrel : ∀ ⦃p q : RelGraphAlgebra X R 1 x₀⦄, relSkeinRel X R 1 x₀ p q →
      relGraphAugmentation R 1 x₀ p = relGraphAugmentation R 1 x₀ q := by
    rintro p q (⟨F, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine (relGraphAugmentation_of R 1 x₀ _).trans (Eq.symm ?_)
      rw [map_sum, Fintype.sum_unique, map_zsmul]
      refine (congrArg _ (relGraphAugmentation_of R 1 x₀ _)).trans ?_
      rw [Equiv.Perm.default_eq, Equiv.Perm.sign_one, Units.val_one, one_zsmul]
    · refine (relGraphAugmentation_of R 1 x₀ _).trans (Eq.symm ?_)
      rw [Nat.cast_one, map_one]
  refine ⟨RingQuot.liftAlgHom R ⟨relGraphAugmentation R 1 x₀, hrel⟩, fun c ↦ ?_⟩
  rw [RelGraphSkeinAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, relGraphAugmentation_of]

/-- For `n = 1` and a nontrivial coefficient ring the class of a relative graph in the relative
skein algebra is not zero. -/
theorem relGraphSkeinAlgebra_of_ne_zero [Nontrivial R] (x₀ : X) (c : RelGraphIn X x₀ 1) :
    RelGraphSkeinAlgebra.of X R 1 x₀ c ≠ 0 := fun h ↦ by
  obtain ⟨φ, hφ⟩ := exists_relGraphSkeinAlgebra_augmentation R x₀
  have key := hφ c
  rw [h, map_zero] at key
  exact zero_ne_one key

/-- The evaluation at the trivial representation.  For every `n` there is an algebra map from the
relative skein algebra to the matrices of size `n` which sends the class of the edge along every
loop to the identity matrix and the class of the edge with a loop along every loop to `n` times
the identity matrix. -/
theorem exists_relGraphSkeinAlgebra_evaluation (n : ℕ) (x₀ : X) :
    ∃ φ : RelGraphSkeinAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R,
      (∀ γ, φ (RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ)) = 1) ∧
        ∀ γ, φ (RelGraphSkeinAlgebra.of X R n x₀ (edgeLoopGraph n γ)) = n :=
  ⟨stateEval R n x₀,
    fun γ ↦ (stateEval_of R n x₀ _).trans (RelGraphIn.stateMatrix_edgeGraph R γ),
    fun γ ↦ (stateEval_of R n x₀ _).trans (RelGraphIn.stateMatrix_edgeLoopGraph R γ)⟩

/-- For every `n ≥ 1` and a nontrivial coefficient ring the class of the edge along a loop is not
zero in the relative skein algebra, which is therefore not the zero ring. -/
theorem relGraphSkeinAlgebra_of_edgeGraph_ne_zero [Nontrivial R] {n : ℕ} (hn : n ≠ 0) {x₀ : X}
    (γ : FundamentalGroup.Concat X x₀) :
    RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ) ≠ 0 := fun h ↦ by
  obtain ⟨φ, hφ, -⟩ := exists_relGraphSkeinAlgebra_evaluation R n x₀
  have key := hφ γ
  rw [h, map_zero] at key
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact zero_ne_one key

/-- A loop is not dropped: for `n ≥ 2` and integer coefficients the class of an edge with a loop
is the class of no edge without loop. -/
theorem relGraphSkeinAlgebra_of_edgeLoopGraph_ne_of_edgeGraph {n : ℕ} (hn : 2 ≤ n) {x₀ : X}
    (γ γ' : FundamentalGroup.Concat X x₀) :
    RelGraphSkeinAlgebra.of X ℤ n x₀ (edgeLoopGraph n γ) ≠
      RelGraphSkeinAlgebra.of X ℤ n x₀ (edgeGraph n γ') := fun h ↦ by
  obtain ⟨φ, hφ, hφ'⟩ := exists_relGraphSkeinAlgebra_evaluation ℤ n x₀
  have key : (n : Matrix (Fin n) (Fin n) ℤ) = 1 := (hφ' γ).symm.trans ((congrArg φ h).trans (hφ γ'))
  have h0 := congrFun (congrFun key ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.natCast_apply, if_pos rfl, Matrix.one_apply_eq] at h0
  omega

/-- **The evaluation at a scalar representation.**  For a path connected space `X`, a character
`ζ` of the fundamental group whose values are `n`-th roots of `1` in the coefficient ring gives
the representation `γ ↦ ζ γ` by scalar matrices of determinant `1`; there is an algebra map from
the relative skein algebra to the matrices of size `n` which sends the class of the edge along
`γ` to the scalar matrix `ζ γ` and the class of the edge with a loop along `γ` to `n ζ γ`, the
trace of that matrix. -/
theorem exists_relGraphSkeinAlgebra_evaluation_scalar [PathConnectedSpace X] (n : ℕ) (x₀ : X)
    (ζ : FundamentalGroup X x₀ →* Rˣ) (hζ : ∀ γ, ζ γ ^ n = 1) :
    ∃ φ : RelGraphSkeinAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R,
      (∀ γ : FundamentalGroup.Concat X x₀,
        φ (RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ)) =
          ((ζ γ.unop : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R)) ∧
      ∀ γ : FundamentalGroup.Concat X x₀,
        φ (RelGraphSkeinAlgebra.of X R n x₀ (edgeLoopGraph n γ)) =
          ((ζ γ.unop : Rˣ) : R) • (n : Matrix (Fin n) (Fin n) R) :=
  exists_relGraphSkeinAlgebra_scalarEval R n x₀ ζ hζ

/-- The loop under an edge matters in the relative skein algebra: two edges along loops at which
a character with values `n`-th roots of `1` differs have different classes. -/
theorem relGraphSkeinAlgebra_of_edgeGraph_ne_of_character [PathConnectedSpace X] {n : ℕ}
    (hn : n ≠ 0) {x₀ : X} (ζ : FundamentalGroup X x₀ →* Rˣ) (hζ : ∀ γ, ζ γ ^ n = 1)
    {γ γ' : FundamentalGroup.Concat X x₀} (h : ζ γ.unop ≠ ζ γ'.unop) :
    RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ) ≠
      RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ') := fun heq ↦ by
  obtain ⟨φ, hφ, -⟩ := exists_relGraphSkeinAlgebra_evaluation_scalar R n x₀ ζ hζ
  have key := (hφ γ).symm.trans ((congrArg φ heq).trans (hφ γ'))
  have h0 := congrFun (congrFun key ⟨0, Nat.pos_of_ne_zero hn⟩) ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h0
  exact h (Units.ext h0)

/-- **The loop of an edge with a loop matters in the relative skein algebra.**  In the
complement of the great circle of the 3-sphere, with `n = 2` and integer coefficients, at every
base point there is a loop `γ` such that the edge with a loop along `γ` is not `2`, the value of
the edge with a loop along the constant loop, and the edge along `γ` is not the identity
element: the evaluation at the scalar representation by the parity of the winding number
sends them to `-2` and `-1`. -/
theorem exists_relGraphSkeinAlgebra_of_edgeLoopGraph_ne
    (x : Knot.SphereTube.greatCircle.complement) :
    ∃ γ : FundamentalGroup.Concat Knot.SphereTube.greatCircle.complement x,
      RelGraphSkeinAlgebra.of Knot.SphereTube.greatCircle.complement ℤ 2 x
        (edgeLoopGraph 2 γ) ≠ 2 ∧
      RelGraphSkeinAlgebra.of Knot.SphereTube.greatCircle.complement ℤ 2 x
        (edgeGraph 2 γ) ≠ 1 := by
  obtain ⟨γ, hγ⟩ := (Knot.SphereTube.groupEquiv x).surjective (Multiplicative.ofAdd 1)
  let ζ : FundamentalGroup Knot.SphereTube.greatCircle.complement x →* ℤˣ :=
    (zpowersHom ℤˣ (-1)).comp (Knot.SphereTube.groupEquiv x).toMonoidHom
  have hζγ : ζ γ = -1 := by
    change zpowersHom ℤˣ (-1) (Knot.SphereTube.groupEquiv x γ) = -1
    rw [hγ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  obtain ⟨φ, hφ, hφ'⟩ := exists_relGraphSkeinAlgebra_evaluation_scalar ℤ 2 x ζ
    fun γ ↦ Int.units_sq _
  refine ⟨MulOpposite.op γ, fun h ↦ ?_, fun h ↦ ?_⟩
  · have key := hφ' (MulOpposite.op γ)
    rw [h.trans Nat.cast_ofNat.symm, map_natCast, MulOpposite.unop_op, hζγ] at key
    have h0 := congrFun (congrFun key 0) 0
    rw [Matrix.smul_apply, Matrix.natCast_apply, if_pos rfl, Units.val_neg, Units.val_one,
      smul_eq_mul] at h0
    norm_num at h0
  · have key := hφ (MulOpposite.op γ)
    rw [h, map_one, MulOpposite.unop_op, hζγ] at key
    have h0 := congrFun (congrFun key 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, Units.val_neg, Units.val_one, smul_eq_mul] at h0
    norm_num at h0

/-- **The relative skein algebra does not depend on the base point**: for two points `x₀`, `x₁`
joined by a path the algebras `A_n(X, x₀)` and `A_n(X, x₁)` are isomorphic, by an isomorphism
induced by a bijection between the classes of the relative graphs at the two base points. -/
theorem exists_relGraphSkeinAlgebra_algEquiv_of_joined (n : ℕ) {x₀ x₁ : X} (h : Joined x₀ x₁) :
    ∃ (φ : RelGraphSkeinAlgebra X R n x₀ ≃ₐ[R] RelGraphSkeinAlgebra X R n x₁)
      (β : RelGraphIn X x₀ n ≃ RelGraphIn X x₁ n), ∀ c : RelGraphIn X x₀ n,
        φ (RelGraphSkeinAlgebra.of X R n x₀ c) = RelGraphSkeinAlgebra.of X R n x₁ (β c) := by
  obtain ⟨p⟩ : Nonempty (Path x₁ x₀) := h.symm
  exact ⟨rebaseSkeinEquiv R n p, ⟨RelGraphIn.rebase p, RelGraphIn.rebase p.symm,
    RelGraphIn.rebase_rebase p, fun c ↦ (congrArg (fun q ↦ (c.rebase p.symm).rebase q)
      p.symm_symm.symm).trans (RelGraphIn.rebase_rebase p.symm c)⟩,
    rebaseSkeinEquiv_of R n p⟩

/-- **The source's statement on the base point**: for a path connected space `X` the relative
skein algebras `A_n(X, x₀)` and `A_n(X, x₀')` at any two points are isomorphic, and the
isomorphism carries the class of every relative graph to the class of a relative graph. -/
theorem exists_relGraphSkeinAlgebra_algEquiv [PathConnectedSpace X] (n : ℕ) (x₀ x₁ : X) :
    ∃ φ : RelGraphSkeinAlgebra X R n x₀ ≃ₐ[R] RelGraphSkeinAlgebra X R n x₁,
      ∀ c : RelGraphIn X x₀ n, ∃ c' : RelGraphIn X x₁ n,
        φ (RelGraphSkeinAlgebra.of X R n x₀ c) = RelGraphSkeinAlgebra.of X R n x₁ c' := by
  obtain ⟨φ, β, hφ⟩ := exists_relGraphSkeinAlgebra_algEquiv_of_joined R n
    (PathConnectedSpace.joined x₀ x₁)
  exact ⟨φ, fun c ↦ ⟨β c, hφ c⟩⟩

/-- The isomorphism of the relative skein algebras at two base points carries the edge along the
constant loop to the edge along the constant loop, the edge with a loop along the constant loop
to the edge with a loop along the constant loop, and the class of a stacking product to the class
of a stacking product of the carried graphs: it is induced by carrying the graphs along a
path. -/
theorem exists_relGraphSkeinAlgebra_algEquiv_edgeGraph (n : ℕ) {x₀ x₁ : X} (h : Joined x₀ x₁) :
    ∃ (φ : RelGraphSkeinAlgebra X R n x₀ ≃ₐ[R] RelGraphSkeinAlgebra X R n x₁)
      (β : RelGraphIn X x₀ n → RelGraphIn X x₁ n),
      (∀ c, φ (RelGraphSkeinAlgebra.of X R n x₀ c) = RelGraphSkeinAlgebra.of X R n x₁ (β c)) ∧
      β (edgeGraph n 1) = edgeGraph n 1 ∧ β (edgeLoopGraph n 1) = edgeLoopGraph n 1 ∧
      ∀ c d, β (c.stack d) = (β c).stack (β d) := by
  obtain ⟨p⟩ : Nonempty (Path x₁ x₀) := h.symm
  refine ⟨rebaseSkeinEquiv R n p, RelGraphIn.rebase p, rebaseSkeinEquiv_of R n p,
    RelGraphIn.rebase_edgeGraph_one p, RelGraphIn.rebase_edgeLoopGraph_one p, fun c d ↦ ?_⟩
  induction c using Quot.ind with
  | mk f =>
    induction d using Quot.ind with
    | mk g => exact f.mk_rebase_stack p g

end Algebra

end Skein.RelGraphSanity

/-!
# Tests for the product of graphs

`Skein.GraphAlgebra.of X R n c` is the class of a graph `c` in `X` in the algebra `RG_n(X)`, whose
product is the disjoint sum of graphs and whose unit is the empty graph.

* The source's product: for all graphs `f`, `g` in `X` the class of the disjoint sum `f ∪ g` is
  the product of the classes, and the class of the empty graph is `1`.  The disjoint sum is a
  regluing of the pair in the sense of the relations of the algebra; a single loop is not a
  regluing of two loops or of two empty graphs, and a single edge is not one of two edges.
* The algebra does not collapse: an augmentation sends every class to `1`, and the numbers of
  loops and of vertices of a graph define homomorphisms to a polynomial ring.  So the class of a
  graph is not zero, the class of a loop is not the unit, the class of an edge is not the class of
  a loop, and the powers of the class of a loop are linearly independent.
* Vertices of valency `n`: the graph with an `n`-valent source joined by `n` edges to an `n`-valent
  sink has a class that is neither the unit nor the class of a loop.
* Independence of the representatives: homotopic loops have the same class, the loop graph of the
  library is the loop of a representing path, and `f ∪ g` and `g ∪ f` are the same graph in `X`.
* The map to `X` matters: a property of closed curves that homotopic maps of a graph share along
  every loop counts loops and defines a homomorphism to a polynomial ring.  So loops in different
  path components have different classes, and a loop that is not homotopic to a constant loop
  does not have the class of the constant loop; in the complement of the great circle of the
  3-sphere, a path connected space, such a loop exists at every base point.
* The numbers of the ends matter: the number of edges whose numbers at the beginning and at the
  end stand in a given relation defines a homomorphism to a polynomial ring.  So the `n!` graphs
  with `n` edges from a source to a sink that differ in the numbers of the edges at the sink have
  pairwise different classes, and none of them is a regluing of another one and the empty graph.
* The source's free module: the classes of the graphs in `X` form a basis of the algebra over the
  ground ring.  A regluing of a pair `(f, g)` in which no vertex is removed and no edges are
  joined is the graph `f ∪ g` in `X`, and a graph without cells is the empty graph in `X`; the
  disjoint sum makes the set of graphs in `X` a commutative monoid, and the graph algebra is its
  monoid algebra.  So different graphs in `X` have different classes.
* The end vertices matter: beside a single edge, the graph in which the second of two parallel
  edges begins or ends at a vertex of the single edge is not a regluing of the graph with the
  parallel edges.
-/

namespace Skein.GraphAlgebraSanity

universe u v

open SikoraGraph CellMap Polynomial unitInterval

variable {X : Type u} [TopologicalSpace X] (R : Type v) [CommRing R] (n : ℕ)

/-! ### The unit and the product -/

/-- The class of the empty graph is the unit of the algebra. -/
theorem of_emptyRep : GraphAlgebra.of X R n (Quot.mk _ GraphRep.empty) = 1 := by
  have h : unionRel X R n (.X (Quot.mk _ GraphRep.empty)) 1 :=
    Or.inr ⟨GraphRep.empty, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty),
      inferInstanceAs (IsEmpty Empty), rfl, rfl⟩
  have h' := RingQuot.mkAlgHom_rel R h
  rwa [map_one] at h'

variable {n}

/-- The disjoint sum `f ∪ g` of two graphs in `X` is a regluing of the pair `(f, g)` in which no
vertex is removed and no edges are joined. -/
theorem isRegluing_union (f g : GraphRep X n) :
    ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      (f.union g).graph (f.union g).map := by
  refine ⟨(Equiv.subtypeUnivEquiv fun u ↦ Set.notMem_empty u).symm, Sum.inl, fun _ ↦ id, id,
    fun _ ↦ ⟨strictMono_id, continuous_id⟩, Function.injective_id, fun _ _ ↦ Sum.inl_ne_inr,
    ?_, ?_, ?_, fun _ _ h ↦ h.elim, fun e _ ↦ ⟨e, rfl, rfl, rfl, rfl⟩,
    fun e _ ↦ ⟨e, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro (e | l) s
    · exact Or.inl ⟨e, s, rfl, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · rintro e e' t t' he ht - -
    exact ⟨Sum.inl_injective he, ht⟩
  · rintro e e' he
    rw [Sum.inl_injective he]
    exact Relation.EqvGen.refl _
  · rintro (w | w) <;> rfl
  · rintro (e | e) t <;> rfl
  · rintro (l | l) t <;> rfl

variable (n)

/-- The product of the classes of two graphs in `X` is the class of their disjoint sum. -/
theorem of_union (f g : GraphRep X n) :
    GraphAlgebra.of X R n (Quot.mk _ (f.union g)) =
      GraphAlgebra.of X R n (Quot.mk _ f) * GraphAlgebra.of X R n (Quot.mk _ g) := by
  have h : unionRel X R n (.X (Quot.mk _ (f.union g))) (.X (Quot.mk _ f) * .X (Quot.mk _ g)) :=
    Or.inl ⟨f, g, f.union g, isRegluing_union f g, rfl, rfl⟩
  have h' := RingQuot.mkAlgHom_rel R h
  rwa [map_mul] at h'

/-- The product of the classes of two graphs in `X` is the class of a graph: the two graphs have
a regluing in which no vertex is removed and no edges are joined, and its class is the product
of their classes. -/
theorem exists_isRegluing_of_eq_mul (f g : GraphRep X n) :
    ∃ h : GraphRep X n,
      ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
        h.graph h.map ∧
      GraphAlgebra.of X R n (Quot.mk _ h) =
        GraphAlgebra.of X R n (Quot.mk _ f) * GraphAlgebra.of X R n (Quot.mk _ g) :=
  ⟨f.union g, isRegluing_union f g, of_union R n f g⟩

/-! ### The algebra is not zero: the augmentation -/

/-- The augmentation: the homomorphism of algebras from the graph algebra to the ground ring that
sends the class of every graph to `1`. -/
def augmentation : GraphAlgebra X R n →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun _ ↦ 1, by
    rintro p q (⟨f, g, h, -, rfl, rfl⟩ | ⟨h, -, -, -, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [mul_one]
    · rw [map_one]
      erw [MvPolynomial.aeval_X]⟩

theorem augmentation_of (c : GraphIn X n) : augmentation R n (GraphAlgebra.of X R n c) = 1 := by
  rw [augmentation, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

/-- Over a ring that is not zero, the class of a graph in `X` is not zero. -/
theorem of_ne_zero [Nontrivial R] (c : GraphIn X n) : GraphAlgebra.of X R n c ≠ 0 := by
  intro h
  have h' := augmentation_of R n c
  rw [h, map_zero] at h'
  exact zero_ne_one h'

/-! ### The number of loops -/

/-- The number of loops of a graph in `X`. -/
def loopCount : GraphIn X n → ℕ :=
  Quot.lift (fun f ↦ Nat.card f.graph.L) fun _ _ ⟨φ, _⟩ ↦ Nat.card_congr φ.L

variable {n}

/-- A regluing of a pair of graphs in which no vertex is removed and no edges are joined has as
many loops as the two graphs together. -/
theorem card_loops_of_isRegluing {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    Nat.card h.graph.L = Nat.card f.graph.L + Nat.card g.graph.L := by
  obtain ⟨vert, strand, param, loop, -, h2, -, h4, -, -, -, h8, -⟩ := H
  have hsurj : Function.Surjective loop := by
    intro l'
    rcases h4 (.inr l') 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · obtain ⟨a, ha, -⟩ := h8 e (Set.notMem_empty _)
      rw [ha] at he
      exact absurd he Sum.inl_ne_inr
    · exact ⟨l, (Sum.inr_injective hl).symm⟩
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective loop ⟨h2, hsurj⟩)).symm

variable (n)

/-- The homomorphism of algebras from the graph algebra to the polynomial ring that sends the
class of a graph with `k` loops to `T ^ k`. -/
def loopDegree : GraphAlgebra X R n →ₐ[R] R[X] :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun c ↦ (Polynomial.X : R[X]) ^ loopCount n c, by
    rintro p q (⟨f, g, h, H, rfl, rfl⟩ | ⟨h, -, -, hL, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [← pow_add]
      exact congrArg _ (card_loops_of_isRegluing H)
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      show (Polynomial.X : R[X]) ^ Nat.card h.graph.L = 1
      rw [Nat.card_of_isEmpty, pow_zero]⟩

theorem loopDegree_of (c : GraphIn X n) :
    loopDegree R n (GraphAlgebra.of X R n c) = Polynomial.X ^ loopCount n c := by
  rw [loopDegree, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

/-- A single loop is a graph with one loop. -/
theorem loopCount_loopRep {x₀ : X} (p : Path x₀ x₀) :
    loopCount n (Quot.mk _ (GraphRep.loop p)) = 1 :=
  Nat.card_unique (α := Unit)

/-- The disjoint sum of two graphs has as many loops as the two graphs together. -/
theorem loopCount_union (f g : GraphRep X n) :
    loopCount n (Quot.mk _ (f.union g)) = loopCount n (Quot.mk _ f) + loopCount n (Quot.mk _ g) :=
  Nat.card_sum

/-- Over a ring that is not zero, the class of a loop is not the unit of the graph algebra: the
empty graph is the only graph that the algebra identifies with `1`. -/
theorem of_loopRep_ne_one [Nontrivial R] {x₀ : X} (p : Path x₀ x₀) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ≠ 1 := by
  intro h
  have h' := loopDegree_of R n (Quot.mk _ (GraphRep.loop p))
  rw [h, map_one, loopCount_loopRep, pow_one] at h'
  simpa using congrArg Polynomial.natDegree h'

/-- The same for the loop graphs of the library: the loop of a class `γ` of the fundamental group
is not the unit of the graph algebra. -/
theorem of_loopGraph_ne_one [Nontrivial R] {x₀ : X} (γ : FundamentalGroup.Concat X x₀) :
    GraphAlgebra.of X R n (loopGraph n γ) ≠ 1 :=
  of_loopRep_ne_one R n _

/-- Over a ring that is not zero, the powers of the class of a loop are pairwise different, so the
class of a loop generates a polynomial ring inside the graph algebra. -/
theorem of_loopRep_pow_injective [Nontrivial R] {x₀ : X} (p : Path x₀ x₀) :
    Function.Injective fun k : ℕ ↦ GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ k := by
  intro k l h
  have h' : loopDegree R n (GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ k) =
      loopDegree R n (GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ l) :=
    congrArg (loopDegree R n) h
  rw [map_pow, map_pow] at h'
  erw [loopDegree_of, loopCount_loopRep, pow_one] at h'
  simpa using congrArg Polynomial.natDegree h'

/-- Two loops do not form a single loop: a graph with one loop is not a regluing of a pair of
single loops. -/
theorem not_isRegluing_two_loops {x₀ : X} (p q r : Path x₀ x₀) :
    ¬ ((ofMap (GraphRep.loop (n := n) p).graph (GraphRep.loop (n := n) p).map).union
        (ofMap (GraphRep.loop (n := n) q).graph (GraphRep.loop (n := n) q).map)).IsRegluing ∅
      (fun _ _ ↦ False) (GraphRep.loop (n := n) r).graph (GraphRep.loop (n := n) r).map := by
  intro H
  have h := card_loops_of_isRegluing H
  have h1 : Nat.card (GraphRep.loop (n := n) r).graph.L = 1 := Nat.card_unique (α := Unit)
  have h2 : Nat.card (GraphRep.loop (n := n) p).graph.L = 1 := Nat.card_unique (α := Unit)
  have h3 : Nat.card (GraphRep.loop (n := n) q).graph.L = 1 := Nat.card_unique (α := Unit)
  omega

/-- The square of the class of a loop is the class of the graph made of two copies of the loop. -/
theorem of_loopRep_sq {x₀ : X} (p : Path x₀ x₀) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ 2 =
      GraphAlgebra.of X R n (Quot.mk _ ((GraphRep.loop p).union (GraphRep.loop p))) := by
  rw [of_union, sq]

/-! ### Vertices and edges of a product -/

variable {n}

/-- A regluing of a pair of graphs in which no vertex is removed and no edges are joined has as
many vertices as the two graphs together. -/
theorem card_vertices_of_isRegluing {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    Nat.card h.graph.V = Nat.card f.graph.V + Nat.card g.graph.V := by
  obtain ⟨vert, -⟩ := H
  rw [← Nat.card_sum]
  exact Nat.card_congr (vert.trans (Equiv.subtypeUnivEquiv fun u ↦ Set.notMem_empty u))

/-- A regluing of a pair of graphs in which no vertex is removed and no edges are joined has as
many edges as the two graphs together. -/
theorem card_edges_of_isRegluing {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    Nat.card h.graph.E = Nat.card f.graph.E + Nat.card g.graph.E := by
  obtain ⟨vert, strand, param, loop, -, -, -, h4, -, h6, -, h8, -⟩ := H
  choose a ha using fun e ↦ h8 e (Set.notMem_empty _)
  have hinj : Function.Injective a := fun e e' hee ↦
    eq_of_eqvGen_false (h6 e e' (by rw [(ha e).1, (ha e').1, hee]))
  have hsurj : Function.Surjective a := by
    intro b
    rcases h4 (.inl b) 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · exact ⟨e, Sum.inl_injective (by rw [← (ha e).1, he])⟩
    · exact absurd hl Sum.inl_ne_inr
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective a ⟨hinj, hsurj⟩)).symm

/-- The disjoint sum of two edges is a graph with four vertices: a single edge is not a regluing
of a pair of edges. -/
theorem not_isRegluing_two_edges {x y : X} (p q r : Path x y) :
    ¬ ((ofMap (GraphRep.edge p).graph (GraphRep.edge p).map).union
        (ofMap (GraphRep.edge q).graph (GraphRep.edge q).map)).IsRegluing ∅ (fun _ _ ↦ False)
      (GraphRep.edge r).graph (GraphRep.edge r).map := by
  intro H
  have h := card_edges_of_isRegluing H
  have h1 : Nat.card (GraphRep.edge r).graph.E = 1 := Nat.card_unique (α := Unit)
  have h2 : Nat.card (GraphRep.edge p).graph.E = 1 := Nat.card_unique (α := Unit)
  have h3 : Nat.card (GraphRep.edge q).graph.E = 1 := Nat.card_unique (α := Unit)
  omega

variable (n)

/-- A loop does not come out of nothing: a single loop is not a regluing of a pair of empty
graphs. -/
theorem not_isRegluing_empty_loop {x₀ : X} (p : Path x₀ x₀) :
    ¬ ((ofMap (GraphRep.empty (X := X) (n := n)).graph
          (GraphRep.empty (X := X) (n := n)).map).union
        (ofMap (GraphRep.empty (X := X) (n := n)).graph
          (GraphRep.empty (X := X) (n := n)).map)).IsRegluing ∅
      (fun _ _ ↦ False) (GraphRep.loop (n := n) p).graph (GraphRep.loop (n := n) p).map := by
  intro H
  have h := card_loops_of_isRegluing H
  have h1 : Nat.card (GraphRep.loop (n := n) p).graph.L = 1 := Nat.card_unique (α := Unit)
  have h2 : Nat.card (GraphRep.empty (X := X) (n := n)).graph.L = 0 :=
    Nat.card_of_isEmpty (α := Empty)
  omega

/-- The number of vertices of a graph in `X`. -/
def vertexCount : GraphIn X n → ℕ :=
  Quot.lift (fun f ↦ Nat.card f.graph.V) fun _ _ ⟨φ, _⟩ ↦ Nat.card_congr φ.V

/-- The homomorphism of algebras from the graph algebra to the polynomial ring that sends the
class of a graph with `k` vertices to `T ^ k`. -/
def vertexDegree : GraphAlgebra X R n →ₐ[R] R[X] :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun c ↦ (Polynomial.X : R[X]) ^ vertexCount n c, by
    rintro p q (⟨f, g, h, H, rfl, rfl⟩ | ⟨h, hV, -, -, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [← pow_add]
      exact congrArg _ (card_vertices_of_isRegluing H)
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      show (Polynomial.X : R[X]) ^ Nat.card h.graph.V = 1
      rw [Nat.card_of_isEmpty, pow_zero]⟩

theorem vertexDegree_of (c : GraphIn X n) :
    vertexDegree R n (GraphAlgebra.of X R n c) = Polynomial.X ^ vertexCount n c := by
  rw [vertexDegree, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

/-- Over a ring that is not zero, the class of an edge (a graph with two vertices) is not the
class of a loop (a graph without vertices). -/
theorem of_edge_ne_of_loop [Nontrivial R] {x y x₀ : X} (p : Path x y) (q : Path x₀ x₀) :
    GraphAlgebra.of X R 1 (Quot.mk _ (GraphRep.edge p)) ≠
      GraphAlgebra.of X R 1 (Quot.mk _ (GraphRep.loop q)) := by
  intro h
  have h' := congrArg (vertexDegree R 1) h
  erw [vertexDegree_of, vertexDegree_of] at h'
  have h1 : vertexCount 1 (Quot.mk _ (GraphRep.edge p)) = 2 :=
    (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool
  have h2 : vertexCount 1 (Quot.mk _ (GraphRep.loop (n := 1) q)) = 0 :=
    Nat.card_of_isEmpty (α := Empty)
  erw [h1, h2] at h'
  simpa using congrArg Polynomial.natDegree h'

/-! ### A graph with vertices of valency `n` -/

/-- The graph with an `n`-valent source joined by `n` edges to an `n`-valent sink has two
vertices. -/
theorem vertexCount_theta (x₀ : X) : vertexCount n (Quot.mk _ (GraphRep.theta n x₀)) = 2 :=
  (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool

/-- Over a ring that is not zero, the class of the graph with an `n`-valent source joined by `n`
edges to an `n`-valent sink is not the unit. -/
theorem of_theta_ne_one [Nontrivial R] (x₀ : X) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.theta n x₀)) ≠ 1 := by
  intro h
  have h' := vertexDegree_of R n (Quot.mk _ (GraphRep.theta n x₀))
  rw [h, map_one, vertexCount_theta] at h'
  simpa using congrArg Polynomial.natDegree h'

/-- Over a ring that is not zero, it is not the class of a loop either. -/
theorem of_theta_ne_of_loop [Nontrivial R] {x₀ : X} (p : Path x₀ x₀) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.theta n x₀)) ≠
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) := by
  intro h
  have h' := congrArg (vertexDegree R n) h
  erw [vertexDegree_of, vertexDegree_of, vertexCount_theta] at h'
  have h2 : vertexCount n (Quot.mk _ (GraphRep.loop (n := n) p)) = 0 :=
    Nat.card_of_isEmpty (α := Empty)
  erw [h2] at h'
  simpa using congrArg Polynomial.natDegree h'

/-- Its product with the class of a loop is the class of the graph made of both. -/
theorem of_theta_mul_of_loop {x₀ : X} (p : Path x₀ x₀) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.theta n x₀)) *
        GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) =
      GraphAlgebra.of X R n (Quot.mk _ ((GraphRep.theta n x₀).union (GraphRep.loop p))) :=
  (of_union R n _ _).symm

/-! ### Independence of the representatives -/

/-- The classes of homotopic loops are the same element of the graph algebra. -/
theorem of_loopRep_eq_of_homotopic {x₀ : X} {p q : Path x₀ x₀} (h : p.Homotopic q) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) =
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop q)) :=
  congrArg _ (GraphRep.loop_eq_of_homotopic h)

/-- The loop graph of the class of a loop `p` in the fundamental group is the graph made of the
single loop `p`. -/
theorem loopGraph_mk {x₀ : X} (p : Path x₀ x₀) :
    loopGraph n (FundamentalGroup.Concat.mk p) = Quot.mk _ (GraphRep.loop p) :=
  GraphRep.loop_eq_of_homotopic (Quotient.mk_out (s := Path.Homotopic.setoid x₀ x₀) p)

/-- The graphs `f ∪ g` and `g ∪ f` have the same class: the product of classes of graphs does not
depend on the order, already before the algebra is formed. -/
theorem of_union_comm (f g : GraphRep X n) :
    GraphAlgebra.of X R n (Quot.mk _ (f.union g)) = GraphAlgebra.of X R n (Quot.mk _ (g.union f)) :=
  congrArg _ (f.union_comm g)

/-! ### Linear independence -/

/-- The powers of the class of a loop are linearly independent over the ground ring: the classes
of the graphs made of `0, 1, 2, …` copies of a loop are part of a basis. -/
theorem linearIndependent_of_loopRep_pow {x₀ : X} (p : Path x₀ x₀) :
    LinearIndependent R fun k : ℕ ↦ GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ k := by
  refine LinearIndependent.of_comp (loopDegree R n).toLinearMap ?_
  have h : (loopDegree R n).toLinearMap ∘
      (fun k : ℕ ↦ GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ k) =
      fun k : ℕ ↦ Polynomial.monomial k (1 : R) := by
    funext k
    show loopDegree R n (GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ^ k) = _
    rw [map_pow]
    erw [loopDegree_of, loopCount_loopRep, pow_one]
    exact Polynomial.X_pow_eq_monomial k
  rw [h, ← Polynomial.coe_basisMonomials]
  exact (Polynomial.basisMonomials R).linearIndependent

/-! ### The maps matter: loops told apart by their curves -/

/-- The closed curve in `X` that a map `m` of a graph traces along the loop `l`. -/
def loopCurve {D : SikoraGraph} (m : C(D.Realization, X)) (l : D.L) : I → X :=
  fun t ↦ m (D.cellPoint (.inr l) t)

/-- A property of curves in `X` is an invariant of loops if two homotopic maps of a graph have it
or fail it together along every loop of the graph. -/
def IsLoopInvariant (Q : (I → X) → Prop) : Prop :=
  ∀ (D : SikoraGraph) (m m' : C(D.Realization, X)) (l : D.L), m.Homotopic m' →
    (Q (loopCurve m l) ↔ Q (loopCurve m' l))

/-- The number of loops of a graph in `X` whose curves have the property `Q`, an invariant of
loops. -/
def loopCountWith (Q : (I → X) → Prop) (hQ : IsLoopInvariant Q) : GraphIn X n → ℕ :=
  Quot.lift (fun f ↦ Nat.card {l : f.graph.L // Q (loopCurve f.map l)}) fun f g ⟨φ, H⟩ ↦
    Nat.card_congr (φ.L.subtypeEquiv fun l ↦
      (hQ f.graph (g.map.comp φ.realize) f.map l H).symm)

variable {n}

/-- A regluing of a pair of graphs in which no vertex is removed and no edges are joined has as
many loops with the property `Q` as the two graphs together: its loops are the loops of the two
graphs, with their maps. -/
theorem card_loopsWith_of_isRegluing (Q : (I → X) → Prop) {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    Nat.card {l : h.graph.L // Q (loopCurve h.map l)} =
      Nat.card {l : f.graph.L // Q (loopCurve f.map l)} +
        Nat.card {l : g.graph.L // Q (loopCurve g.map l)} := by
  obtain ⟨vert, strand, param, loop, -, h2, -, h4, -, -, -, h8, -, -, -, h12⟩ := H
  have hsurj : Function.Surjective loop := by
    intro l'
    rcases h4 (.inr l') 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · obtain ⟨a, ha, -⟩ := h8 e (Set.notMem_empty _)
      rw [ha] at he
      exact absurd he Sum.inl_ne_inr
    · exact ⟨l, (Sum.inr_injective hl).symm⟩
  have hf : (fun l : f.graph.L ↦ Q (loopCurve h.map (loop (.inl l)))) =
      fun l ↦ Q (loopCurve f.map l) :=
    funext fun l ↦ congrArg Q (funext fun t ↦ h12 (.inl l) t)
  have hg : (fun l : g.graph.L ↦ Q (loopCurve h.map (loop (.inr l)))) =
      fun l ↦ Q (loopCurve g.map l) :=
    funext fun l ↦ congrArg Q (funext fun t ↦ h12 (.inr l) t)
  rw [← Nat.card_sum, ← hf, ← hg]
  exact Nat.card_congr (((Equiv.ofBijective loop ⟨h2, hsurj⟩).subtypeEquiv
    (p := fun l ↦ Q (loopCurve h.map (loop l))) fun l ↦ Iff.rfl).symm.trans Equiv.subtypeSum)

variable (n)

/-- The homomorphism of algebras from the graph algebra to the polynomial ring that sends the
class of a graph with `k` loops of the property `Q` to `T ^ k`. -/
def loopDegreeWith (Q : (I → X) → Prop) (hQ : IsLoopInvariant Q) :
    GraphAlgebra X R n →ₐ[R] R[X] :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun c ↦
    (Polynomial.X : R[X]) ^ loopCountWith n Q hQ c, by
    rintro p q (⟨f, g, h, H, rfl, rfl⟩ | ⟨h, -, -, hL, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [← pow_add]
      exact congrArg _ (card_loopsWith_of_isRegluing Q H)
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      show (Polynomial.X : R[X]) ^ Nat.card {l : h.graph.L // Q (loopCurve h.map l)} = 1
      rw [Nat.card_of_isEmpty, pow_zero]⟩

theorem loopDegreeWith_of (Q : (I → X) → Prop) (hQ : IsLoopInvariant Q) (c : GraphIn X n) :
    loopDegreeWith R n Q hQ (GraphAlgebra.of X R n c) = Polynomial.X ^ loopCountWith n Q hQ c := by
  rw [loopDegreeWith, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

/-- The curve of the graph made of the single loop `p` is `p`. -/
theorem loopCurve_loopRep {x₀ : X} (p : Path x₀ x₀) (l : (GraphRep.loop (n := n) p).graph.L) :
    loopCurve (GraphRep.loop (n := n) p).map l = p :=
  rfl

/-- The graph made of a single loop whose curve has the property `Q` has one loop of that
property. -/
theorem loopCountWith_loopRep {Q : (I → X) → Prop} (hQ : IsLoopInvariant Q) {x₀ : X}
    (p : Path x₀ x₀) (hp : Q p) : loopCountWith n Q hQ (Quot.mk _ (GraphRep.loop p)) = 1 :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv (α := Unit) fun _ ↦ hp)).trans Nat.card_unique

/-- The graph made of a single loop whose curve fails the property `Q` has no loop of that
property. -/
theorem loopCountWith_loopRep_of_not {Q : (I → X) → Prop} (hQ : IsLoopInvariant Q) {x₀ : X}
    (p : Path x₀ x₀) (hp : ¬ Q p) : loopCountWith n Q hQ (Quot.mk _ (GraphRep.loop p)) = 0 :=
  haveI : IsEmpty {l : (GraphRep.loop (n := n) p).graph.L //
      Q (loopCurve (GraphRep.loop (n := n) p).map l)} := ⟨fun l ↦ hp l.2⟩
  Nat.card_of_isEmpty

/-- Over a ring that is not zero, two loops that an invariant of loops tells apart have different
classes in the graph algebra. -/
theorem of_loopRep_ne_of_isLoopInvariant [Nontrivial R] {Q : (I → X) → Prop}
    (hQ : IsLoopInvariant Q) {a b : X} (p : Path a a) (q : Path b b) (hp : Q p) (hq : ¬ Q q) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ≠
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop q)) := by
  intro h
  have h' := congrArg (loopDegreeWith R n Q hQ) h
  erw [loopDegreeWith_of, loopDegreeWith_of] at h'
  erw [loopCountWith_loopRep n hQ p hp, loopCountWith_loopRep_of_not n hQ q hq] at h'
  simpa using congrArg Polynomial.natDegree h'

/-! #### Loops in different path components -/

/-- Whether a curve begins in the path component of `a` is an invariant of loops. -/
theorem isLoopInvariant_joined (a : X) : IsLoopInvariant fun c : I → X ↦ Joined a (c 0) := by
  rintro D m m' l ⟨H⟩
  have hj : Joined (m (D.cellPoint (.inr l) 0)) (m' (D.cellPoint (.inr l) 0)) :=
    ⟨H.evalAt _⟩
  exact ⟨fun h ↦ h.trans hj, fun h ↦ h.trans hj.symm⟩

/-- Over a ring that is not zero, loops in two different path components of `X` have different
classes in the graph algebra: the class of a graph in `X` remembers its map to `X`. -/
theorem of_loopRep_ne_of_not_joined [Nontrivial R] {a b : X} (hab : ¬ Joined a b) (p : Path a a)
    (q : Path b b) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) ≠
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop q)) :=
  of_loopRep_ne_of_isLoopInvariant R n (isLoopInvariant_joined a) p q
    (by rw [p.source]) (by rwa [q.source])

/-- The two points of the discrete space of two points are not joined by a path. -/
theorem not_joined_false_true : ¬ Joined false true := by
  rintro ⟨γ⟩
  have h := PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace I)) γ.continuous
    (x := 0) (y := 1)
  rw [γ.source, γ.target] at h
  exact Bool.false_ne_true h

/-- In the space of two points, the constant loops at the two points have different classes in
the graph algebra over the integers. -/
theorem of_loopRep_false_ne_of_loopRep_true :
    GraphAlgebra.of Bool ℤ n (Quot.mk _ (GraphRep.loop (Path.refl false))) ≠
      GraphAlgebra.of Bool ℤ n (Quot.mk _ (GraphRep.loop (Path.refl true))) :=
  of_loopRep_ne_of_not_joined ℤ n not_joined_false_true _ _

/-! #### Loops that are not homotopic to a constant loop -/

/-- A curve in `X` is null-homotopic if it is a loop homotopic to the constant loop at its base
point, with the base point fixed. -/
def IsNullCurve (c : I → X) : Prop :=
  ∃ (x : X) (p : Path x x), ⇑p = c ∧ p.Homotopic (Path.refl x)

/-- The loop `p` is a null-homotopic curve exactly when it is homotopic to the constant loop. -/
theorem isNullCurve_coe_iff {x₀ : X} (p : Path x₀ x₀) :
    IsNullCurve p ↔ p.Homotopic (Path.refl x₀) := by
  refine ⟨?_, fun h ↦ ⟨x₀, p, rfl, h⟩⟩
  rintro ⟨x, p', hp', h⟩
  have hx : x = x₀ := by rw [← p'.source, ← p.source, hp']
  subst hx
  rwa [← Path.ext hp']

/-- The closed path in the realization of a graph that runs once along the loop `l`. -/
def loopPath (D : SikoraGraph) (l : D.L) :
    Path (D.cellPoint (.inr l) 0) (D.cellPoint (.inr l) 0) where
  toFun t := D.cellPoint (.inr l) t
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp (continuous_inr.comp
    (continuous_const.prodMk continuous_id)))
  source' := rfl
  target' := (Quot.sound (Glue.loop l)).symm

/-- Being null-homotopic is an invariant of loops: a homotopy of maps of a graph moves the base
point of the curve of a loop along a path, and conjugation by this path carries the one curve to
the other. -/
theorem isLoopInvariant_isNullCurve : IsLoopInvariant (IsNullCurve (X := X)) := by
  have key : ∀ (D : SikoraGraph) (m m' : C(D.Realization, X)) (l : D.L), m.Homotopic m' →
      IsNullCurve (loopCurve m l) → IsNullCurve (loopCurve m' l) := by
    rintro D m m' l ⟨F⟩ hm
    have hnull : ((loopPath D l).map m.continuous).Homotopic (Path.refl _) :=
      (isNullCurve_coe_iff ((loopPath D l).map m.continuous)).1 hm
    refine ⟨_, (loopPath D l).map m'.continuous, rfl, ?_⟩
    set P := (loopPath D l).map m.continuous
    set P' := (loopPath D l).map m'.continuous
    set τ := F.evalAt (D.cellPoint (.inr l) 0)
    have h1 : (P.trans τ).Homotopic (τ.trans P') := Path.Homotopic.map_trans_evalAt F _
    have h2 : (τ.trans P').Homotopic τ :=
      h1.symm.trans ((Path.Homotopic.hcomp hnull (Path.Homotopic.refl τ)).trans
        ⟨Path.Homotopy.reflTrans τ⟩)
    have h3 : P'.Homotopic ((τ.symm.trans τ).trans P') :=
      Path.Homotopic.trans (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans P'⟩)
        (Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans τ⟩ (Path.Homotopic.refl P'))
    have h4 : ((τ.symm.trans τ).trans P').Homotopic (τ.symm.trans (τ.trans P')) :=
      ⟨Path.Homotopy.transAssoc τ.symm τ P'⟩
    have h5 : (τ.symm.trans (τ.trans P')).Homotopic (Path.refl _) :=
      Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl τ.symm) h2)
        (Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans τ⟩)
    exact h3.trans (h4.trans h5)
  exact fun D m m' l H ↦ ⟨key D m m' l H, key D m' m l H.symm⟩

/-- Over a ring that is not zero, a loop that is not homotopic to the constant loop at its base
point does not have the class of that constant loop in the graph algebra. -/
theorem of_loopRep_ne_of_loopRep_refl [Nontrivial R] {x₀ : X} (p : Path x₀ x₀)
    (hp : ¬ p.Homotopic (Path.refl x₀)) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop (Path.refl x₀))) ≠
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) :=
  of_loopRep_ne_of_isLoopInvariant R n isLoopInvariant_isNullCurve _ _
    ((isNullCurve_coe_iff _).2 (Path.Homotopic.refl _)) fun h ↦ hp ((isNullCurve_coe_iff p).1 h)

/-- A path connected space in which the map of a loop matters: in the complement of the great
circle of the 3-sphere, at every base point there is a loop whose class in the graph algebra over
the integers is not the class of the constant loop. -/
theorem exists_of_loopRep_ne_of_loopRep_refl (x : Knot.SphereTube.greatCircle.complement) :
    ∃ p : Path x x,
      GraphAlgebra.of Knot.SphereTube.greatCircle.complement ℤ n
          (Quot.mk _ (GraphRep.loop (Path.refl x))) ≠
        GraphAlgebra.of Knot.SphereTube.greatCircle.complement ℤ n
          (Quot.mk _ (GraphRep.loop p)) := by
  obtain ⟨γ, hγ⟩ := (Knot.SphereTube.groupEquiv x).surjective (Multiplicative.ofAdd 1)
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ)
  refine ⟨p, of_loopRep_ne_of_loopRep_refl ℤ n p fun h ↦ ?_⟩
  have h1 : γ = 1 := by
    have : FundamentalGroup.toPath γ = Path.Homotopic.Quotient.mk (Path.refl x) := by
      rw [← hp]
      exact Quotient.sound h
    exact this
  rw [h1, map_one] at hγ
  exact absurd (Multiplicative.ofAdd.symm.congr_arg hγ) (by decide)

/-! ### The numbers of the ends matter: edges told apart by their numbers -/

/-- The number of edges of a graph in `X` whose numbers at the beginning and at the end stand in
the relation `Q`. -/
def edgeCountWith (Q : ℕ → ℕ → Prop) : GraphIn X n → ℕ :=
  Quot.lift (fun f ↦ Nat.card {e : f.graph.E //
    Q (f.graph.incidenceIndex (e, false)) (f.graph.incidenceIndex (e, true))}) fun f g ⟨φ, _⟩ ↦
      Nat.card_congr (φ.E.subtypeEquiv fun e ↦ by
        rw [φ.index_comm (e, false), φ.index_comm (e, true)])

variable {n}

/-- A regluing of a pair of graphs in which no vertex is removed and no edges are joined has as
many edges with numbers in the relation `Q` as the two graphs together: its edges are the edges
of the two graphs, with their numbers at both ends. -/
theorem edgeCountWith_of_isRegluing (Q : ℕ → ℕ → Prop) {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    edgeCountWith n Q (Quot.mk _ h) =
      edgeCountWith n Q (Quot.mk _ f) + edgeCountWith n Q (Quot.mk _ g) := by
  obtain ⟨vert, strand, param, loop, -, -, -, h4, -, h6, -, h8, h9, -⟩ := H
  choose a ha using fun e ↦ h8 e (Set.notMem_empty _)
  have hinj : Function.Injective a := fun e e' hee ↦
    eq_of_eqvGen_false (h6 e e' (by rw [(ha e).1, (ha e').1, hee]))
  have hsurj : Function.Surjective a := by
    intro b
    rcases h4 (.inl b) 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · exact ⟨e, Sum.inl_injective (by rw [← (ha e).1, he])⟩
    · exact absurd hl Sum.inl_ne_inr
  have htrue : ∀ e, h.graph.incidenceIndex (a e, true) =
      (f.graph.sum g.graph).incidenceIndex (e, true) := by
    intro e
    obtain ⟨a', ha', -, -, hidx⟩ := h9 e (Set.notMem_empty _)
    rw [Sum.inl_injective ((ha e).1.symm.trans ha')]
    exact hidx
  show Nat.card {e : h.graph.E //
      Q (h.graph.incidenceIndex (e, false)) (h.graph.incidenceIndex (e, true))} =
    Nat.card {e : f.graph.E //
        Q (f.graph.incidenceIndex (e, false)) (f.graph.incidenceIndex (e, true))} +
      Nat.card {e : g.graph.E //
        Q (g.graph.incidenceIndex (e, false)) (g.graph.incidenceIndex (e, true))}
  rw [← Nat.card_sum]
  exact Nat.card_congr (((Equiv.ofBijective a ⟨hinj, hsurj⟩).subtypeEquiv
    (p := fun e ↦ Q (h.graph.incidenceIndex (a e, false)) (h.graph.incidenceIndex (a e, true)))
      fun e ↦ Iff.rfl).symm.trans
    ((Equiv.subtypeEquivRight fun e ↦ by rw [(ha e).2.2.2, htrue e]).trans Equiv.subtypeSum))

variable (n)

/-- The homomorphism of algebras from the graph algebra to the polynomial ring that sends the
class of a graph with `k` edges whose numbers stand in the relation `Q` to `T ^ k`. -/
def edgeDegreeWith (Q : ℕ → ℕ → Prop) : GraphAlgebra X R n →ₐ[R] R[X] :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun c ↦
    (Polynomial.X : R[X]) ^ edgeCountWith n Q c, by
    rintro p q (⟨f, g, h, H, rfl, rfl⟩ | ⟨h, -, hE, -, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [← pow_add]
      exact congrArg _ (edgeCountWith_of_isRegluing Q H)
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      show (Polynomial.X : R[X]) ^ Nat.card {e : h.graph.E //
        Q (h.graph.incidenceIndex (e, false)) (h.graph.incidenceIndex (e, true))} = 1
      rw [Nat.card_of_isEmpty, pow_zero]⟩

theorem edgeDegreeWith_of (Q : ℕ → ℕ → Prop) (c : GraphIn X n) :
    edgeDegreeWith R n Q (GraphAlgebra.of X R n c) = Polynomial.X ^ edgeCountWith n Q c := by
  rw [edgeDegreeWith, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

variable {n}

/-- In the graph with `n` edges from a source to a sink, numbered at the sink by the permutation
`τ`, exactly one edge has the number `k + 1` at its beginning and the number `τ k + 1` at its
end. -/
theorem edgeCountWith_thetaPerm (x₀ : X) (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    edgeCountWith n (fun a b ↦ a = k + 1 ∧ b = τ k + 1)
      (Quot.mk _ (GraphRep.thetaPerm τ x₀)) = 1 := by
  have : Nonempty {e : Fin n // (e : ℕ) + 1 = k + 1 ∧ (τ e : ℕ) + 1 = τ k + 1} :=
    ⟨⟨k, rfl, rfl⟩⟩
  have : Subsingleton {e : Fin n // (e : ℕ) + 1 = k + 1 ∧ (τ e : ℕ) + 1 = τ k + 1} :=
    ⟨fun a b ↦ Subtype.ext (Fin.ext (by have := a.2.1; have := b.2.1; omega))⟩
  exact Nat.card_unique (α := {e : Fin n // (e : ℕ) + 1 = k + 1 ∧ (τ e : ℕ) + 1 = τ k + 1})

/-- If another permutation `τ'` takes a different value at `k`, then in the graph numbered by
`τ'` no edge has these numbers. -/
theorem edgeCountWith_thetaPerm_of_ne (x₀ : X) {τ τ' : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : τ' k ≠ τ k) :
    edgeCountWith n (fun a b ↦ a = k + 1 ∧ b = τ k + 1)
      (Quot.mk _ (GraphRep.thetaPerm τ' x₀)) = 0 := by
  have : IsEmpty {e : Fin n // (e : ℕ) + 1 = k + 1 ∧ (τ' e : ℕ) + 1 = τ k + 1} :=
    ⟨fun a ↦ hk (by
      have h1 : a.1 = k := Fin.ext (Nat.add_right_cancel a.2.1)
      have h2 := a.2.2
      rw [h1] at h2
      exact Fin.ext (Nat.add_right_cancel h2))⟩
  exact Nat.card_of_isEmpty (α := {e : Fin n // (e : ℕ) + 1 = k + 1 ∧ (τ' e : ℕ) + 1 = τ k + 1})

/-- Over a ring that is not zero, the graphs with `n` edges from a source to a sink that differ
in the numbers of the edges at the sink have different classes in the graph algebra: the class
of a graph in `X` remembers the numbers of the ends of its edges. -/
theorem of_thetaPerm_injective [Nontrivial R] (x₀ : X) :
    Function.Injective fun τ : Equiv.Perm (Fin n) ↦
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.thetaPerm τ x₀)) := by
  intro τ τ' h
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, τ' k ≠ τ k := by
    by_contra hall
    exact hne (Equiv.ext fun k ↦ (not_not.1 fun hk ↦ hall ⟨k, hk⟩).symm)
  have h' := congrArg (edgeDegreeWith R n fun a b ↦ a = k + 1 ∧ b = τ k + 1) h
  erw [edgeDegreeWith_of, edgeDegreeWith_of] at h'
  erw [edgeCountWith_thetaPerm x₀ τ k, edgeCountWith_thetaPerm_of_ne x₀ hk] at h'
  simpa using congrArg Polynomial.natDegree h'

/-- Over a ring that is not zero, a renumbering of the edges at the sink changes the class of the
graph with `n` edges from a source to a sink whose edges have the same number at both ends. -/
theorem of_theta_ne_of_thetaPerm [Nontrivial R] (x₀ : X) {τ : Equiv.Perm (Fin n)} (hτ : τ ≠ 1) :
    GraphAlgebra.of X R n (Quot.mk _ (GraphRep.theta n x₀)) ≠
      GraphAlgebra.of X R n (Quot.mk _ (GraphRep.thetaPerm τ x₀)) := by
  rw [← GraphRep.thetaPerm_one]
  exact fun h ↦ hτ (of_thetaPerm_injective R x₀ h).symm

/-- The graph numbered by `τ'` is not a regluing of the graph numbered by another permutation `τ`
and the empty graph: a regluing keeps the numbers of the ends. -/
theorem not_isRegluing_thetaPerm (x₀ : X) {τ τ' : Equiv.Perm (Fin n)} (hne : τ ≠ τ') :
    ¬ ((ofMap (GraphRep.thetaPerm τ x₀).graph (GraphRep.thetaPerm τ x₀).map).union
        (ofMap (GraphRep.empty (X := X) (n := n)).graph
          (GraphRep.empty (X := X) (n := n)).map)).IsRegluing ∅ (fun _ _ ↦ False)
      (GraphRep.thetaPerm τ' x₀).graph (GraphRep.thetaPerm τ' x₀).map := by
  intro H
  obtain ⟨k, hk⟩ : ∃ k, τ' k ≠ τ k := by
    by_contra hall
    exact hne (Equiv.ext fun k ↦ (not_not.1 fun hk ↦ hall ⟨k, hk⟩).symm)
  have h := edgeCountWith_of_isRegluing (fun a b ↦ a = k + 1 ∧ b = τ k + 1) H
  have h0 : edgeCountWith n (fun a b ↦ a = (k : ℕ) + 1 ∧ b = (τ k : ℕ) + 1)
      (Quot.mk _ (GraphRep.empty (X := X) (n := n))) = 0 :=
    Nat.card_of_isEmpty (α := {e : Empty // _})
  rw [edgeCountWith_thetaPerm x₀ τ k, edgeCountWith_thetaPerm_of_ne x₀ hk, h0] at h
  exact absurd h (by omega)

/-! ### The graphs in `X` form a basis -/

section Basis

/-- The map of the disjoint sum `f ∪ g` restricts on every cell to the cell map of the pair. -/
theorem union_map_mk (f g : GraphRep X n) (c : (f.graph.sum g.graph).Cells) :
    (f.union g).map (Quot.mk _ c) = ((ofMap f.graph f.map).union (ofMap g.graph g.map)).2 c := by
  rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩ <;> rfl

/-- The point of the unit interval between `t` and `p` at the time `s`. -/
def mix (s t p : I) : I := Set.projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * t + s * p)

theorem mix_zero (t p : I) : mix 0 t p = t := by
  rw [mix, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, Set.projIcc_val]

theorem mix_one (t p : I) : mix 1 t p = p := by
  rw [mix, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, Set.projIcc_val]

theorem mix_self (s t : I) : mix s t t = t := by
  rw [mix, ← add_mul, sub_add_cancel, one_mul, Set.projIcc_val]

theorem continuous_mix : Continuous fun x : I × I × I ↦ mix x.1 x.2.1 x.2.2 := by
  unfold mix
  fun_prop

/-- A regluing of a cell map in which no vertex is removed and no edges are joined is the graph of
the cell map: if the cell map `c` of a graph `G` comes from a map `mG : G → X`, then a regluing
`m : D → X` is carried to `mG` by an isomorphism of `G` with `D`, up to homotopy. -/
theorem exists_iso_of_isRegluing {G D : SikoraGraph} (c : G.Cells → X) (mG : C(G.Realization, X))
    (hc : ∀ x, mG (Quot.mk _ x) = c x) (m : C(D.Realization, X))
    (H : CellMap.IsRegluing (⟨G, c⟩ : CellMap X) ∅ (fun _ _ ↦ False) D m) :
    ∃ φ : Iso G D, (m.comp φ.realize).Homotopic mG := by
  obtain ⟨vert, strand, param, loop, h1, h2, -, h4, -, h6, -, h8, h9, h10, h11, h12⟩ := H
  dsimp only at vert strand param loop h1 h2 h4 h6 h8 h9 h10 h11 h12
  choose a ha using fun e ↦ h8 e (Set.notMem_empty _)
  have hinj : Function.Injective a := fun e e' hee ↦
    eq_of_eqvGen_false (h6 e e' (by rw [(ha e).1, (ha e').1, hee]))
  have hsurj : Function.Surjective a := by
    intro b
    rcases h4 (.inl b) 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · exact ⟨e, Sum.inl_injective (by rw [← (ha e).1, he])⟩
    · exact absurd hl Sum.inl_ne_inr
  have hlsurj : Function.Surjective loop := by
    intro l'
    rcases h4 (.inr l') 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · rw [(ha e).1] at he
      exact absurd he Sum.inl_ne_inr
    · exact ⟨l, (Sum.inr_injective hl).symm⟩
  have h9' : ∀ e, param e 1 = 1 ∧ (vert (D.tgt (a e))).1 = G.tgt e ∧
      D.incidenceIndex (a e, true) = G.incidenceIndex (e, true) := by
    intro e
    obtain ⟨a', ha', hp, hv, hidx⟩ := h9 e (Set.notMem_empty _)
    rw [Sum.inl_injective ((ha e).1.symm.trans ha')]
    exact ⟨hp, hv, hidx⟩
  let V : G.V ≃ D.V := (vert.trans (Equiv.subtypeUnivEquiv fun u ↦ Set.notMem_empty u)).symm
  have hV : ∀ w, V (vert w).1 = w := fun w ↦ vert.symm_apply_apply w
  have hV' : ∀ v, (vert (V v)).1 = v := fun v ↦
    congrArg Subtype.val (vert.apply_symm_apply ⟨v, Set.notMem_empty v⟩)
  let φ : Iso G D :=
    { V := V
      E := Equiv.ofBijective a ⟨hinj, hsurj⟩
      L := Equiv.ofBijective loop ⟨h2, hlsurj⟩
      src_comm := fun e ↦ by
        show D.src (a e) = V (G.src e)
        rw [← (ha e).2.2.1, hV]
      tgt_comm := fun e ↦ by
        show D.tgt (a e) = V (G.tgt e)
        rw [← (h9' e).2.1, hV]
      index_comm := fun x ↦ by
        rcases x with ⟨e, b⟩
        cases b
        · exact (ha e).2.2.2
        · exact (h9' e).2.2 }
  refine ⟨φ, ?_⟩
  -- the straight-line homotopy of the parameters of the edges
  have hcell : ∀ b : D.E ⊕ D.L, Continuous fun t : I ↦ D.cellPoint b t := by
    rintro (b | b)
    · exact continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id)))
    · exact continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id)))
  let edgeHom : G.E → C(I × I, X) := fun e ↦
    ⟨fun x ↦ m (D.cellPoint (.inl (a e)) (mix x.2 x.1 (param e x.1))),
      m.continuous.comp ((hcell (.inl (a e))).comp (continuous_mix.comp
        (continuous_snd.prodMk (continuous_fst.prodMk ((h1 e).2.comp continuous_fst)))))⟩
  let F : G.Cells → C(I, X) :=
    Sum.elim (fun v ↦ ContinuousMap.const I (mG (Quot.mk _ (.inl v))))
      (Sum.elim (fun x ↦ (edgeHom x.1).curry x.2)
        fun x ↦ ContinuousMap.const I (m (D.cellPoint (.inr (loop x.1)) x.2)))
  have hF : Continuous F := by
    refine continuous_of_discreteTopology.sumElim (Continuous.sumElim ?_ ?_)
    · exact continuous_prod_of_discrete_left.2 fun e ↦ (edgeHom e).curry.continuous
    · exact continuous_prod_of_discrete_left.2 fun l ↦ ContinuousMap.continuous_const'.comp
        (m.continuous.comp (hcell (.inr (loop l))))
  let K : C(G.Realization, C(I, X)) :=
    liftCells (D := G) ⟨F, hF⟩ <| by
      intro x y hxy
      cases hxy with
      | src e =>
        refine ContinuousMap.ext fun s ↦ ?_
        show m (D.cellPoint (.inl (a e)) (mix s 0 (param e 0))) = mG (Quot.mk _ (.inl (G.src e)))
        rw [(ha e).2.1, mix_self, hc, ← (ha e).2.2.1, ← h10]
        exact congrArg m (Quot.sound (Glue.src (a e)))
      | tgt e =>
        refine ContinuousMap.ext fun s ↦ ?_
        show m (D.cellPoint (.inl (a e)) (mix s 1 (param e 1))) = mG (Quot.mk _ (.inl (G.tgt e)))
        rw [(h9' e).1, mix_self, hc, ← (h9' e).2.1, ← h10]
        exact congrArg m (Quot.sound (Glue.tgt (a e)))
      | loop l =>
        exact congrArg (fun y ↦ ContinuousMap.const I (m y)) (Quot.sound (Glue.loop (loop l)))
  refine homotopic_of_curried K _ _ ?_ ?_
  · intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with v | ⟨e, t⟩ | ⟨l, t⟩
      · show mG (Quot.mk _ (.inl v)) = m (D.vertex (V v))
        rw [hc, h10, hV']
      · show m (D.cellPoint (.inl (a e)) (mix 0 t (param e t))) = m (D.cellPoint (.inl (a e)) t)
        rw [mix_zero]
      · rfl
  · intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with v | ⟨e, t⟩ | ⟨l, t⟩
      · rfl
      · show m (D.cellPoint (.inl (a e)) (mix 1 t (param e t))) =
          mG (Quot.mk _ (.inr (.inl (e, t))))
        rw [mix_one, hc, ← h11, (ha e).1]
      · show m (D.cellPoint (.inr (loop l)) t) = mG (Quot.mk _ (.inr (.inr (l, t))))
        rw [hc, ← h12]

/-- A regluing of a pair of graphs in which no vertex is removed and no edges are joined is the
disjoint sum of the two graphs, as a graph in `X`: the relations of the graph algebra identify
the class of no graph but `f ∪ g` with the product of the classes of `f` and `g`. -/
theorem mk_eq_union_of_isRegluing {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    (Quot.mk _ h : GraphIn X n) = Quot.mk _ (f.union g) :=
  (Quot.sound (exists_iso_of_isRegluing _ (f.union g).map (union_map_mk f g) h.map H)).symm

/-- A graph in `X` without vertices, edges and loops is the empty graph in `X`. -/
theorem mk_eq_empty_of_isEmpty (h : GraphRep X n) (hV : IsEmpty h.graph.V)
    (hE : IsEmpty h.graph.E) (hL : IsEmpty h.graph.L) :
    (Quot.mk _ h : GraphIn X n) = Quot.mk _ GraphRep.empty := by
  let φ : Iso h.graph SikoraGraph.empty :=
    ⟨Equiv.equivOfIsEmpty h.graph.V Empty, Equiv.equivOfIsEmpty h.graph.E Empty,
      Equiv.equivOfIsEmpty h.graph.L Empty, fun e ↦ isEmptyElim e, fun e ↦ isEmptyElim e,
      fun x ↦ isEmptyElim x.1⟩
  refine Quot.sound ⟨φ, ?_⟩
  have e : (GraphRep.empty (X := X) (n := n)).map.comp φ.realize = h.map := by
    ext x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact isEmptyElim v
      · exact isEmptyElim e
      · exact isEmptyElim l
  exact ⟨(ContinuousMap.Homotopy.refl _).cast e.symm rfl⟩

attribute [local instance] GraphIn.commMonoid

variable (n)

/-- The homomorphism from the graph algebra to the monoid algebra of the graphs in `X` under the
disjoint sum that sends the class of a graph to the graph. -/
def toMonoidAlgebra : GraphAlgebra X R n →ₐ[R] MonoidAlgebra R (GraphIn X n) :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun c ↦ MonoidAlgebra.of R (GraphIn X n) c, by
    rintro p q (⟨f, g, h, H, rfl, rfl⟩ | ⟨h, hV, hE, hL, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [mk_eq_union_of_isRegluing H]
      exact (MonoidAlgebra.of R (GraphIn X n)).map_mul (Quot.mk _ f) (Quot.mk _ g)
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      rw [mk_eq_empty_of_isEmpty h hV hE hL]
      exact (MonoidAlgebra.of R (GraphIn X n)).map_one⟩

theorem toMonoidAlgebra_of (c : GraphIn X n) :
    toMonoidAlgebra R n (GraphAlgebra.of X R n c) = MonoidAlgebra.of R (GraphIn X n) c := by
  rw [toMonoidAlgebra, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

/-- The class of a graph in the graph algebra, as a homomorphism from the monoid of the graphs in
`X` under the disjoint sum. -/
def ofHom : GraphIn X n →* GraphAlgebra X R n where
  toFun := GraphAlgebra.of X R n
  map_one' := of_emptyRep R n
  map_mul' a b := by
    induction a using Quot.ind with
    | mk f =>
      induction b using Quot.ind with
      | mk g => exact of_union R n f g

/-- The graph algebra is the monoid algebra of the graphs in `X` under the disjoint sum: the
isomorphism of algebras that sends the class of a graph to the graph. -/
def equivMonoidAlgebra : GraphAlgebra X R n ≃ₐ[R] MonoidAlgebra R (GraphIn X n) :=
  AlgEquiv.ofAlgHom (toMonoidAlgebra R n)
    (MonoidAlgebra.lift R (GraphAlgebra X R n) (GraphIn X n) (ofHom R n))
    ((MonoidAlgebra.lift R _ (GraphIn X n)).symm.injective <| MonoidHom.ext fun c ↦ by
      change toMonoidAlgebra R n (MonoidAlgebra.lift R (GraphAlgebra X R n) (GraphIn X n)
        (ofHom R n) (MonoidAlgebra.of R (GraphIn X n) c)) = MonoidAlgebra.of R (GraphIn X n) c
      rw [MonoidAlgebra.lift_of]
      exact toMonoidAlgebra_of R n c)
    (RingQuot.ringQuot_ext' _ _ _ <| MvPolynomial.algHom_ext fun c ↦ by
      change MonoidAlgebra.lift R (GraphAlgebra X R n) (GraphIn X n) (ofHom R n)
        (toMonoidAlgebra R n (GraphAlgebra.of X R n c)) = GraphAlgebra.of X R n c
      rw [toMonoidAlgebra_of, MonoidAlgebra.lift_of]
      rfl)

theorem equivMonoidAlgebra_of (c : GraphIn X n) :
    equivMonoidAlgebra R n (GraphAlgebra.of X R n c) = MonoidAlgebra.of R (GraphIn X n) c :=
  toMonoidAlgebra_of R n c

/-- The classes of the graphs in `X` form a basis of the graph algebra over the ground ring: the
algebra `RG_n(X)` is the free module on the set of graphs in `X`. -/
theorem exists_basis_of :
    ∃ b : Module.Basis (GraphIn X n) R (GraphAlgebra X R n),
      ∀ c, b c = GraphAlgebra.of X R n c := by
  refine ⟨(MonoidAlgebra.basis (GraphIn X n) R).map (equivMonoidAlgebra R n).symm.toLinearEquiv,
    fun c ↦ ?_⟩
  rw [Module.Basis.map_apply, MonoidAlgebra.basis_apply]
  apply (equivMonoidAlgebra R n).injective
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply, equivMonoidAlgebra_of]
  rfl

/-- The classes of the graphs in `X` are linearly independent over the ground ring. -/
theorem linearIndependent_of : LinearIndependent R (GraphAlgebra.of X R n) := by
  obtain ⟨b, hb⟩ := exists_basis_of (X := X) R n
  have h : ⇑b = GraphAlgebra.of X R n := funext hb
  rw [← h]
  exact b.linearIndependent

/-- The classes of the graphs in `X` span the graph algebra over the ground ring. -/
theorem span_range_of : Submodule.span R (Set.range (GraphAlgebra.of X R n)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis_of (X := X) R n
  have h : ⇑b = GraphAlgebra.of X R n := funext hb
  rw [← h]
  exact b.span_eq

/-- Over a ring that is not zero, different graphs in `X` have different classes in the graph
algebra. -/
theorem of_injective [Nontrivial R] : Function.Injective (GraphAlgebra.of X R n) :=
  (linearIndependent_of R n).injective

/-! #### The vertices of the ends matter -/

/-- A regluing keeps the vertices at which the edges end: take a pair of parallel edges beside a
single edge.  The graph in which the second parallel edge ends at the sink of the single edge is
not a regluing of it in which no vertex is removed and no edges are joined. -/
theorem not_isRegluing_fork_tgt (x₀ : X) :
    ¬ (ofMap (fork false false) (forkMap false false x₀)).IsRegluing ∅ (fun _ _ ↦ False)
      (fork false true) (forkMap false true x₀) := fun H ↦
  let ⟨φ, _⟩ := exists_iso_of_isRegluing _ (forkMap false false x₀) (fun _ ↦ rfl) _ H
  isEmpty_iso_fork_tgt.false φ

/-- A regluing keeps the vertices at which the edges begin: the graph in which the second
parallel edge begins at the source of the single edge is not a regluing either. -/
theorem not_isRegluing_fork_src (x₀ : X) :
    ¬ (ofMap (fork false false) (forkMap false false x₀)).IsRegluing ∅ (fun _ _ ↦ False)
      (fork true false) (forkMap true false x₀) := fun H ↦
  let ⟨φ, _⟩ := exists_iso_of_isRegluing _ (forkMap false false x₀) (fun _ ↦ rfl) _ H
  isEmpty_iso_fork_src.false φ

end Basis

end Skein.GraphAlgebraSanity

/-!
# Tests for the families of skein related graphs

`Skein.SkeinFamily X n` is a family of skein related graphs in `X` and `Skein.RelSkeinFamily X x₀ n`
a family of skein related relative graphs in `X × [0, 1]`: a base graph with an `n`-valent source
`w` and an `n`-valent sink `v` at one point, and for every permutation `τ` the graph in which `w`
and `v` are replaced by a coupon labelled `τ`.

* The source's example, `n = 2`: the graph with two vertices and two edges along two loops `p 0`,
  `p 1` at a point.  The coupon labelled by the identity gives the two loops, the coupon labelled
  by the transposition the single loop `p 0 · p 1`; the identity does not give a single loop and
  the transposition does not give two loops.
* The planar theta graph `Θ₂ ⊂ ℝ²`, with the two arcs `t ↦ (t, ± t (1 - t))` from `(0, 0)` to
  `(1, 0)`: its cells are these two points and arcs, and it is not the base of a family, because
  its source and its sink lie at different points.
* The relative example: the same graph beside the vertical edge `{x₀} × [0, 1]`, and more generally
  every family in `X × [0, 1]` beside a relative graph.
* A family for every `n`: two graphs with `n` edges from a source to a sink at a point, joined
  through the coupons.  The member labelled `τ` is the graph with `n` edges from a source to a
  sink numbered at the sink by `τ`, and the `n!` members have different classes in the algebra of
  graphs.  Beside the vertical edge it is a family in the relative setting for every `n ≠ 1`.
* Properties: every member of a family has two vertices fewer than the base; in the skein
  algebras the example reads `[base] = [p 0] [p 1] - [p 0 · p 1]`.
* The convention of the coupon: in every family the coupon labelled `τ` continues the edge `i`
  arriving at the sink by the edge `τ i` leaving the source, and the signed sum of the members is
  the same for the labels `τ` and `τ⁻¹`.
* Values: the evaluation at the trivial representation takes the values `4` and `2` at the two
  members of the relative example and `2 = 4 - 2` at its base, so the three classes are not zero
  and the relation needs the sign of the permutation.
-/

namespace Skein.SkeinFamilySanity

universe u v

open SikoraGraph CellMap unitInterval Skein.RelGraphSanity

variable {X : Type u} [TopologicalSpace X]

/-- A permutation of two letters is the identity or the transposition. -/
theorem perm_fin_two (τ : Equiv.Perm (Fin 2)) : τ = 1 ∨ τ = Equiv.swap 0 1 := by
  revert τ
  decide

theorem swap_ne_one : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide

/-- The coupon labelled by the identity joins the end of each edge of the graph with two
vertices and two edges to the beginning of the same edge. -/
theorem couponJoins_theta_one {x₁ : X} (p : Fin 2 → Path x₁ x₁) (e e' : Fin 2) :
    (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2 1 false true
      e e' ↔ e' = e := by
  constructor
  · rintro ⟨-, -, i, h1, h2⟩
    have h1' : (e : ℕ) + 1 = i + 1 := h1
    have h2' : (e' : ℕ) + 1 = i + 1 := h2
    exact Fin.ext (by omega)
  · intro h
    rw [h]
    exact ⟨rfl, rfl, e, rfl, rfl⟩

/-- The coupon labelled by the transposition joins the end of each edge of the graph with two
vertices and two edges to the beginning of the other edge. -/
theorem couponJoins_theta_swap {x₁ : X} (p : Fin 2 → Path x₁ x₁) (e e' : Fin 2) :
    (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2
      (Equiv.swap 0 1) false true e e' ↔ e' = Equiv.swap 0 1 e := by
  constructor
  · rintro ⟨-, -, i, h1, h2⟩
    have h1' : (e : ℕ) + 1 = i + 1 := h1
    have h2' : (e' : ℕ) + 1 = (Equiv.swap (0 : Fin 2) 1 i : ℕ) + 1 := h2
    have hi : e = i := Fin.ext (by omega)
    rw [hi]
    exact Fin.ext (by omega)
  · intro h
    rw [h]
    exact ⟨rfl, rfl, e, rfl, rfl⟩

theorem isEmpty_compl_pair : IsEmpty {u : Bool // u ∉ ({false, true} : Set Bool)} :=
  ⟨fun u ↦ u.2 (by rcases u with ⟨_ | _, _⟩ <;> simp)⟩

/-- The loop on which an edge of the graph with two vertices and two edges lies when each edge
is closed up on its own. -/
def twoLoopStrand : Fin 2 → (Empty ⊕ Empty) ⊕ (Unit ⊕ Unit) :=
  ![Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())]

theorem twoLoopStrand_injective : Function.Injective twoLoopStrand := by decide

/-- **The coupon labelled by the identity.**  Removing the two vertices of the graph with two
edges along the loops `p 0` and `p 1` and joining the end of each edge to its own beginning
gives the two loops `p 0` and `p 1`. -/
theorem isRegluing_theta_one {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).IsRegluing {false, true}
      ((ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2 1 false
        true)
      ((GraphRep.loop (n := 2) (p 0)).union (GraphRep.loop (p 1))).graph
      ((GraphRep.loop (n := 2) (p 0)).union (GraphRep.loop (p 1))).map := by
  have := isEmpty_compl_pair
  refine ⟨(Equiv.equivOfIsEmpty (Empty ⊕ Empty) {u : Bool // u ∉ ({false, true} : Set Bool)} :),
    twoLoopStrand, fun _ ↦ id,
    fun l : Empty ↦ l.elim, fun _ ↦ ⟨strictMono_id, continuous_id⟩, fun l ↦ l.elim,
    fun _ l ↦ l.elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the two loops are covered
    rintro ((a | a) | (a | a)) s
    · exact a.elim
    · exact a.elim
    · exact Or.inl ⟨(0 : Fin 2), s, rfl, rfl⟩
    · exact Or.inl ⟨(1 : Fin 2), s, rfl, rfl⟩
  · intro (e : Fin 2) (e' : Fin 2) t t' he ht _ _
    exact ⟨twoLoopStrand_injective he, ht⟩
  · intro (e : Fin 2) (e' : Fin 2) he
    rw [twoLoopStrand_injective he]
    exact Relation.EqvGen.refl _
  · intro (e : Fin 2) (e' : Fin 2) hJ
    rw [(couponJoins_theta_one p e e').1 hJ]
    refine ⟨rfl, Or.inr ⟨?_, rfl, rfl⟩⟩
    fin_cases e <;> rfl
  · intro e he
    exact absurd (Or.inl rfl) he
  · intro e he
    exact absurd (Or.inr rfl) he
  · rintro (w | w) <;> exact w.elim
  · intro (e : Fin 2) t
    fin_cases e <;> rfl
  · intro l
    exact l.elim

/-- The segments of the loop `p 0 · p 1` on which the two edges lie. -/
def oneLoopParam : Fin 2 → I → I := ![lowerHalf, upperHalf]

/-- **The coupon labelled by the transposition.**  Removing the two vertices of the graph with
two edges along the loops `p 0` and `p 1` and joining the end of each edge to the beginning of the
other gives the single loop that runs along `p 0` and then along `p 1`. -/
theorem isRegluing_theta_swap {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).IsRegluing {false, true}
      ((ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2
        (Equiv.swap 0 1) false true)
      (GraphRep.loop (n := 2) ((p 0).trans (p 1))).graph
      (GraphRep.loop (n := 2) ((p 0).trans (p 1))).map := by
  have hJ : (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2
      (Equiv.swap 0 1) false true (0 : Fin 2) (1 : Fin 2) :=
    (couponJoins_theta_swap p 0 1).2 (by decide)
  have := isEmpty_compl_pair
  refine ⟨(Equiv.equivOfIsEmpty Empty {u : Bool // u ∉ ({false, true} : Set Bool)} :),
    fun _ : Fin 2 ↦ (Sum.inr () : Empty ⊕ Unit), oneLoopParam,
    fun l : Empty ↦ l.elim, ?_, fun l ↦ l.elim, fun _ l ↦ l.elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the parameters are strictly increasing and continuous
    intro (e : Fin 2)
    fin_cases e
    · exact ⟨strictMono_lowerHalf, continuous_lowerHalf⟩
    · exact ⟨strictMono_upperHalf, continuous_upperHalf⟩
  · -- the two halves cover the loop
    rintro (a | a) s
    · exact a.elim
    · left
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · refine ⟨(0 : Fin 2), ⟨2 * s, by constructor <;> linarith [s.2.1]⟩, rfl, Subtype.ext ?_⟩
        change (lowerHalf _ : ℝ) = s
        rw [coe_lowerHalf]
        change 2 * (s : ℝ) / 2 = s
        ring
      · refine ⟨(1 : Fin 2), ⟨2 * s - 1, by constructor <;> linarith [s.2.2]⟩, rfl,
          Subtype.ext ?_⟩
        change (upperHalf _ : ℝ) = s
        rw [coe_upperHalf]
        change (2 * (s : ℝ) - 1) / 2 + 1 / 2 = s
        ring
  · -- the two halves meet only at their ends
    intro (e : Fin 2) (e' : Fin 2) t t' _ h h0 h1
    fin_cases e <;> fin_cases e'
    · have h' : (lowerHalf t : ℝ) = lowerHalf t' := congrArg Subtype.val h
      rw [coe_lowerHalf, coe_lowerHalf] at h'
      exact ⟨rfl, Subtype.ext (by linarith)⟩
    · have h' : (lowerHalf t : ℝ) = upperHalf t' := congrArg Subtype.val h
      rw [coe_lowerHalf, coe_upperHalf] at h'
      exact absurd (Subtype.coe_lt_coe.2 h1) (by
        change ¬ (t : ℝ) < 1
        linarith [t'.2.1])
    · have h' : (upperHalf t : ℝ) = lowerHalf t' := congrArg Subtype.val h
      rw [coe_upperHalf, coe_lowerHalf] at h'
      exact absurd (Subtype.coe_lt_coe.2 h0) (by
        change ¬ (0 : ℝ) < t
        linarith [t'.2.2])
    · have h' : (upperHalf t : ℝ) = upperHalf t' := congrArg Subtype.val h
      rw [coe_upperHalf, coe_upperHalf] at h'
      exact ⟨rfl, Subtype.ext (by linarith)⟩
  · -- the two edges are joined
    intro (e : Fin 2) (e' : Fin 2) _
    fin_cases e <;> fin_cases e'
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hJ
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hJ)
    · exact Relation.EqvGen.refl _
  · -- at the joints the parameters agree
    intro (e : Fin 2) (e' : Fin 2) hJ'
    have he' := (couponJoins_theta_swap p e e').1 hJ'
    rw [he']
    refine ⟨rfl, ?_⟩
    fin_cases e
    · refine Or.inl (Subtype.ext ?_)
      change (lowerHalf 1 : ℝ) = upperHalf 0
      rw [coe_lowerHalf, coe_upperHalf]
      norm_num
    · refine Or.inr ⟨rfl, Subtype.ext ?_, Subtype.ext ?_⟩
      · change (upperHalf 1 : ℝ) = (1 : I)
        rw [coe_upperHalf]
        norm_num
      · change (lowerHalf 0 : ℝ) = (0 : I)
        rw [coe_lowerHalf]
        norm_num
  · intro e he
    exact absurd (Or.inl rfl) he
  · intro e he
    exact absurd (Or.inr rfl) he
  · intro w
    exact w.elim
  · intro (e : Fin 2) t
    fin_cases e
    · exact trans_lowerHalf (p 0) (p 1) t
    · exact trans_upperHalf (p 0) (p 1) t
  · intro l
    exact l.elim

/-! ### The family of the source's example -/

/-- **A family of skein related graphs at a point** (the source's example for `n = 2`).  The
base is the graph with a 2-valent source, a 2-valent sink and two edges, which run along two loops
`p 0` and `p 1` at a point `x₁` of `X`.  The coupon labelled by the identity gives the two loops
`p 0` and `p 1`, and the coupon labelled by the transposition gives the single loop `p 0 · p 1`. -/
def thetaFamily {x₁ : X} (p : Fin 2 → Path x₁ x₁) : SkeinFamily X 2 where
  base := GraphRep.thetaPaths p
  w := false
  v := true
  ne := Bool.false_ne_true
  isSource := ⟨by simp [GraphRep.thetaPaths, SikoraGraph.theta, Set.ncard_univ],
    fun _ h ↦ Bool.noConfusion h⟩
  isSink := ⟨by simp [GraphRep.thetaPaths, SikoraGraph.theta, Set.ncard_univ],
    fun _ h ↦ Bool.noConfusion h⟩
  map_eq := rfl
  term τ := if τ = 1 then (GraphRep.loop (p 0)).union (GraphRep.loop (p 1))
    else GraphRep.loop ((p 0).trans (p 1))
  isRegluing τ := by
    rcases perm_fin_two τ with rfl | rfl
    · rw [if_pos rfl]
      exact isRegluing_theta_one p
    · rw [if_neg swap_ne_one]
      exact isRegluing_theta_swap p

theorem thetaFamily_term_one {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    (thetaFamily p).term 1 = (GraphRep.loop (p 0)).union (GraphRep.loop (p 1)) :=
  show (if (1 : Equiv.Perm (Fin 2)) = 1 then (GraphRep.loop (n := 2) (p 0)).union
    (GraphRep.loop (p 1)) else GraphRep.loop ((p 0).trans (p 1))) = _ from if_pos rfl

theorem thetaFamily_term_swap {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    (thetaFamily p).term (Equiv.swap 0 1) = GraphRep.loop ((p 0).trans (p 1)) :=
  show (if Equiv.swap (0 : Fin 2) 1 = 1 then (GraphRep.loop (n := 2) (p 0)).union
    (GraphRep.loop (p 1)) else GraphRep.loop ((p 0).trans (p 1))) = _ from if_neg swap_ne_one

/-- The source's example: there is a family of skein related graphs whose base is the graph with
two vertices and two edges along the loops `p 0` and `p 1`, whose member at the identity is the
pair of loops `p 0`, `p 1` and whose member at the transposition is the single loop
`p 0 · p 1`. -/
theorem exists_skeinFamily_theta {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    ∃ F : SkeinFamily X 2, F.base = GraphRep.thetaPaths p ∧
      F.term 1 = (GraphRep.loop (p 0)).union (GraphRep.loop (p 1)) ∧
      F.term (Equiv.swap 0 1) = GraphRep.loop ((p 0).trans (p 1)) :=
  ⟨thetaFamily p, rfl, thetaFamily_term_one p, thetaFamily_term_swap p⟩

/-! ### The label of the coupon matters -/

/-- The coupon labelled by the identity does not cross its strands: the graph with two vertices
and two edges is not turned into a single loop. -/
theorem not_isRegluing_theta_one_loop {x₁ : X} (p : Fin 2 → Path x₁ x₁) (q : Path x₁ x₁) :
    ¬ (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).IsRegluing {false, true}
      ((ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2 1 false
        true)
      (GraphRep.loop (n := 2) q).graph (GraphRep.loop (n := 2) q).map := by
  rintro ⟨vert, strand, param, loop, -, -, -, -, -, h6, -⟩
  have hsub : ∀ a b : Empty ⊕ Unit, a = b := by
    rintro (a | ⟨⟩) (b | ⟨⟩) <;> first | exact a.elim | exact b.elim | rfl
  have h01 : (0 : Fin 2) = 1 :=
    Relation.EqvGen.eqvGen_le (r' := Eq)
      (fun e e' h ↦ ((couponJoins_theta_one p e e').1 h).symm) _ _
      (h6 (0 : Fin 2) (1 : Fin 2) (hsub _ _))
  exact absurd h01 (by decide)

/-- The coupon labelled by the transposition crosses its strands: the graph with two vertices
and two edges is not turned into a pair of loops. -/
theorem not_isRegluing_theta_swap_two_loops {x₁ : X} (p : Fin 2 → Path x₁ x₁)
    (q q' : Path x₁ x₁) :
    ¬ (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).IsRegluing {false, true}
      ((ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2
        (Equiv.swap 0 1) false true)
      ((GraphRep.loop (n := 2) q).union (GraphRep.loop q')).graph
      ((GraphRep.loop (n := 2) q).union (GraphRep.loop q')).map := by
  rintro ⟨vert, strand, param, loop, -, -, -, h4, -, -, h7, -⟩
  have hs : strand (0 : Fin 2) = strand (1 : Fin 2) :=
    (h7 (0 : Fin 2) (1 : Fin 2) ((couponJoins_theta_swap p 0 1).2 (by decide))).1
  have hall : ∀ e : Fin 2, strand e = strand (0 : Fin 2) := by
    intro e
    fin_cases e
    · rfl
    · exact hs.symm
  rcases h4 (Sum.inr (Sum.inl ())) 0 with ⟨e, t, he, -⟩ | ⟨l, -⟩
  · rcases h4 (Sum.inr (Sum.inr ())) 0 with ⟨e', t', he', -⟩ | ⟨l, -⟩
    · have h := (he.symm.trans (hall e)).trans ((hall e').symm.trans he')
      exact Sum.inl_ne_inr (Sum.inr_injective h)
    · exact l.elim
  · exact l.elim

/-- In a family of skein related graphs whose base is the graph with two vertices and two edges,
the source is the first vertex and the sink is the second: every member of the family is obtained
by removing them and joining the two edges as the coupon says. -/
theorem isRegluing_of_skeinFamily_theta {x₁ : X} (p : Fin 2 → Path x₁ x₁) (F : SkeinFamily X 2)
    (hF : F.base = GraphRep.thetaPaths p) (τ : Equiv.Perm (Fin 2)) :
    (ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).IsRegluing {false, true}
      ((ofMap (GraphRep.thetaPaths p).graph (GraphRep.thetaPaths p).map).couponJoins 2 τ false
        true) (F.term τ).graph (F.term τ).map := by
  obtain ⟨base, w, v, ne, hs, hk, me, term, hR⟩ := F
  subst hF
  have hw : w = false := by
    cases w
    · rfl
    · exact absurd rfl (hs.2 (0 : Fin 2))
  have hv : v = true := by
    cases v
    · exact absurd rfl (hk.2 (0 : Fin 2))
    · rfl
  subst hw hv
  exact hR τ

/-- No family of skein related graphs turns the graph with two vertices and two edges into a
single loop at the coupon labelled by the identity. -/
theorem not_exists_skeinFamily_theta_one_loop {x₁ : X} (p : Fin 2 → Path x₁ x₁)
    (q : Path x₁ x₁) :
    ¬ ∃ F : SkeinFamily X 2, F.base = GraphRep.thetaPaths p ∧ F.term 1 = GraphRep.loop q := by
  rintro ⟨F, hF, h1⟩
  have h := isRegluing_of_skeinFamily_theta p F hF 1
  rw [h1] at h
  exact not_isRegluing_theta_one_loop p q h

/-- No family of skein related graphs turns the graph with two vertices and two edges into a
pair of loops at the coupon labelled by the transposition. -/
theorem not_exists_skeinFamily_theta_swap_two_loops {x₁ : X} (p : Fin 2 → Path x₁ x₁)
    (q q' : Path x₁ x₁) :
    ¬ ∃ F : SkeinFamily X 2, F.base = GraphRep.thetaPaths p ∧
      F.term (Equiv.swap 0 1) = (GraphRep.loop q).union (GraphRep.loop q') := by
  rintro ⟨F, hF, h1⟩
  have h := isRegluing_of_skeinFamily_theta p F hF (Equiv.swap 0 1)
  rw [h1] at h
  exact not_isRegluing_theta_swap_two_loops p q q' h

/-! ### The planar theta graph -/

/-- The arc `t ↦ (t, ± t (1 - t))` of the plane from `(0, 0)` to `(1, 0)`, with the sign `+` for
`i = 0` and the sign `-` for `i = 1`. -/
def planarArc (i : Fin 2) : Path ((0, 0) : ℝ × ℝ) (1, 0) where
  toFun t := ((t : ℝ), (if i = 0 then 1 else -1) * ((t : ℝ) * (1 - (t : ℝ))))
  continuous_toFun := continuous_subtype_val.prodMk (continuous_const.mul
    (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)))
  source' := by simp
  target' := by simp

/-- The planar theta graph `Θ₂`: the graph in the plane with the vertices `(0, 0)` and `(1, 0)`
and the two arcs `t ↦ (t, ± t (1 - t))` from the first to the second. -/
def planarTheta : GraphRep (ℝ × ℝ) 2 := GraphRep.thetaPaths planarArc

/-- The cells of the planar theta graph: the vertices `(0, 0)` and `(1, 0)`, and the arcs
`t ↦ (t, t (1 - t))` and `t ↦ (t, - t (1 - t))`. -/
theorem ofMap_planarTheta (t : I) :
    (ofMap planarTheta.graph planarTheta.map).2 (.inl false) = (0, 0) ∧
      (ofMap planarTheta.graph planarTheta.map).2 (.inl true) = (1, 0) ∧
      (ofMap planarTheta.graph planarTheta.map).2 (.inr (.inl ((0 : Fin 2), t))) =
        ((t : ℝ), (t : ℝ) * (1 - (t : ℝ))) ∧
      (ofMap planarTheta.graph planarTheta.map).2 (.inr (.inl ((1 : Fin 2), t))) =
        ((t : ℝ), -((t : ℝ) * (1 - (t : ℝ)))) :=
  ⟨rfl, rfl, Prod.ext rfl (one_mul _), Prod.ext rfl (neg_one_mul _)⟩

/-- The planar theta graph is not the base of a family of skein related graphs: its source and
its sink lie at the different points `(0, 0)` and `(1, 0)`. -/
theorem not_exists_skeinFamily_planarTheta :
    ¬ ∃ F : SkeinFamily (ℝ × ℝ) 2, F.base = planarTheta := by
  rintro ⟨⟨base, w, v, ne, hs, hk, me, term, hR⟩, hF⟩
  subst hF
  have hw : w = false := by
    cases w
    · rfl
    · exact absurd rfl (hs.2 (0 : Fin 2))
  have hv : v = true := by
    cases v
    · exact absurd rfl (hk.2 (0 : Fin 2))
    · rfl
  subst hw hv
  have h : ((0 : ℝ), (0 : ℝ)) = (1, 0) := me
  exact zero_ne_one (congrArg Prod.fst h)

/-! ### Two theta graphs joined through a coupon -/

/-- In the disjoint sum of two graphs with `n` edges from a source to a sink, the coupon labelled
`τ` that replaces the sink of the first graph and the source of the second joins the end of the
edge `i` of the first to the beginning of the edge `τ i` of the second. -/
theorem couponJoins_theta_union {n : ℕ} (x₀ : X) (τ : Equiv.Perm (Fin n))
    (e e' : Fin n ⊕ Fin n) :
    (ofMap ((GraphRep.theta n x₀).union (GraphRep.theta n x₀)).graph
      ((GraphRep.theta n x₀).union (GraphRep.theta n x₀)).map).couponJoins n τ (.inr false)
        (.inl true) e e' ↔ ∃ i, e = .inl i ∧ e' = .inr (τ i) := by
  constructor
  · rintro ⟨he, he', i, h1, h2⟩
    rcases e with k | k
    · rcases e' with k' | k'
      · exact absurd he' Sum.inl_ne_inr
      · have h1' : (k : ℕ) + 1 = i + 1 := h1
        have h2' : (k' : ℕ) + 1 = (τ i : ℕ) + 1 := h2
        have hk : k = i := Fin.ext (Nat.add_right_cancel h1')
        have hk' : k' = τ i := Fin.ext (Nat.add_right_cancel h2')
        exact ⟨k, rfl, congrArg Sum.inr (hk'.trans (congrArg τ hk.symm))⟩
    · exact absurd he Sum.inr_ne_inl
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨rfl, rfl, i, rfl, rfl⟩

/-- **Two theta graphs joined through a coupon.**  Removing the sink of the first and the source
of the second of two graphs with `n` edges from a source to a sink at the point `x₀`, and
inserting the coupon labelled `τ`, gives the graph with `n` edges from a source to a sink in
which the edge with the number `i + 1` at the source has the number `τ i + 1` at the sink. -/
theorem isRegluing_theta_union {n : ℕ} (x₀ : X) (τ : Equiv.Perm (Fin n)) :
    (ofMap ((GraphRep.theta n x₀).union (GraphRep.theta n x₀)).graph
      ((GraphRep.theta n x₀).union (GraphRep.theta n x₀)).map).IsRegluing {.inr false, .inl true}
      ((ofMap ((GraphRep.theta n x₀).union (GraphRep.theta n x₀)).graph
        ((GraphRep.theta n x₀).union (GraphRep.theta n x₀)).map).couponJoins n τ (.inr false)
          (.inl true))
      (GraphRep.thetaPerm τ x₀).graph (GraphRep.thetaPerm τ x₀).map := by
  obtain ⟨vert, strand, param, loop, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_regluing_theta_sum τ
  refine ⟨vert, strand, param, loop, h1, h2, h3, h4, h5,
    fun e e' h ↦ (h6 e e' h).mono fun a b hab ↦ (couponJoins_theta_union x₀ τ a b).2 hab,
    fun e e' h ↦ h7 e e' ((couponJoins_theta_union x₀ τ e e').1 h), h8, h9, ?_, ?_, ?_⟩
  · intro w
    rcases (vert w).1 with u | u <;> rfl
  · rintro (e | e) t <;> rfl
  · rintro (l | l) t <;> exact l.elim

/-- **The family of two theta graphs joined through a coupon.**  The base is the disjoint sum
of two graphs with `n` edges from a source to a sink at the point `x₀`; the sink `v` is that of
the first and the source `w` that of the second.  The coupon labelled `τ` gives the graph with
`n` edges from a source to a sink in which the edge with the number `i + 1` at the source has the
number `τ i + 1` at the sink. -/
def thetaUnionFamily (n : ℕ) (x₀ : X) : SkeinFamily X n where
  base := (GraphRep.theta n x₀).union (GraphRep.theta n x₀)
  w := .inr false
  v := .inl true
  ne := Sum.inr_ne_inl
  isSource := isSource_sum_inr (show (SikoraGraph.theta n).IsSource n false from
    ⟨by simp [SikoraGraph.theta, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩)
  isSink := isSink_sum_inl (show (SikoraGraph.theta n).IsSink n true from
    ⟨by simp [SikoraGraph.theta, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩)
  map_eq := rfl
  term τ := GraphRep.thetaPerm τ x₀
  isRegluing := isRegluing_theta_union x₀

/-- **A family of skein related graphs for every `n`**: two graphs with `n` edges from a source
to a sink at a point, joined through the coupons.  The member labelled `τ` is the graph with `n`
edges from a source to a sink numbered at the sink by `τ`. -/
theorem exists_skeinFamily_theta_union (n : ℕ) (x₀ : X) :
    ∃ F : SkeinFamily X n, F.base = (GraphRep.theta n x₀).union (GraphRep.theta n x₀) ∧
      ∀ τ, F.term τ = GraphRep.thetaPerm τ x₀ :=
  ⟨thetaUnionFamily n x₀, rfl, fun _ ↦ rfl⟩

/-- Over a ring that is not zero, the `n!` members of the family of two theta graphs joined
through a coupon have different classes in the algebra of graphs; for `n = 3` the members
labelled by a cyclic permutation and by its inverse differ, so that the direction in which a
coupon joins the edges matters for the members of a family. -/
theorem of_term_thetaUnionFamily_injective (R : Type v) [CommRing R] [Nontrivial R] (n : ℕ)
    (x₀ : X) :
    Function.Injective fun τ : Equiv.Perm (Fin n) ↦
      GraphAlgebra.of X R n (Quot.mk _ ((thetaUnionFamily n x₀).term τ)) :=
  Skein.GraphAlgebraSanity.of_thetaPerm_injective R x₀

/-! ### Properties of all families -/

/-- A regluing that removes two different vertices has two vertices fewer. -/
theorem card_vertices_of_isRegluing {Y : Type u} [TopologicalSpace Y] {C : CellMap Y}
    {w v : C.1.V} (hne : w ≠ v) {J : C.1.E → C.1.E → Prop} {D : SikoraGraph}
    {m : C(D.Realization, Y)} (H : C.IsRegluing {w, v} J D m) :
    Nat.card D.V + 2 = Nat.card C.1.V := by
  obtain ⟨vert, -⟩ := H
  have h1 : Nat.card D.V = Nat.card {u // u ∉ ({w, v} : Set C.1.V)} := Nat.card_congr vert
  have h2 : Nat.card {u // u ∉ ({w, v} : Set C.1.V)} = (({w, v} : Set C.1.V)ᶜ).ncard :=
    Nat.card_coe_set_eq ({w, v}ᶜ : Set C.1.V)
  have h3 := Set.ncard_add_ncard_compl ({w, v} : Set C.1.V)
  rw [Set.ncard_pair hne] at h3
  omega

/-- Every member of a family of skein related graphs has two vertices fewer than the base: the
source and the sink are removed, and they are different vertices. -/
theorem card_vertices_term_skeinFamily {n : ℕ} (F : SkeinFamily X n) (τ : Equiv.Perm (Fin n)) :
    Nat.card (F.term τ).graph.V + 2 = Nat.card F.base.graph.V :=
  card_vertices_of_isRegluing F.ne (F.isRegluing τ)

/-- In the relative setting too, every member of a family of skein related graphs has two vertices
fewer than the base. -/
theorem card_vertices_term_relSkeinFamily {n : ℕ} {x₀ : X} (F : RelSkeinFamily X x₀ n)
    (τ : Equiv.Perm (Fin n)) :
    Nat.card (F.term τ).graph.V + 2 = Nat.card F.base.graph.V :=
  card_vertices_of_isRegluing F.ne (F.isRegluing τ)

/-- A regluing along a coupon labelled `τ` that replaces a source `w` and a sink `v`: if the
edge `e` has the number `i + 1` at `v` and the edge `e'` the number `τ i + 1` at `w`, and `e` does
not begin at `w` and `e'` does not end at `v`, then the reglued graph has an edge with the number
of `e` at its beginning and the number of `e'` at its end. -/
theorem exists_edge_of_isRegluing_couponJoins {Y : Type u} [TopologicalSpace Y] {C : CellMap Y}
    {n : ℕ} {τ : Equiv.Perm (Fin n)} {w v : C.1.V} {D : SikoraGraph} {m : C(D.Realization, Y)}
    (H : C.IsRegluing {w, v} (C.couponJoins n τ w v) D m) (hw : ∀ e, C.1.tgt e ≠ w)
    (hv : ∀ e, C.1.src e ≠ v) {e e' : C.1.E} {i : Fin n} (he : C.1.tgt e = v)
    (he' : C.1.src e' = w) (hi : C.1.incidenceIndex (e, true) = i + 1)
    (hi' : C.1.incidenceIndex (e', false) = τ i + 1) (hs : C.1.src e ≠ w)
    (ht : C.1.tgt e' ≠ v) :
    ∃ a : D.E, D.incidenceIndex (a, false) = C.1.incidenceIndex (e, false) ∧
      D.incidenceIndex (a, true) = C.1.incidenceIndex (e', true) := by
  obtain ⟨vert, strand, param, loop, -, -, -, -, -, -, h7, h8, h9, -, -, -⟩ := H
  have hsrc : C.1.src e ∉ ({w, v} : Set C.1.V) := by
    rintro (h | h)
    · exact hs h
    · exact hv e h
  have htgt : C.1.tgt e' ∉ ({w, v} : Set C.1.V) := by
    rintro (h | h)
    · exact hw e' h
    · exact ht h
  obtain ⟨a, ha, -, -, hia⟩ := h8 e hsrc
  obtain ⟨a', ha', -, -, hia'⟩ := h9 e' htgt
  have hj : strand e = strand e' := (h7 e e' ⟨he, he', i, hi, hi'⟩).1
  have haa : a = a' := Sum.inl_injective (ha.symm.trans (hj.trans ha'))
  exact ⟨a, hia, haa ▸ hia'⟩

/-- **The convention of the coupon.**  In a family of skein related graphs let `e` be the edge
with the number `i + 1` at the sink `v` and `e'` the edge with the number `τ i + 1` at the source
`w`, where `e` does not begin at `w` and `e'` does not end at `v`.  Then the member labelled `τ`
has an edge with the number of `e` at its beginning and the number of `e'` at its end: the coupon
labelled `τ` continues the edge `i` arriving at `v` by the edge `τ i` leaving `w`. -/
theorem exists_edge_term_skeinFamily {n : ℕ} (F : SkeinFamily X n) (τ : Equiv.Perm (Fin n))
    {e e' : F.base.graph.E} {i : Fin n} (he : F.base.graph.tgt e = F.v)
    (he' : F.base.graph.src e' = F.w) (hi : F.base.graph.incidenceIndex (e, true) = i + 1)
    (hi' : F.base.graph.incidenceIndex (e', false) = τ i + 1) (hs : F.base.graph.src e ≠ F.w)
    (ht : F.base.graph.tgt e' ≠ F.v) :
    ∃ a : (F.term τ).graph.E,
      (F.term τ).graph.incidenceIndex (a, false) = F.base.graph.incidenceIndex (e, false) ∧
        (F.term τ).graph.incidenceIndex (a, true) = F.base.graph.incidenceIndex (e', true) :=
  exists_edge_of_isRegluing_couponJoins (F.isRegluing τ) F.isSource.2 F.isSink.2 he he' hi hi' hs
    ht

/-- The convention of the coupon in the relative setting: the coupon labelled `τ` of a family of
skein related relative graphs continues the edge `i` arriving at the sink `v` by the edge `τ i`
leaving the source `w`. -/
theorem exists_edge_term_relSkeinFamily {n : ℕ} {x₀ : X} (F : RelSkeinFamily X x₀ n)
    (τ : Equiv.Perm (Fin n)) {e e' : F.base.graph.E} {i : Fin n}
    (he : F.base.graph.tgt e = F.v) (he' : F.base.graph.src e' = F.w)
    (hi : F.base.graph.incidenceIndex (e, true) = i + 1)
    (hi' : F.base.graph.incidenceIndex (e', false) = τ i + 1) (hs : F.base.graph.src e ≠ F.w)
    (ht : F.base.graph.tgt e' ≠ F.v) :
    ∃ a : (F.term τ).graph.E,
      (F.term τ).graph.incidenceIndex (a, false) = F.base.graph.incidenceIndex (e, false) ∧
        (F.term τ).graph.incidenceIndex (a, true) = F.base.graph.incidenceIndex (e', true) :=
  exists_edge_of_isRegluing_couponJoins (F.isRegluing τ) F.isSource.2 F.isSink.2 he he' hi hi' hs
    ht

/-- The right side of the skein relation of a family, the signed sum of the classes of its
members, does not change when the labels `τ` and `τ⁻¹` of the members are exchanged, because a
permutation and its inverse have the same sign.  Reading the coupons in the other direction
exchanges these labels, so the skein relation of a family is the same in both conventions. -/
theorem sum_sign_term_inv (R : Type v) [CommRing R] {n : ℕ} {x₀ : X}
    (F : RelSkeinFamily X x₀ n) :
    ∑ τ, (Equiv.Perm.sign τ : ℤ) • RelGraphAlgebra.of X R n x₀ (Quot.mk _ (F.term τ⁻¹)) =
      ∑ τ, (Equiv.Perm.sign τ : ℤ) • RelGraphAlgebra.of X R n x₀ (Quot.mk _ (F.term τ)) := by
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun τ ↦ ?_
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv]

/-! ### The skein relation of the example -/

theorem univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

/-- The skein relation of the source's example, in the skein algebra of graphs in `X`: the graph
with two vertices and two edges along the loops `p 0` and `p 1` is the product of the two loops
minus the loop `p 0 · p 1`. -/
theorem graphSkeinAlgebra_of_theta (R : Type v) [CommRing R] {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    GraphSkeinAlgebra.of X R 2 (Quot.mk _ (GraphRep.thetaPaths p)) =
      GraphSkeinAlgebra.of X R 2 (Quot.mk _ (GraphRep.loop (p 0))) *
          GraphSkeinAlgebra.of X R 2 (Quot.mk _ (GraphRep.loop (p 1))) -
        GraphSkeinAlgebra.of X R 2 (Quot.mk _ (GraphRep.loop ((p 0).trans (p 1)))) := by
  have h := RingQuot.mkAlgHom_rel R (s := skeinRel X R 2) (Or.inl ⟨thetaFamily p, rfl, rfl⟩)
  rw [map_sum, univ_perm_fin_two, Finset.sum_pair swap_ne_one.symm, map_zsmul, map_zsmul,
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide), thetaFamily_term_one,
    thetaFamily_term_swap, GraphAlgebraSanity.of_union, map_mul] at h
  refine h.trans ?_
  rw [Units.val_one, one_zsmul, Units.val_neg, Units.val_one, neg_one_zsmul]
  exact (sub_eq_add_neg _ _).symm

/-! ### The relative setting -/

/-- The vertices of a disjoint sum outside a set of vertices of the second summand. -/
def sumVert {A B B' : Type} {del : Set B} (vert : B' ≃ {u // u ∉ del}) :
    A ⊕ B' ≃ {u : A ⊕ B // u ∉ Sum.inr '' del} where
  toFun := Sum.elim (fun x ↦ ⟨Sum.inl x, by simp⟩)
    fun y ↦ ⟨Sum.inr (vert y).1, by simpa using (vert y).2⟩
  invFun u := match u with
    | ⟨Sum.inl x, _⟩ => Sum.inl x
    | ⟨Sum.inr z, hz⟩ => Sum.inr (vert.symm ⟨z, fun h ↦ hz ⟨z, h, rfl⟩⟩)
  left_inv := by
    rintro (x | y)
    · rfl
    · simp
  right_inv := by
    rintro ⟨x | z, hz⟩
    · rfl
    · simp

theorem eqvGen_inr {A B : Type} {J : B → B → Prop} {a b : B} (h : Relation.EqvGen J a b) :
    Relation.EqvGen (fun e e' : A ⊕ B ↦ ∃ a a', e = Sum.inr a ∧ e' = Sum.inr a' ∧ J a a')
      (Sum.inr a) (Sum.inr b) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ ⟨a, b, rfl, rfl, h⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem sumMap_cellPoint_inr {Y : Type u} [TopologicalSpace Y] {D D' : SikoraGraph}
    (m : C(D.Realization, Y)) (m' : C(D'.Realization, Y)) (a : D'.E ⊕ D'.L) (t : I) :
    sumMap m m' ((D.sum D').cellPoint (Sum.map Sum.inr Sum.inr a) t) = m' (D'.cellPoint a t) := by
  rcases a with a | a <;> rfl

/-- **A regluing beside another graph.**  If the graph `m₂ : D₂ → Y` is a regluing of the graph
`μ₂ : G₂ → Y`, then for every graph `m₁ : G₁ → Y` the disjoint sum of `m₁` and `m₂` is a regluing
of the disjoint sum of `m₁` and `μ₂`: the same vertices of `G₂` are removed and the same edges of
`G₂` are joined, and `G₁` is left as it is. -/
theorem isRegluing_sum_inr {Y : Type u} [TopologicalSpace Y] {G₁ G₂ D₂ : SikoraGraph}
    (m₁ : C(G₁.Realization, Y)) (μ₂ : C(G₂.Realization, Y)) (m₂ : C(D₂.Realization, Y))
    {del : Set G₂.V} {J : G₂.E → G₂.E → Prop} (H : (ofMap G₂ μ₂).IsRegluing del J D₂ m₂) :
    (ofMap (G₁.sum G₂) (sumMap m₁ μ₂)).IsRegluing (Sum.inr '' del)
      (fun e e' ↦ ∃ a a', e = Sum.inr a ∧ e' = Sum.inr a' ∧ J a a') (G₁.sum D₂)
      (sumMap m₁ m₂) := by
  obtain ⟨vert, strand, param, loop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := H
  refine ⟨sumVert vert, Sum.elim (fun e ↦ Sum.inl (Sum.inl e))
    (fun e ↦ Sum.map Sum.inr Sum.inr (strand e)), Sum.elim (fun _ ↦ id) param,
    Sum.map id loop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (e | e)
    · exact ⟨strictMono_id, continuous_id⟩
    · exact h1 e
  · exact Function.Injective.sumMap Function.injective_id h2
  · rintro (e | e) (l | l) h
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
    · rcases hs : strand e with b | b <;> rw [Sum.elim_inr, hs] at h
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl (Sum.inr_injective h)
    · rcases hs : strand e with b | b <;> rw [Sum.elim_inr, hs] at h
      · exact Sum.inl_ne_inr h
      · exact h3 e l (hs.trans (congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))))
  · rintro ((e | b) | (l | l)) s
    · exact Or.inl ⟨Sum.inl e, s, rfl, rfl⟩
    · rcases h4 (Sum.inl b) s with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨Sum.inr e, t, congrArg (Sum.map Sum.inr Sum.inr) he, ht⟩
      · exact absurd hl Sum.inl_ne_inr
    · exact Or.inr ⟨Sum.inl l, rfl⟩
    · rcases h4 (Sum.inr l) s with ⟨e, t, he, ht⟩ | ⟨l', hl⟩
      · exact Or.inl ⟨Sum.inr e, t, congrArg (Sum.map Sum.inr Sum.inr) he, ht⟩
      · exact Or.inr ⟨Sum.inr l', by rw [(Sum.inr_injective hl : l = loop l')]; rfl⟩
  · rintro (e | e) (e' | e') t t' he ht h0 h1'
    · exact ⟨congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective he)), ht⟩
    · rcases hs : strand e' with b | b <;> rw [Sum.elim_inl, Sum.elim_inr, hs] at he
      · exact absurd (Sum.inl_injective he) Sum.inl_ne_inr
      · exact absurd he Sum.inl_ne_inr
    · rcases hs : strand e with b | b <;> rw [Sum.elim_inl, Sum.elim_inr, hs] at he
      · exact absurd (Sum.inl_injective he) Sum.inr_ne_inl
      · exact absurd he Sum.inr_ne_inl
    · have hse : strand e = strand e' :=
        (Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩) he
      obtain ⟨h, h'⟩ := h5 e e' t t' hse ht h0 h1'
      exact ⟨congrArg Sum.inr h, h'⟩
  · rintro (e | e) (e' | e') he
    · rw [Sum.inl_injective (Sum.inl_injective he)]
      exact Relation.EqvGen.refl _
    · rcases hs : strand e' with b | b <;> rw [Sum.elim_inl, Sum.elim_inr, hs] at he
      · exact absurd (Sum.inl_injective he) Sum.inl_ne_inr
      · exact absurd he Sum.inl_ne_inr
    · rcases hs : strand e with b | b <;> rw [Sum.elim_inl, Sum.elim_inr, hs] at he
      · exact absurd (Sum.inl_injective he) Sum.inr_ne_inl
      · exact absurd he Sum.inr_ne_inl
    · have hse : strand e = strand e' :=
        (Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩) he
      exact eqvGen_inr (h6 e e' hse)
  · rintro _ _ ⟨a, a', rfl, rfl, hJ⟩
    obtain ⟨hs, hp⟩ := h7 a a' hJ
    exact ⟨congrArg (Sum.map Sum.inr Sum.inr) hs,
      hp.imp id fun h ↦ ⟨(Sum.isRight_map _ _ _).trans h.1, h.2⟩⟩
  · rintro (e | e) he
    · exact ⟨Sum.inl e, rfl, rfl, rfl, rfl⟩
    · obtain ⟨b, hb, hp, hv, hi⟩ := h8 e fun h ↦ he ⟨_, h, rfl⟩
      exact ⟨Sum.inr b, congrArg (Sum.map Sum.inr Sum.inr) hb, hp, congrArg Sum.inr hv, hi⟩
  · rintro (e | e) he
    · exact ⟨Sum.inl e, rfl, rfl, rfl, rfl⟩
    · obtain ⟨b, hb, hp, hv, hi⟩ := h9 e fun h ↦ he ⟨_, h, rfl⟩
      exact ⟨Sum.inr b, congrArg (Sum.map Sum.inr Sum.inr) hb, hp, congrArg Sum.inr hv, hi⟩
  · rintro (w | w)
    · rfl
    · exact h10 w
  · rintro (e | e) t
    · rfl
    · exact (sumMap_cellPoint_inr m₁ m₂ (strand e) (param e t)).trans (h11 e t)
  · rintro (l | l) t
    · rfl
    · exact h12 l t

/-- A regluing depends only on the set of removed vertices and on the joined pairs of edges. -/
theorem isRegluing_congr {Y : Type u} [TopologicalSpace Y] {C : CellMap Y} {del del' : Set C.1.V}
    {J J' : C.1.E → C.1.E → Prop} (hd : del = del') (hJ : J = J') {D : SikoraGraph}
    {m : C(D.Realization, Y)} (H : C.IsRegluing del J D m) : C.IsRegluing del' J' D m :=
  hd ▸ hJ ▸ H

/-- The edges that a coupon joins in a disjoint sum, at a source and a sink of the second summand,
are the edges that it joins in the second summand. -/
theorem couponJoins_sum_inr {Y : Type u} [TopologicalSpace Y] {G₁ G₂ : SikoraGraph}
    (m₁ : C(G₁.Realization, Y)) (μ₂ : C(G₂.Realization, Y)) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (w v : G₂.V) :
    (ofMap (G₁.sum G₂) (sumMap m₁ μ₂)).couponJoins n τ (Sum.inr w) (Sum.inr v) =
      fun e e' ↦ ∃ a a', e = Sum.inr a ∧ e' = Sum.inr a' ∧
        (ofMap G₂ μ₂).couponJoins n τ w v a a' := by
  funext e e'
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, h2, i, h3, h4⟩
    rcases e with e | e
    · exact absurd h1 Sum.inl_ne_inr
    rcases e' with e' | e'
    · exact absurd h2 Sum.inl_ne_inr
    exact ⟨e, e', rfl, rfl, Sum.inr_injective h1, Sum.inr_injective h2, i, h3, h4⟩
  · rintro ⟨a, a', rfl, rfl, h1, h2, i, h3, h4⟩
    exact ⟨congrArg Sum.inr h1, congrArg Sum.inr h2, i, h3, h4⟩

/-- **From the absolute to the relative setting.**  A family of skein related graphs in
`X × [0, 1]` beside a relative graph `f` is a family of skein related graphs in the relative
setting: the base and the members are the base and the members of the family, each beside `f`.
Here `n ≠ 1`, so that the graphs beside `f` have no 1-valent vertex. -/
def relFamilyBeside {x₀ : X} {n : ℕ} (f : RelGraphRep X x₀ n) (G : SkeinFamily (X × I) n)
    (hn : n ≠ 1) : RelSkeinFamily X x₀ n where
  base := f.beside G.base hn
  w := Sum.inr G.w
  v := Sum.inr G.v
  ne h := G.ne (Sum.inr_injective h)
  isSource := isSource_sum_inr G.isSource
  isSink := isSink_sum_inr G.isSink
  map_eq := G.map_eq
  term τ := f.beside (G.term τ) hn
  isRegluing τ := by
    exact isRegluing_congr (Set.image_pair _ _ _)
      (couponJoins_sum_inr f.map G.base.map n τ G.w G.v).symm
      (isRegluing_sum_inr f.map G.base.map (G.term τ).map (G.isRegluing τ))

theorem relFamilyBeside_term {x₀ : X} {n : ℕ} (f : RelGraphRep X x₀ n)
    (G : SkeinFamily (X × I) n) (hn : n ≠ 1) (τ : Equiv.Perm (Fin n)) :
    (relFamilyBeside f G hn).term τ = f.beside (G.term τ) hn := rfl

/-- The straight edge of the tests of the relative graph algebra is the straight edge used
here. -/
theorem straightEdge_eq (x₀ : X) (n : ℕ) : straightEdge x₀ n = RelGraphRep.straight x₀ n := rfl

/-- The source's example in the relative setting: the vertical edge `{x₀} × [0, 1]` with the
graph with two vertices and two edges along two loops `p 0`, `p 1` of `X × [0, 1]` beside it is
the base of a family of skein related graphs; the member at the identity is the edge with the two
loops `p 0`, `p 1`, and the member at the transposition is the edge with the loop `p 0 · p 1`. -/
theorem exists_relSkeinFamily_theta (x₀ : X) {y : X × I} (p : Fin 2 → Path y y) :
    ∃ F : RelSkeinFamily X x₀ 2,
      F.base = (RelGraphRep.straight x₀ 2).beside (GraphRep.thetaPaths p) (by decide) ∧
      F.term 1 = (RelGraphRep.straight x₀ 2).beside
        ((GraphRep.loop (p 0)).union (GraphRep.loop (p 1))) (by decide) ∧
      F.term (Equiv.swap 0 1) = (RelGraphRep.straight x₀ 2).beside
        (GraphRep.loop ((p 0).trans (p 1))) (by decide) :=
  ⟨relFamilyBeside (RelGraphRep.straight x₀ 2) (thetaFamily p) (by decide), rfl,
    congrArg (fun g ↦ (RelGraphRep.straight x₀ 2).beside g (by decide)) (thetaFamily_term_one p),
    congrArg (fun g ↦ (RelGraphRep.straight x₀ 2).beside g (by decide))
      (thetaFamily_term_swap p)⟩

/-- **A family of skein related relative graphs for every `n ≠ 1`**: the vertical edge
`{x₀} × [0, 1]` with two graphs with `n` edges from a source to a sink at a point `y` of
`X × [0, 1]` beside it, joined through the coupons.  The member labelled `τ` is the edge with the
graph numbered at the sink by `τ` beside it. -/
theorem exists_relSkeinFamily_theta_union (x₀ : X) (y : X × I) {n : ℕ} (hn : n ≠ 1) :
    ∃ F : RelSkeinFamily X x₀ n,
      F.base = (RelGraphRep.straight x₀ n).beside
        ((GraphRep.theta n y).union (GraphRep.theta n y)) hn ∧
      ∀ τ, F.term τ = (RelGraphRep.straight x₀ n).beside (GraphRep.thetaPerm τ y) hn :=
  ⟨relFamilyBeside (RelGraphRep.straight x₀ n) (thetaUnionFamily n y) hn, rfl, fun _ ↦ rfl⟩

/-- The base of the relative example has four vertices, its member at the identity two loops and
its member at the transposition one loop. -/
theorem card_relFamilyBeside_theta (x₀ : X) {y : X × I} (p : Fin 2 → Path y y) :
    Nat.card (relFamilyBeside (RelGraphRep.straight x₀ 2) (thetaFamily p)
        (by decide)).base.graph.V = 4 ∧
      Nat.card ((relFamilyBeside (RelGraphRep.straight x₀ 2) (thetaFamily p)
        (by decide)).term 1).graph.L = 2 ∧
      Nat.card ((relFamilyBeside (RelGraphRep.straight x₀ 2) (thetaFamily p)
        (by decide)).term (Equiv.swap 0 1)).graph.L = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card (Bool ⊕ Bool) = 4
    simp
  · change Nat.card ((RelGraphRep.straight x₀ 2).beside ((thetaFamily p).term 1)
      (by decide)).graph.L = 2
    rw [thetaFamily_term_one]
    change Nat.card (Empty ⊕ (Unit ⊕ Unit)) = 2
    simp
  · change Nat.card ((RelGraphRep.straight x₀ 2).beside ((thetaFamily p).term (Equiv.swap 0 1))
      (by decide)).graph.L = 1
    rw [thetaFamily_term_swap]
    change Nat.card (Empty ⊕ Unit) = 1
    simp

/-- The skein relation of the relative example, in the relative skein algebra: the edge with the
graph with two vertices and two edges beside it is the edge with the two loops minus the edge
with the loop `p 0 · p 1`. -/
theorem relGraphSkeinAlgebra_of_theta (R : Type v) [CommRing R] (x₀ : X) {y : X × I}
    (p : Fin 2 → Path y y) :
    RelGraphSkeinAlgebra.of X R 2 x₀ (Quot.mk _
        ((RelGraphRep.straight x₀ 2).beside (GraphRep.thetaPaths p) (by decide))) =
      RelGraphSkeinAlgebra.of X R 2 x₀ (Quot.mk _ ((RelGraphRep.straight x₀ 2).beside
          ((GraphRep.loop (p 0)).union (GraphRep.loop (p 1))) (by decide))) -
        RelGraphSkeinAlgebra.of X R 2 x₀ (Quot.mk _ ((RelGraphRep.straight x₀ 2).beside
          (GraphRep.loop ((p 0).trans (p 1))) (by decide))) := by
  have h := relGraphSkeinAlgebra_of_family R
    (relFamilyBeside (RelGraphRep.straight x₀ 2) (thetaFamily p) (by decide))
  rw [univ_perm_fin_two, Finset.sum_pair swap_ne_one.symm, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide), Units.val_one, one_zsmul, Units.val_neg, Units.val_one,
    neg_one_zsmul, relFamilyBeside_term, relFamilyBeside_term, thetaFamily_term_one,
    thetaFamily_term_swap] at h
  exact h.trans (by abel)

/-- The evaluation at the trivial representation of the vertical edge with loops beside it and
nothing else, for `n = 2`: the identity matrix times `2` for every loop. -/
theorem stateMatrix_straight_beside (x₀ : X) (g : GraphRep (X × I) 2)
    (hV : IsEmpty g.graph.V) (hE : IsEmpty g.graph.E) :
    RelGraphIn.stateMatrix ℤ (Quot.mk _ ((RelGraphRep.straight x₀ 2).beside g (by decide))) =
      (2 : ℤ) ^ Nat.card g.graph.L • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have h1 : Sum.inl () = ((RelGraphRep.straight x₀ 2).beside g (by decide)).firstEdge :=
    RelGraphRep.eq_firstEdge (f := (RelGraphRep.straight x₀ 2).beside g (by decide))
      (e := Sum.inl ()) rfl
  refine (RelGraphIn.stateMatrix_of_forall_eq ℤ _ ?_ ?_).trans ?_
  · rintro (v | v)
    · cases v
      exacts [Or.inl rfl, Or.inr rfl]
    · exact hV.elim v
  · rintro (e | e)
    · exact h1
    · exact hE.elim e
  · change ((2 : ℕ) : ℤ) ^ Nat.card (Empty ⊕ g.graph.L) • (1 : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [Nat.card_congr (Equiv.emptySum Empty g.graph.L), Nat.cast_ofNat]

/-- **The values of the relative example.**  There are an algebra map `φ` from the relative skein
algebra over the integers to the matrices of size `2`, the evaluation at the trivial
representation, and a family `F` of skein related graphs whose base is the vertical edge with the
graph with two vertices and two edges beside it, such that the values of `φ` at the classes of
the member of `F` at the identity (the edge with two loops), of its member at the transposition
(the edge with one loop) and of its base are `4`, `2` and `2 = 4 - 2`.  So none of the three
classes is zero and the sign of the permutation in the skein relation cannot be dropped. -/
theorem exists_evaluation_relSkeinFamily_theta (x₀ : X) {y : X × I} (p : Fin 2 → Path y y) :
    ∃ (φ : RelGraphSkeinAlgebra X ℤ 2 x₀ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ)
      (F : RelSkeinFamily X x₀ 2),
      F.base = (RelGraphRep.straight x₀ 2).beside (GraphRep.thetaPaths p) (by decide) ∧
      ∀ i : Fin 3, φ (RelGraphSkeinAlgebra.of X ℤ 2 x₀
        (Quot.mk _ (![F.term 1, F.term (Equiv.swap 0 1), F.base] i))) = ![4, 2, 2] i := by
  have h1 : stateEval ℤ 2 x₀ (RelGraphSkeinAlgebra.of X ℤ 2 x₀ (Quot.mk _
      ((RelGraphRep.straight x₀ 2).beside ((GraphRep.loop (p 0)).union (GraphRep.loop (p 1)))
        (by decide)))) = 4 := by
    refine (stateEval_of ℤ 2 x₀ _).trans ((stateMatrix_straight_beside x₀ _
      (inferInstanceAs (IsEmpty (Empty ⊕ Empty)))
      (inferInstanceAs (IsEmpty (Empty ⊕ Empty)))).trans ?_)
    change (2 : ℤ) ^ Nat.card (Unit ⊕ Unit) • (1 : Matrix (Fin 2) (Fin 2) ℤ) = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, zsmul_one]
    norm_num
  have h2 : stateEval ℤ 2 x₀ (RelGraphSkeinAlgebra.of X ℤ 2 x₀ (Quot.mk _
      ((RelGraphRep.straight x₀ 2).beside (GraphRep.loop ((p 0).trans (p 1)))
        (by decide)))) = 2 := by
    refine (stateEval_of ℤ 2 x₀ _).trans ((stateMatrix_straight_beside x₀ _
      (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty))).trans ?_)
    change (2 : ℤ) ^ Nat.card Unit • (1 : Matrix (Fin 2) (Fin 2) ℤ) = 2
    rw [Nat.card_unique, pow_one, zsmul_one]
    norm_num
  have h3 : stateEval ℤ 2 x₀ (RelGraphSkeinAlgebra.of X ℤ 2 x₀ (Quot.mk _
      ((RelGraphRep.straight x₀ 2).beside (GraphRep.thetaPaths p) (by decide)))) = 2 := by
    have hsub : ∀ a b : RelGraphSkeinAlgebra X ℤ 2 x₀,
        stateEval ℤ 2 x₀ (a - b) = stateEval ℤ 2 x₀ a - stateEval ℤ 2 x₀ b :=
      fun a b ↦ map_sub (stateEval ℤ 2 x₀) a b
    refine (congrArg (stateEval ℤ 2 x₀) (relGraphSkeinAlgebra_of_theta ℤ x₀ p)).trans
      ((hsub _ _).trans ?_)
    rw [h1, h2]
    norm_num
  have hi : ∀ i : Fin 3, (i = 0 ∨ i = 1) ∨ i = 2 := by decide
  refine ⟨stateEval ℤ 2 x₀, relFamilyBeside (RelGraphRep.straight x₀ 2) (thetaFamily p) (by decide),
    rfl, fun i ↦ ?_⟩
  rcases hi i with (rfl | rfl) | rfl
  · exact (congrArg (fun g ↦ stateEval ℤ 2 x₀ (RelGraphSkeinAlgebra.of X ℤ 2 x₀ (Quot.mk _
      ((RelGraphRep.straight x₀ 2).beside g (by decide))))) (thetaFamily_term_one p)).trans h1
  · exact (congrArg (fun g ↦ stateEval ℤ 2 x₀ (RelGraphSkeinAlgebra.of X ℤ 2 x₀ (Quot.mk _
      ((RelGraphRep.straight x₀ 2).beside g (by decide))))) (thetaFamily_term_swap p)).trans h2
  · exact h3

end Skein.SkeinFamilySanity

/-!
# Tests for the skein algebra of graphs

`Skein.GraphSkeinAlgebra X R n` and the class `Skein.GraphSkeinAlgebra.of` of a graph in it.

* The two relations, the product and the unit.
* Renumbering the edges at a sink by a permutation multiplies the class by the sign of that
  permutation, wherever the sink is the sink of a family of skein related graphs.
* The algebra is spanned by the classes of graphs.
* The evaluation at the trivial representation is a homomorphism of algebras to `R`; it takes the
  value `n ^ k` at `k` circles, so the algebra is not zero and a circle is neither `0` nor `1`.
-/

namespace Skein.GraphSkeinAlgebraSanity

universe u v

open SikoraGraph CellMap unitInterval

variable {X : Type u} [TopologicalSpace X] (R : Type v) [CommRing R] {n : ℕ}

/-- The product in the skein algebra of the classes of two graphs is the class of their disjoint
sum. -/
theorem of_union (f g : GraphRep X n) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (f.union g)) =
      GraphSkeinAlgebra.of X R n (Quot.mk _ f) * GraphSkeinAlgebra.of X R n (Quot.mk _ g) :=
  (congrArg (RingQuot.mkAlgHom R (skeinRel X R n)) (GraphAlgebraSanity.of_union R n f g)).trans
    (map_mul (RingQuot.mkAlgHom R (skeinRel X R n)) _ _)

/-- The class of the empty graph is the unit of the skein algebra. -/
theorem of_empty :
    GraphSkeinAlgebra.of X R n (Quot.mk _ GraphRep.empty) = (1 : GraphSkeinAlgebra X R n) :=
  (congrArg (RingQuot.mkAlgHom R (skeinRel X R n)) (GraphAlgebraSanity.of_emptyRep R n)).trans
    (map_one (RingQuot.mkAlgHom R (skeinRel X R n)))

/-- The skein relation at a source and a sink with the same image. -/
theorem of_family (F : SkeinFamily X n) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ F.base) =
      ∑ τ, (Equiv.Perm.sign τ : ℤ) • GraphSkeinAlgebra.of X R n (Quot.mk _ (F.term τ)) := by
  have h := RingQuot.mkAlgHom_rel R (s := skeinRel X R n) (Or.inl ⟨F, rfl, rfl⟩)
  rw [map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun τ _ ↦ map_zsmul (RingQuot.mkAlgHom R (skeinRel X R n)) _ _)

/-- A circle along a constant path is `n`. -/
theorem of_loopGraph_one (x₀ : X) :
    GraphSkeinAlgebra.of X R n (loopGraph n (1 : FundamentalGroup.Concat X x₀)) =
      (n : GraphSkeinAlgebra X R n) :=
  (RingQuot.mkAlgHom_rel R (s := skeinRel X R n) (Or.inr ⟨x₀, rfl, rfl⟩)).trans
    (map_natCast (RingQuot.mkAlgHom R (skeinRel X R n)) n)

/-- A circle along a loop that contracts to a point is `n`. -/
theorem of_loop_of_homotopic_refl {x₀ : X} {p : Path x₀ x₀}
    (h : p.Homotopic (Path.refl x₀)) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (GraphRep.loop p)) = (n : GraphSkeinAlgebra X R n) := by
  refine (congrArg (GraphSkeinAlgebra.of X R n) (GraphRep.loop_eq_of_homotopic ?_)).trans
    (of_loopGraph_one R x₀)
  exact h.trans (Quotient.exact (s := Path.Homotopic.setoid x₀ x₀) (Quotient.out_eq _)).symm

/-- The classes of the graphs span the skein algebra. -/
theorem span_range_of :
    Submodule.span R (Set.range (GraphSkeinAlgebra.of X R n)) = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (skeinRel X R n) a
  have key : Submodule.span R (Set.range (GraphAlgebra.of X R n)) ≤
      (Submodule.span R (Set.range (GraphSkeinAlgebra.of X R n))).comap
        (RingQuot.mkAlgHom R (skeinRel X R n)).toLinearMap :=
    Submodule.span_le.2 fun _ ⟨c, hc⟩ ↦ Submodule.subset_span ⟨c, hc ▸ rfl⟩
  rw [GraphAlgebraSanity.span_range_of R n] at key
  exact key (Submodule.mem_top (x := b))

/-! ### Renumbering at a sink -/

/-- The numbering `k + 1 ↦ τ k + 1` of `1, …, n`, extended by the identity. -/
def permNumber (τ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then τ ⟨k - 1, by omega⟩ + 1 else k

theorem permNumber_bijOn (τ : Equiv.Perm (Fin n)) :
    Set.BijOn (permNumber τ) (Set.Icc 1 n) (Set.Icc 1 n) := by
  refine ⟨fun k hk ↦ ?_, fun k hk l hl h ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : 1 ≤ k ∧ k ≤ n := hk
    rw [permNumber, dif_pos hk']
    exact ⟨Nat.le_add_left 1 _, (τ _).isLt⟩
  · have hk' : 1 ≤ k ∧ k ≤ n := hk
    have hl' : 1 ≤ l ∧ l ≤ n := hl
    rw [permNumber, dif_pos hk', permNumber, dif_pos hl'] at h
    have h' := congrArg Fin.val (τ.injective (Fin.ext (Nat.add_right_cancel h)))
    change k - 1 = l - 1 at h'
    omega
  · have hk' : 1 ≤ k ∧ k ≤ n := hk
    let j := τ.symm ⟨k - 1, by omega⟩
    have hj : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n := ⟨Nat.le_add_left 1 _, j.isLt⟩
    refine ⟨j + 1, hj, ?_⟩
    rw [permNumber, dif_pos hj]
    have : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel _ _)
    rw [this, τ.apply_symm_apply]
    exact Nat.sub_add_cancel hk'.1

theorem ncard_ends_of_isSink {D : SikoraGraph} {v : D.V} (hv : D.IsSink n v) :
    Set.ncard {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} = n := by
  have hS : {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} =
      (fun e ↦ (e, true)) '' {e | D.tgt e = v} := by
    ext ⟨e, b⟩
    cases b
    · simp [hv.2 e]
    · simp
  rw [hS, Set.ncard_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1]
  exact hv.1

theorem ncard_ends_of_isSource {D : SikoraGraph} {v : D.V} (hv : D.IsSource n v) :
    Set.ncard {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} = n := by
  have hS : {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} =
      (fun e ↦ (e, false)) '' {e | D.src e = v} := by
    ext ⟨e, b⟩
    cases b
    · simp
    · simp [hv.2 e]
  rw [hS, Set.ncard_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1]
  exact hv.1

theorem ncard_ends (f : GraphRep X n) (v : f.graph.V) :
    Set.ncard {h : f.graph.E × Bool |
      (bif h.2 then f.graph.tgt h.1 else f.graph.src h.1) = v} = n :=
  (f.isGn v).elim ncard_ends_of_isSource ncard_ends_of_isSink

theorem incidenceIndex_mem_Icc (f : GraphRep X n) (h : f.graph.E × Bool) :
    f.graph.incidenceIndex h ∈ Set.Icc 1 n :=
  Eq.subst (motive := fun k ↦ f.graph.incidenceIndex h ∈ Set.Icc 1 k) (ncard_ends f _)
    ((f.graph.incidenceIndex_bijOn (f.graph.vertexOf h)).mapsTo rfl)

open scoped Classical in
/-- The graph `D` with the numbers at the `n`-valent vertex `v` permuted by `τ`. -/
def renumber (D : SikoraGraph) (v : D.V)
    (hv : Set.ncard {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} = n)
    (τ : Equiv.Perm (Fin n)) : SikoraGraph where
  V := D.V
  E := D.E
  L := D.L
  src := D.src
  tgt := D.tgt
  incidenceIndex h := if D.vertexOf h = v then permNumber τ (D.incidenceIndex h)
    else D.incidenceIndex h
  incidenceIndex_bijOn u := by
    have h0 := D.incidenceIndex_bijOn u
    by_cases hu : u = v
    · subst hu
      rw [hv] at h0 ⊢
      refine ((permNumber_bijOn τ).comp h0).congr fun h hh ↦ ?_
      exact (if_pos (show D.vertexOf h = u from hh)).symm
    · refine h0.congr fun h hh ↦ ?_
      exact (if_neg fun h' ↦ hu ((show D.vertexOf h = u from hh).symm.trans h')).symm

/-- The graph `f` with the numbers at its vertex `v` permuted by `τ`, with the same map. -/
def renumberedAt (f : GraphRep X n) (v : f.graph.V) (τ : Equiv.Perm (Fin n)) : GraphRep X n where
  graph := renumber f.graph v (ncard_ends f v) τ
  isGn := f.isGn
  map := liftCells (D := renumber f.graph v (ncard_ends f v) τ)
    ⟨fun a : f.graph.Cells ↦ f.map (Quot.mk _ a), f.map.continuous.comp continuous_quot_mk⟩
    fun _ _ h ↦ by
    cases h with
    | src e => exact congrArg f.map (Quot.sound (SikoraGraph.Glue.src (D := f.graph) e))
    | tgt e => exact congrArg f.map (Quot.sound (SikoraGraph.Glue.tgt (D := f.graph) e))
    | loop l => exact congrArg f.map (Quot.sound (SikoraGraph.Glue.loop (D := f.graph) l))

theorem renumberedAt_index_of_ne (f : GraphRep X n) (v : f.graph.V) (τ : Equiv.Perm (Fin n))
    (h : f.graph.E × Bool) (hh : f.graph.vertexOf h ≠ v) :
    (renumberedAt f v τ).graph.incidenceIndex h = f.graph.incidenceIndex h := by
  classical
  exact if_neg hh

/-- At `v` the edge numbered `i + 1` gets the number `τ i + 1`. -/
theorem renumberedAt_index_iff (f : GraphRep X n) (v : f.graph.V) (τ : Equiv.Perm (Fin n))
    (h : f.graph.E × Bool) (hh : f.graph.vertexOf h = v) (i : Fin n) :
    (renumberedAt f v τ).graph.incidenceIndex h = τ i + 1 ↔
      f.graph.incidenceIndex h = i + 1 := by
  classical
  have hb : 1 ≤ f.graph.incidenceIndex h ∧ f.graph.incidenceIndex h ≤ n :=
    incidenceIndex_mem_Icc f h
  have hv : (renumberedAt f v τ).graph.incidenceIndex h =
      τ ⟨f.graph.incidenceIndex h - 1, by omega⟩ + 1 := by
    refine (if_pos hh).trans ?_
    rw [permNumber, dif_pos hb]
  rw [hv]
  refine ⟨fun e ↦ ?_, fun e ↦ congrArg (fun k : Fin n ↦ (τ k : ℕ) + 1) (Fin.ext ?_)⟩
  · have h' := congrArg Fin.val (τ.injective (Fin.ext (Nat.add_right_cancel e)))
    change f.graph.incidenceIndex h - 1 = (i : ℕ) at h'
    omega
  · change f.graph.incidenceIndex h - 1 = (i : ℕ)
    omega

/-- If renumbering at `v` turns the coupon `c ρ` into the coupon `ρ` of a family, the class of
the base is multiplied by the sign that relates them. -/
theorem of_renumberedAt_family (F : SkeinFamily X n) (v : F.base.graph.V)
    (hv : v = F.w ∨ v = F.v) (τ : Equiv.Perm (Fin n))
    (c : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (hc : ∀ ρ, Equiv.Perm.sign ρ = Equiv.Perm.sign τ * Equiv.Perm.sign (c ρ))
    (hJ : ∀ (ρ : Equiv.Perm (Fin n)) (e e' : F.base.graph.E),
      (ofMap (renumberedAt F.base v τ).graph (renumberedAt F.base v τ).map).couponJoins n ρ
          F.w F.v e e' ↔
        (ofMap F.base.graph F.base.map).couponJoins n (c ρ) F.w F.v e e') :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (renumberedAt F.base v τ)) =
      (Equiv.Perm.sign τ : ℤ) • GraphSkeinAlgebra.of X R n (Quot.mk _ F.base) := by
  classical
  let F' : SkeinFamily X n :=
    { base := renumberedAt F.base v τ
      w := F.w
      v := F.v
      ne := F.ne
      isSource := F.isSource
      isSink := F.isSink
      map_eq := F.map_eq
      term := fun ρ ↦ F.term (c ρ)
      isRegluing := fun ρ ↦ by
        obtain ⟨vert, strand, param, loop, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
          F.isRegluing (c ρ)
        refine ⟨vert, strand, param, loop, a1, a2, a3, a4, a5, fun e e' h ↦ ?_,
          fun e e' h ↦ a7 e e' ((hJ ρ e e').1 h), fun e he ↦ ?_, fun e he ↦ ?_, a10, a11, a12⟩
        · exact Relation.EqvGen.mono (fun a b hab ↦ (hJ ρ a b).2 hab) _ _ (a6 e e' h)
        · obtain ⟨a, b1, b2, b3, b4⟩ := a8 e he
          exact ⟨a, b1, b2, b3, b4.trans (renumberedAt_index_of_ne F.base v τ (e, false) fun h ↦
            he (hv.elim (fun hw ↦ Or.inl (h.trans hw)) fun hw ↦ Or.inr (h.trans hw))).symm⟩
        · obtain ⟨a, b1, b2, b3, b4⟩ := a9 e he
          exact ⟨a, b1, b2, b3, b4.trans (renumberedAt_index_of_ne F.base v τ (e, true) fun h ↦
            he (hv.elim (fun hw ↦ Or.inl (h.trans hw)) fun hw ↦ Or.inr (h.trans hw))).symm⟩ }
  refine (of_family R F').trans ?_
  rw [of_family R F, Finset.smul_sum]
  refine Fintype.sum_equiv c _ _ fun ρ ↦ ?_
  rw [smul_smul, ← Units.val_mul, ← hc]

/-- **Renumbering at the sink of a family gives the sign.** -/
theorem of_renumberedAt_sink (F : SkeinFamily X n) (τ : Equiv.Perm (Fin n)) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (renumberedAt F.base F.v τ)) =
      (Equiv.Perm.sign τ : ℤ) • GraphSkeinAlgebra.of X R n (Quot.mk _ F.base) := by
  refine of_renumberedAt_family R F F.v (Or.inr rfl) τ (Equiv.mulRight τ) (fun ρ ↦ ?_)
    fun ρ e e' ↦ ⟨?_, ?_⟩
  · rw [Equiv.coe_mulRight, map_mul, mul_comm (Equiv.Perm.sign ρ), ← mul_assoc,
      Int.units_mul_self, one_mul]
  · rintro ⟨h1, h2, i, h3, h4⟩
    have h3' : (renumberedAt F.base F.v τ).graph.incidenceIndex (e, true) =
        τ (τ.symm i) + 1 := by
      rw [τ.apply_symm_apply]; exact h3
    refine ⟨h1, h2, τ.symm i, (renumberedAt_index_iff F.base F.v τ (e, true) h1 _).1 h3', ?_⟩
    rw [Equiv.coe_mulRight, Equiv.Perm.mul_apply, τ.apply_symm_apply]
    exact (renumberedAt_index_of_ne F.base F.v τ (e', false)
      fun h ↦ F.ne (h2.symm.trans h)).symm.trans h4
  · rintro ⟨h1, h2, i, h3, h4⟩
    exact ⟨h1, h2, τ i, (renumberedAt_index_iff F.base F.v τ (e, true) h1 i).2 h3,
      (renumberedAt_index_of_ne F.base F.v τ (e', false) fun h ↦ F.ne (h2.symm.trans h)).trans h4⟩

/-- **Renumbering at the source of a family gives the sign.** -/
theorem of_renumberedAt_source (F : SkeinFamily X n) (τ : Equiv.Perm (Fin n)) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (renumberedAt F.base F.w τ)) =
      (Equiv.Perm.sign τ : ℤ) • GraphSkeinAlgebra.of X R n (Quot.mk _ F.base) := by
  refine of_renumberedAt_family R F F.w (Or.inl rfl) τ (Equiv.mulLeft τ⁻¹) (fun ρ ↦ ?_)
    fun ρ e e' ↦ ⟨?_, ?_⟩
  · rw [Equiv.coe_mulLeft, map_mul, Equiv.Perm.sign_inv, ← mul_assoc, Int.units_mul_self,
      one_mul]
  · rintro ⟨h1, h2, i, h3, h4⟩
    have h4' : (renumberedAt F.base F.w τ).graph.incidenceIndex (e', false) =
        τ (τ.symm (ρ i)) + 1 := by
      rw [τ.apply_symm_apply]; exact h4
    exact ⟨h1, h2, i, (renumberedAt_index_of_ne F.base F.w τ (e, true)
      fun h ↦ F.ne (h.symm.trans h1)).symm.trans h3,
      (renumberedAt_index_iff F.base F.w τ (e', false) h2 _).1 h4'⟩
  · rintro ⟨h1, h2, i, h3, h4⟩
    refine ⟨h1, h2, i, (renumberedAt_index_of_ne F.base F.w τ (e, true)
      fun h ↦ F.ne (h.symm.trans h1)).trans h3, ?_⟩
    have h4' := (renumberedAt_index_iff F.base F.w τ (e', false) h2 _).2 h4
    rwa [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply τ, mul_inv_cancel,
      Equiv.Perm.one_apply] at h4'

/-- A source and a sink of a graph whose vertices all go to one point belong to a family of skein
related graphs. -/
theorem exists_family (f : GraphRep X n) (w v : f.graph.V) (hw : f.graph.IsSource n w)
    (hv : f.graph.IsSink n v) (hne : w ≠ v)
    (hpt : ∀ u, f.map (f.graph.vertex u) = f.map (f.graph.vertex v)) :
    ∃ F : SkeinFamily X n, F.base = f ∧ HEq F.w w ∧ HEq F.v v := by
  have key : ∀ κ : Equiv.Perm (Fin n), ∃ g : GraphRep X n,
      (ofMap f.graph f.map).IsRegluing {w, v}
        ((ofMap f.graph f.map).couponJoins n κ w v) g.graph g.map := by
    intro κ
    obtain ⟨h1, h2, h3, h4⟩ := couponJoins_spec (ofMap f.graph f.map) κ hw hv hne
    obtain ⟨D, ⟨J⟩, hGn⟩ := Regluing.exists_of_join f.graph {w, v}
      ((ofMap f.graph f.map).couponJoins n κ w v) h1 h2
      (fun x y hxy ↦ ⟨Set.mem_insert_of_mem _ hxy.1, hxy.2.1 ▸ Set.mem_insert _ _⟩) h3 h4
    obtain ⟨m, hV, hE, hL⟩ := J.exists_map f.map (f.map (f.graph.vertex v)) fun u _ ↦ hpt u
    exact ⟨⟨D, hGn n f.isGn, m⟩, J.isRegluing f.map m hV hE hL⟩
  choose g hg using key
  exact ⟨⟨f, w, v, hne, hw, hv, hpt w, g, hg⟩, rfl, HEq.rfl, HEq.rfl⟩

/-- The signed rule for a graph with all vertices at one point. -/
theorem of_renumberedAt_of_map_eq (f : GraphRep X n) (hn : 0 < n) (v : f.graph.V)
    (τ : Equiv.Perm (Fin n))
    (hpt : ∀ u, f.map (f.graph.vertex u) = f.map (f.graph.vertex v)) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (renumberedAt f v τ)) =
      (Equiv.Perm.sign τ : ℤ) • GraphSkeinAlgebra.of X R n (Quot.mk _ f) := by
  rcases f.isGn v with hv | hv
  · obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (hv.1.symm ▸ hn.ne')
    have ht : f.graph.IsSink n (f.graph.tgt e) :=
      (f.isGn (f.graph.tgt e)).resolve_left fun h ↦ h.2 e rfl
    obtain ⟨F, rfl, hw', -⟩ := exists_family f v (f.graph.tgt e) hv ht (fun h ↦ hv.2 e h.symm)
      fun u ↦ (hpt u).trans (hpt (f.graph.tgt e)).symm
    cases hw'
    exact of_renumberedAt_source R F τ
  · obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (hv.1.symm ▸ hn.ne')
    have hw : f.graph.IsSource n (f.graph.src e) :=
      (f.isGn (f.graph.src e)).resolve_right fun h ↦ h.2 e rfl
    obtain ⟨F, rfl, -, hv'⟩ := exists_family f (f.graph.src e) v hw hv (hv.2 e) hpt
    cases hv'
    exact of_renumberedAt_sink R F τ

/-- **Renumbering at any vertex gives the sign.**  In a path connected space, for positive `n`,
permuting the numbers at a vertex of any graph by `τ` multiplies its class by the sign of `τ`:
the relation is a consequence of the two relations of the algebra. -/
theorem of_renumberedAt [PathConnectedSpace X] (hn : 0 < n) (f : GraphRep X n) (v : f.graph.V)
    (τ : Equiv.Perm (Fin n)) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ (renumberedAt f v τ)) =
      (Equiv.Perm.sign τ : ℤ) • GraphSkeinAlgebra.of X R n (Quot.mk _ f) := by
  let x₀ : X := f.map (f.graph.vertex v)
  let a : ∀ u, Path x₀ (f.map (f.graph.vertex u)) := fun u ↦ PathConnectedSpace.somePath _ _
  let b : ∀ l, Path x₀ (f.map (f.graph.cellPoint (.inr l) 0)) := fun l ↦
    PathConnectedSpace.somePath _ _
  rw [GraphRep.mk_eq_atBase f a b, GraphRep.mk_eq_atBase (renumberedAt f v τ) a b]
  refine Eq.trans (congrArg (GraphSkeinAlgebra.of X R n) ?_)
    (of_renumberedAt_of_map_eq R (GraphRep.atBase f.graph f.isGn _ _) hn v τ fun u ↦ rfl)
  refine Quot.sound ⟨SikoraGraph.Iso.refl _, ?_⟩
  refine (congrArg₂ ContinuousMap.Homotopic ?_ rfl).mpr (ContinuousMap.Homotopic.refl _)
  exact ContinuousMap.ext (Quot.ind fun c ↦ by rcases c with u | ⟨d, t⟩ | ⟨l, t⟩ <;> rfl)

/-! ### The evaluation at the trivial representation -/

/-- The weight of a vertex at which the edge numbered `k + 1` has the colour `g k`. -/
theorem innerWeight_range (s₀ : Bool) (g : Fin n → Fin n) :
    innerWeight R (Set.range fun i : Fin n ↦ ((i : ℕ) + 1, s₀, g i)) =
      Matrix.det (Matrix.of fun k j : Fin n ↦ boole R (g k = j)) := by
  rw [innerWeight]
  refine congrArg Matrix.det (congrArg Matrix.of (funext fun k ↦ funext fun j ↦ ?_))
  refine boole_congr ⟨?_, fun h ↦ ⟨s₀, k, congrArg (fun x ↦ ((k : ℕ) + 1, s₀, x)) h⟩⟩
  rintro ⟨s, i, hi⟩
  have h1 : (i : ℕ) + 1 = k + 1 := (Prod.mk.inj hi).1
  have h3 : g i = j := (Prod.mk.inj (Prod.mk.inj hi).2).2
  rw [← Fin.ext (Nat.succ_injective h1)]
  exact h3

/-- The evaluation of a graph with trivial holonomy. -/
def value (n : ℕ) (D : SikoraGraph) : R :=
  (n : R) ^ Nat.card D.L * ∑ᶠ c : D.E → Fin n, ∏ᶠ v : D.V, innerWeight R (D.colourAt c v)

theorem value_iso {D D' : SikoraGraph} (φ : Iso D D') : value R n D = value R n D' := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  have := Fintype.ofFinite D'.E
  have := Fintype.ofFinite D'.V
  unfold value
  rw [Nat.card_congr φ.L, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype]
  congr 1
  refine (Fintype.sum_equiv (Equiv.arrowCongr φ.E (Equiv.refl (Fin n))).symm _ _ fun c ↦ ?_).symm
  refine (Fintype.prod_equiv φ.V _ _ fun v ↦ ?_).symm
  exact congrArg _ (colourAt_iso φ c v).symm

/-- A graph without vertices and edges has the value `n` to the number of its circles. -/
theorem value_of_isEmpty (D : SikoraGraph) [IsEmpty D.V] [IsEmpty D.E] :
    value R n D = (n : R) ^ Nat.card D.L := by
  classical
  have := Fintype.ofFinite D.E
  rw [value, finsum_eq_sum_of_fintype]
  simp only [finprod_of_isEmpty]
  rw [Fintype.sum_unique, mul_one]

/-- A sum over the functions on a disjoint sum of a product of a function of each restriction. -/
theorem finsum_comp_sum {A B : Type*} [Finite A] [Finite B] (F : (A → Fin n) → R)
    (F' : (B → Fin n) → R) :
    ∑ᶠ c : A ⊕ B → Fin n, F (c ∘ Sum.inl) * F' (c ∘ Sum.inr) = (∑ᶠ a, F a) * ∑ᶠ b, F' b := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact (Equiv.sumArrowEquivProdArrow A B (Fin n)).sum_comp fun p ↦ F p.1 * F' p.2

theorem value_of_isRegluing_union {f g h : GraphRep X n}
    (hr : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅ (fun _ _ ↦ False)
      h.graph h.map) :
    value R n h.graph = value R n f.graph * value R n g.graph := by
  classical
  have := Fintype.ofFinite f.graph.E
  have := Fintype.ofFinite g.graph.E
  have hs := sum_colourAt_of_isRegluing (R := R) (n := n) hr (fun e he ↦ he.elim) (fun e he ↦ he.elim)
    (innerWeight R)
  have hp : ∀ c : f.graph.E ⊕ g.graph.E → Fin n,
      boole R (∀ e e' : f.graph.E ⊕ g.graph.E, False → c e = c e') *
        ∏ᶠ v : f.graph.V ⊕ g.graph.V, offAt ∅
          (fun v ↦ innerWeight R ((f.graph.sum g.graph).colourAt c v)) v =
      (∏ᶠ v, innerWeight R (f.graph.colourAt (c ∘ Sum.inl) v)) *
        ∏ᶠ v, innerWeight R (g.graph.colourAt (c ∘ Sum.inr) v) := by
    intro c
    rw [boole_of_true fun _ _ h ↦ h.elim, one_mul, ← finprod_sum_elim]
    refine finprod_congr fun v ↦ ?_
    refine (offAt_of_notMem (∅ : Set (f.graph.V ⊕ g.graph.V)) _ (Set.notMem_empty v)).trans ?_
    rcases v with v | v
    · exact congrArg _ (colourAt_sum_inl f.graph g.graph c v)
    · exact congrArg _ (colourAt_sum_inr f.graph g.graph c v)
  refine hs.trans ?_
  rw [show ((ofMap f.graph f.map).union (ofMap g.graph g.map)).1.L = (f.graph.L ⊕ g.graph.L)
    from rfl, Nat.card_sum, pow_add]
  unfold value
  rw [mul_mul_mul_comm]
  exact congrArg _ ((finsum_congr hp).trans (finsum_comp_sum R
    (fun x : f.graph.E → Fin n ↦ ∏ᶠ v, innerWeight R (f.graph.colourAt x v))
    fun y : g.graph.E → Fin n ↦ ∏ᶠ v, innerWeight R (g.graph.colourAt y v)))

theorem value_of_family (F : SkeinFamily X n) :
    value R n F.base.graph =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • value R n (F.term τ).graph := by
  classical
  obtain ⟨out, hout, hout', hcolw⟩ := exists_numbering (n := n) false F.isSource.1 F.isSource.2
  obtain ⟨inn, hinn, hinn', hcolv⟩ := exists_numbering (n := n) true F.isSink.1 F.isSink.2
  have hJ : ∀ (τ : Equiv.Perm (Fin n)) (c : F.base.graph.E → Fin n),
      (∀ e e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e e' → c e = c e') ↔
        ∀ i, c (inn i) = c (out (τ i)) := by
    intro τ c
    constructor
    · intro h i
      exact h _ _ ⟨(hinn i).1, (hout (τ i)).1, i, (hinn i).2, (hout (τ i)).2⟩
    · rintro h e e' ⟨h1, h2, i, h3, h4⟩
      obtain ⟨i₁, rfl⟩ := hinn' e h1
      obtain ⟨i₂, rfl⟩ := hout' e' h2
      have e1 : i₁ = i := Fin.ext (Nat.succ_injective ((hinn i₁).2.symm.trans h3))
      have e2 : i₂ = τ i := Fin.ext (Nat.succ_injective ((hout i₂).2.symm.trans h4))
      rw [e1, e2]
      exact h i
  have hterm : ∀ τ : Equiv.Perm (Fin n), value R n (F.term τ).graph =
      (n : R) ^ Nat.card F.base.graph.L * ∑ᶠ c : F.base.graph.E → Fin n,
        boole R (∀ i, c (inn i) = c (out (τ i))) *
          ∏ᶠ u : F.base.graph.V, offAt {F.w, F.v}
            (fun u ↦ innerWeight R (F.base.graph.colourAt c u)) u := by
    intro τ
    have H1 : ∀ e, F.base.graph.src e ∈ ({F.w, F.v} : Set F.base.graph.V) →
        ∃ e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e' e := by
      rintro e (he | he)
      · obtain ⟨i, rfl⟩ := hout' e he
        refine ⟨inn (τ.symm i), (hinn _).1, he, τ.symm i, (hinn _).2, ?_⟩
        rw [τ.apply_symm_apply]
        exact (hout i).2
      · exact absurd he (F.isSink.2 e)
    have H2 : ∀ e, F.base.graph.tgt e ∈ ({F.w, F.v} : Set F.base.graph.V) →
        ∃ e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e e' := by
      rintro e (he | he)
      · exact absurd he (F.isSource.2 e)
      · obtain ⟨i, rfl⟩ := hinn' e he
        exact ⟨out (τ i), he, (hout _).1, i, (hinn i).2, (hout _).2⟩
    refine (sum_colourAt_of_isRegluing (F.isRegluing τ) H1 H2 (innerWeight R)).trans ?_
    exact congrArg _ (finsum_congr fun c ↦ congrArg (· * _) (boole_congr (hJ τ c)))
  have hbase : ∀ c : F.base.graph.E → Fin n,
      ∏ᶠ u, innerWeight R (F.base.graph.colourAt c u) =
        ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) •
          (boole R (∀ i, c (inn i) = c (out (τ i))) *
            ∏ᶠ u : F.base.graph.V, offAt {F.w, F.v}
              (fun u ↦ innerWeight R (F.base.graph.colourAt c u)) u) := by
    intro c
    rw [prod_eq_mul_mul_prod_offAt F.ne _ _ fun _ _ _ ↦ rfl, hcolw c, hcolv c,
      innerWeight_range R false fun i ↦ c (out i),
      innerWeight_range R true fun i ↦ c (inn i), det_boole_mul_det_boole,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ ↦ smul_mul_assoc _ _ _
  have := Fintype.ofFinite F.base.graph.E
  simp only [hterm]
  unfold value
  rw [finsum_congr hbase, finsum_eq_sum_of_fintype, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [finsum_eq_sum_of_fintype, ← Finset.smul_sum, mul_smul_comm]

/-- The value of a class of graphs in `X`. -/
def valueIn : GraphIn X n → R :=
  Quot.lift (fun f : GraphRep X n ↦ value R n f.graph) fun _ _ ⟨φ, _⟩ ↦ value_iso R φ

/-- The evaluation at the trivial representation on the algebra of graphs. -/
def valueHom : GraphAlgebra X R n →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval (valueIn R), by
    rintro p q (⟨f, g, h, hr, rfl, rfl⟩ | ⟨h, hV, hE, hL, rfl, rfl⟩)
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact value_of_isRegluing_union R hr
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      exact (value_of_isEmpty R h.graph).trans (by rw [Nat.card_of_isEmpty, pow_zero])⟩

theorem valueHom_of (c : GraphIn X n) :
    valueHom R (GraphAlgebra.of X R n c) = valueIn R c := by
  rw [valueHom, GraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, MvPolynomial.aeval_X]

/-- **The evaluation at the trivial representation**: an algebra map from the skein algebra to `R`
that takes a graph to the signed number of its admissible colourings, times `n` for each circle. -/
theorem exists_value :
    ∃ φ : GraphSkeinAlgebra X R n →ₐ[R] R, ∀ f : GraphRep X n,
      φ (GraphSkeinAlgebra.of X R n (Quot.mk _ f)) = value R n f.graph := by
  let φ : RingQuot (skeinRel X R n) →ₐ[R] R := RingQuot.liftAlgHom R ⟨valueHom R, by
    rintro p q (⟨F, rfl, rfl⟩ | ⟨x₀, rfl, rfl⟩)
    · refine (valueHom_of R _).trans ((value_of_family R F).trans ?_)
      rw [map_sum]
      exact Finset.sum_congr rfl fun τ _ ↦
        ((map_zsmul (valueHom R) (Equiv.Perm.sign τ : ℤ)
          (GraphAlgebra.of X R n (Quot.mk _ (F.term τ)))).trans
            (congrArg _ (valueHom_of R _))).symm
    · refine (valueHom_of R _).trans (Eq.trans ?_ (map_natCast (valueHom R) n).symm)
      refine (@value_of_isEmpty R _ n circle ⟨fun v ↦ v.elim⟩ ⟨fun e ↦ e.elim⟩).trans ?_
      change (n : R) ^ Nat.card Unit = n
      rw [Nat.card_unique, pow_one]⟩
  exact ⟨φ, fun f ↦ (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (valueHom_of R _)⟩

/-- Over the integers a circle is `n` under an algebra map, so for `n ≥ 2` its class is neither
`0` nor `1`, and the algebra is not zero. -/
theorem of_loop_ne (hn : 2 ≤ n) {x₀ : X} (p : Path x₀ x₀) :
    GraphSkeinAlgebra.of X ℤ n (Quot.mk _ (GraphRep.loop p)) ≠ 0 ∧
      GraphSkeinAlgebra.of X ℤ n (Quot.mk _ (GraphRep.loop p)) ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_value (X := X) ℤ (n := n)
  have h : φ (GraphSkeinAlgebra.of X ℤ n (Quot.mk _ (GraphRep.loop p))) = n := by
    refine (hφ _).trans ((@value_of_isEmpty ℤ _ n circle ⟨fun v ↦ v.elim⟩
      ⟨fun e ↦ e.elim⟩).trans ?_)
    change (n : ℤ) ^ Nat.card Unit = n
    rw [Nat.card_unique, pow_one]
  constructor
  · intro h'
    rw [h', map_zero] at h
    omega
  · intro h'
    rw [h', map_one] at h
    omega

/-- Over the integers there is an algebra map that takes a circle to `n` and the unit to `1`. -/
theorem exists_hom_loop (x₀ : X) :
    ∃ φ : GraphSkeinAlgebra X ℤ n →ₐ[ℤ] ℤ,
      φ (GraphSkeinAlgebra.of X ℤ n (loopGraph n (1 : FundamentalGroup.Concat X x₀))) = n := by
  obtain ⟨φ, -⟩ := exists_value (X := X) ℤ (n := n)
  exact ⟨φ, by rw [of_loopGraph_one, map_natCast]⟩

/-- **The values of the example.**  An algebra map to the integers and a family of skein related
graphs with base the graph with two vertices and two edges along loops, with the values `4` at the
two circles, `2` at the one circle and `2 = 4 - 2` at the base: the sign of the permutation in the
skein relation cannot be dropped. -/
theorem exists_evaluation_skeinFamily_theta {x₁ : X} (p : Fin 2 → Path x₁ x₁) :
    ∃ (φ : GraphSkeinAlgebra X ℤ 2 →ₐ[ℤ] ℤ) (F : SkeinFamily X 2),
      F.base = GraphRep.thetaPaths p ∧
      ∀ i : Fin 3, φ (GraphSkeinAlgebra.of X ℤ 2
        (Quot.mk _ (![F.term 1, F.term (Equiv.swap 0 1), F.base] i))) = ![4, 2, 2] i := by
  obtain ⟨φ, hφ⟩ := exists_value (X := X) ℤ (n := 2)
  have hloop : ∀ {y : X} (q : Path y y),
      φ (GraphSkeinAlgebra.of X ℤ 2 (Quot.mk _ (GraphRep.loop q))) = 2 := by
    intro y q
    refine (hφ _).trans ((@value_of_isEmpty ℤ _ 2 circle ⟨fun v ↦ v.elim⟩
      ⟨fun e ↦ e.elim⟩).trans ?_)
    change ((2 : ℕ) : ℤ) ^ Nat.card Unit = 2
    rw [Nat.card_unique, pow_one, Nat.cast_ofNat]
  have h1 : φ (GraphSkeinAlgebra.of X ℤ 2
      (Quot.mk _ ((GraphRep.loop (p 0)).union (GraphRep.loop (p 1))))) = 4 := by
    rw [of_union, map_mul, hloop, hloop]
    rfl
  have h3 : φ (GraphSkeinAlgebra.of X ℤ 2 (Quot.mk _ (GraphRep.thetaPaths p))) = 2 := by
    rw [SkeinFamilySanity.graphSkeinAlgebra_of_theta, map_sub, map_mul, hloop, hloop, hloop]
    rfl
  have hi : ∀ i : Fin 3, (i = 0 ∨ i = 1) ∨ i = 2 := by decide
  refine ⟨φ, SkeinFamilySanity.thetaFamily p, rfl, fun i ↦ ?_⟩
  rcases hi i with (rfl | rfl) | rfl
  · exact (congrArg (fun g ↦ φ (GraphSkeinAlgebra.of X ℤ 2 (Quot.mk _ g)))
      (SkeinFamilySanity.thetaFamily_term_one p)).trans h1
  · exact (congrArg (fun g ↦ φ (GraphSkeinAlgebra.of X ℤ 2 (Quot.mk _ g)))
      (SkeinFamilySanity.thetaFamily_term_swap p)).trans (hloop _)
  · exact h3

/-- **A circle remembers its class.**  For every representation of the fundamental group of a path
connected space in `SL_n` there is an algebra map that takes the circle of `γ` to the trace of its
matrix. -/
theorem exists_hom_loopGraph [PathConnectedSpace X] {x₀ : X}
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) R) :
    ∃ φ : GraphSkeinAlgebra X R n →ₐ[R] R, ∀ γ : FundamentalGroup.Concat X x₀,
      φ (GraphSkeinAlgebra.of X R n (loopGraph n γ)) =
        Matrix.trace (ρ γ : Matrix (Fin n) (Fin n) R) := by
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  refine ⟨(Pi.evalAlgHom R (fun _ ↦ R) ρ).comp (SLnWeb.graphHom c), fun γ ↦ ?_⟩
  rw [AlgHom.comp_apply, SLnWeb.graphHom_of, Pi.evalAlgHom_apply, SLnWeb.graphValue_loopGraph]

/-- In the complement of the great circle of the 3-sphere some circle is not `2`. -/
theorem exists_of_loopGraph_ne (x : Knot.SphereTube.greatCircle.complement) :
    ∃ γ : FundamentalGroup.Concat Knot.SphereTube.greatCircle.complement x,
      GraphSkeinAlgebra.of Knot.SphereTube.greatCircle.complement ℤ 2 (loopGraph 2 γ) ≠ 2 := by
  obtain ⟨γ, hγ⟩ := (Knot.SphereTube.groupEquiv x).surjective (Multiplicative.ofAdd 1)
  let J : Matrix.SpecialLinearGroup (Fin 2) ℤ := -1
  let ρ : FundamentalGroup.Concat Knot.SphereTube.greatCircle.complement x →*
      Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    MonoidHom.mk' (fun g ↦ zpowersHom _ J (Knot.SphereTube.groupEquiv x g.unop)) fun a b ↦ by
      rw [MulOpposite.unop_mul, map_mul, mul_comm, map_mul]
  obtain ⟨φ, hφ⟩ := exists_hom_loopGraph (X := Knot.SphereTube.greatCircle.complement) ℤ ρ
  refine ⟨MulOpposite.op γ, fun h ↦ ?_⟩
  have key := hφ (MulOpposite.op γ)
  have hρ : ρ (MulOpposite.op γ) = J := by
    change zpowersHom _ J (Knot.SphereTube.groupEquiv x γ) = J
    rw [hγ]
    exact zpow_one J
  rw [h, hρ] at key
  have h2 : φ 2 = 2 := map_ofNat φ 2
  have h3 : Matrix.trace (J : Matrix (Fin 2) (Fin 2) ℤ) = -2 := by
    simp [J]
  exact absurd (h2.symm.trans (key.trans h3)) (by decide)

end Skein.GraphSkeinAlgebraSanity

end
