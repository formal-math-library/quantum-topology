/-
Tests for the nilHecke algebra on any number of strands.
-/
import Canon.RingTheory.NilHecke.Strands
import Canon.RingTheory.NilHecke.Idempotent
import Canon.Lemmas.NilHecke.BlockMonomial
import Canon.Lemmas.NilHecke.SmallPlus.Flip
import Canon.Lemmas.NilHecke.Staircase
import Canon.Lemmas.NilHecke.StrandDifferential
import Canon.Lemmas.NilHecke.StrandPDG
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the nilHecke algebra on `n` strands

On `m + 1` strands it is `NilHeckeAlgebra k m`, and with no strands the ground ring; dots and
crossings act on polynomials by multiplication and divided difference, so the algebra is not
commutative; a crossing has degree `-2` and not `0`.  Over a domain the monomials in the dots
times `δ_w` are a basis, the crossings span the nilCoxeter algebra with the basis `δ_w`, and
`NH_n` is the algebra of the endomorphisms of polynomials linear over the symmetric ones, a
matrix algebra of size `n!`; there are the two reflection symmetries.  For each residue `a`
modulo `p` the derivation with `x ↦ x²` and `δ ↦ a - (a + 1) x δ + (a - 1) y δ` exists, is
unique and has `p`-th power zero, and its second and third iterates on generators are computed.
-/

noncomputable section

namespace NilHecke

namespace StrandsSanity

open FreeAlgebra MvPolynomial

section Equiv

variable (k : Type) [CommRing k] (m : ℕ)

/-- The map to `NilHeckeAlgebra k m` on the generators. -/
def toNilHecke : StrandAlgebra k (m + 1) →ₐ[k] NilHeckeAlgebra k m :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
      (Sum.elim (NilHeckeAlgebra.x k) fun j : Fin m => NilHeckeAlgebra.u k j), by
    intro a b h
    induction h
    case dot_comm i i' =>
      simpa [NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.x_comm (R := k) i i')
    case crossing_sq j =>
      simpa [NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.u_sq (R := k) (n := m) j)
    case crossing_comm j j' h =>
      simpa [NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.u_comm (R := k) (n := m) j j' h)
    case crossing_braid j j' h =>
      simpa [NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.u_braid (R := k) (n := m) j j' h)
    case crossing_dot_comm j i hl hr =>
      simpa [NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.u_x_comm (R := k) (n := m) j i hl hr)
    case crossing_dot j =>
      simpa [leftStrand, rightStrand, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.u_x (R := k) (n := m) j)
    case dot_crossing j =>
      simpa [leftStrand, rightStrand, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, NilHeckeAlgebra.x, NilHeckeAlgebra.u] using RingQuot.mkAlgHom_rel k (NilHeckeAlgebra.Rel.x_u (R := k) (n := m) j)⟩

/-- The map from `NilHeckeAlgebra k m` on the generators. -/
def ofNilHecke : NilHeckeAlgebra k m →ₐ[k] StrandAlgebra k (m + 1) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
      (Sum.elim (dot k) fun j : Fin m => crossing (n := m + 1) k j), by
    intro a b h
    induction h
    case x_comm i i' =>
      simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.dot_comm (k := k) i i')
    case u_sq j =>
      simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_sq (k := k) (n := m + 1) j)
    case u_comm j j' h =>
      simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_comm (k := k) (n := m + 1) j j' h)
    case u_braid j j' h =>
      simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_braid (k := k) (n := m + 1) j j' h)
    case u_x_comm j i hl hr =>
      simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot_comm (k := k) (n := m + 1) j i hl hr)
    case x_u j =>
      simpa [leftStrand, rightStrand, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) (n := m + 1) j)
    case u_x j =>
      simpa [leftStrand, rightStrand, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot (k := k) (n := m + 1) j)⟩

/-- Give-back. On `m + 1` strands it is the nilHecke algebra `NilHeckeAlgebra k m`, generator by
generator. -/
theorem exists_strandEquiv :
    ∃ e : StrandAlgebra k (m + 1) ≃ₐ[k] NilHeckeAlgebra k m,
      (∀ i, e (dot k i) = NilHeckeAlgebra.x k i) ∧
        ∀ j : Fin m, e (crossing (n := m + 1) k j) = NilHeckeAlgebra.u k j := by
  refine ⟨AlgEquiv.ofAlgHom (toNilHecke k m) (ofNilHecke k m) ?_ ?_, fun i => ?_, fun j => ?_⟩
  · refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    cases g <;> simp [toNilHecke, ofNilHecke, dot, crossing, NilHeckeAlgebra.x, NilHeckeAlgebra.u]
  · refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    cases g <;> simp [toNilHecke, ofNilHecke, dot, crossing, NilHeckeAlgebra.x, NilHeckeAlgebra.u]
  · simp [toNilHecke, dot, NilHeckeAlgebra.x]
  · simp [toNilHecke, crossing, NilHeckeAlgebra.u]

end Equiv

/-- Value. With no strands the algebra is the ground ring. -/
theorem bijective_algebraMap_zero (k : Type) [CommRing k] :
    Function.Bijective (algebraMap k (StrandAlgebra k 0)) := by
  let f : StrandAlgebra k 0 →ₐ[k] k :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => Sum.elim Fin.elim0 Fin.elim0 g,
      fun a b h => by
        cases h
        all_goals first | (rename_i i; exact i.elim0) | (rename_i i _; exact i.elim0) |
          (rename_i i _ _; exact i.elim0)⟩
  refine ⟨Function.LeftInverse.injective (g := f) fun r => by simp, fun a => ⟨f a, ?_⟩⟩
  have h : (Algebra.ofId k (StrandAlgebra k 0)).comp f = AlgHom.id k _ :=
    RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => by
      rcases g with i | i <;> exact i.elim0))
  exact AlgHom.congr_fun h a

/-- Value. With no strands and two scalars the algebra has two elements. -/
theorem card_zero_zmod_two : Nat.card (StrandAlgebra (ZMod 2) 0) = 2 :=
  (Nat.card_eq_of_bijective _ (bijective_algebraMap_zero (ZMod 2))).symm.trans (Nat.card_zmod 2)

/-- The divided difference of two strands takes `1` to `0` and `x_0` to `1`. -/
theorem exists_action_two :
    ∃ ρ : StrandAlgebra ℚ 2 →ₐ[ℚ] Module.End ℚ (MvPolynomial (Fin 2) ℚ),
      ρ (crossing ℚ 0) 1 = 0 ∧ ρ (crossing ℚ 0) (X 0) = 1 ∧
        ρ (dot ℚ 0) 1 = X 0 := by
  obtain ⟨e, hx, hu⟩ := exists_strandEquiv ℚ 1
  refine ⟨(NilHeckeAlgebra.polynomialRep ℚ 1).comp e.toAlgHom, ?_, ?_, ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hu, NilHeckeAlgebra.polynomialRep,
      NilHeckeAlgebra.u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr]
    refine Schubert.divDiff_eq ℚ 1 0 _ _ ?_
    simp
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hu, NilHeckeAlgebra.polynomialRep,
      NilHeckeAlgebra.u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr]
    refine Schubert.divDiff_eq ℚ 1 0 _ _ ?_
    simp only [rename_X]
    rw [show Equiv.Perm.coxeterGen 1 0 (0 : Fin 2) = 1 from Equiv.swap_apply_left _ _]
    simp
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hx, NilHeckeAlgebra.polynomialRep,
      NilHeckeAlgebra.x, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inl]
    simp

/-- Give-back. For every number of strands there is a representation on polynomials in which the
dot `i` is multiplication by the variable `i` and the crossing `j` is the divided difference in
the variables `j` and `j + 1`. -/
theorem exists_polynomialRep (k : Type) [CommRing k] [IsDomain k] (n : ℕ) :
    ∃ ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k),
      (∀ i, ρ (dot k i) = LinearMap.mulLeft k (X i)) ∧
      ∀ (j : Fin (n - 1)) (P : MvPolynomial (Fin n) k),
        (X ⟨j, by omega⟩ - X ⟨j + 1, by omega⟩) * ρ (crossing k j) P =
          P - rename (Equiv.swap (⟨j, by omega⟩ : Fin n) ⟨j + 1, by omega⟩) P :=
  let ⟨ρ, _, hdot, hcr⟩ := exists_strandRep k n
  ⟨ρ, hdot, hcr⟩

/-- Values. For each residue `a` modulo `p` there is exactly one derivation `D` with `D x = x²` and
`D δ = a - (a + 1) x δ + (a - 1) y δ`, for `x` and `y` the dots on the strands that `δ` crosses.
It has `D² x = 2 x³`, the second and third iterates on `δ` below, and `p`-th iterate zero on the
generators and everywhere. -/
theorem exists_differential (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [IsDomain k]
    [CharP k p] (n a : ℕ) :
    ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n, PDG.IsLeibniz D ∧
      (∀ i, D (dot k i) = dot k i ^ 2 ∧ (D ^ 2) (dot k i) = 2 • dot k i ^ 3 ∧
        (D ^ p) (dot k i) = 0) ∧
      (∀ j : Fin (n - 1),
        let x := dot k (⟨j, by omega⟩ : Fin n)
        let y := dot k (⟨j + 1, by omega⟩ : Fin n)
        let δ := crossing k j
        D δ = (a : k) • 1 - ((a : k) + 1) • (x * δ) + ((a : k) - 1) • (y * δ) ∧
        (D ^ 2) δ = (((a : k) + 1) * a) • (x ^ 2 * δ) -
          (2 * ((a : k) + 1) * ((a : k) - 1)) • (x * y * δ) +
          (((a : k) - 1) * a) • (y ^ 2 * δ) - (((a : k) + 1) * a) • x +
          ((a : k) * ((a : k) - 1)) • y ∧
        (D ^ 3) δ =
          (((a : k) + 1) * a * ((a : k) - 1)) • ((y - x) ^ 3 * δ + (x - y) ^ 2) ∧
        (D ^ p) δ = 0) ∧
      D ^ p = 0 ∧
      ∀ D' : StrandAlgebra k n →ₗ[k] StrandAlgebra k n, PDG.IsLeibniz D' →
        (∀ i, D' (dot k i) = D (dot k i)) → (∀ j, D' (crossing k j) = D (crossing k j)) →
        D' = D := by
  obtain ⟨D, hD, hx, hu, hp, huniq⟩ := exists_strandDifferential p k n a
  have hcomm : ∀ j : Fin (n - 1), dot k (rightStrand j) * dot k (leftStrand j) =
      dot k (leftStrand j) * dot k (rightStrand j) := fun j => by
    simpa [dot] using
      RingQuot.mkAlgHom_rel k (StrandRel.dot_comm (k := k) (rightStrand j) (leftStrand j))
  refine ⟨D, hD, fun i => ⟨hx i, ?_, by rw [hp]; rfl⟩,
    fun j => ⟨hu j, ?_, ?_, by rw [hp]; rfl⟩, hp, huniq⟩
  · simpa using iterate_derivation_of_sq hD (hx i) 2
  · exact iterate_two_derivation_crossing hD
      (hcomm j) (hx _) (hx _) (hu j)
  · exact iterate_three_derivation_crossing hD
      (hcomm j) (hx _) (hx _) (hu j)

/-- Non-example. A dot does not commute with the crossing of its strand. -/
theorem dot_mul_crossing_ne :
    dot ℚ (0 : Fin 2) * crossing ℚ 0 ≠ crossing ℚ 0 * dot ℚ (0 : Fin 2) := fun h => by
  obtain ⟨ρ, h₁, h₂, h₃⟩ := exists_action_two
  have := congrArg (fun a => ρ a 1) h
  simp [h₁, h₂, h₃] at this

/-- A crossing is not zero. -/
theorem crossing_ne_zero : crossing ℚ (0 : Fin (2 - 1)) ≠ 0 := fun h => by
  obtain ⟨ρ, -, h₂, -⟩ := exists_action_two
  simp [show crossing ℚ (0 : Fin (2 - 1)) = 0 from h] at h₂

/-- The degrees of the generators. -/
theorem generators_mem_strandGrading (k : Type) [CommRing k] (n : ℕ) :
    (∀ i : Fin n, dot k i ∈ strandGrading k n 2) ∧
      (∀ j : Fin (n - 1), crossing k j ∈ strandGrading k n (-2)) ∧
      (1 : StrandAlgebra k n) ∈ strandGrading k n 0 :=
  ⟨fun i => Submodule.subset_span ⟨[.inl i], by simp⟩,
    fun j => Submodule.subset_span ⟨[.inr j], by simp⟩, Submodule.subset_span ⟨[], by simp⟩⟩

/-- The homomorphism that records the degree of a product of generators. -/
def degreeHom (k : Type) [CommRing k] :
    StrandAlgebra k 2 →ₐ[k] AddMonoidAlgebra (StrandAlgebra k 2) ℤ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim
      (fun i => AddMonoidAlgebra.single 2 (dot k i))
      fun j => AddMonoidAlgebra.single (-2) (crossing k j)), by
    intro a b h
    have hr := RingQuot.mkAlgHom_rel k h
    induction h
    case crossing_sq j =>
      simp [dot, crossing] at hr ⊢
      simp [hr]
    all_goals simp [AddMonoidAlgebra.single_mul_single, dot, crossing] at hr ⊢
    all_goals
      first
      | (rw [hr]; done)
      | simp [hr, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_add]⟩

/-- A product of generators of total degree `d` is recorded in degree `d`. -/
theorem degreeHom_of_mem (k : Type) [CommRing k] {d : ℤ} {a : StrandAlgebra k 2}
    (h : a ∈ strandGrading k 2 d) : degreeHom k a = AddMonoidAlgebra.single d a := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
    (fun r a _ ha => by simp [ha, AddMonoidAlgebra.smul_single]) h
  rintro _ ⟨l, rfl, rfl⟩
  clear h
  induction l with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih]
    cases g <;> simp [degreeHom, dot, crossing, AddMonoidAlgebra.single_mul_single]

/-- Non-example. A crossing is not of degree `0`. -/
theorem crossing_notMem_strandGrading_zero :
    crossing ℚ (0 : Fin (2 - 1)) ∉ strandGrading ℚ 2 0 := fun h => by
  have e := (degreeHom_of_mem ℚ h).symm.trans
    (degreeHom_of_mem ℚ ((generators_mem_strandGrading ℚ 2).2.1 0))
  rcases AddMonoidAlgebra.single_inj.1 e with ⟨h0, -⟩ | ⟨h0, -⟩
  · norm_num at h0
  · exact crossing_ne_zero h0

/-- Non-example. A dot is of no degree other than `2`. -/
theorem dot_notMem_strandGrading_of_ne {d : ℤ} (hd : d ≠ 2) :
    dot ℚ (0 : Fin 2) ∉ strandGrading ℚ 2 d := fun h => by
  have e := (degreeHom_of_mem ℚ h).symm.trans
    (degreeHom_of_mem ℚ ((generators_mem_strandGrading ℚ 2).1 0))
  rcases AddMonoidAlgebra.single_inj.1 e with ⟨h0, -⟩ | ⟨h0, -⟩
  · exact hd h0
  · obtain ⟨ρ, -, -, h₃⟩ := exists_action_two
    simp [h0] at h₃
    exact X_ne_zero 0 h₃.symm

/-- Property. Degrees add under multiplication and the algebra is the direct sum of its pieces. -/
theorem strandGrading_isGrading (k : Type) [CommRing k] (n : ℕ) :
    SetLike.GradedMonoid (strandGrading k n) ∧ DirectSum.IsInternal (strandGrading k n) :=
  ⟨gradedMonoid_strandGrading k n, isInternal_strandGrading k n⟩

/-- Value. On one strand the powers of the dot are distinct, so the algebra is infinite even
over two scalars: no power of a dot is set to zero. -/
theorem infinite_strandAlgebra : Infinite (StrandAlgebra (ZMod 2) 1) := by
  obtain ⟨e, hx, -⟩ := exists_strandEquiv (ZMod 2) 0
  refine Infinite.of_injective (fun j : ℕ => dot (ZMod 2) (0 : Fin 1) ^ j) fun i j h => ?_
  have he := congrArg (fun a => NilHeckeAlgebra.polynomialRep (ZMod 2) 0 (e a) 1) h
  simp only [map_pow e, hx, ← NilHeckeAlgebra.polynomialInclusion_X_eq_x] at he
  simp only [← map_pow (NilHeckeAlgebra.polynomialInclusion (ZMod 2) 0),
    NilHeckeAlgebra.polynomialRep_polynomialInclusion] at he
  simpa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_left_inj,
    Finsupp.single_eq_single_iff] using he

/-- Value. The square of a dot has degree `4`. -/
theorem dot_sq_mem :
    dot ℚ (0 : Fin 1) * dot ℚ (0 : Fin 1) ∈ strandGrading ℚ 1 4 :=
  Submodule.subset_span ⟨[.inl 0, .inl 0], by simp⟩

section Structure

variable (k : Type) [CommRing k] (m : ℕ)

/-- The product of crossings along a word. -/
def crossingWord (l : List (Fin m)) : StrandAlgebra k (m + 1) :=
  (l.map fun j => crossing (n := m + 1) k j).prod

/-- The image of a product of crossings. -/
theorem strandEquiv_crossingWord (l : List (Fin m)) :
    strandEquiv k m (crossingWord k m l) = (l.map (NilHeckeAlgebra.u k)).prod := by
  induction l with
  | nil => simp [crossingWord]
  | cons j l ih =>
    simp only [crossingWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, ih, strandEquiv_crossing]

/-- Property. The elements `f(x) δ_w` give each element once, so that the `x^b δ_w` are a basis. -/
theorem existsUnique_normalForm [IsDomain k]
    (φ : MvPolynomial (Fin (m + 1)) k →ₐ[k] StrandAlgebra k (m + 1))
    (hφ : ∀ i, φ (X i) = dot k i) (a : StrandAlgebra k (m + 1)) :
    ∃! f : Equiv.Perm (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) k,
      a = ∑ w, φ (f w) * crossingWord k m (Equiv.Perm.reducedWord m w) := by
  classical
  have hφ' : (strandEquiv k m).toAlgHom.comp φ = NilHeckeAlgebra.polynomialInclusion k m :=
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, hφ, NilHeckeAlgebra.polynomialInclusion_X_eq_x]
      exact strandEquiv_dot k m i
  have hs : ∀ f : Equiv.Perm (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) k,
      strandEquiv k m (∑ w, φ (f w) * crossingWord k m (Equiv.Perm.reducedWord m w)) =
        ∑ w, NilHeckeAlgebra.polynomialInclusion k m (f w) * NilHeckeAlgebra.partialOfPerm k w :=
    fun f => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, strandEquiv_crossingWord, ← hφ']
      rfl
  obtain ⟨f, hf⟩ := NilHeckeAlgebra.exists_eq_sum k (strandEquiv k m a)
  refine ⟨f, (strandEquiv k m).injective (hf.trans (hs f).symm), fun g hg => ?_⟩
  have hg' := congrArg (strandEquiv k m) hg
  have hg'' := hf.symm.trans (hg'.trans (hs g))
  have h0 : ∑ w, NilHeckeAlgebra.polynomialInclusion k m (g w - f w) *
      NilHeckeAlgebra.partialOfPerm k w = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hg'', sub_self]
  exact funext fun w =>
    sub_eq_zero.1 (congrFun ((NilHeckeAlgebra.sum_eq_zero_iff k _).1 h0) w)

/-- Property. The products `δ_w` are independent, and with them the crossings generate no more:
the diagrams without dots form the nilCoxeter algebra with the basis `δ_w`. -/
theorem crossings_nilCoxeter [IsDomain k] :
    LinearIndependent k
        (fun w : Equiv.Perm (Fin (m + 1)) => crossingWord k m (Equiv.Perm.reducedWord m w)) ∧
      ∀ a ∈ Algebra.adjoin k (Set.range (crossing (n := m + 1) k)),
        a ∈ Submodule.span k (Set.range fun w : Equiv.Perm (Fin (m + 1)) =>
          crossingWord k m (Equiv.Perm.reducedWord m w)) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_dotAlgHom (k := k) (m + 1)
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc w => ?_, fun a ha => ?_⟩
  · obtain ⟨f, -, hu⟩ := existsUnique_normalForm k m φ hφ 0
    have h1 := hu (fun w => C (c w)) (by
      simp only [← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, hc])
    have h2 := hu (fun _ => 0) (by simp)
    exact C_injective _ _ (((congrFun h1 w).trans (congrFun h2 w).symm).trans C_0.symm)
  · have ha' : a ∈ Submodule.span k (Set.range (crossingWord k m)) := by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨[j], by simp [crossingWord]⟩
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp [crossingWord]⟩)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy =>
        have hm := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
        exact ⟨l ++ l', by simp [crossingWord]⟩
    refine Submodule.span_le.2 ?_ ha'
    rintro _ ⟨l, rfl⟩
    by_cases hl : Equiv.Perm.coxeterLength m (l.map (Equiv.Perm.coxeterGen m)).prod = l.length
    · refine Submodule.subset_span ⟨(l.map (Equiv.Perm.coxeterGen m)).prod,
        (strandEquiv k m).injective ?_⟩
      simp only [strandEquiv_crossingWord]
      exact (NilHeckeAlgebra.prod_map_u_of_reduced k l hl).symm
    · have : crossingWord k m l = 0 := (strandEquiv k m).injective (by
        rw [strandEquiv_crossingWord, map_zero, NilHeckeAlgebra.prod_map_u_eq_zero k l hl])
      rw [this]
      exact zero_mem _

/-- Give-back. Over a domain `NH_n` is the algebra of endomorphisms of the polynomials that are
linear over the symmetric ones, and so the matrix algebra of size `n!` over them. -/
theorem endomorphisms_over_symmetric [IsDomain k] :
    ∃ ρ : StrandAlgebra k (m + 1) →ₐ[k] Module.End k (MvPolynomial (Fin (m + 1)) k),
      Function.Injective ρ ∧
      (∀ i, ρ (dot k i) = LinearMap.mulLeft k (X i)) ∧
      (∀ Φ : Module.End k (MvPolynomial (Fin (m + 1)) k), (∃ a, ρ a = Φ) ↔
        ∀ s ∈ symmetricSubalgebra (Fin (m + 1)) k, ∀ P, Φ (s * P) = s * Φ P) ∧
      Nonempty (Module.Basis (Equiv.Perm (Fin (m + 1))) (symmetricSubalgebra (Fin (m + 1)) k)
        (MvPolynomial (Fin (m + 1)) k)) ∧
      Fintype.card (Equiv.Perm (Fin (m + 1))) = (m + 1).factorial := by
  refine ⟨(NilHeckeAlgebra.polynomialRep k m).comp (strandEquiv k m).toAlgHom,
    (NilHeckeAlgebra.polynomialRep_injective k m).comp (strandEquiv k m).injective,
    fun i => ?_, fun Φ => ?_, ⟨schubertBasis' k m⟩, by simp [Fintype.card_perm]⟩
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_dot,
      ← NilHeckeAlgebra.polynomialInclusion_X_eq_x,
      NilHeckeAlgebra.polynomialRep_polynomialInclusion]
  · rw [← mem_adjoin_operators_iff k m, ← range_polynomialRep]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩,
      fun ⟨b, hb⟩ => ⟨(strandEquiv k m).symm b, by simpa using hb⟩⟩

/-- Symmetry. Reflection in a horizontal axis reverses products and fixes the generators; in a
vertical one, with a sign for each crossing, it is an automorphism. -/
theorem exists_reflections (n : ℕ) :
    (∃ ψ : StrandAlgebra k n ≃ₐ[k] (StrandAlgebra k n)ᵐᵒᵖ,
        (∀ i, ψ (dot k i) = MulOpposite.op (dot k i)) ∧
          ∀ j, ψ (crossing k j) = MulOpposite.op (crossing k j)) ∧
      ∃ σ : StrandAlgebra k n ≃ₐ[k] StrandAlgebra k n,
        (∀ i, σ (dot k i) = dot k i.rev) ∧ ∀ j, σ (crossing k j) = -crossing k j.rev := by
  refine ⟨?_, strandFlip k n, strandFlip_dot k, strandFlip_crossing k⟩
  let f : StrandAlgebra k n →ₐ[k] (StrandAlgebra k n)ᵐᵒᵖ :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
        (Sum.elim (fun i => MulOpposite.op (dot k i)) fun j => MulOpposite.op (crossing k j)),
      fun a b h => by
      apply MulOpposite.unop_injective
      cases h with
      | dot_comm i i' =>
        simpa [dot] using RingQuot.mkAlgHom_rel k (StrandRel.dot_comm (k := k) i' i)
      | crossing_sq j =>
        simpa [crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_sq (k := k) j)
      | crossing_comm j j' hj =>
        simpa [crossing] using
          (RingQuot.mkAlgHom_rel k (StrandRel.crossing_comm (k := k) j j' hj)).symm
      | crossing_braid j j' hj =>
        simpa [crossing, mul_assoc] using
          RingQuot.mkAlgHom_rel k (StrandRel.crossing_braid (k := k) j j' hj)
      | crossing_dot_comm j i hl hr =>
        simpa [dot, crossing] using
          (RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot_comm (k := k) j i hl hr)).symm
      | crossing_dot j =>
        simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) j)
      | dot_crossing j =>
        simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot (k := k) j)⟩
  have hd : ∀ i, f (dot k i) = MulOpposite.op (dot k i) := fun i => by simp [f, dot]
  have hc : ∀ j, f (crossing k j) = MulOpposite.op (crossing k j) := fun j => by
    simp [f, crossing]
  have hff : ∀ a, MulOpposite.unop (f (MulOpposite.unop (f a))) = a := fun a => by
    induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
        a ∈ Algebra.adjoin k (Set.range (dot (n := n) k) ∪ Set.range (crossing (n := n) k)))
      using Algebra.adjoin_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> simp [hd, hc]
    | algebraMap r => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [hx, hy]
  exact ⟨AlgEquiv.ofBijective f ⟨fun a b h => by rw [← hff a, h, hff],
    fun b => ⟨MulOpposite.unop (f (MulOpposite.unop b)), MulOpposite.unop_injective (hff _)⟩⟩,
    hd, hc⟩

end Structure

/-- The powers of a dot are distinct, so `NH_1` is infinite over the field with two elements. -/
theorem infinite_one_zmod_two : Infinite (StrandAlgebra (ZMod 2) 1) := by
  obtain ⟨ρ, -, hdot, -⟩ := endomorphisms_over_symmetric (ZMod 2) 0
  refine Infinite.of_injective (fun d : ℕ => dot (ZMod 2) (0 : Fin (0 + 1)) ^ d) fun a b h => ?_
  have hpow : ∀ d : ℕ, ρ (dot (ZMod 2) (0 : Fin (0 + 1)) ^ d) 1 = X 0 ^ d := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hdot, LinearMap.mulLeft_apply, pow_succ']
  have h' := (hpow a).symm.trans ((congrArg (fun c => ρ c 1) h).trans (hpow b))
  simpa [MvPolynomial.totalDegree_X_pow] using congrArg MvPolynomial.totalDegree h'

end StrandsSanity

end NilHecke

end
