import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity.KroneckerAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases

noncomputable section

open ComplementaryLemmas QuantumSl2 Quiver

namespace SlTwoKroneckerAlgebra

variable (k : Type*) [Field k]

/-- The idempotent of the vertex `a`, at which both arrows start. -/
abbrev va : KroneckerAlgebra k := PathAlgebra.vertex k KroneckerQuiver.a

/-- The idempotent of the vertex `b`, at which both arrows end. -/
abbrev vb : KroneckerAlgebra k := PathAlgebra.vertex k KroneckerQuiver.b

/-- The arrow `X`. -/
abbrev ax : KroneckerAlgebra k :=
  PathAlgebra.arrow k (KroneckerQuiver.Arrow.X : KroneckerQuiver.a ⟶ KroneckerQuiver.b)

/-- The arrow `Y`. -/
abbrev ay : KroneckerAlgebra k :=
  PathAlgebra.arrow k (KroneckerQuiver.Arrow.Y : KroneckerQuiver.a ⟶ KroneckerQuiver.b)

/-- The products of the vertices, and their sum. -/
theorem vertex_relations : va k * va k = va k ∧ va k * vb k = 0 ∧ vb k * va k = 0 ∧
    vb k * vb k = vb k ∧ va k + vb k = 1 := by
  have idem (i j : KroneckerQuiver) : PathAlgebra.vertex k i * PathAlgebra.vertex k j =
      if i = j then PathAlgebra.vertex k i else 0 := by
    have h := RingQuot.mkAlgHom_rel k (PathAlgebra.Rel.idem (k := k) i j)
    rw [map_mul] at h
    refine h.trans ?_
    split_ifs <;> simp [PathAlgebra.vertex]
  refine ⟨by simp [idem], by simp [idem], by simp [idem], by simp [idem], ?_⟩
  have h := RingQuot.mkAlgHom_rel k (PathAlgebra.Rel.sum (k := k) (Q := KroneckerQuiver))
  rw [map_one, map_sum] at h
  rw [← h, show (Finset.univ : Finset KroneckerQuiver) = {.a, .b} from rfl,
    Finset.sum_pair (by decide)]
  rfl

/-- An arrow starts at `a` and ends at `b`. -/
theorem arrow_relations (x : KroneckerQuiver.a ⟶ KroneckerQuiver.b) :
    vb k * PathAlgebra.arrow k x = PathAlgebra.arrow k x ∧
      PathAlgebra.arrow k x * va k = PathAlgebra.arrow k x := by
  constructor
  · have h := RingQuot.mkAlgHom_rel k (PathAlgebra.Rel.target (k := k) x)
    rwa [map_mul] at h
  · have h := RingQuot.mkAlgHom_rel k (PathAlgebra.Rel.source (k := k) x)
    rwa [map_mul] at h

/-- The image of a generator of the path algebra, from the images of the two vertices and the two
arrows. -/
def genImage {B : Type*} (p q x y : B) : PathAlgebra.Gen KroneckerQuiver → B
  | .inl .a => p
  | .inl .b => q
  | .inr ⟨.a, .b, .X⟩ => x
  | .inr ⟨.a, .b, .Y⟩ => y

/-- Universal property: two orthogonal idempotents with sum `1` and two elements that lead from the
first to the second are the images of the vertices and arrows under an algebra map. -/
theorem exists_algHom {B : Type*} [Ring B] [Algebra k B] (p q x y : B) (hpp : p * p = p)
    (hpq : p * q = 0) (hqp : q * p = 0) (hqq : q * q = q) (h1 : p + q = 1) (hx : q * x = x)
    (hx' : x * p = x) (hy : q * y = y) (hy' : y * p = y) :
    ∃ φ : KroneckerAlgebra k →ₐ[k] B,
      φ (va k) = p ∧ φ (vb k) = q ∧ φ (ax k) = x ∧ φ (ay k) = y := by
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (genImage p q x y), fun u v h => ?_⟩, ?_⟩
  · cases h with
    | idem i j => cases i <;> cases j <;> simp [genImage, hpp, hpq, hqp, hqq]
    | sum =>
      rw [show (Finset.univ : Finset KroneckerQuiver) = {.a, .b} from rfl,
        Finset.sum_pair (by decide)]
      simp [genImage, h1]
    | target x => cases x <;> simp [genImage, hx, hy]
    | source x => cases x <;> simp [genImage, hx', hy']
  · simp only [PathAlgebra.vertex, PathAlgebra.arrow, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The other products of two vertices or arrows vanish: no path has length two. -/
theorem products_eq_zero (x y : KroneckerQuiver.a ⟶ KroneckerQuiver.b) :
    va k * PathAlgebra.arrow k x = 0 ∧ PathAlgebra.arrow k x * vb k = 0 ∧
      PathAlgebra.arrow k x * PathAlgebra.arrow k y = 0 := by
  obtain ⟨-, hab, -, -, -⟩ := vertex_relations k
  obtain ⟨hx, hx'⟩ := arrow_relations k x
  obtain ⟨hy, -⟩ := arrow_relations k y
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx, ← mul_assoc, hab, zero_mul]
  · rw [← hx', mul_assoc, hab, mul_zero]
  · rw [← hx', ← hy, mul_assoc, ← mul_assoc (va k), hab, zero_mul, mul_zero]

/-- The vertices and arrows span the Kronecker algebra. -/
theorem span_eq_top : Submodule.span k (Set.range ![va k, vb k, ax k, ay k]) = ⊤ := by
  set v := ![va k, vb k, ax k, ay k]
  obtain ⟨haa, hab, hba, hbb, h1⟩ := vertex_relations k
  have hv (i : Fin 4) : v i ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
  have hmul : Submodule.span k (Set.range v) * Submodule.span k (Set.range v) ≤
      Submodule.span k (Set.range v) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have h (x y : KroneckerQuiver.a ⟶ KroneckerQuiver.b) := products_eq_zero k x y
    have h' (x : KroneckerQuiver.a ⟶ KroneckerQuiver.b) := arrow_relations k x
    suffices v i * v j = 0 ∨ ∃ l, v i * v j = v l by
      rcases this with h | ⟨l, h⟩ <;> simp only [SetLike.mem_coe, h]
      · exact zero_mem _
      · exact hv l
    fin_cases i <;> fin_cases j
    · exact .inr ⟨0, haa⟩
    · exact .inl hab
    · exact .inl (h _ .X).1
    · exact .inl (h _ .X).1
    · exact .inl hba
    · exact .inr ⟨1, hbb⟩
    · exact .inr ⟨2, (h' _).1⟩
    · exact .inr ⟨3, (h' _).1⟩
    · exact .inr ⟨2, (h' _).2⟩
    · exact .inl (h _ .X).2.1
    · exact .inl (h _ _).2.2
    · exact .inl (h _ _).2.2
    · exact .inr ⟨3, (h' _).2⟩
    · exact .inl (h _ .X).2.1
    · exact .inl (h _ _).2.2
    · exact .inl (h _ _).2.2
  have hone : (1 : KroneckerAlgebra k) ∈ Submodule.span k (Set.range v) := by
    rw [← h1]; exact add_mem (hv 0) (hv 1)
  rw [eq_top_iff]
  rintro z -
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k _ z
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r hone
  | grade1 g =>
    match g with
    | .inl .a => exact hv 0
    | .inl .b => exact hv 1
    | .inr ⟨.a, .b, .X⟩ => exact hv 2
    | .inr ⟨.a, .b, .Y⟩ => exact hv 3
  | mul a b ha hb => rw [map_mul]; exact hmul (Submodule.mul_mem_mul ha hb)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The Kronecker algebra acts on `k ⊕ k²`, the projective module of the vertex `a`. -/
theorem exists_matrix : ∃ φ : KroneckerAlgebra k →ₐ[k] Matrix (Fin 3) (Fin 3) k,
    φ (va k) = !![1, 0, 0; 0, 0, 0; 0, 0, 0] ∧ φ (vb k) = !![0, 0, 0; 0, 1, 0; 0, 0, 1] ∧
      φ (ax k) = !![0, 0, 0; 1, 0, 0; 0, 0, 0] ∧ φ (ay k) = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  refine exists_algHom k _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The vertices and arrows are linearly independent. -/
theorem linearIndependent : LinearIndependent k ![va k, vb k, ax k, ay k] := by
  obtain ⟨φ, ha, hb, hx, hy⟩ := exists_matrix k
  refine LinearIndependent.of_comp φ.toLinearMap ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Function.comp, AlgHom.toLinearMap_apply, Matrix.cons_val] at hg
  rw [ha, hb, hx, hy] at hg
  have h (i j : Fin 3) := congrFun (congrFun hg i) j
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 1 0
  have h3 := h 2 0
  simp at h0 h1 h2 h3
  intro i
  fin_cases i <;> assumption

/-- Value: the Kronecker algebra has dimension four, with basis the two vertices and the two
arrows. -/
theorem finrank_kroneckerAlgebra : Module.finrank k (KroneckerAlgebra k) = 4 :=
  (Module.finrank_eq_card_basis (Module.Basis.mk (linearIndependent k) (span_eq_top k).ge)).trans
    (Fintype.card_fin 4)

/-- The Kronecker algebra is not commutative. -/
theorem exists_mul_ne_mul : ∃ x y : KroneckerAlgebra k, x * y ≠ y * x := by
  refine ⟨ax k, va k, fun h => ?_⟩
  rw [(arrow_relations k _).2, (products_eq_zero k _ .X).1] at h
  exact (linearIndependent k).ne_zero 2 h

/-- The Kronecker algebra has two characters: one for each vertex. -/
theorem natCard_characters : Nat.card (KroneckerAlgebra k →ₐ[k] k) = 2 := by
  obtain ⟨-, hab, -, -, h1⟩ := vertex_relations k
  obtain ⟨f, fa, fb, fx, fy⟩ := exists_algHom k (1 : k) 0 0 0 (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨g, ga, gb, gx, gy⟩ := exists_algHom k (0 : k) 1 0 0 (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ext (χ ψ : KroneckerAlgebra k →ₐ[k] k)
      (h : ∀ i, χ (![va k, vb k, ax k, ay k] i) = ψ (![va k, vb k, ax k, ay k] i)) : χ = ψ := by
    refine AlgHom.toLinearMap_injective (LinearMap.ext_on_range (span_eq_top k) h)
  refine Nat.card_eq_two_iff.2 ⟨f, g, fun h => ?_, Set.eq_univ_of_forall fun χ => ?_⟩
  · rw [h, ga] at fa
    exact zero_ne_one fa
  · have hv : χ (va k) * χ (vb k) = 0 := by rw [← map_mul, hab, map_zero]
    have hs : χ (va k) + χ (vb k) = 1 := by rw [← map_add, h1, map_one]
    have hx (x : KroneckerQuiver.a ⟶ KroneckerQuiver.b) : χ (PathAlgebra.arrow k x) = 0 := by
      rw [← (arrow_relations k x).1, ← (arrow_relations k x).2, map_mul, map_mul, mul_left_comm,
        mul_comm (χ (vb k)), hv, mul_zero]
    rcases mul_eq_zero.1 hv with h | h
    · right
      refine ext _ _ fun i => ?_
      rw [h, zero_add] at hs
      fin_cases i
      · exact h.trans ga.symm
      · exact hs.trans gb.symm
      · exact (hx _).trans gx.symm
      · exact (hx _).trans gy.symm
    · left
      refine ext _ _ fun i => ?_
      rw [h, add_zero] at hs
      fin_cases i
      · exact hs.trans fa.symm
      · exact h.trans fb.symm
      · exact (hx _).trans fx.symm
      · exact (hx _).trans fy.symm

/-- On a nonzero module some nonzero vector is an eigenvector of the whole algebra. -/
theorem exists_eigenvector (M : Type*) [AddCommGroup M] [Module (KroneckerAlgebra k) M]
    [Nontrivial M] : ∃ (χ : KroneckerAlgebra k →ₐ[k] k) (m : M), m ≠ 0 ∧
      ∀ x : KroneckerAlgebra k, x • m = algebraMap k (KroneckerAlgebra k) (χ x) • m := by
  obtain ⟨haa, hab, hba, hbb, h1⟩ := vertex_relations k
  have key (χ : KroneckerAlgebra k →ₐ[k] k) (m : M)
      (h : ∀ i, (![va k, vb k, ax k, ay k] i) • m =
        algebraMap k (KroneckerAlgebra k) (χ (![va k, vb k, ax k, ay k] i)) • m)
      (x : KroneckerAlgebra k) : x • m = algebraMap k (KroneckerAlgebra k) (χ x) • m := by
    have hx : x ∈ Submodule.span k (Set.range ![va k, vb k, ax k, ay k]) := by
      rw [span_eq_top]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ hx hy => rw [add_smul, hx, hy, map_add, map_add, add_smul]
    | smul c x _ hx =>
      rw [map_smul, smul_eq_mul, map_mul, mul_smul, ← hx, Algebra.smul_def, mul_smul]
  by_cases hM : ∃ m : M, vb k • m ≠ 0
  · obtain ⟨m, hm⟩ := hM
    obtain ⟨g, ga, gb, gx, gy⟩ := exists_algHom k (0 : k) 1 0 0 (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    refine ⟨g, vb k • m, hm, key _ _ fun i => ?_⟩
    fin_cases i
    · change va k • vb k • m = algebraMap k _ (g (va k)) • vb k • m
      rw [ga, map_zero, zero_smul, smul_smul, hab, zero_smul]
    · change vb k • vb k • m = algebraMap k _ (g (vb k)) • vb k • m
      rw [gb, map_one, one_smul, smul_smul, hbb]
    · change ax k • vb k • m = algebraMap k _ (g (ax k)) • vb k • m
      rw [gx, map_zero, zero_smul, smul_smul, (products_eq_zero k _ .X).2.1, zero_smul]
    · change ay k • vb k • m = algebraMap k _ (g (ay k)) • vb k • m
      rw [gy, map_zero, zero_smul, smul_smul, (products_eq_zero k _ .X).2.1, zero_smul]
  · push Not at hM
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨f, fa, fb, fx, fy⟩ := exists_algHom k (1 : k) 0 0 0 (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hx (x : KroneckerQuiver.a ⟶ KroneckerQuiver.b) : PathAlgebra.arrow k x • m = 0 := by
      rw [← (arrow_relations k x).1, mul_smul, hM]
    refine ⟨f, m, hm, key _ _ fun i => ?_⟩
    fin_cases i
    · change va k • m = algebraMap k _ (f (va k)) • m
      rw [fa, map_one, ← h1, add_smul, hM, add_zero]
    · change vb k • m = algebraMap k _ (f (vb k)) • m
      rw [fb, map_zero, zero_smul, hM]
    · change ax k • m = algebraMap k _ (f (ax k)) • m
      rw [fx, map_zero, zero_smul, hx]
    · change ay k • m = algebraMap k _ (f (ay k)) • m
      rw [fy, map_zero, zero_smul, hx]

/-- Every simple module is the quotient by the kernel of exactly one of the two characters
(`natCard_characters`), so there are two simple modules up to isomorphism. -/
theorem existsUnique_character (M : Type*) [AddCommGroup M] [Module (KroneckerAlgebra k) M]
    [IsSimpleModule (KroneckerAlgebra k) M] : ∃! χ : KroneckerAlgebra k →ₐ[k] k,
      Nonempty (M ≃ₗ[KroneckerAlgebra k] KroneckerAlgebra k ⧸ RingHom.ker χ) := by
  have := IsSimpleModule.nontrivial (KroneckerAlgebra k) M
  obtain ⟨χ, m, hm, hχ⟩ := exists_eigenvector k M
  have act (ψ : KroneckerAlgebra k →ₐ[k] k)
      (e : M ≃ₗ[KroneckerAlgebra k] KroneckerAlgebra k ⧸ RingHom.ker ψ) (x : KroneckerAlgebra k)
      (hx : ψ x = 0) (n : M) : x • n = 0 := by
    apply e.injective
    rw [map_smul, map_zero]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e n)
    rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, RingHom.mem_ker,
      smul_eq_mul, map_mul, hx, zero_mul]
  refine ⟨χ, ⟨?_⟩, fun ψ ⟨e⟩ => ?_⟩
  · have hker : LinearMap.ker (LinearMap.toSpanSingleton (KroneckerAlgebra k) M m) =
        RingHom.ker χ := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hχ, RingHom.mem_ker]
      refine ⟨fun h => by_contra fun h0 => hm ?_, fun h => by rw [h, map_zero, zero_smul]⟩
      have h2 := congrArg (algebraMap k (KroneckerAlgebra k) (χ x)⁻¹ • ·) h
      simpa [smul_smul, ← map_mul, inv_mul_cancel₀ h0] using h2
    have hsurj := LinearMap.range_eq_top.1 ((eq_bot_or_eq_top (LinearMap.range
      (LinearMap.toSpanSingleton (KroneckerAlgebra k) M m))).resolve_left fun h => hm (by
        have := (Submodule.eq_bot_iff _).1 h m ⟨1, by simp⟩
        exact this))
    exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hsurj)).symm
  · refine AlgHom.ext fun x => ?_
    have h0 : ψ (x - algebraMap k _ (ψ x)) = 0 := by simp
    have h := act ψ e _ h0 m
    rw [sub_smul, hχ, ← sub_smul, ← map_sub] at h
    by_contra hne
    have h2 := congrArg (algebraMap k (KroneckerAlgebra k) (χ x - ψ x)⁻¹ • ·) h
    simp only [smul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hne)), map_one,
      one_smul, smul_zero] at h2
    exact hm h2

/-- The class of `X` in `k[X, Y]/(X², Y²)`. -/
abbrev cx : SquareZeroPairAlgebra k := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The class of `Y` in `k[X, Y]/(X², Y²)`. -/
abbrev cy : SquareZeroPairAlgebra k := Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- Both generators of the commutative algebra have square zero. -/
theorem squareZeroPair_sq : cx k ^ 2 = 0 ∧ cy k ^ 2 = 0 := by
  constructor <;> rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] <;>
    exact Ideal.subset_span (by simp)

/-- The commutative algebra is spanned by `1`, `X`, `Y` and `XY`. -/
theorem squareZeroPair_exists_eq (z : SquareZeroPairAlgebra k) :
    ∃ c : Fin 4 → k, z = algebraMap k _ (c 0) + algebraMap k _ (c 1) * cx k +
      algebraMap k _ (c 2) * cy k + algebraMap k _ (c 3) * (cx k * cy k) := by
  obtain ⟨hx, hy⟩ := squareZeroPair_sq k
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨![c, 0, 0, 0], by simp; rfl⟩
  | add p q hp hq =>
    obtain ⟨c, hp⟩ := hp
    obtain ⟨d, hq⟩ := hq
    refine ⟨c + d, ?_⟩
    simp only [map_add, hp, hq, Pi.add_apply]
    ring
  | mul_X p i hp =>
    obtain ⟨c, hp⟩ := hp
    rw [map_mul, hp]
    fin_cases i
    · change ∃ d : Fin 4 → k, _ * cx k = _
      refine ⟨![0, c 0, 0, c 2], ?_⟩
      simp only [Matrix.cons_val, map_zero]
      linear_combination (algebraMap k _ (c 1) + algebraMap k _ (c 3) * cy k) * hx
    · change ∃ d : Fin 4 → k, _ * cy k = _
      refine ⟨![0, 0, c 0, c 1], ?_⟩
      simp only [Matrix.cons_val, map_zero]
      linear_combination (algebraMap k _ (c 2) + algebraMap k _ (c 3) * cx k) * hy

/-- The commutative algebra is Mathlib's iterated algebra of dual numbers `k[ε][δ]`, by `X ↦ ε` and
`Y ↦ δ`. -/
theorem exists_algEquiv_dualNumber :
    ∃ e : SquareZeroPairAlgebra k ≃ₐ[k] DualNumber (DualNumber k),
      e (cx k) = TrivSqZeroExt.inl DualNumber.eps ∧ e (cy k) = DualNumber.eps := by
  let f : MvPolynomial (Fin 2) k →ₐ[k] DualNumber (DualNumber k) :=
    MvPolynomial.aeval (![TrivSqZeroExt.inl DualNumber.eps, DualNumber.eps] :
      Fin 2 → DualNumber (DualNumber k))
  have f0 : f (MvPolynomial.X 0) = TrivSqZeroExt.inl DualNumber.eps := by simp [f]
  have f1 : f (MvPolynomial.X 1) = DualNumber.eps := by simp [f]
  let e : SquareZeroPairAlgebra k →ₐ[k] DualNumber (DualNumber k) :=
    Ideal.Quotient.liftₐ _ f fun a ha => by
      refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ : _ ≤ RingHom.ker f.toRingHom) ha)
      rintro _ (rfl | rfl) <;> simp [pow_two, f0, f1, ← TrivSqZeroExt.inl_mul]
  have hx : e (cx k) = TrivSqZeroExt.inl DualNumber.eps := f0
  have hy : e (cy k) = DualNumber.eps := f1
  refine ⟨AlgEquiv.ofBijective e ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩,
    hx, hy⟩
  · obtain ⟨c, rfl⟩ := squareZeroPair_exists_eq k z
    simp only [map_add, map_mul, AlgHom.commutes, hx, hy] at hz
    have h0 := congrArg (fun w => w.fst.fst) hz
    have h1 := congrArg (fun w => w.fst.snd) hz
    have h2 := congrArg (fun w => w.snd.fst) hz
    have h3 := congrArg (fun w => w.snd.snd) hz
    simp [Algebra.algebraMap_eq_smul_one] at h0 h1 h2 h3
    simp [h0, h1, h2, h3]
  · refine ⟨algebraMap k _ w.fst.fst + algebraMap k _ w.fst.snd * cx k +
      algebraMap k _ w.snd.fst * cy k + algebraMap k _ w.snd.snd * (cx k * cy k), ?_⟩
    simp only [map_add, map_mul, AlgHom.commutes, hx, hy]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The commutative algebra has one character, where the Kronecker algebra has two. -/
theorem natCard_characters_squareZeroPair : Nat.card (SquareZeroPairAlgebra k →ₐ[k] k) = 1 := by
  obtain ⟨hx, hy⟩ := squareZeroPair_sq k
  have key (χ : SquareZeroPairAlgebra k →ₐ[k] k) : χ (cx k) = 0 ∧ χ (cy k) = 0 := by
    constructor <;> refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    · rw [← map_pow, hx, map_zero]
    · rw [← map_pow, hy, map_zero]
  obtain ⟨e, -⟩ := exists_algEquiv_dualNumber k
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun χ ψ => AlgHom.ext fun z => ?_⟩,
    ⟨((TrivSqZeroExt.fstHom k k k).comp (TrivSqZeroExt.fstHom k _ _)).comp e.toAlgHom⟩⟩
  obtain ⟨c, rfl⟩ := squareZeroPair_exists_eq k z
  simp only [map_add, map_mul, AlgHom.commutes, key]

/-- The commutative algebra is not the path algebra of the Kronecker quiver. -/
theorem isEmpty_algEquiv : IsEmpty (SquareZeroPairAlgebra k ≃ₐ[k] KroneckerAlgebra k) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, y, h⟩ := exists_mul_ne_mul k
  exact h (e.symm.injective (by rw [map_mul, map_mul, mul_comm]))

/-- The commutative algebra maps to the Kronecker algebra by `X ↦ X` and `Y ↦ Y` (and `1` to
`1_a + 1_b`), with kernel spanned by `XY`: its quotient by `XY` embeds there. -/
theorem exists_algHom_ker : ∃ i : SquareZeroPairAlgebra k →ₐ[k] KroneckerAlgebra k,
    i (cx k) = ax k ∧ i (cy k) = ay k ∧ i 1 = va k + vb k ∧
      ∀ z, i z = 0 ↔ ∃ c : k, z = c • (cx k * cy k) := by
  have hx (x y : KroneckerQuiver.a ⟶ KroneckerQuiver.b) := (products_eq_zero k x y).2.2
  -- the polynomials first go to `k ⊕ k²` with square zero on `k²`
  let f : MvPolynomial (Fin 2) k →ₐ[k] TrivSqZeroExt k (k × k) :=
    MvPolynomial.aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]
  have f0 : f (MvPolynomial.X 0) = TrivSqZeroExt.inr (1, 0) := by simp [f]
  have f1 : f (MvPolynomial.X 1) = TrivSqZeroExt.inr (0, 1) := by simp [f]
  let f' : SquareZeroPairAlgebra k →ₐ[k] TrivSqZeroExt k (k × k) :=
    Ideal.Quotient.liftₐ _ f fun a ha => by
      refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ : _ ≤ RingHom.ker f.toRingHom) ha)
      rintro _ (rfl | rfl) <;> simp [pow_two, f0, f1]
  let g : TrivSqZeroExt k (k × k) →ₐ[k] KroneckerAlgebra k :=
    TrivSqZeroExt.lift (Algebra.ofId k _)
      ((LinearMap.toSpanSingleton k _ (ax k)).coprod (LinearMap.toSpanSingleton k _ (ay k)))
      (fun x y => by simp [add_mul, mul_add, hx])
      (fun r x => by simp [Algebra.ofId_apply, ← Algebra.smul_def, smul_smul])
      (fun r x => by simp [Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def, smul_smul])
  have ix : g.comp f' (cx k) = ax k := by
    change g (f (MvPolynomial.X 0)) = _
    simp [f0, g]
  have iy : g.comp f' (cy k) = ay k := by
    change g (f (MvPolynomial.X 1)) = _
    simp [f1, g]
  refine ⟨g.comp f', ix, iy, by rw [map_one, (vertex_relations k).2.2.2.2], fun z => ⟨fun hz => ?_,
    ?_⟩⟩
  · obtain ⟨c, rfl⟩ := squareZeroPair_exists_eq k z
    rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, ix, iy, hx, mul_zero,
      add_zero, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      ← (vertex_relations k).2.2.2.2, ← Algebra.smul_def, ← Algebra.smul_def] at hz
    have h := Fintype.linearIndependent_iff.1 (linearIndependent k) ![c 0, c 0, c 1, c 2] (by
      simpa [Fin.sum_univ_four, smul_add] using hz)
    have h0 := h 0
    have h1 := h 2
    have h2 := h 3
    simp only [Matrix.cons_val] at h0 h1 h2
    refine ⟨c 3, ?_⟩
    simp only [h0, h1, h2, map_zero, zero_mul, zero_add]
    exact (Algebra.smul_def _ _).symm
  · rintro ⟨c, rfl⟩
    rw [map_smul, map_mul, ix, iy, hx, smul_zero]

end SlTwoKroneckerAlgebra

end
