import Canon.TemperleyLieb.Presented
import Canon.TemperleyLieb.Algebra.Sanity
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Skein.TemperleyLieb.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for the presented Temperley–Lieb algebra

The relations hold between the generators, and the algebra is universal for them: elements of
any algebra with the three relations are the images of the generators under exactly one
homomorphism. The generators generate. Values: the algebra is the diagram algebra on `n` strands
(`TemperleyLiebB.TL`), each generator going to the diagram generator with the same index, so
that it is free of rank the `n`-th Catalan number: of rank `5` for `n = 3` over the complex
numbers, of rank `14` for `n = 4`. For `n ≤ 1` it is the ground ring; for `n = 2` it has the
basis `1, e` and is commutative; for `n = 3` it is not commutative. The generators are different
from each other, from `0` and from `1`; divided by an invertible parameter they are
idempotents. Over the rationals with the parameter `2`: the square of a generator is not the
generator, `e₁ e₂ e₁` is neither `e₂` nor `2 e₁`, and `e₁ e₂ ≠ e₂ e₁`, while `e₁ e₃ = e₃ e₁`.
The older presentation `TemperleyLieb`, whose relations are listed in another order, gives the
same algebra with the same generators.
-/

namespace TemperleyLiebB.PresentedSanity

open TemperleyLiebB

universe u v

variable {k : Type u} [CommRing k] {τ : k} {n : ℕ}

/-! ### The quotient map -/

/-- The quotient map from the free algebra on the generators. -/
noncomputable def mk (k : Type u) [CommRing k] (τ : k) (n : ℕ) :
    FreeAlgebra k (Fin (n - 1)) →ₐ[k] PresentedTL k τ n :=
  RingQuot.mkAlgHom k (PresentedTL.Rel k τ n)

/-- The quotient map sends a generator of the free algebra to the generator of the same index. -/
theorem mk_ι (i : Fin (n - 1)) : mk k τ n (FreeAlgebra.ι k i) = PresentedTL.gen k τ n i :=
  rfl

/-- The quotient map is surjective. -/
theorem mk_surjective : Function.Surjective (mk k τ n) :=
  RingQuot.mkAlgHom_surjective k _

/-- Two algebra maps out of the presented algebra that agree on the generators are equal. -/
theorem algHom_ext_gen {A : Type v} [Semiring A] [Algebra k A] {f g : PresentedTL k τ n →ₐ[k] A}
    (h : ∀ i, f (PresentedTL.gen k τ n i) = g (PresentedTL.gen k τ n i)) : f = g := by
  have h1 : f.comp (mk k τ n) = g.comp (mk k τ n) := FreeAlgebra.hom_ext (funext h)
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  exact DFunLike.congr_fun h1 y

/-! ### The relations -/

/-- Relation (iii): the square of a generator is `τ` times the generator. -/
theorem gen_mul_self (i : Fin (n - 1)) :
    PresentedTL.gen k τ n i * PresentedTL.gen k τ n i = τ • PresentedTL.gen k τ n i := by
  have h : PresentedTL.Rel k τ n (FreeAlgebra.ι k i * FreeAlgebra.ι k i) (τ • FreeAlgebra.ι k i) :=
    Or.inr (Or.inr ⟨i, rfl, rfl⟩)
  have h1 := RingQuot.mkAlgHom_rel k h
  rwa [map_mul, map_smul] at h1

/-- Relation (ii): a generator absorbs a neighbour placed between two copies of it. -/
theorem gen_mul_gen_mul_gen (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    PresentedTL.gen k τ n i * PresentedTL.gen k τ n j * PresentedTL.gen k τ n i =
      PresentedTL.gen k τ n i := by
  have h : PresentedTL.Rel k τ n (FreeAlgebra.ι k i * FreeAlgebra.ι k j * FreeAlgebra.ι k i)
      (FreeAlgebra.ι k i) := Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
  have h1 := RingQuot.mkAlgHom_rel k h
  rwa [map_mul, map_mul] at h1

/-- Relation (i): generators whose indices differ by more than one commute. -/
theorem gen_mul_gen_comm (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    PresentedTL.gen k τ n i * PresentedTL.gen k τ n j =
      PresentedTL.gen k τ n j * PresentedTL.gen k τ n i := by
  have h : PresentedTL.Rel k τ n (FreeAlgebra.ι k i * FreeAlgebra.ι k j)
      (FreeAlgebra.ι k j * FreeAlgebra.ι k i) := Or.inl ⟨i, j, hij, rfl, rfl⟩
  have h1 := RingQuot.mkAlgHom_rel k h
  rwa [map_mul, map_mul] at h1

/-! ### The universal property -/

/-- An algebra map out of the free algebra that respects the relations factors through the
presented algebra. -/
theorem exists_comp_mk_eq {A : Type v} [Semiring A] [Algebra k A]
    (g : FreeAlgebra k (Fin (n - 1)) →ₐ[k] A)
    (hg : ∀ x y, PresentedTL.Rel k τ n x y → g x = g y) :
    ∃ f : PresentedTL k τ n →ₐ[k] A, ∀ x, f (mk k τ n x) = g x :=
  ⟨RingQuot.liftAlgHom k ⟨g, fun x y h => hg x y h⟩,
    fun x => RingQuot.liftAlgHom_mkAlgHom_apply k g (fun x y h => hg x y h) x⟩

/-- **The universal property of the presentation**: elements `a i` of an algebra that satisfy
the three relations are the images of the generators under exactly one homomorphism. -/
theorem existsUnique_algHom_gen {A : Type v} [Semiring A] [Algebra k A] (a : Fin (n - 1) → A)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j → a i * a j = a j * a i)
    (hbraid : ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → a i * a j * a i = a i)
    (hsq : ∀ i, a i * a i = τ • a i) :
    ∃! f : PresentedTL k τ n →ₐ[k] A, ∀ i, f (PresentedTL.gen k τ n i) = a i := by
  obtain ⟨f, hf⟩ := exists_comp_mk_eq (τ := τ) (FreeAlgebra.lift k a) (by
    rintro x y (⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      rcases hij with hij | hij
      · exact hcomm i j hij
      · exact (hcomm j i hij).symm
    · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact hbraid i j hij
    · rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact hsq i)
  have hf' : ∀ i, f (PresentedTL.gen k τ n i) = a i := fun i => by
    rw [← mk_ι, hf, FreeAlgebra.lift_ι_apply]
  exact ⟨f, hf', fun g hg => algHom_ext_gen fun i => (hg i).trans (hf' i).symm⟩

/-- The generators generate the presented algebra. -/
theorem adjoin_range_gen_eq_top :
    Algebra.adjoin k (Set.range (PresentedTL.gen k τ n)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 i => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-! ### The diagram algebra -/

/-- **The presented algebra is the diagram algebra**: there is an isomorphism of algebras from
the presented Temperley–Lieb algebra to the algebra of Temperley–Lieb diagrams on `n` strands
with loop value `τ` that sends each generator to the diagram generator with the same index. -/
theorem exists_algEquiv_diagram (k : Type u) [CommRing k] (τ : k) (n : ℕ) :
    ∃ φ : PresentedTL k τ n ≃ₐ[k] TL k τ n,
      ∀ i : Fin (n - 1), φ (PresentedTL.gen k τ n i) = TL.gen k τ (i : ℕ) (by omega) := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_gen (k := k) (τ := τ) (n := n)
    (fun i : Fin (n - 1) => TL.gen k τ (i : ℕ) (by omega))
    (fun i j hij => TL.gen_mul_gen_comm (i : ℕ) (j : ℕ) (Nat.add_lt_of_lt_sub j.2) hij)
    (fun i j hij => TL.gen_mul_gen_mul_gen (i : ℕ) (j : ℕ) (Nat.add_lt_of_lt_sub i.2)
      (Nat.add_lt_of_lt_sub j.2) (by omega))
    (fun i => TL.gen_mul_self (i : ℕ) (Nat.add_lt_of_lt_sub i.2))
  obtain ⟨g, hg⟩ := TL.exists_algHom_of_relations (k := k) (δ := τ) (n := n)
    (fun i => if hi : i < n - 1 then PresentedTL.gen k τ n ⟨i, hi⟩ else 0)
    (fun i hi => by
      rw [dif_pos (by omega : i < n - 1)]
      exact gen_mul_self _)
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact gen_mul_gen_mul_gen _ _ (by
        rcases hij with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl))
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact gen_mul_gen_comm _ _ (Or.inl hij))
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
    rintro x ⟨i, hi, rfl⟩
    rw [AlgHom.comp_apply, hg i hi, dif_pos (by omega : i < n - 1), hf, AlgHom.id_apply]
  · refine algHom_ext_gen fun i => ?_
    rw [AlgHom.comp_apply, hf, hg (i : ℕ) (by omega), dif_pos i.2, AlgHom.id_apply]

/-- The presented algebra is free of rank the `n`-th Catalan number. -/
theorem finrank_eq_catalan [Nontrivial k] (τ : k) (n : ℕ) :
    Module.finrank k (PresentedTL k τ n) = catalan n := by
  obtain ⟨φ, -⟩ := exists_algEquiv_diagram k τ n
  rw [φ.toLinearEquiv.finrank_eq, AlgebraSanity.finrank_eq_catalan]

/-- The source's case: over the complex numbers, on three strands, with any parameter, the
algebra has dimension `5`. -/
theorem finrank_three (τ : ℂ) : Module.finrank ℂ (PresentedTL ℂ τ 3) = 5 := by
  rw [finrank_eq_catalan, catalan_three]

/-- The presented algebra is a free module. -/
theorem free (k : Type u) [CommRing k] (τ : k) (n : ℕ) : Module.Free k (PresentedTL k τ n) := by
  obtain ⟨φ, -⟩ := exists_algEquiv_diagram k τ n
  exact Module.Free.of_basis ((TL.basis k τ n).map φ.symm.toLinearEquiv)

/-! ### Few strands -/

/-- For `n ≤ 1` there is no generator and the algebra is the ground ring: for `n = 1`, the
source's smallest case, and for `n = 0`, outside it. -/
theorem bijective_algebraMap_of_le_one (k : Type u) [CommRing k] (τ : k) {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap k (PresentedTL k τ n)) := by
  have hempty : IsEmpty (Fin (n - 1)) := by
    rw [Nat.sub_eq_zero_of_le hn]
    exact Fin.isEmpty'
  obtain ⟨f, -, -⟩ := existsUnique_algHom_gen (k := k) (τ := τ) (n := n) (A := k)
    (fun i => hempty.elim i) (fun i => hempty.elim i) (fun i => hempty.elim i)
    (fun i => hempty.elim i)
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · have h := congrArg f hab
    rwa [AlgHom.commutes, AlgHom.commutes] at h
  · have hx : x ∈ Algebra.adjoin k (Set.range (PresentedTL.gen k τ n)) := by
      rw [adjoin_range_gen_eq_top]
      exact Algebra.mem_top
    rw [Set.range_eq_empty, Algebra.adjoin_empty] at hx
    exact Algebra.mem_bot.1 hx

/-- On one strand over the complex numbers the algebra is `ℂ`. -/
theorem bijective_algebraMap_one (τ : ℂ) :
    Function.Bijective (algebraMap ℂ (PresentedTL ℂ τ 1)) :=
  bijective_algebraMap_of_le_one ℂ τ le_rfl

/-- On one strand over the rationals with the parameter `1` the algebra is `ℚ`: there is no
generator. -/
theorem bijective_algebraMap_one_rat :
    Function.Bijective (algebraMap ℚ (PresentedTL ℚ 1 1)) :=
  bijective_algebraMap_of_le_one ℚ 1 le_rfl

/-- On two strands the unit and the generator form a basis: every element is `a + b e` for
exactly one pair of scalars `a`, `b`. -/
theorem existsUnique_eq_smul_one_add_smul_gen (x : PresentedTL k τ 2) :
    ∃! p : k × k, x = p.1 • (1 : PresentedTL k τ 2) + p.2 • PresentedTL.gen k τ 2 0 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram k τ 2
  have h0 : φ (PresentedTL.gen k τ 2 0) = TL.gen k τ 0 (Nat.lt_succ_self 1) := hφ 0
  refine ⟨(TL.eps k τ 2 (φ x),
    (TL.basis k τ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (φ x)), ?_, ?_⟩
  · apply φ.injective
    rw [map_add, map_smul, map_smul, map_one, h0]
    exact TL.eq_smul_one_add_smul_gen (φ x)
  · rintro ⟨a, b⟩ hab
    have h1 := congrArg φ hab
    rw [map_add, map_smul, map_smul, map_one, h0] at h1
    have h2 := (TL.eq_smul_one_add_smul_gen (φ x)).symm.trans h1
    have h3 : (TL.eps k τ 2 (φ x) - a) • (1 : TL k τ 2) +
        ((TL.basis k τ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (φ x) - b) •
          TL.gen k τ 0 (Nat.lt_succ_self 1) = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, h2, sub_self]
    obtain ⟨h4, h5⟩ := TL.smul_one_add_smul_gen_eq_zero 0 (Nat.lt_succ_self 1) h3
    rw [sub_eq_zero.1 h4, sub_eq_zero.1 h5]

/-- On two strands the algebra is commutative. -/
theorem mul_comm_two (x y : PresentedTL k τ 2) : x * y = y * x := by
  obtain ⟨⟨a, b⟩, rfl, -⟩ := existsUnique_eq_smul_one_add_smul_gen x
  obtain ⟨⟨c, d⟩, rfl, -⟩ := existsUnique_eq_smul_one_add_smul_gen y
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul]
  rw [mul_comm c a, mul_comm d b, mul_comm c b, mul_comm d a]
  abel

/-! ### The generators -/

/-- Over a nontrivial ring a generator is not zero. -/
theorem gen_ne_zero [Nontrivial k] (i : Fin (n - 1)) : PresentedTL.gen k τ n i ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram k τ n
  intro h
  have h1 := congrArg φ h
  rw [hφ, map_zero] at h1
  exact TL.gen_ne_zero _ _ h1

/-- Over a nontrivial ring a generator is not the unit. -/
theorem gen_ne_one [Nontrivial k] (i : Fin (n - 1)) : PresentedTL.gen k τ n i ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram k τ n
  intro h
  have h1 := congrArg φ h
  rw [hφ, map_one] at h1
  exact TL.gen_ne_one _ _ h1

/-- Over a nontrivial ring generators with different indices are different. -/
theorem gen_injective [Nontrivial k] : Function.Injective (PresentedTL.gen k τ n) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram k τ n
  intro i j h
  have h1 := congrArg φ h
  rw [hφ, hφ] at h1
  exact Fin.ext (AlgebraSanity.gen_injective _ _ h1)

/-- When `τ` is invertible, a generator divided by `τ` is an idempotent. -/
theorem smul_gen_mul_smul_gen (τ' : k) (hτ : τ * τ' = 1) (i : Fin (n - 1)) :
    (τ' • PresentedTL.gen k τ n i) * (τ' • PresentedTL.gen k τ n i) =
      τ' • PresentedTL.gen k τ n i := by
  rw [smul_mul_assoc, mul_smul_comm, gen_mul_self, smul_smul, smul_smul, mul_assoc,
    mul_comm τ' τ, hτ, mul_one]

/-- The product of two neighbouring generators squares to itself. -/
theorem gen_mul_gen_mul_self (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    PresentedTL.gen k τ n i * PresentedTL.gen k τ n j *
      (PresentedTL.gen k τ n i * PresentedTL.gen k τ n j) =
      PresentedTL.gen k τ n i * PresentedTL.gen k τ n j := by
  rw [← mul_assoc, gen_mul_gen_mul_gen i j hij]

/-- On three strands the two generators do not commute, whatever the parameter: the algebra is
not commutative. -/
theorem gen_mul_gen_ne [Nontrivial k] (τ : k) :
    PresentedTL.gen k τ 3 0 * PresentedTL.gen k τ 3 1 ≠
      PresentedTL.gen k τ 3 1 * PresentedTL.gen k τ 3 0 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram k τ 3
  have h0 : φ (PresentedTL.gen k τ 3 0) = TL.gen k τ 0 (by decide) := hφ 0
  have h1 : φ (PresentedTL.gen k τ 3 1) = TL.gen k τ 1 (by decide) := hφ 1
  have e1 : AlgebraSanity.u₂.comp AlgebraSanity.u₁ = AlgebraSanity.u₁₂ := by decide
  have e2 : AlgebraSanity.u₂.loops AlgebraSanity.u₁ = 0 := by decide
  have e3 : AlgebraSanity.u₁.comp AlgebraSanity.u₂ = AlgebraSanity.u₂₁ := by decide
  have e4 : AlgebraSanity.u₁.loops AlgebraSanity.u₂ = 0 := by decide
  intro h
  have h2 := congrArg φ h
  rw [map_mul, map_mul, h0, h1, AlgebraSanity.gen_three.1, AlgebraSanity.gen_three.2,
    AlgebraSanity.basis_mul_basis, AlgebraSanity.basis_mul_basis, e1, e2, e3, e4, pow_zero,
    one_smul, one_smul] at h2
  exact absurd ((TL.basis k τ 3).injective h2) (by decide)

/-- The source's case: over the complex numbers with any parameter, `e₁ e₂ ≠ e₂ e₁` in
`TL_3(τ)`. -/
theorem gen_mul_gen_ne_complex (τ : ℂ) :
    PresentedTL.gen ℂ τ 3 0 * PresentedTL.gen ℂ τ 3 1 ≠
      PresentedTL.gen ℂ τ 3 1 * PresentedTL.gen ℂ τ 3 0 :=
  gen_mul_gen_ne τ

/-! ### Values over the rationals with the parameter `2` -/

/-- Over the rationals with the parameter `2`, the generator on two strands is not zero. -/
theorem gen_ne_zero_two : PresentedTL.gen ℚ 2 2 0 ≠ 0 :=
  gen_ne_zero 0

/-- Over the rationals with the parameter `2`, the square of the generator on two strands is
twice the generator and not the generator: the factor `τ` of relation (iii) counts. -/
theorem gen_mul_self_ne_gen :
    PresentedTL.gen ℚ 2 2 0 * PresentedTL.gen ℚ 2 2 0 ≠ PresentedTL.gen ℚ 2 2 0 := by
  rw [gen_mul_self, two_smul]
  exact fun h => gen_ne_zero_two (add_left_cancel (h.trans (add_zero _).symm))

/-- Over the rationals with the parameter `2`, on three strands the generators do not
commute: relation (i) does not reach neighbours. -/
theorem gen_mul_gen_ne_two :
    PresentedTL.gen ℚ 2 3 0 * PresentedTL.gen ℚ 2 3 1 ≠
      PresentedTL.gen ℚ 2 3 1 * PresentedTL.gen ℚ 2 3 0 :=
  gen_mul_gen_ne 2

/-- Over the rationals with the parameter `2`, on three strands `e₁ e₂ e₁` is `e₁` and not
`e₂`. -/
theorem gen_mul_gen_mul_gen_ne_gen :
    PresentedTL.gen ℚ 2 3 0 * PresentedTL.gen ℚ 2 3 1 * PresentedTL.gen ℚ 2 3 0 ≠
      PresentedTL.gen ℚ 2 3 1 := by
  rw [gen_mul_gen_mul_gen 0 1 (Or.inl rfl)]
  exact fun h => absurd (gen_injective h) (by decide)

/-- Over the rationals with the parameter `2`, on three strands `e₁ e₂ e₁` is `e₁` and not
`2 e₁`: relation (ii) carries no factor `τ`. -/
theorem gen_mul_gen_mul_gen_ne_smul :
    PresentedTL.gen ℚ 2 3 0 * PresentedTL.gen ℚ 2 3 1 * PresentedTL.gen ℚ 2 3 0 ≠
      (2 : ℚ) • PresentedTL.gen ℚ 2 3 0 := by
  rw [gen_mul_gen_mul_gen 0 1 (Or.inl rfl)]
  rw [two_smul]
  exact fun h => gen_ne_zero 0 (add_left_cancel ((add_zero _).trans h)).symm

/-- Over the rationals with the parameter `2`, on four strands the first and the last
generator commute. -/
theorem gen_mul_gen_comm_four :
    PresentedTL.gen ℚ 2 4 0 * PresentedTL.gen ℚ 2 4 2 =
      PresentedTL.gen ℚ 2 4 2 * PresentedTL.gen ℚ 2 4 0 :=
  gen_mul_gen_comm 0 2 (Or.inl (by decide))

/-- Over the rationals with the parameter `2`, the algebra on four strands has dimension
`14`. -/
theorem finrank_four : Module.finrank ℚ (PresentedTL ℚ 2 4) = 14 := by
  rw [finrank_eq_catalan, catalan_eq_centralBinom_div]
  decide

/-! ### The older presentation -/

/-- **The older presentation gives the same algebra**: the algebra `TemperleyLieb`, presented by
the same generators with the relations listed in another order, is isomorphic to the presented
algebra by an isomorphism that matches the generators. -/
theorem exists_algEquiv_temperleyLieb (k : Type u) [CommRing k] (τ : k) (n : ℕ) :
    ∃ φ : PresentedTL k τ n ≃ₐ[k] TemperleyLieb k τ n,
      ∀ i : Fin (n - 1), φ (PresentedTL.gen k τ n i) = TemperleyLieb.e k τ n i := by
  have hsq : ∀ i : Fin (n - 1),
      TemperleyLieb.e k τ n i * TemperleyLieb.e k τ n i = τ • TemperleyLieb.e k τ n i := by
    intro i
    have h : TemperleyLieb.Rel k τ n (FreeAlgebra.ι k i * FreeAlgebra.ι k i)
        (τ • FreeAlgebra.ι k i) := Or.inl ⟨i, rfl, rfl⟩
    have h1 := RingQuot.mkAlgHom_rel k h
    rwa [map_mul, map_smul] at h1
  have hbraid : ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      TemperleyLieb.e k τ n i * TemperleyLieb.e k τ n j * TemperleyLieb.e k τ n i =
        TemperleyLieb.e k τ n i := by
    intro i j hij
    have h : TemperleyLieb.Rel k τ n (FreeAlgebra.ι k i * FreeAlgebra.ι k j * FreeAlgebra.ι k i)
        (FreeAlgebra.ι k i) := Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
    have h1 := RingQuot.mkAlgHom_rel k h
    rwa [map_mul, map_mul] at h1
  have hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j →
      TemperleyLieb.e k τ n i * TemperleyLieb.e k τ n j =
        TemperleyLieb.e k τ n j * TemperleyLieb.e k τ n i := by
    intro i j hij
    have h : TemperleyLieb.Rel k τ n (FreeAlgebra.ι k i * FreeAlgebra.ι k j)
        (FreeAlgebra.ι k j * FreeAlgebra.ι k i) := Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩)
    have h1 := RingQuot.mkAlgHom_rel k h
    rwa [map_mul, map_mul] at h1
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_gen (k := k) (τ := τ) (n := n)
    (TemperleyLieb.e k τ n) hcomm hbraid hsq
  let g : TemperleyLieb k τ n →ₐ[k] PresentedTL k τ n :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (PresentedTL.gen k τ n), by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
      · rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        exact gen_mul_self i
      · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact gen_mul_gen_mul_gen i j hij
      · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact gen_mul_gen_comm i j (Or.inl hij)⟩
  have hg : ∀ i, g (TemperleyLieb.e k τ n i) = PresentedTL.gen k τ n i := fun i => by
    change (RingQuot.liftAlgHom k _) (RingQuot.mkAlgHom k _ _) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    change f (g (TemperleyLieb.e k τ n i)) = TemperleyLieb.e k τ n i
    rw [hg, hf]
  · refine algHom_ext_gen fun i => ?_
    rw [AlgHom.comp_apply, hf, hg, AlgHom.id_apply]

end TemperleyLiebB.PresentedSanity
