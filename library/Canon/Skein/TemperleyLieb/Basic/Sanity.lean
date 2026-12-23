import Canon.Skein.TemperleyLieb.Basic
import Canon.TemperleyLieb.Presented
import Canon.TemperleyLieb.Algebra.Sanity
import Canon.Lemmas.TemperleyLieb.Presentation
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for the Temperley–Lieb algebra presented by generators and relations

The tests concern the relations `TemperleyLieb.Rel`, the algebra `TemperleyLieb` that they
present and its generators `TemperleyLieb.e`.

* The generators satisfy the three families of relations. A family of elements of an algebra is
  compatible with `TemperleyLieb.Rel` exactly when it satisfies them; such a family is the image
  of the generators under one and only one homomorphism, and the generators generate.
* The algebra is the algebra of Temperley–Lieb diagrams `TemperleyLiebB.TL` and the presented
  algebra `TemperleyLiebB.PresentedTL`, generators going to generators.
* Values. The algebra is free of rank the `n`-th Catalan number: rank `1` for `n ≤ 1`, where it
  is the ground ring; rank `2` for `n = 2`, where `1` and the generator form a basis and the
  algebra is commutative; rank `5` for `n = 3`; rank `14` for `n = 4`. Over the field with two
  elements it has `2`, `4`, `32` elements for `n = 1`, `2`, `3`. On three strands the
  generators act on a free module of rank two by the matrices with rows `(δ, 1)`, `(0, 0)` and
  `(0, 0)`, `(1, δ)`. The generators are pairwise different and different from `0` and `1`.
* What fails. The two generators on three strands do not commute, and the products of the free
  generators in the two orders are not related; with the parameter `2` a generator is not
  idempotent, and `e₁ e₂ e₁` is neither `e₂` nor `2 e₁`; elements of an algebra that fail a
  relation are not the images of the generators under any homomorphism.
-/

namespace TemperleyLieb.BasicSanity

open TemperleyLieb TemperleyLiebB

universe u v

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-! ### The three relations -/

/-- The square of a generator is `δ` times the generator. -/
theorem e_mul_self (i : Fin (n - 1)) : e R δ n i * e R δ n i = δ • e R δ n i := by
  have h : Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R i) (δ • FreeAlgebra.ι R i) :=
    Or.inl ⟨i, rfl, rfl⟩
  have h1 := RingQuot.mkAlgHom_rel R h
  rwa [map_mul, map_smul] at h1

/-- A generator multiplied on both sides of a neighbour gives the generator back. -/
theorem e_mul_e_mul_e (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e R δ n i * e R δ n j * e R δ n i = e R δ n i := by
  have h : Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
      (FreeAlgebra.ι R i) := Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
  have h1 := RingQuot.mkAlgHom_rel R h
  rwa [map_mul, map_mul] at h1

/-- Generators whose indices differ by more than one commute, in whichever order the indices
come. -/
theorem e_mul_e_comm (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    e R δ n i * e R δ n j = e R δ n j * e R δ n i := by
  have key : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j →
      e R δ n i * e R δ n j = e R δ n j * e R δ n i := by
    intro i j h
    have h0 : Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R j)
        (FreeAlgebra.ι R j * FreeAlgebra.ι R i) := Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩)
    have h1 := RingQuot.mkAlgHom_rel R h0
    rwa [map_mul, map_mul] at h1
  rcases hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-! ### Compatible families and the universal property -/

/-- A family of elements of an algebra is compatible with `TemperleyLieb.Rel`, in the sense that
the homomorphism of the free algebra that it defines takes related elements to equal ones,
exactly when it satisfies the three families of relations of the Temperley–Lieb algebra. -/
theorem forall_rel_lift_eq_iff {A : Type v} [Semiring A] [Algebra R A] (a : Fin (n - 1) → A) :
    (∀ x y, Rel R δ n x y → FreeAlgebra.lift R a x = FreeAlgebra.lift R a y) ↔
      (∀ i j : Fin (n - 1), ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) → a i * a j = a j * a i) ∧
      (∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → a i * a j * a i = a i) ∧
      ∀ i, a i * a i = δ • a i := by
  constructor
  · intro H
    have key : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j → a i * a j = a j * a i := by
      intro i j h
      have h1 := H _ _ (Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩))
      rwa [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h1
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rcases hij with h | h
      · exact key i j h
      · exact (key j i h).symm
    · have h1 := H _ _ (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩))
      rwa [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h1
    · have h1 := H _ _ (Or.inl ⟨i, rfl, rfl⟩)
      rwa [map_mul, map_smul, FreeAlgebra.lift_ι_apply] at h1
  · rintro ⟨hcomm, hbraid, hsq⟩ x y
      (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact hsq i
    · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact hbraid i j hij
    · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact hcomm i j (Or.inl hij)

/-- Two homomorphisms out of the algebra that agree on the generators are equal. -/
theorem algHom_ext_e {A : Type v} [Semiring A] [Algebra R A]
    {f g : TemperleyLieb R δ n →ₐ[R] A} (h : ∀ i, f (e R δ n i) = g (e R δ n i)) : f = g :=
  RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext h))

/-- **The universal property**: elements of an algebra that satisfy the three families of
relations are the images of the generators under one and only one homomorphism. -/
theorem existsUnique_algHom_e {A : Type v} [Semiring A] [Algebra R A] (a : Fin (n - 1) → A)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j → a i * a j = a j * a i)
    (hbraid : ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → a i * a j * a i = a i)
    (hsq : ∀ i, a i * a i = δ • a i) :
    ∃! f : TemperleyLieb R δ n →ₐ[R] A, ∀ i, f (e R δ n i) = a i := by
  have hrel : ∀ x y, Rel R δ n x y → FreeAlgebra.lift R a x = FreeAlgebra.lift R a y :=
    (forall_rel_lift_eq_iff a).2 ⟨fun i j hij => by
      rcases hij with h | h
      · exact hcomm i j h
      · exact (hcomm j i h).symm, hbraid, hsq⟩
  have hf : ∀ i, RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R a, hrel⟩ (e R δ n i) = a i := by
    intro i
    change RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R _ _) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  exact ⟨_, hf, fun g hg => algHom_ext_e fun i => (hg i).trans (hf i).symm⟩

/-- The images of the generators under a homomorphism satisfy the relations: a family one of
whose members does not square to `δ` times itself is not the image of the generators. -/
theorem not_exists_algHom_of_mul_self_ne {A : Type v} [Semiring A] [Algebra R A]
    (a : Fin (n - 1) → A) (i : Fin (n - 1)) (hi : a i * a i ≠ δ • a i) :
    ¬ ∃ f : TemperleyLieb R δ n →ₐ[R] A, ∀ j, f (e R δ n j) = a j := by
  rintro ⟨f, hf⟩
  apply hi
  rw [← hf i, ← map_mul, e_mul_self, map_smul]

/-- The generators generate the algebra. -/
theorem adjoin_range_e_eq_top : Algebra.adjoin R (Set.range (e R δ n)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R δ n) x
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

/-! ### The same algebra as the other constructions -/

/-- The algebra is the algebra of Temperley–Lieb diagrams on `n` strands with loop value `δ`,
the generator with index `i` going to the diagram with an arc between the points `i`, `i + 1` at
the bottom and at the top. -/
theorem exists_algEquiv_diagram (R : Type u) [CommRing R] (δ : R) (n : ℕ) :
    ∃ φ : TemperleyLieb R δ n ≃ₐ[R] TL R δ n,
      ∀ i : Fin (n - 1), φ (e R δ n i) = TL.gen R δ (i : ℕ) (by omega) := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_e (δ := δ) (n := n)
    (fun i : Fin (n - 1) => TL.gen R δ (i : ℕ) (by omega))
    (fun i j hij => TL.gen_mul_gen_comm (i : ℕ) (j : ℕ) (Nat.add_lt_of_lt_sub j.2) hij)
    (fun i j hij => TL.gen_mul_gen_mul_gen (i : ℕ) (j : ℕ) (Nat.add_lt_of_lt_sub i.2)
      (Nat.add_lt_of_lt_sub j.2) (by omega))
    (fun i => TL.gen_mul_self (i : ℕ) (Nat.add_lt_of_lt_sub i.2))
  obtain ⟨g, hg⟩ := TL.exists_algHom_of_relations (k := R) (δ := δ) (n := n)
    (fun i => if hi : i < n - 1 then e R δ n ⟨i, hi⟩ else 0)
    (fun i hi => by
      rw [dif_pos (by omega : i < n - 1)]
      exact e_mul_self _)
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact e_mul_e_mul_e _ _ (by
        rcases hij with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl))
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact e_mul_e_comm _ _ (Or.inl hij))
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
    rintro x ⟨i, hi, rfl⟩
    rw [AlgHom.comp_apply, hg i hi, dif_pos (by omega : i < n - 1), hf, AlgHom.id_apply]
  · refine algHom_ext_e fun i => ?_
    rw [AlgHom.comp_apply, hf, hg (i : ℕ) (by omega), dif_pos i.2, AlgHom.id_apply]

/-- The algebra is the presented Temperley–Lieb algebra `TemperleyLiebB.PresentedTL`, whose
relations are listed in another order, each generator going to the generator with the same
index. -/
theorem exists_algEquiv_presentedTL (R : Type u) [CommRing R] (δ : R) (n : ℕ) :
    ∃ φ : TemperleyLieb R δ n ≃ₐ[R] PresentedTL R δ n,
      ∀ i : Fin (n - 1), φ (e R δ n i) = PresentedTL.gen R δ n i := by
  have hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j →
      PresentedTL.gen R δ n i * PresentedTL.gen R δ n j =
        PresentedTL.gen R δ n j * PresentedTL.gen R δ n i := by
    intro i j h
    have h0 : PresentedTL.Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R j)
        (FreeAlgebra.ι R j * FreeAlgebra.ι R i) := Or.inl ⟨i, j, Or.inl h, rfl, rfl⟩
    have h1 := RingQuot.mkAlgHom_rel R h0
    rwa [map_mul, map_mul] at h1
  have hbraid : ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      PresentedTL.gen R δ n i * PresentedTL.gen R δ n j * PresentedTL.gen R δ n i =
        PresentedTL.gen R δ n i := by
    intro i j h
    have h0 : PresentedTL.Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
        (FreeAlgebra.ι R i) := Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩)
    have h1 := RingQuot.mkAlgHom_rel R h0
    rwa [map_mul, map_mul] at h1
  have hsq : ∀ i : Fin (n - 1),
      PresentedTL.gen R δ n i * PresentedTL.gen R δ n i = δ • PresentedTL.gen R δ n i := by
    intro i
    have h0 : PresentedTL.Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R i)
        (δ • FreeAlgebra.ι R i) := Or.inr (Or.inr ⟨i, rfl, rfl⟩)
    have h1 := RingQuot.mkAlgHom_rel R h0
    rwa [map_mul, map_smul] at h1
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_e (δ := δ) (PresentedTL.gen R δ n) hcomm hbraid hsq
  let g : PresentedTL R δ n →ₐ[R] TemperleyLieb R δ n :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (e R δ n), by
      rintro x y (⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact e_mul_e_comm i j hij
      · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact e_mul_e_mul_e i j hij
      · rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        exact e_mul_self i⟩
  have hg : ∀ i, g (PresentedTL.gen R δ n i) = e R δ n i := fun i => by
    change (RingQuot.liftAlgHom R _) (RingQuot.mkAlgHom R _ _) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    change f (g (PresentedTL.gen R δ n i)) = PresentedTL.gen R δ n i
    rw [hg, hf]
  · refine algHom_ext_e fun i => ?_
    rw [AlgHom.comp_apply, hf, hg, AlgHom.id_apply]

/-! ### Rank -/

/-- The algebra is a free module over the ground ring. -/
theorem free (R : Type u) [CommRing R] (δ : R) (n : ℕ) :
    Module.Free R (TemperleyLieb R δ n) := by
  obtain ⟨φ, -⟩ := exists_algEquiv_diagram R δ n
  exact Module.Free.of_basis ((TL.basis R δ n).map φ.symm.toLinearEquiv)

/-- The rank of the algebra on `n` strands is the `n`-th Catalan number. -/
theorem finrank_eq_catalan [Nontrivial R] (δ : R) (n : ℕ) :
    Module.finrank R (TemperleyLieb R δ n) = catalan n := by
  obtain ⟨φ, -⟩ := exists_algEquiv_diagram R δ n
  rw [φ.toLinearEquiv.finrank_eq, AlgebraSanity.finrank_eq_catalan]

/-- Over the complex numbers, as in the source, the algebra on three strands has dimension `5`
for every value of the parameter. -/
theorem finrank_three (τ : ℂ) : Module.finrank ℂ (TemperleyLieb ℂ τ 3) = 5 := by
  rw [finrank_eq_catalan, catalan_three]

/-- Over the complex numbers the algebra on two strands has dimension `2`. -/
theorem finrank_two (τ : ℂ) : Module.finrank ℂ (TemperleyLieb ℂ τ 2) = 2 := by
  rw [finrank_eq_catalan, catalan_two]

/-- Over the rationals with the parameter `2` the algebra on four strands has dimension `14`. -/
theorem finrank_four : Module.finrank ℚ (TemperleyLieb ℚ 2 4) = 14 := by
  rw [finrank_eq_catalan, catalan_eq_centralBinom_div]
  decide

/-- The quotient of the free algebra on two generators by `TemperleyLieb.Rel` with three strands
has rank `5`, over any nontrivial ring. -/
theorem finrank_ringQuot_rel_three [Nontrivial R] (δ : R) :
    Module.finrank R (RingQuot (Rel R δ 3)) = 5 :=
  (finrank_eq_catalan δ 3).trans catalan_three

/-! ### Counting over a finite field -/

/-- The number of elements of the algebra on `n` strands over a field `K` is
`Nat.card K ^ catalan n`: over a field with `q` elements it has `q ^ catalan n` elements. -/
theorem natCard_eq_pow (K : Type u) [Field K] (δ : K) (n : ℕ) :
    Nat.card (TemperleyLieb K δ n) = Nat.card K ^ catalan n := by
  obtain ⟨φ, -⟩ := exists_algEquiv_diagram K δ n
  have hfin : Module.Finite K (TemperleyLieb K δ n) :=
    Module.Finite.of_basis ((TL.basis K δ n).map φ.symm.toLinearEquiv)
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_eq_catalan]

/-- Over the field with two elements and with the parameter `1`, the algebra on one strand has
two elements. -/
theorem natCard_one : Nat.card (TemperleyLieb (ZMod 2) 1 1) = 2 := by
  rw [natCard_eq_pow, Nat.card_zmod, catalan_one, pow_one]

/-- Over the field with two elements and with the parameter `1`, the algebra on two strands has
four elements. -/
theorem natCard_two : Nat.card (TemperleyLieb (ZMod 2) 1 2) = 4 := by
  rw [natCard_eq_pow, Nat.card_zmod, catalan_two]
  rfl

/-- Over the field with two elements and with the parameter `1`, the algebra on three strands
has `2 ^ 5 = 32` elements. -/
theorem natCard_three : Nat.card (TemperleyLieb (ZMod 2) 1 3) = 32 := by
  rw [natCard_eq_pow, Nat.card_zmod, catalan_three]
  rfl

/-! ### Few strands -/

/-- For `n ≤ 1` there is no generator and the algebra is the ground ring. This covers `n = 1`,
the smallest case of the source, and `n = 0`, which the source leaves out. -/
theorem bijective_algebraMap_of_le_one (R : Type u) [CommRing R] (δ : R) {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap R (TemperleyLieb R δ n)) := by
  have hempty : IsEmpty (Fin (n - 1)) := by
    rw [Nat.sub_eq_zero_of_le hn]
    exact Fin.isEmpty'
  obtain ⟨f, -, -⟩ := existsUnique_algHom_e (δ := δ) (n := n) (A := R)
    (fun i => hempty.elim i) (fun i => hempty.elim i) (fun i => hempty.elim i)
    (fun i => hempty.elim i)
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · have h := congrArg f hab
    rwa [AlgHom.commutes, AlgHom.commutes] at h
  · have hx : x ∈ Algebra.adjoin R (Set.range (e R δ n)) := by
      rw [adjoin_range_e_eq_top]
      exact Algebra.mem_top
    rw [Set.range_eq_empty, Algebra.adjoin_empty] at hx
    exact Algebra.mem_bot.1 hx

/-- The algebra on one strand over the complex numbers is `ℂ`. -/
theorem bijective_algebraMap_one (τ : ℂ) :
    Function.Bijective (algebraMap ℂ (TemperleyLieb ℂ τ 1)) :=
  bijective_algebraMap_of_le_one ℂ τ le_rfl

/-- On two strands every element is `a + b e` for exactly one pair of scalars `a`, `b`. -/
theorem existsUnique_eq_smul_one_add_smul_e (x : TemperleyLieb R δ 2) :
    ∃! p : R × R, x = p.1 • (1 : TemperleyLieb R δ 2) + p.2 • e R δ 2 0 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram R δ 2
  have h0 : φ (e R δ 2 0) = TL.gen R δ 0 (Nat.lt_succ_self 1) := hφ 0
  refine ⟨(TL.eps R δ 2 (φ x),
    (TL.basis R δ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (φ x)), ?_, ?_⟩
  · apply φ.injective
    rw [map_add, map_smul, map_smul, map_one, h0]
    exact TL.eq_smul_one_add_smul_gen (φ x)
  · rintro ⟨a, b⟩ hab
    have h1 := congrArg φ hab
    rw [map_add, map_smul, map_smul, map_one, h0] at h1
    have h2 := (TL.eq_smul_one_add_smul_gen (φ x)).symm.trans h1
    have h3 : (TL.eps R δ 2 (φ x) - a) • (1 : TL R δ 2) +
        ((TL.basis R δ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (φ x) - b) •
          TL.gen R δ 0 (Nat.lt_succ_self 1) = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, h2, sub_self]
    obtain ⟨h4, h5⟩ := TL.smul_one_add_smul_gen_eq_zero 0 (Nat.lt_succ_self 1) h3
    rw [sub_eq_zero.1 h4, sub_eq_zero.1 h5]

/-- The algebra on two strands is commutative. -/
theorem mul_comm_two (x y : TemperleyLieb R δ 2) : x * y = y * x := by
  obtain ⟨⟨a, b⟩, rfl, -⟩ := existsUnique_eq_smul_one_add_smul_e x
  obtain ⟨⟨c, d⟩, rfl, -⟩ := existsUnique_eq_smul_one_add_smul_e y
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul]
  rw [mul_comm c a, mul_comm d b, mul_comm c b, mul_comm d a]
  abel

/-! ### Three strands: the action on the link states with one arc -/

/-- On three strands there is a representation on a free module of rank two in which the two
generators act by the matrices with rows `(δ, 1)`, `(0, 0)` and `(0, 0)`, `(1, δ)`. -/
theorem exists_algHom_matrix_three (δ : R) :
    ∃ f : TemperleyLieb R δ 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R,
      f (e R δ 3 0) = !![δ, 1; 0, 0] ∧ f (e R δ 3 1) = !![0, 0; 1, δ] := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_e (δ := δ) (n := 3)
    (![!![δ, 1; 0, 0], !![0, 0; 1, δ]] : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (fun i j hij => by
      have hj : (j : ℕ) < 2 := j.2
      omega)
    (fun i j hij => by
      have hi : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
        have hi2 : (i : ℕ) < 2 := i.2
        have hj2 : (j : ℕ) < 2 := j.2
        rcases hij with h | h
        · exact Or.inl ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
        · exact Or.inr ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (fun i => by
      have hi : i = 0 ∨ i = 1 := by
        have hi2 : (i : ℕ) < 2 := i.2
        rcases Nat.lt_or_ge (i : ℕ) 1 with h | h
        · exact Or.inl (Fin.ext (by simp; omega))
        · exact Or.inr (Fin.ext (by simp; omega))
      rcases hi with rfl | rfl
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  exact ⟨f, hf 0, hf 1⟩

/-- On three strands the two generators do not commute, whatever the parameter. -/
theorem e_mul_e_ne [Nontrivial R] (δ : R) :
    e R δ 3 0 * e R δ 3 1 ≠ e R δ 3 1 * e R δ 3 0 := by
  obtain ⟨f, h0, h1⟩ := exists_algHom_matrix_three δ
  intro h
  have h2 := congrArg (fun x => f x 0 0) h
  simp only [map_mul, h0, h1, Matrix.mul_apply, Fin.sum_univ_two] at h2
  simp at h2

/-- Over the complex numbers `e₁ e₂ ≠ e₂ e₁` on three strands. -/
theorem e_mul_e_ne_complex (τ : ℂ) :
    e ℂ τ 3 0 * e ℂ τ 3 1 ≠ e ℂ τ 3 1 * e ℂ τ 3 0 :=
  e_mul_e_ne τ

/-- The products of the two free generators on three strands in the two orders are not related
by `TemperleyLieb.Rel`: there is no commutation relation between neighbours. -/
theorem not_rel_ι_mul_ι [Nontrivial R] (δ : R) :
    ¬ Rel R δ 3 (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1)
      (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) := by
  intro h
  have h1 := RingQuot.mkAlgHom_rel R h
  rw [map_mul, map_mul] at h1
  exact e_mul_e_ne δ h1

/-! ### The generators -/

/-- Over a nontrivial ring no generator is zero. -/
theorem e_ne_zero [Nontrivial R] (i : Fin (n - 1)) : e R δ n i ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram R δ n
  intro h
  have h1 := congrArg φ h
  rw [hφ, map_zero] at h1
  exact TL.gen_ne_zero _ _ h1

/-- Over a nontrivial ring no generator is the unit. -/
theorem e_ne_one [Nontrivial R] (i : Fin (n - 1)) : e R δ n i ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram R δ n
  intro h
  have h1 := congrArg φ h
  rw [hφ, map_one] at h1
  exact TL.gen_ne_one _ _ h1

/-- Over a nontrivial ring the generators with different indices are different. -/
theorem e_injective [Nontrivial R] : Function.Injective (e R δ n) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_diagram R δ n
  intro i j h
  have h1 := congrArg φ h
  rw [hφ, hφ] at h1
  exact Fin.ext (AlgebraSanity.gen_injective _ _ h1)

/-- When `δ` has an inverse `δ'`, the multiple `δ' e` of a generator is an idempotent. -/
theorem smul_e_mul_smul_e (δ' : R) (hδ : δ * δ' = 1) (i : Fin (n - 1)) :
    (δ' • e R δ n i) * (δ' • e R δ n i) = δ' • e R δ n i := by
  rw [smul_mul_assoc, mul_smul_comm, e_mul_self, smul_smul, smul_smul, mul_assoc,
    mul_comm δ' δ, hδ, mul_one]

/-! ### Values over the rationals with the parameter `2` -/

/-- Over the rationals with the parameter `2`, the generator on two strands is not an
idempotent: its square is twice itself. -/
theorem e_mul_self_ne_e : e ℚ 2 2 0 * e ℚ 2 2 0 ≠ e ℚ 2 2 0 := by
  rw [e_mul_self, two_smul]
  exact fun h => e_ne_zero (0 : Fin (2 - 1)) (add_left_cancel (h.trans (add_zero _).symm))

/-- Over the rationals with the parameter `2`, on three strands `e₁ e₂ e₁` is not `e₂`. -/
theorem e_mul_e_mul_e_ne_e : e ℚ 2 3 0 * e ℚ 2 3 1 * e ℚ 2 3 0 ≠ e ℚ 2 3 1 := by
  rw [e_mul_e_mul_e 0 1 (Or.inl rfl)]
  exact fun h => absurd (e_injective h) (by decide)

/-- Over the rationals with the parameter `2`, on three strands `e₁ e₂ e₁` is not `2 e₁`. -/
theorem e_mul_e_mul_e_ne_smul :
    e ℚ 2 3 0 * e ℚ 2 3 1 * e ℚ 2 3 0 ≠ (2 : ℚ) • e ℚ 2 3 0 := by
  rw [e_mul_e_mul_e 0 1 (Or.inl rfl), two_smul]
  exact fun h => e_ne_zero (0 : Fin (3 - 1)) (add_left_cancel ((add_zero _).trans h)).symm

/-- Over the rationals with the parameter `2`, on four strands the first and the third
generator commute. -/
theorem e_mul_e_comm_four : e ℚ 2 4 0 * e ℚ 2 4 2 = e ℚ 2 4 2 * e ℚ 2 4 0 :=
  e_mul_e_comm 0 2 (Or.inl (by decide))

end TemperleyLieb.BasicSanity
