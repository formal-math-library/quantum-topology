import Canon.Published2.HeckeSeminormal.Character
import Canon.Published2.HeckeSeminormal.Eigenvalues
import Canon.Published2.HeckeSeminormal.PathIdempotent.Sanity
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for the eigenvalues of elements of the Hecke algebra

The elements with eigenvalues are the central ones, and the eigenvalues determine them. The sum of
the additive Jucys–Murphy elements and the full twist have the eigenvalues of the source, and a
generator has eigenvalues for two strands only.
-/

namespace Published2.HeckeSeminormal.EigenvaluesSanity

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram RepresentationSanity PathIdempotentSanity

variable {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {n : ℕ}

/-- A sum over the entries of a tableau is a sum over the cells of its shape. -/
theorem sum_content {μ : YoungDiagram} (V : StandardTableau n μ) {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) : ∑ i, f (V.1.content i) = ∑ c ∈ μ.cells, f (c.2 - c.1) := by
  refine Finset.sum_bij (fun i _ => V.1.box i) (fun i _ => ?_) (fun i _ j _ h => V.1.isStdSeq.1 h)
    (fun c hc => ?_) fun i _ => rfl
  · exact V.2.le (Std.mem_shape.2 ⟨i, rfl⟩)
  · obtain ⟨i, hi⟩ := Std.mem_shape.1 (V.2.ge hc)
    exact ⟨i, Finset.mem_univ i, hi⟩

/-- The additive Jucys–Murphy elements act by diagonal matrices of quantum integers. -/
theorem representation_jucysMurphy_add (μ : YoungDiagram) (i : Fin n) :
    representation ht n μ (Published.Hecke.jucysMurphy ((t : R) - 1) (t : R) i) =
      Matrix.diagonal fun V => qnum t (V.1.content i) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.2; omega⟩
  ext U V
  rw [representation_apply, jucysMurphy_eq_jm, rev_jm, seminormalRep_jm, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases h : U = V
  · rw [if_pos h, if_pos (congrArg Subtype.val h.symm), h]
  · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]

/-- **The source's example.** The sum of the Jucys–Murphy elements has the sums of the quantum
integers of the contents as eigenvalues. -/
theorem hasEigenvalues_sum_jucysMurphy :
    HasEigenvalues ht (∑ i : Fin n, Published.Hecke.jucysMurphy ((t : R) - 1) (t : R) i)
      fun μ => ∑ c ∈ μ.cells, qnum t (c.2 - c.1) := by
  intro μ
  rw [map_sum]
  ext U V
  rw [Matrix.sum_apply, Matrix.algebraMap_matrix_apply]
  simp only [representation_jucysMurphy_add, Matrix.diagonal_apply]
  split_ifs with h
  · exact sum_content U (qnum t)
  · exact Finset.sum_const_zero

/-- The full twist, the product of the Jucys–Murphy elements, has powers of the parameter as
eigenvalues, whose exponents contain the sum of the contents. -/
theorem hasEigenvalues_fullTwist :
    HasEigenvalues ht
      (List.ofFn fun i : Fin n => Published3.heckeJucysMurphy ((t : R) - 1) (t : R) i).prod
      fun μ => (t ^ (((n * (n - 1) / 2 : ℕ) : ℤ) + ∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : Rˣ) := by
  intro μ
  have h : representation ht n μ ∘ (fun i => Published3.heckeJucysMurphy ((t : R) - 1) (t : R) i) =
      Matrix.diagonalRingHom (StandardTableau n μ) R ∘ fun (i : Fin n) V =>
        ((t ^ ((i : ℤ) + V.1.content i) : Rˣ) : R) := by
    funext i
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.2; omega⟩
    exact representation_jucysMurphy ht i
  have h1 (V : StandardTableau n μ) : ∏ i : Fin n, t ^ ((i : ℤ) + V.1.content i) =
      t ^ (((n * (n - 1) / 2 : ℕ) : ℤ) + ∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) := by
    rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i), ← sum_content V fun c => c,
      Nat.cast_sum, ← Finset.sum_add_distrib]
    exact (map_prod (zpowersHom Rˣ t)
      (fun i : Fin n => Multiplicative.ofAdd ((i : ℤ) + V.1.content i)) _).symm
  rw [map_list_prod, List.map_ofFn, h, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn,
    Matrix.algebraMap_eq_diagonal]
  refine congrArg Matrix.diagonal (funext fun V => ?_)
  rw [Finset.prod_apply, ← Units.coe_prod, h1]
  rfl

/-- The source's condition `y e_V = m_μ e_V` for the idempotents. -/
theorem hasEigenvalues_iff_mul_pathIdempotent (y : HeckeAlgebraB R ((t : R) - 1) t n)
    (m : YoungDiagram → R) : HasEigenvalues ht y m ↔
      ∀ V : Std n, y * pathIdempotent t V = m V.shape • pathIdempotent t V := by
  have h1 (V : Std n) (μ : YoungDiagram) : m μ • representation ht n μ (pathIdempotent t V) =
      m V.shape • representation ht n μ (pathIdempotent t V) := by
    ext U W
    rw [Matrix.smul_apply, Matrix.smul_apply, representation_pathIdempotent t ht]
    split_ifs with h
    · rw [← h.2, U.2]
    · rw [smul_zero, smul_zero]
  constructor
  · intro h V
    rw [← sub_eq_zero]
    refine eq_zero_of_representation_eq_zero ht _ fun μ => ?_
    rw [map_sub, map_mul, map_smul, h, ← Algebra.smul_def, h1, sub_self]
  · intro h μ
    rw [← mul_one y, ← sum_pathIdempotent t ht, Finset.mul_sum, map_sum]
    simp only [h, map_smul, ← h1]
    rw [← Finset.smul_sum, ← map_sum, sum_pathIdempotent t ht, map_one,
      Algebra.smul_def, mul_one]

/-- An element has eigenvalues if and only if it is central. -/
theorem exists_hasEigenvalues_iff (y : HeckeAlgebraB R ((t : R) - 1) t n) :
    (∃ m, HasEigenvalues ht y m) ↔ y ∈ Subalgebra.center R _ := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · rintro ⟨m, h⟩ x
    rw [← sub_eq_zero]
    refine eq_zero_of_representation_eq_zero ht _ fun μ => ?_
    rw [map_sub, map_mul, map_mul, h, Algebra.commutes, sub_self]
  · intro h
    have h1 (μ) : representation ht n μ y ∈ Set.range (Matrix.scalar _) := by
      refine Matrix.mem_range_scalar_of_commute_single fun U V _ => ?_
      obtain ⟨x, hx⟩ := representation_surjective ht (Matrix.single U V 1)
      rw [← hx, Commute, SemiconjBy, ← map_mul, ← map_mul, h]
    choose m hm using h1
    exact ⟨m, fun μ => (hm μ).symm⟩

/-- A central element is determined by its eigenvalues. -/
theorem eq_of_hasEigenvalues {y y' : HeckeAlgebraB R ((t : R) - 1) t n} {m : YoungDiagram → R}
    (h : HasEigenvalues ht y m) (h' : HasEigenvalues ht y' m) : y = y' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_representation_eq_zero ht _ fun μ => ?_
  rw [map_sub, h, h', sub_self]

/-- The eigenvalues in terms of the irreducible characters. -/
theorem hasEigenvalues_iff_character (y : HeckeAlgebraB R ((t : R) - 1) t n)
    (m : YoungDiagram → R) :
    HasEigenvalues ht y m ↔ ∀ μ x, character ht n μ (y * x) = m μ * character ht n μ x := by
  constructor
  · intro h μ x
    rw [character, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul, h, ← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro h μ
    refine Matrix.ext_iff_trace_mul_right.2 fun M => ?_
    obtain ⟨x, rfl⟩ := representation_surjective ht M
    rw [← map_mul, ← Algebra.smul_def, Matrix.trace_smul]
    exact h μ x

/-- For two strands the generator has the eigenvalue `t` for the row and `-1` for the column. -/
theorem hasEigenvalues_T : HasEigenvalues ht (T ((t : R) - 1) (t : R) (0 : Fin (2 - 1)))
    fun μ => if (0, 1) ∈ μ then (t : R) else -1 := by
  intro μ
  beta_reduce
  by_cases hμ : μ.card = 2
  · split_ifs with h
    · rw [representation_T_of_row, Algebra.algebraMap_eq_smul_one]
      intro c hc
      by_contra h1
      have h2 : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) ⊆ μ.cells := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact μ.up_left_mem le_rfl (Nat.zero_le _) h
        · exact h
        · exact μ.up_left_mem (Nat.one_le_iff_ne_zero.2 h1) (Nat.zero_le _) hc
      exact absurd (Finset.card_le_card h2) (by rw [← YoungDiagram.card, hμ]; decide)
    · rw [representation_T_of_column, map_neg, map_one]
      intro c hc
      by_contra h1
      exact h (μ.up_left_mem (Nat.zero_le _) (Nat.one_le_iff_ne_zero.2 h1) hc)
  · have := StandardTableauSanity.isEmpty_of_card_ne hμ
    exact Subsingleton.elim _ _

/-- For three strands the generators have no eigenvalues. -/
theorem not_hasEigenvalues_T [Nontrivial R] (m : YoungDiagram → R) :
    ¬ HasEigenvalues ht (T ((t : R) - 1) (t : R) (0 : Fin (3 - 1))) m := by
  intro h
  let μ : YoungDiagram := ⟨{(0, 0), (0, 1), (1, 0)}, fun a b hb ha => by
    obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hb
    simp at ha ⊢
    omega⟩
  obtain ⟨U, hU⟩ := (StandardTableauSanity.exists_box_eq_iff_of_hook (μ := μ) rfl _).2 (Or.inl rfl)
  obtain ⟨V, hV⟩ := (StandardTableauSanity.exists_box_eq_iff_of_hook (μ := μ) rfl _).2 (Or.inr rfl)
  have hd (W : StandardTableau 3 μ) : m μ = diagC t (W.1.content 1 - W.1.content 0) := by
    have h1 := congrFun (congrFun (h μ) W) W
    rw [representation_T, generatorMatrix, if_pos rfl, Matrix.algebraMap_matrix_apply,
      if_pos rfl] at h1
    exact h1.symm
  have h1 : m μ = t := (hd U).trans ((congrArg (diagC t) (by simp [Std.content, hU])).trans
    (diagC_one t))
  have h2 : m μ = -1 :=
    (hd V).trans ((congrArg (diagC t) (by simp [Std.content, hV])).trans (diagC_neg_one ht))
  have h3 := ht.isUnit_qnum (d := 1 + 1) (by decide)
  rw [qnum_add_one, qnum_one, zp, zpow_one, ← h1, h2, add_neg_cancel] at h3
  exact not_isUnit_zero h3

end Published2.HeckeSeminormal.EigenvaluesSanity
