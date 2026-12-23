import Canon.Published2.LegLabels.Reparametrize
import Canon.Lemmas.Links2.LegLabels.Reparametrize
import Canon.FiniteTypeFoundations.JacobiCategory.Space

/-!
# Tests for linear changes of the variables on the legs of Jacobi diagrams

The change `x → α + β`, `y → α - β` is computed on struts, a change of sign on the tripod; maps of
colours give the change of colours of the library, changes of variables compose like matrices, and
they agree with the substitution of vectors in the value of a diagram. On series the exponential
of a quadratic goes to the exponential of the changed quadratic.
-/

noncomputable section

namespace Published2.LegLabels.ReparametrizeSanity

open Jacobi FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' C'' : Type}

/-! ### Values -/

/-- The change of variables `x → α + β`, `y → α - β`, where `x`, `α` are numbered `0` and `y`,
`β` are numbered `1`. A strut with both ends of colour `x` goes to the four struts of the choices:
`αα`, twice `αβ` and `ββ`. -/
theorem sumDifference_square :
    reparametrize ![Finsupp.single 0 (1 : ℚ) + Finsupp.single 1 1,
        Finsupp.single 0 1 - Finsupp.single 1 1] (strut ℚ (0 : Fin 2) 0) =
      strut ℚ (0 : Fin 2) 0 + (2 : ℚ) • strut ℚ 0 1 + strut ℚ 1 1 := by
  simp only [reparametrize_strut_eq_sum, Fin.sum_univ_two, strut_swap (1 : Fin 2) 0]
  simp
  module

/-- After `x → α + β`, `y → α - β` the strut between `x` and `y` is the difference of the struts
`αα` and `ββ`. -/
theorem sumDifference_product :
    reparametrize ![Finsupp.single 0 (1 : ℚ) + Finsupp.single 1 1,
        Finsupp.single 0 1 - Finsupp.single 1 1] (strut ℚ (0 : Fin 2) 1) =
      strut ℚ (0 : Fin 2) 0 - strut ℚ 1 1 := by
  simp only [reparametrize_strut_eq_sum, Fin.sum_univ_two, strut_swap (1 : Fin 2) 0]
  simp
  module

/-- Every leg counts: if every colour `c` is replaced by the multiple `a c • c`, a diagram is
multiplied by the product of the factors of its legs. -/
theorem reparametrize_smul_single (a : C → k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) :
    reparametrize (fun c => Finsupp.single c (a c)) (of k G col) =
      (∏ l, a (col l)) • of k G col := by
  rw [reparametrize_of_eq_sum_piFinset _ G col (fun l => {col l})
    fun l => Finsupp.support_single_subset, Fintype.piFinset_singleton, Finset.sum_singleton]
  simp

/-- A diagram without legs does not change. -/
theorem reparametrize_theta (M : C → C' →₀ k) :
    reparametrize M (of k Diagram.theta (Empty.elim : Empty → C)) =
      of k Diagram.theta (Empty.elim : Empty → C') := by
  rw [reparametrize_of, Fintype.piFinset_of_isEmpty, Fintype.sum_unique, Finset.univ_eq_empty,
    Finset.prod_empty, one_smul]
  exact congrArg (of k _) (funext fun l => l.elim)

/-- The change of sign of one of the three colours of a tripod changes its sign, and the tripod is
not zero: the change of variables is not the identity. -/
theorem reparametrize_tripod_ne :
    reparametrize (fun c : Fin 3 => Finsupp.single c (if c = 0 then (-1 : ℚ) else 1))
        (of ℚ Diagram.tripod id) = - of ℚ Diagram.tripod id ∧
      of ℚ Diagram.tripod (id : Fin 3 → Fin 3) ≠ 0 := by
  constructor
  · rw [reparametrize_smul_single, Fin.prod_univ_three]
    simp
  · intro h
    have h' := congrArg (crossEval ℚ fun i a : Fin 3 => if i = a then (1 : ℚ) else 0) h
    rw [map_zero, crossEval_tripod, Finset.sum_eq_single id] at h'
    · simp [epsilon, epsilonInt_zero_one_two] at h'
    · intro c _ hc
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm), zero_mul]
    · exact fun hm => absurd (Finset.mem_univ _) hm

/-! ### First properties -/

/-- A map of colours, as a change of variables, is the change of colours of the library. -/
theorem reparametrize_map (u : C → C') :
    reparametrize (fun c => Finsupp.single (u c) (1 : k)) = recolour k u :=
  reparametrize_single k u

/-- Two changes of variables, one after the other, are the change of variables by the combinations
of the combinations. -/
theorem reparametrize_comp (M : C → C' →₀ k) (N : C' → C'' →₀ k) (x : DiagramSpace k C) :
    reparametrize N (reparametrize M x) =
      reparametrize (fun c => (M c).sum fun a r => r • N a) x :=
  reparametrize_reparametrize M N x

/-- The change of variables `x → α + β`, `y → α - β` is undone by `α → (x + y) / 2`,
`β → (x - y) / 2`. -/
theorem sumDifference_inverse (x : DiagramSpace ℚ (Fin 2)) :
    reparametrize ![Finsupp.single 0 (2⁻¹ : ℚ) + Finsupp.single 1 2⁻¹,
        Finsupp.single 0 2⁻¹ - Finsupp.single 1 2⁻¹]
      (reparametrize ![Finsupp.single 0 (1 : ℚ) + Finsupp.single 1 1,
        Finsupp.single 0 1 - Finsupp.single 1 1] x) = x := by
  have h : (fun c => ((![Finsupp.single 0 (1 : ℚ) + Finsupp.single 1 1,
      Finsupp.single 0 1 - Finsupp.single 1 1] : Fin 2 → Fin 2 →₀ ℚ) c).sum fun a r => r •
        (![Finsupp.single 0 (2⁻¹ : ℚ) + Finsupp.single 1 2⁻¹,
          Finsupp.single 0 2⁻¹ - Finsupp.single 1 2⁻¹] : Fin 2 → Fin 2 →₀ ℚ) a) =
      fun c : Fin 2 => Finsupp.single c (1 : ℚ) := by
    funext c
    rw [Finsupp.sum_fintype _ _ fun a => by simp, Fin.sum_univ_two]
    ext a
    fin_cases c <;> fin_cases a <;> norm_num
  rw [reparametrize_comp, h, reparametrize_single ℚ fun c : Fin 2 => c]
  have h1 : (recolour ℚ fun c : Fin 2 => c).toLinearMap = LinearMap.id :=
    hom_ext fun n L _ _ G col => by simp [Function.comp_def]
  exact LinearMap.congr_fun h1 x

/-- The value of a diagram at vectors, one for each colour, is unchanged if a linear change of
variables is made in the diagram and the opposite one in the vectors. -/
theorem value_reparametrize (M : C → C' →₀ k) (v : C' → Fin 3 → k) (x : DiagramSpace k C) :
    crossEval k v (reparametrize M x) =
      crossEval k (fun c i => (M c).sum fun a r => r * v a i) x :=
  crossEval_reparametrize M v x

/-! ### Series -/

/-- The change of variables acts on every term of a series. -/
theorem component_reparametrizeSeries (M : C → C' →₀ k) (x : JacobiSeries k C) (d : ℕ) :
    GradedCompletion.component _ d (reparametrizeSeries M x) =
      reparametrize M (GradedCompletion.component _ d x) :=
  GradedCompletion.component_map _ _ _ _

/-- The change of variables that keeps every colour keeps every series. -/
theorem reparametrizeSeries_id (x : JacobiSeries ℚ (Fin 3)) :
    reparametrizeSeries (fun c => Finsupp.single c (1 : ℚ)) x = x := by
  refine GradedCompletion.ext fun d => ?_
  have h1 : (recolour ℚ fun c : Fin 3 => c).toLinearMap = LinearMap.id :=
    hom_ext fun n L _ _ G col => by simp [Function.comp_def]
  rw [component_reparametrizeSeries, reparametrize_single ℚ fun c : Fin 3 => c]
  exact LinearMap.congr_fun h1 _

/-- The exponential of the quadratic with matrix `A` goes to the exponential of the quadratic with
matrix `Nᵀ A N`, where `N` is the matrix of the change of variables. -/
theorem reparametrizeSeries_expStruts [Algebra ℚ k] [Fintype C] [Fintype C'] (A : Matrix C C k)
    (M : C → C' →₀ k) (N : Matrix C C' k) (hN : ∀ c a, N c a = M c a) :
    reparametrizeSeries M (JacobiSeries.expStruts k A) =
      JacobiSeries.expStruts k (N.transpose * A * N) := by
  rw [reparametrizeSeries, JacobiSeries.expStruts, GradedCompletion.map_exp,
    JacobiSeries.expStruts]
  refine congrArg GradedCompletion.exp (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · simp only [strutsOfMatrix, map_sum, map_smul, reparametrize_strut_eq_sum, Finset.smul_sum,
      smul_smul, Matrix.mul_apply, Matrix.transpose_apply, hN, Finset.sum_mul, Finset.sum_smul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset C'))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show A i j * (M i a * M j b) = M i a * A i j * M j b by ring]
  · exact map_zero _

end Published2.LegLabels.ReparametrizeSanity

end
