/-
Tests for Chevalley generators of a Lie superalgebra.
-/
import Canon.Lemmas.Links2.LieSuper.Leibniz
import Canon.Lemmas.Links2.LieSuper.OspOneTwo
import Canon.Lemmas.Links2.LieSuper.SlTwoOne
import Canon.Lemmas.Links2.LieSuper.Subalgebra
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.Published2.LieSuper.Chevalley
import Canon.Published2.LieSuper.Roots
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Tests for Chevalley generators of a Lie superalgebra

The Lie superalgebras `osp(1|2)` and `sl(2|1)` have Chevalley generators of rank one and two.  Each
of the conditions on Chevalley generators is needed, and the generators determine the Cartan matrix.
-/

namespace Published2.LieSuper.ChevalleySanity

open LieSuperalgebraB.Witness Module

section Examples

/-- **Example.** The odd basis vectors of `osp(1|2)` are Chevalley generators with the Cartan matrix
`(1)`. -/
theorem isChevalleySystem_osp : IsChevalleySystem (ospOneTwo ℚ) !![1] (fun _ : Fin 1 => 1)
    (fun _ => ![0, 0, 0, 1, 0]) (fun _ => ![0, 0, 0, 0, 1]) (fun _ => ![1, 0, 0, 0, 0]) := by
  refine ⟨fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun i j => ?_, fun i j => ?_,
    linearIndependent_unique_iff.2 fun h => one_ne_zero (congrFun h 0),
    eq_top_of_odd isSubalgebra_generatedSubalgebra.2 (subset_generatedSubalgebra (.inl ⟨0, rfl⟩))
      (subset_generatedSubalgebra (.inr ⟨0, rfl⟩))⟩
  · rw [if_pos (Subsingleton.elim i j)]
    ext k
    fin_cases k <;> simp [ospOneTwo_bracket]
  · constructor <;> ext k <;> fin_cases k <;> simp [ospOneTwo_bracket]

/-- **Example.** The matrices next to the diagonal are Chevalley generators of `sl(2|1)`.  The first
simple root is even and the second one is odd. -/
theorem isChevalleySystem_sl :
    IsChevalleySystem (slTwoOne ℚ) !![2, -1; 1, 0] ![0, 1] (slE ℚ) (slF ℚ) (slH ℚ) :=
  ⟨fun i => ⟨slE_mem i, slF_mem i⟩, slE_bracket_slF,
    fun i j => ⟨slH_bracket_slE i j, slH_bracket_slF i j⟩, slH_linearIndependent,
    eq_top_of_slE_of_slF isSubalgebra_generatedSubalgebra.2
      (fun i => subset_generatedSubalgebra (.inl ⟨i, rfl⟩))
      fun i => subset_generatedSubalgebra (.inr ⟨i, rfl⟩)⟩

/-- **Value.** In `sl(2|1)` the even simple root has the value `1` at the second coroot. -/
theorem simpleRoot_sl :
    simpleRoot (slH_linearIndependent (K := ℚ)) !![2, -1; 1, 0] 0
      ⟨slH ℚ 1, Submodule.subset_span ⟨1, rfl⟩⟩ = 1 := by
  rw [← Basis.span_apply (slH_linearIndependent (K := ℚ)) 1, simpleRoot, Basis.constr_basis]
  rfl

/-- **Value.** The simple roots `ε₁ - ε₂`, `ε₂` of type `B₂` have the coroots `ε₁ - ε₂`, `2ε₂`; the
long root has the value `-2` at the coroot of the short one. -/
theorem cartanMatrix_typeB :
    cartanMatrix (K := ℚ) ![![1, -1], ![0, 2]]
      ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 - LinearMap.proj 1, LinearMap.proj 1] =
      !![2, -1; -2, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cartanMatrix]

/-- **Non-example.** The odd generators of `osp(1|2)` are no Chevalley generators of even degree. -/
theorem not_isChevalleySystem_degree : ¬ IsChevalleySystem (ospOneTwo ℚ) !![1] (fun _ : Fin 1 => 0)
    (fun _ => ![0, 0, 0, 1, 0]) (fun _ => ![0, 0, 0, 0, 1]) (fun _ => ![1, 0, 0, 0, 0]) :=
  fun h => one_ne_zero (h.mem_part 0).1.1

/-- **Non-example.** The element `h` is the bracket of the generators, so it cannot be replaced by
`2h`. -/
theorem not_isChevalleySystem_double : ¬ IsChevalleySystem (ospOneTwo ℚ) !![2] (fun _ : Fin 1 => 1)
    (fun _ => ![0, 0, 0, 1, 0]) (fun _ => ![0, 0, 0, 0, 1]) (fun _ => ![2, 0, 0, 0, 0]) := by
  intro h
  have h1 := congrFun (h.bracket_e_f 0 0) 0
  simp [ospOneTwo_bracket] at h1

/-- **Non-example.** The number `2` is not the Cartan matrix of the odd generators of `osp(1|2)`. -/
theorem not_isChevalleySystem_matrix : ¬ IsChevalleySystem (ospOneTwo ℚ) !![2] (fun _ : Fin 1 => 1)
    (fun _ => ![0, 0, 0, 1, 0]) (fun _ => ![0, 0, 0, 0, 1]) (fun _ => ![1, 0, 0, 0, 0]) := by
  intro h
  have h1 := congrFun (h.bracket_h 0 0).1 3
  simp [ospOneTwo_bracket] at h1

/-- **Non-example.** Two basis vectors of an abelian Lie algebra are no Chevalley generators, as
their bracket is zero. -/
theorem not_isChevalleySystem_abelian : ¬ IsChevalleySystem evenPlane 0 (fun _ : Fin 1 => 0)
    (fun _ => (1, 0)) (fun _ => (0, 1)) (fun _ => 0) :=
  fun h => h.linearIndependent.ne_zero 0 rfl

/-- **Non-example.** The even elements `e`, `f`, `h` of `osp(1|2)` satisfy the relations of
Chevalley generators, but they do not generate the algebra. -/
theorem not_isChevalleySystem_even : ¬ IsChevalleySystem (ospOneTwo ℚ) !![2] (fun _ : Fin 1 => 0)
    (fun _ => ![0, 1, 0, 0, 0]) (fun _ => ![0, 0, 1, 0, 0]) (fun _ => ![1, 0, 0, 0, 0]) := by
  intro h
  have h1 : generatedSubalgebra (ospOneTwo ℚ) (Set.range (fun _ : Fin 1 => ![0, 1, 0, 0, 0]) ∪
      Set.range fun _ : Fin 1 => ![0, 0, 1, 0, 0]) ≤ (ospOneTwo ℚ).part 0 := by
    refine generatedSubalgebra_le ⟨fun x hx => Submodule.mem_sup_left ⟨hx, hx⟩, fun x hx y hy =>
      (ospOneTwo ℚ).bracket_mem 0 0 x y hx hy⟩ ?_
    rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact ⟨rfl, rfl⟩
  rw [h.generatedSubalgebra_eq] at h1
  exact one_ne_zero (h1 (Submodule.mem_top (x := ![0, 0, 0, 1, 0]))).1

end Examples

section Matrices

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L] {h : ι → L}

/-- **Value.** The simple root `α_i` has the value `A_ki` at `h_k`. -/
theorem simpleRoot_apply (hh : LinearIndependent K h) (A : Matrix ι ι K) (i k : ι) :
    simpleRoot hh A i ⟨h k, Submodule.subset_span ⟨k, rfl⟩⟩ = A k i := by
  rw [← Basis.span_apply hh k, simpleRoot, Basis.constr_basis]

/-- **Value.** The Cartan matrix of the simple roots is `A`. -/
theorem cartanMatrix_simpleRoot (hh : LinearIndependent K h) (A : Matrix ι ι K) :
    cartanMatrix (fun i => (⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span K (Set.range h)))
      (simpleRoot hh A) = A :=
  Matrix.ext fun i j => simpleRoot_apply hh A j i

/-- **Link.** For a base of a root system the Cartan matrix of the simple roots and coroots is the
transpose of Mathlib's. -/
theorem cartanMatrix_base {κ M N : Type*} [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {P : RootPairing κ K M N} [P.IsCrystallographic] (b : P.Base) :
    cartanMatrix (fun i : b.support => P.coroot i) (fun j => P.toLinearMap (P.root j)) =
      b.cartanMatrix.transpose.map (algebraMap ℤ K) := by
  ext i j
  exact (b.algebraMap_cartanMatrixIn_apply ℤ j i).symm

/-- **Example.** The Cartan matrix of `sl(2|1)` has the Gram matrix of its simple roots as a
symmetrisation. -/
theorem isSymmetrization_sl : IsSymmetrization !![(2 : ℚ), -1; 1, 0] !![2, -1; -1, 0] := by
  refine ⟨?_, ![1, -1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

/-- **Non-example.** A matrix with one nonzero entry off the diagonal has no symmetrisation. -/
theorem not_isSymmetrization (B : Matrix (Fin 2) (Fin 2) ℚ) :
    ¬ IsSymmetrization !![0, 1; 0, 0] B := by
  rintro ⟨hB, d, hd, h⟩
  have h1 : 1 = d 0 * B 0 1 := h 0 1
  have h2 : 0 = d 1 * B 1 0 := h 1 0
  have h3 : B 0 1 = 0 := (hB.apply 1 0).trans ((mul_eq_zero.1 h2.symm).resolve_left (hd 1))
  rw [h3, mul_zero] at h1
  exact one_ne_zero h1

/-- **Non-example.** The zero matrix is no multiple of a nonzero one by an invertible matrix. -/
theorem not_isSymmetrization_zero : ¬ IsSymmetrization (0 : Matrix (Fin 1) (Fin 1) ℚ) 1 := by
  rintro ⟨-, d, hd, h⟩
  exact hd 0 (by simpa using (h 0 0).symm)

end Matrices

section Properties

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {A : Matrix ι ι K} {p : ι → ZMod 2} {e f h : ι → L}

/-- **Property.** The elements `h_i` are even. -/
theorem h_mem (H : IsChevalleySystem g A p e f h) (i : ι) : h i ∈ g.part 0 := by
  have h1 := g.bracket_mem (p i) (p i) _ _ (H.mem_part i).1 (H.mem_part i).2
  rwa [H.bracket_e_f, if_pos rfl, show p i + p i = 0 by generalize p i = x; revert x; decide] at h1

/-- **Property.** The elements `h_i` commute. -/
theorem bracket_h_h (H : IsChevalleySystem g A p e f h) (i j : ι) : g.bracket (h i) (h j) = 0 := by
  have h1 := bracket_leibniz g (h_mem H i) (H.mem_part j).1 (f j)
  rw [H.bracket_e_f, if_pos rfl, (H.bracket_h i j).1, (H.bracket_h i j).2] at h1
  rw [h1]
  simp [H.bracket_e_f]

/-- **Property.** The generators determine the Cartan matrix. -/
theorem matrix_unique {A' : Matrix ι ι K} (H : IsChevalleySystem g A p e f h)
    (H' : IsChevalleySystem g A' p e f h) : A = A' := by
  ext i j
  have he : e j ≠ 0 := fun h0 => H.linearIndependent.ne_zero j (by
    have h1 := H.bracket_e_f j j
    rwa [h0, map_zero, LinearMap.zero_apply, if_pos rfl, eq_comm] at h1)
  exact smul_left_injective K he ((H.bracket_h i j).1.symm.trans (H'.bracket_h i j).1)

/-- **Property.** The raising generator `e_i` is a root vector for the simple root `α_i`. -/
theorem e_mem_weightSpace (H : IsChevalleySystem g A p e f h) (i : ι) :
    e i ∈ weightSpace g (Submodule.span K (Set.range h)) (simpleRoot H.linearIndependent A i) := by
  refine (Submodule.mem_iInf _).2 fun x => End.mem_eigenspace_iff.2 ?_
  have h1 : (g.bracket.flip (e i)).domRestrict (Submodule.span K (Set.range h)) =
      (simpleRoot H.linearIndependent A i).smulRight (e i) := by
    refine (Basis.span H.linearIndependent).ext fun k => ?_
    rw [Basis.span_apply]
    exact (H.bracket_h k i).1.trans (by rw [LinearMap.smulRight_apply, simpleRoot_apply])
  exact LinearMap.congr_fun h1 x

end Properties

end Published2.LieSuper.ChevalleySanity
