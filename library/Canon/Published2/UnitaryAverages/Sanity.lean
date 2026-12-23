import Canon.Lemmas.Links2.GNS.CommutationTheorem
import Canon.Published2.UnitaryAverages
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Checks on averages over unitaries

The averages of a complex two by two matrix over all unitaries contain the scalar matrix with the
same trace, and those over the diagonal unitaries contain the diagonal part.  All averages have the
same trace.  For a finite von Neumann algebra in its standard representation the averages over the
commutant are those over the right multiplications by unitaries.
-/

namespace Published2.UnitaryAveragesSanity

open Matrix

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {N : StarSubalgebra ℂ B} {b : B}

/-- Conjugates by unitaries of `N` are averages, and so is the element itself. -/
theorem conj_mem {u : B} (hu : u ∈ unitary B) (hN : u ∈ N) :
    u * b * star u ∈ unitaryAverages N b ∧ b ∈ unitaryAverages N b :=
  ⟨subset_convexHull ℝ _ ⟨u, hu, hN, rfl⟩,
    subset_convexHull ℝ _ ⟨1, one_mem _, one_mem _, by simp⟩⟩

/-- The midpoint of two averages is an average. -/
theorem midpoint_mem {x y : B} (hx : x ∈ unitaryAverages N b) (hy : y ∈ unitaryAverages N b) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ unitaryAverages N b :=
  convex_convexHull ℝ _ hx hy (by norm_num) (by norm_num) (by norm_num)

/-- Averages of averages are averages. -/
theorem subset_of_mem {x : B} (hx : x ∈ unitaryAverages N b) :
    unitaryAverages N x ⊆ unitaryAverages N b := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨u, hu, hN, rfl⟩
  let f : B →ₗ[ℝ] B := (LinearMap.mulLeftRight ℂ (u, star u)).restrictScalars ℝ
  have h : f x ∈ f '' unitaryAverages N b := ⟨x, hx, rfl⟩
  rw [unitaryAverages, f.image_convexHull] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨_, ⟨v, hv, hvN, rfl⟩, rfl⟩
  exact ⟨u * v, mul_mem hu hv, mul_mem hN hvN, by simp [f, mul_assoc]⟩

/-- An element that commutes with the unitaries of `N` has no other averages. -/
theorem eq_singleton (h : ∀ u ∈ N, u * b = b * u) : unitaryAverages N b = {b} := by
  have : {x | ∃ u ∈ unitary B, u ∈ N ∧ x = u * b * star u} = {b} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, one_mem _, one_mem _, by simp⟩, ?_⟩
    rintro _ ⟨u, hu, hN, rfl⟩
    rw [h u hN, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  rw [unitaryAverages, this, convexHull_singleton]

/-- A trace is constant on the averages. -/
theorem trace_eq {f : B →ₗ[ℂ] ℂ} (hf : ∀ x y, f (x * y) = f (y * x)) {x : B}
    (hx : x ∈ unitaryAverages N b) : f x = f b := by
  have : x ∈ f.restrictScalars ℝ ⁻¹' {f b} := by
    refine convexHull_min ?_ ((convex_singleton _).linear_preimage _) hx
    rintro _ ⟨u, hu, -, rfl⟩
    show f _ = f b
    rw [hf, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  exact this

/-- The midpoint of `b` and its conjugate by a self-adjoint unitary of `N` is an average. -/
theorem half_add_conj_mem {u : B} (hu : star u = u) (h : u * u = 1) (hN : u ∈ N) :
    (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (u * b * u) ∈ unitaryAverages N b := by
  have := conj_mem (b := b) (Unitary.mem_iff.2 (by simp [hu, h])) hN
  rw [hu] at this
  exact midpoint_mem this.2 this.1

/-- **Dixmier averaging** for two by two matrices: the scalar matrix with the trace of `b` is an
average of `b`. -/
theorem trace_smul_one_mem (b : Matrix (Fin 2) (Fin 2) ℂ) :
    (b.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryAverages ⊤ b := by
  have h₁ : _ ∈ unitaryAverages ⊤ b := half_add_conj_mem (u := !![1, 0; 0, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp [one_fin_two]) trivial
  have h₂ := subset_of_mem h₁ <| half_add_conj_mem (u := !![0, 1; 1, 0])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp [one_fin_two]) trivial
  convert h₂ using 1
  rw [eta_fin_two b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two] <;> ring

/-- The diagonal part of `b` is an average of `b` over the unitary diagonal matrices, that is, over
the unitaries that commute with the matrix with diagonal `(1, -1)`.  It is the only diagonal one. -/
theorem diagonal_mem_iff (b : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) :
    diagonal d ∈ unitaryAverages (StarSubalgebra.centralizer ℂ {!![1, 0; 0, -1]}) b ↔
      d = b.diag := by
  have hD : star !![1, 0; 0, -1] = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  constructor
  · intro h
    have : diagonal d ∈ (diagLinearMap (Fin 2) ℝ ℂ) ⁻¹' {b.diag} := by
      refine convexHull_min ?_ ((convex_singleton _).linear_preimage _) h
      rintro _ ⟨u, hu, hN, rfl⟩
      have hc := ((StarSubalgebra.mem_centralizer_iff ℂ).1 hN _ rfl).1
      have h1 := Unitary.mul_star_self_of_mem hu
      have h01 : u 0 1 = 0 := by simpa [mul_apply, self_eq_neg] using congrFun₂ hc 0 1
      have h10 : u 1 0 = 0 := by simpa [mul_apply, neg_eq_self] using congrFun₂ hc 1 0
      ext i
      have h2 := congrFun₂ h1 i i
      fin_cases i <;> simp [mul_apply, h01, h10, star_apply] at h2 ⊢ <;>
        rw [mul_right_comm, h2, one_mul]
    exact (diag_diagonal d).symm.trans this
  · rintro rfl
    have h := half_add_conj_mem (b := b) hD (by simp [one_fin_two])
      ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => by
        rw [Set.mem_singleton_iff.1 hg, hD]; exact ⟨rfl, rfl⟩)
    convert h using 1
    rw [eta_fin_two b]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

section Trace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {τ : TracialState A}

/-- Let `A` be a finite von Neumann algebra, represented faithfully and with double commutant itself
on the Hilbert space of its trace.  The averages of an operator over the commutant are the convex
combinations of its conjugates by the right multiplications by unitaries of `A`. -/
theorem commutant (hτ : Function.Injective τ.leftMul)
    (hM : ∀ m ∈ τ.leftMul.generatedVonNeumannAlgebra, ∃ a, τ.leftMul a = m)
    (Q : τ.L2 →L[ℂ] τ.L2) :
    unitaryAverages τ.leftMul.generatedVonNeumannAlgebra.commutant.toStarSubalgebra Q =
      convexHull ℝ {x | ∃ u ∈ unitary A,
        x = (τ.rightMul u).unop * Q * (τ.rightMul (star u)).unop} := by
  have hr {c : A} (hc : (τ.rightMul c).unop = 1) : c = 1 := hτ <| by
    refine τ.ext_toL2 fun b => ?_
    have := congrArg (τ.rightMul b).unop (DFunLike.congr_fun hc (τ.toL2 1))
    simpa using this
  refine congrArg (convexHull ℝ) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨U, hU, hUM, rfl⟩
    obtain ⟨m, hm, h⟩ := (τ.mem_commutant_iff U).1 hUM
    obtain ⟨a, rfl⟩ := hM m hm
    obtain rfl : U = (τ.rightMul (star a)).unop := by
      ext ξ
      rw [h, τ.conjugation_leftMul_conjugation]
    have hs : star (τ.rightMul (star a)).unop = (τ.rightMul a).unop := by
      rw [← MulOpposite.unop_star, ← map_star, star_star]
    refine ⟨star a, Unitary.mem_iff.2 ⟨hr ?_, hr ?_⟩, by rw [hs, star_star]⟩
    · rw [star_star, map_mul, MulOpposite.unop_mul, ← hs, Unitary.mul_star_self_of_mem hU]
    · rw [star_star, map_mul, MulOpposite.unop_mul, ← hs, Unitary.star_mul_self_of_mem hU]
  · rintro ⟨u, hu, rfl⟩
    have hs : (τ.rightMul (star u)).unop = star (τ.rightMul u).unop := by
      rw [← MulOpposite.unop_star, ← map_star]
    refine ⟨(τ.rightMul u).unop, Unitary.mem_iff.2 ⟨?_, ?_⟩,
      τ.mem_commutant_iff_forall.2 fun a => ?_, by rw [hs]⟩
    · rw [← hs, ← MulOpposite.unop_mul, ← map_mul, Unitary.mul_star_self_of_mem hu, map_one,
        MulOpposite.unop_one]
    · rw [← hs, ← MulOpposite.unop_mul, ← map_mul, Unitary.star_mul_self_of_mem hu, map_one,
        MulOpposite.unop_one]
    · exact τ.ext_toL2 fun b => by simp [mul_assoc]

end Trace

end Published2.UnitaryAveragesSanity
