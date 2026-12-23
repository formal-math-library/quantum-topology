/-
Tests for the symplectic leaves of affine Poisson varieties.
-/
import Canon.RingTheory.Poisson.SymplecticLeaf
import Canon.Lemmas.FurtherTheory.PoissonSubvariety
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.Poisson.PolynomialBracket
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for symplectic leaves

With the zero bracket every point is a leaf.  The symplectic plane is one leaf.  For `{x, y} = x`
on the plane every point of the line `x = 0` is a leaf by itself and the rest is one leaf.  The
leaves of the dual of `sl₂` are the coadjoint orbits; on the nilpotent cone, which is singular at the
origin, they are the origin and its complement.
-/

noncomputable section

open Set MvPolynomial

namespace PoissonAlgebraSymplecticLeafSanity

open PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A point lies in its leaf. -/
theorem mem_self (P : PoissonAlgebra ℂ A) (χ : A →ₐ[ℂ] ℂ) : χ ∈ P.symplecticLeaf χ :=
  Relation.EqvGen.refl χ

/-- The leaves partition the points. -/
theorem leaf_eq_of_mem (P : PoissonAlgebra ℂ A) {χ χ' : A →ₐ[ℂ] ℂ}
    (h : χ' ∈ P.symplecticLeaf χ) : P.symplecticLeaf χ' = P.symplecticLeaf χ := by
  ext ψ
  exact ⟨fun h' => Relation.EqvGen.trans _ _ _ h h',
    fun h' => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h'⟩

/-- With the zero bracket each point is a leaf by itself. -/
theorem zero_bracket (χ : A →ₐ[ℂ] ℂ) :
    (PoissonPlane.zeroBracket ℂ A).symplecticLeaf χ = {χ} := by
  refine Subset.antisymm (fun χ' h => ?_) (singleton_subset_iff.2 (mem_self _ χ))
  suffices ∀ x y, Relation.EqvGen _ x y → x = y from (this χ χ' h).symm
  intro x y hxy
  induction hxy with
  | rel x y hr =>
    obtain ⟨h, γ, t, h0, ht, hd⟩ := hr
    refine AlgHom.ext fun g => ?_
    have hb : ∀ s ∈ uIcc 0 t, HasDerivWithinAt (fun r => γ r g) (0 : ℂ) (uIcc 0 t) s :=
      fun s hs => by simpa [PoissonPlane.zeroBracket_apply] using hd g s hs
    have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hb
      (fun _ _ => by simp) (left_mem_uIcc (a := (0 : ℝ)) (b := t)) right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [← h0, ← ht]
    exact this.symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### The plane -/

/-- On the plane with the zero bracket each point is a leaf by itself. -/
theorem plane_zero_bracket (χ : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ) :
    (PoissonPlane.zeroBracket ℂ (PoissonPlane.Plane ℂ)).symplecticLeaf χ = {χ} :=
  zero_bracket χ

/-- The derivative of a polynomial along a path in the plane. -/
theorem hasDerivAt_path {u u' : ℝ → Fin 2 → ℂ} {s : ℝ}
    (hu : ∀ n, HasDerivAt (fun r => u r n) (u' s n) s) (g : PoissonPlane.Plane ℂ) :
    HasDerivAt (fun r : ℝ => eval (u r) g)
      (u' s 0 * eval (u s) (pderiv 0 g) + u' s 1 * eval (u s) (pderiv 1 g)) s := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s a
  | add f g hf hg =>
    simp only [map_add]
    exact (hf.add hg).congr_deriv (by ring)
  | mul_X f n hf =>
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    refine (hf.mul (hu n)).congr_deriv ?_
    fin_cases n <;> simp <;> ring

/-- The derivative of a polynomial along a line of the plane. -/
theorem hasDerivAt_line (p v : Fin 2 → ℂ) (g : PoissonPlane.Plane ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => eval (fun i => p i + r * v i) g)
      (v 0 * eval (fun i => p i + s * v i) (pderiv 0 g) +
        v 1 * eval (fun i => p i + s * v i) (pderiv 1 g)) s :=
  hasDerivAt_path (u' := fun _ => v) (fun n => by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (v n)).const_add (p n)) g

/-- The symplectic plane is a single leaf. -/
theorem symplectic_plane (χ χ' : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ) :
    χ' ∈ (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)).symplecticLeaf χ := by
  refine Relation.EqvGen.rel _ _ ?_
  let p : Fin 2 → ℂ := fun i => χ (X i)
  let v : Fin 2 → ℂ := fun i => χ' (X i) - χ (X i)
  refine ⟨C (v 1) * X 0 - C (v 0) * X 1, fun r => aeval (fun i => p i + r * v i), 1, ?_, ?_, ?_⟩
  · refine MvPolynomial.algHom_ext fun i => ?_
    simp [p]
  · refine MvPolynomial.algHom_ext fun i => ?_
    simp [p, v]
  · intro g s _
    refine ((hasDerivAt_line p v g s).congr_deriv ?_).hasDerivWithinAt
    simp [PoissonPlane.planeBracket_apply,
      ← MvPolynomial.aeval_eq_eval]
    ring

/-- A solution of a linear equation `f' = c f` on `[0, t]` that starts at `0` ends at `0`. -/
theorem eq_zero_of_linear {f c : ℝ → ℂ} {t : ℝ}
    (hc : ContinuousOn c (uIcc 0 t))
    (hf : ∀ s ∈ uIcc 0 t, HasDerivWithinAt f (c s * f s) (uIcc 0 t) s) (h0 : f 0 = 0) :
    f t = 0 := by
  have hmaps : MapsTo (fun r : ℝ => t * r) (Icc 0 1) (uIcc 0 t) := by
    intro r hr
    rcases le_total 0 t with ht | ht
    · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg ht hr.1, mul_le_of_le_one_right ht hr.2⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by nlinarith [hr.2], mul_nonpos_iff.2 (Or.inr ⟨ht, hr.1⟩)⟩)
  have hu : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => f (t * r)) (t • (c (t * r) * f (t * r))) (Icc 0 1) r :=
    fun r hr => (hf _ (hmaps hr)).scomp r
      (by simpa using (hasDerivWithinAt_id r _).const_mul t) hmaps
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hc
  have := norm_le_gronwallBound_of_norm_deriv_right_le (K := |t| * K) (ε := 0)
    (fun r hr => (hu r hr).continuousWithinAt)
    (fun r hr => (hu r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr))
    (by simp [h0] : ‖f (t * 0)‖ ≤ 0)
    (fun r hr => by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, add_zero, mul_assoc]
      gcongr
      exact hK _ (hmaps (Ico_subset_Icc_self hr)))
    1 (right_mem_Icc.2 zero_le_one)
  simpa [gronwallBound_ε0_δ0] using this

/-- For `{x, y} = x` a point of the line `x = 0` is a leaf by itself. -/
theorem degenerate_plane (χ : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ) (hχ : χ (X 0) = 0) :
    (PoissonPlane.planeBracket (X 0 : PoissonPlane.Plane ℂ)).symplecticLeaf χ = {χ} := by
  set P := PoissonPlane.planeBracket (X 0 : PoissonPlane.Plane ℂ)
  -- a flow that starts on the line stays at its starting point
  have key : ∀ (h : PoissonPlane.Plane ℂ) (γ : ℝ → PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ) (t : ℝ),
      (∀ g : PoissonPlane.Plane ℂ, ∀ s ∈ uIcc 0 t,
        HasDerivWithinAt (fun r => γ r g) (γ s (P.bracket h g)) (uIcc 0 t) s) →
      γ 0 (X 0) = 0 → γ t = γ 0 := by
    intro h γ t hd h0
    have hx : ∀ s ∈ uIcc (0 : ℝ) t, γ s (X 0) = 0 := by
      intro s hs
      have hsub : uIcc (0 : ℝ) s ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc hs
      refine eq_zero_of_linear (f := fun r => γ r (X 0)) (c := fun r => γ r (-pderiv 1 h))
        (fun r hr => ((hd _ r (hsub hr)).continuousWithinAt.mono hsub)) (fun r hr => ?_) h0
      refine ((hd (X 0) r (hsub hr)).mono hsub).congr_deriv ?_
      rw [PoissonPlane.planeBracket_X_zero, map_neg, map_mul, map_neg]
      ring
    refine MvPolynomial.algHom_ext fun i => ?_
    have hz : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivWithinAt (fun r => γ r (X i)) (0 : ℂ) (uIcc 0 t) s := fun s hs => by
      simpa [P, PoissonPlane.planeBracket_apply, hx s hs] using hd (X i) s hs
    have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hz
      (fun _ _ => by simp) (left_mem_uIcc (a := (0 : ℝ)) (b := t)) right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  refine Subset.antisymm (fun χ' h => ?_) (singleton_subset_iff.2 (mem_self _ χ))
  suffices ∀ x y : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ, Relation.EqvGen _ x y →
      (x (X 0) = 0 ∨ y (X 0) = 0) → y = x from
    this χ χ' h (Or.inl hχ)
  intro x y hxy
  induction hxy with
  | rel x y hr =>
    obtain ⟨h, γ, t, h0, ht, hd⟩ := hr
    intro hor
    rcases hor with hx | hy
    · rw [← h0, ← ht]
      exact key h γ t hd (by rw [h0, hx])
    · -- run the same flow backwards
      have hmaps : MapsTo (fun r : ℝ => t - r) (uIcc 0 t) (uIcc 0 t) := by
        intro r hr
        rcases mem_uIcc.1 hr with ⟨a, b⟩ | ⟨a, b⟩
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      have := key (-h) (fun r => γ (t - r)) t (fun g s hs => by
        refine ((hd g _ (hmaps hs)).scomp s ((hasDerivWithinAt_id s _).const_sub t)
          hmaps).congr_deriv ?_
        simp) (by simpa [ht] using hy)
      simp only [sub_self, sub_zero, h0, ht] at this
      exact this.symm
  | refl x => exact fun _ => rfl
  | symm x y _ ih => exact fun hor => (ih hor.symm).symm
  | trans x y z _ _ ih₁ ih₂ =>
    rintro (hx | hz)
    · have e := ih₁ (Or.inl hx)
      exact (ih₂ (Or.inl (by rw [e, hx]))).trans e
    · have e := ih₂ (Or.inr hz)
      exact e.trans (ih₁ (Or.inr (by rw [← e, hz])))

/-- For `{x, y} = x` the points with `x ≠ 0` form one leaf: flows in every complex direction
occur, and pieces are composed. -/
theorem degenerate_plane_open_leaf (χ χ' : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ) (hχ : χ (X 0) ≠ 0)
    (hχ' : χ' (X 0) ≠ 0) :
    χ' ∈ (PoissonPlane.planeBracket (X 0 : PoissonPlane.Plane ℂ)).symplecticLeaf χ := by
  let x₀ := χ (X 0)
  let c : ℂ := Complex.log (χ' (X 0) / x₀)
  let d : ℂ := (χ' (X 1) - χ (X 1)) / χ' (X 0)
  let M : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ := aeval ![χ' (X 0), χ (X 1)]
  refine Relation.EqvGen.trans _ M _ (Relation.EqvGen.rel _ _ ?_) (Relation.EqvGen.rel _ _ ?_)
  · refine ⟨C (-c) * X 1, fun r => aeval ![x₀ * Complex.exp (r * c), χ (X 1)], 1, ?_, ?_, ?_⟩
    · exact MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [x₀]
    · refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp [M, c, Complex.exp_log (div_ne_zero hχ' hχ), x₀]
        field_simp
      · simp [M]
    · intro g s _
      refine ((hasDerivAt_path (u := fun r : ℝ => ![x₀ * Complex.exp (r * c), χ (X 1)])
        (u' := fun r : ℝ => ![x₀ * Complex.exp (r * c) * c, 0]) (s := s) (fun n => ?_) g).congr_deriv
          ?_).hasDerivWithinAt
      · fin_cases n
        · simpa [mul_assoc] using
            (((hasDerivAt_id s).ofReal_comp.mul_const c).cexp.const_mul x₀)
        · simpa using hasDerivAt_const s (χ (X 1))
      · simp [PoissonPlane.planeBracket_apply, ← MvPolynomial.aeval_eq_eval]
        ring
  · refine ⟨C d * X 0, fun r => aeval ![χ' (X 0), χ (X 1) + r * (d * χ' (X 0))], 1, ?_, ?_, ?_⟩
    · exact MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [M]
    · refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp
      · simp [d]
        field_simp
        ring
    · intro g s _
      refine ((hasDerivAt_path (u := fun r : ℝ => ![χ' (X 0), χ (X 1) + r * (d * χ' (X 0))])
        (u' := fun _ => ![0, d * χ' (X 0)]) (s := s) (fun n => ?_) g).congr_deriv
          ?_).hasDerivWithinAt
      · fin_cases n
        · simpa using hasDerivAt_const s (χ' (X 0))
        · simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (d * χ' (X 0))).const_add (χ (X 1))
      · simp [PoissonPlane.planeBracket_apply, ← MvPolynomial.aeval_eq_eval]
        ring

/-! ### Closed Poisson subvarieties -/

/-- A leaf that meets a closed Poisson subvariety, the zero set of an ideal that is stable under
brackets, lies in it. -/
theorem leaf_in_subvariety [IsNoetherianRing A] (P : PoissonAlgebra ℂ A) {I : Ideal A}
    (hI : ∀ a, ∀ b ∈ I, P.bracket a b ∈ I) {χ χ' : A →ₐ[ℂ] ℂ} (h : χ' ∈ P.symplecticLeaf χ)
    (hχ : ∀ a ∈ I, χ a = 0) : ∀ a ∈ I, χ' a = 0 :=
  (FurtherTheory.PoissonLeaf.forall_apply_eq_zero_iff P hI
    (IsNoetherian.noetherian I) h).1 hχ

/-- The leaves of a closed Poisson subvariety are leaves of the whole variety. -/
theorem mem_leaf_subvariety_iff [IsNoetherianRing A] {B : Type*} [CommRing B] [Algebra ℂ B]
    (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B) (π : A →ₐ[ℂ] B)
    (hπ : Function.Surjective π) (hb : ∀ a b, Q.bracket (π a) (π b) = π (P.bracket a b))
    (χ χ' : B →ₐ[ℂ] ℂ) :
    χ' ∈ Q.symplecticLeaf χ ↔ χ'.comp π ∈ P.symplecticLeaf (χ.comp π) :=
  (FurtherTheory.PoissonLeaf.comp_mem_symplecticLeaf_iff P Q π hπ
    (IsNoetherian.noetherian _) hb χ χ').symm

/-! ### The dual of `sl₂` and its nilpotent cone -/

/-- The brackets of the coordinates `e`, `h`, `f` of the dual of `sl₂`: `{h, e} = 2 e`,
`{h, f} = -2 f`, `{e, f} = h`. -/
def slTable : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![![0, -C 2 * X 0, X 1], ![C 2 * X 0, 0, -C 2 * X 2], ![-X 1, C 2 * X 2, 0]]

theorem exists_slTwo : ∃ P : PoissonAlgebra ℂ (MvPolynomial (Fin 3) ℂ),
    ∀ i j, P.bracket (X i) (X j) = slTable i j := by
  have hc : ∀ i j, slTable i j = -slTable j i := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [slTable]
  have h0 : slTable 0 0 = 0 := rfl
  have h1 : slTable 0 1 = -C 2 * X 0 := rfl
  have h2 : slTable 0 2 = X 1 := rfl
  have h3 : slTable 1 0 = C 2 * X 0 := rfl
  have h4 : slTable 1 1 = 0 := rfl
  have h5 : slTable 1 2 = -C 2 * X 2 := rfl
  have h6 : slTable 2 0 = -X 1 := rfl
  have h7 : slTable 2 1 = C 2 * X 2 := rfl
  have h8 : slTable 2 2 = 0 := rfl
  obtain ⟨P, -, h⟩ := exists_bracket_X_X slTable (fun i => by fin_cases i <;> simp [slTable]) hc
    (fun i j k => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [polyBracket_mul_left, polyBracket_mul_right, polyBracket_X_X hc,
          polyBracket_C_left, polyBracket_C_right, h0, h1, h2, h3, h4, h5, h6, h7, h8])
  exact ⟨P, h⟩

/-- The bracket with a constant vanishes. -/
theorem bracket_C {σ : Type*} (P : PoissonAlgebra ℂ (MvPolynomial σ ℂ)) (a : MvPolynomial σ ℂ)
    (c : ℂ) : P.bracket a (C c) = 0 := by
  have h1 := P.leibniz a 1 1
  simp only [mul_one, one_mul] at h1
  rw [show (C c : MvPolynomial σ ℂ) = c • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
    (add_eq_left.1 h1.symm), smul_zero]

/-- The Casimir function `h² + 4 e f` has zero bracket with every function. -/
theorem casimir_bracket (P : PoissonAlgebra ℂ (MvPolynomial (Fin 3) ℂ))
    (hP : ∀ i j, P.bracket (X i) (X j) = slTable i j) (b : MvPolynomial (Fin 3) ℂ) :
    P.bracket (X 1 ^ 2 + C 4 * (X 0 * X 2)) b = 0 := by
  have h2 : (C 2 : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  have h4 : (C 4 : MvPolynomial (Fin 3) ℂ) = 4 := map_ofNat C 4
  have hC : ∀ (a : MvPolynomial (Fin 3) ℂ) (c : ℂ), P.bracket (C c) a = 0 := fun a c => by
    rw [PoissonPlane.bracket_swap, bracket_C, neg_zero]
  induction b using MvPolynomial.induction_on with
  | C a => exact bracket_C P _ a
  | add p q hp hq => rw [map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    rw [P.leibniz, hp, zero_mul, zero_add, pow_two]
    refine mul_eq_zero_of_right _ ?_
    simp only [map_add, LinearMap.add_apply, PoissonPlane.bracket_mul_left, hC, hP]
    fin_cases n
    · simp [slTable, h2, h4]
      ring
    · simp [slTable, h2, h4]
      exact Or.inr (by ring)
    · simp [slTable, h2, h4]
      ring

/-- The symplectic leaves of the dual of `sl₂` are the coadjoint orbits: the origin, the rest of the
nilpotent cone, and the quadrics on which the Casimir function is a constant other than `0`. -/
theorem mem_leaf_slTwo_iff (P : PoissonAlgebra ℂ (MvPolynomial (Fin 3) ℂ))
    (hP : ∀ i j, P.bracket (X i) (X j) = slTable i j) (χ χ' : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) :
    χ' ∈ P.symplecticLeaf χ ↔
      χ' (X 1) ^ 2 + 4 * (χ' (X 0) * χ' (X 2)) = χ (X 1) ^ 2 + 4 * (χ (X 0) * χ (X 2)) ∧
        ((∀ i, χ' (X i) = 0) ↔ ∀ i, χ (X i) = 0) := by
  constructor
  · intro h
    constructor
    · -- the Casimir function has zero bracket with every function
      set k : ℂ := χ (X 1) ^ 2 + 4 * (χ (X 0) * χ (X 2))
      have hk := (FurtherTheory.PoissonLeaf.forall_apply_eq_zero_iff P
        (I := Ideal.span {X 1 ^ 2 + C 4 * (X 0 * X 2) - C k}) (fun a b hb =>
          PoissonPlane.bracket_mem_right P (PoissonPlane.bracket_mem_span P fun s hs b => by
            rw [mem_singleton_iff.1 hs, map_sub, LinearMap.sub_apply, casimir_bracket P hP,
              PoissonPlane.bracket_swap, bracket_C, neg_zero, sub_zero]
            exact Ideal.zero_mem _) hb a) (Submodule.fg_span_singleton _) h).1 fun a ha => by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        simp [k]
      have := hk _ (Ideal.mem_span_singleton_self _)
      simpa [sub_eq_zero] using this
    · have hspan : ∀ ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ,
          (∀ a ∈ Ideal.span (range (X : Fin 3 → MvPolynomial (Fin 3) ℂ)), ψ a = 0) ↔
            ∀ i, ψ (X i) = 0 := fun ψ => by
        refine ⟨fun h i => h _ (Ideal.subset_span (mem_range_self i)), fun h a ha => ?_⟩
        have : Ideal.span (range (X : Fin 3 → MvPolynomial (Fin 3) ℂ)) ≤ RingHom.ker ψ :=
          Ideal.span_le.2 (range_subset_iff.2 h)
        exact this ha
      rw [← hspan, ← hspan]
      refine (FurtherTheory.PoissonLeaf.forall_apply_eq_zero_iff P (fun a b hb =>
        PoissonPlane.bracket_mem_right P (PoissonPlane.bracket_mem_span P ?_) hb a)
          (Submodule.fg_span (finite_range _)) h).symm
      rintro _ ⟨i, rfl⟩ b
      have hX : ∀ i, (X i : MvPolynomial (Fin 3) ℂ) ∈ Ideal.span (range X) := fun i =>
        Ideal.subset_span (mem_range_self i)
      induction b using MvPolynomial.induction_on with
      | C a => rw [bracket_C]; exact Ideal.zero_mem _
      | add p q hp hq => rw [map_add]; exact Ideal.add_mem _ hp hq
      | mul_X p n hp =>
        rw [P.leibniz, hP]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i <;> fin_cases n <;> simp [slTable, hX]
  · -- the flows of the three coordinates
    have hmove : ∀ (i : Fin 3) (a : ℂ) (u : ℝ → Fin 3 → ℂ), (∀ s j,
        HasDerivAt (fun r => u r j) (a * eval (u s) (slTable i j)) s) →
        (aeval (u 1) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval (u 0)) :=
      fun i a u hu => FurtherTheory.PoissonLeaf.aeval_mem_symplecticLeaf P (a • X i) u 1
        fun s j => by
          rw [map_smul, LinearMap.smul_apply, hP, smul_eval]
          exact hu s j
    have hquad : ∀ (α β γ : ℂ) (s : ℝ),
        HasDerivAt (fun r : ℝ => α + β * r + γ * r ^ 2) (β + γ * (2 * s)) s := fun α β γ s => by
      have h1 := (hasDerivAt_id s).ofReal_comp
      exact (((h1.const_mul β).const_add α).fun_add ((h1.fun_pow 2).const_mul γ)).congr_deriv
        (by simp)
    have he : ∀ e h f a : ℂ, (aeval ![e, h - 2 * a * e, f + a * h - a ^ 2 * e] :
        MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval ![e, h, f]) := by
      intro e h f a
      have := hmove 0 a (fun r => ![e, h + -(2 * a * e) * r + 0 * r ^ 2,
        f + a * h * r + -(a ^ 2 * e) * r ^ 2]) fun s j => by
          fin_cases j
          · simpa [slTable] using hasDerivAt_const s e
          · exact (hquad h (-(2 * a * e)) 0 s).congr_deriv (by simp [slTable]; ring)
          · exact (hquad f (a * h) (-(a ^ 2 * e)) s).congr_deriv (by simp [slTable]; ring)
      simpa [sub_eq_add_neg] using this
    have hf : ∀ e h f a : ℂ, (aeval ![e - a * h - a ^ 2 * f, h + 2 * a * f, f] :
        MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval ![e, h, f]) := by
      intro e h f a
      have := hmove 2 a (fun r => ![e + -(a * h) * r + -(a ^ 2 * f) * r ^ 2,
        h + 2 * a * f * r + 0 * r ^ 2, f]) fun s j => by
          fin_cases j
          · exact (hquad e (-(a * h)) (-(a ^ 2 * f)) s).congr_deriv (by simp [slTable]; ring)
          · exact (hquad h (2 * a * f) 0 s).congr_deriv (by simp [slTable]; ring)
          · simpa [slTable] using hasDerivAt_const s f
      simpa [sub_eq_add_neg] using this
    have hh : ∀ e h f a : ℂ, (aeval ![e * Complex.exp (2 * a), h, f * Complex.exp (-(2 * a))] :
        MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval ![e, h, f]) := by
      intro e h f a
      have hexp : ∀ (α b : ℂ) (s : ℝ), HasDerivAt (fun r : ℝ => α * Complex.exp (b * r))
          (α * (Complex.exp (b * s) * b)) s := fun α b s => by
        simpa using (((hasDerivAt_id s).ofReal_comp.const_mul b).cexp.const_mul α)
      have := hmove 1 a (fun r => ![e * Complex.exp (2 * a * r), h,
        f * Complex.exp (-(2 * a) * r)]) fun s j => by
          fin_cases j
          · exact (hexp e (2 * a) s).congr_deriv (by simp [slTable]; ring)
          · simpa [slTable] using hasDerivAt_const s h
          · exact (hexp f (-(2 * a)) s).congr_deriv (by simp [slTable]; ring)
      simpa using this
    -- every point other than the origin is joined to a standard point
    have hmain : ∀ e h f : ℂ, ![e, h, f] ≠ 0 → (aeval ![1, 0, (h ^ 2 + 4 * (e * f)) / 4] :
        MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval ![e, h, f]) := by
      have hne : ∀ e h f : ℂ, e ≠ 0 → (aeval ![1, 0, (h ^ 2 + 4 * (e * f)) / 4] :
          MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval ![e, h, f]) := by
        intro e h f hne
        have h1 := he e h f (h / (2 * e))
        have h2 := hh e (h - 2 * (h / (2 * e)) * e)
          (f + h / (2 * e) * h - (h / (2 * e)) ^ 2 * e) (-Complex.log e / 2)
        rw [mul_div_cancel₀ _ two_ne_zero, neg_neg, Complex.exp_neg, Complex.exp_log hne,
          mul_inv_cancel₀ hne, show h - 2 * (h / (2 * e)) * e = 0 by field_simp; ring,
          show (f + h / (2 * e) * h - (h / (2 * e)) ^ 2 * e) * e = (h ^ 2 + 4 * (e * f)) / 4 by
            field_simp; ring] at h2
        rw [show h - 2 * (h / (2 * e)) * e = 0 by field_simp; ring] at h1
        exact Relation.EqvGen.trans _ _ _ h1 h2
      intro e h f hne0
      by_cases he0 : e = 0
      · subst he0
        obtain ⟨a, ha⟩ : ∃ a : ℂ, 0 - a * h - a ^ 2 * f ≠ 0 := by
          by_contra hall
          push Not at hall
          have h1 := hall 1
          have h2 := hall (-1)
          have hh0 : h = 0 := by linear_combination (h2 - h1) / 2
          have hf0 : f = 0 := by linear_combination -(h2 + h1) / 2
          exact hne0 (by simp [hh0, hf0])
        have h3 := hne _ (h + 2 * a * f) f ha
        rw [show (h + 2 * a * f) ^ 2 + 4 * ((0 - a * h - a ^ 2 * f) * f) =
          h ^ 2 + 4 * (0 * f) by ring] at h3
        exact Relation.EqvGen.trans _ _ _ (hf 0 h f a) h3
      · exact hne e h f he0
    have hpt : ∀ ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ, ψ = aeval ![ψ (X 0), ψ (X 1), ψ (X 2)] :=
      fun ψ => MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp
    have hz : ∀ ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ,
        ![ψ (X 0), ψ (X 1), ψ (X 2)] = 0 ↔ ∀ i, ψ (X i) = 0 := fun ψ => by
      rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp [Fin.forall_fin_succ]
    rintro ⟨hcas, h0⟩
    by_cases hχ : ∀ i, χ (X i) = 0
    · rw [MvPolynomial.algHom_ext fun i => (h0.2 hχ i).trans (hχ i).symm]
      exact Relation.EqvGen.refl _
    · have h1 := hmain _ _ _ (mt (hz χ).1 hχ)
      have h2 := hmain _ _ _ (mt (hz χ').1 (mt h0.1 hχ))
      rw [← hpt] at h1 h2
      rw [hcas] at h2
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

/-- On the nilpotent cone `h² + 4 e f = 0`, which is singular at the origin, the leaves are the two
strata of the source: the origin and the smooth locus. -/
theorem nilpotent_cone : ∃ Q : PoissonAlgebra ℂ
    (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {(X 1 ^ 2 + C 4 * (X 0 * X 2) : MvPolynomial (Fin 3) ℂ)}),
    (∀ i j, Q.bracket (Ideal.Quotient.mk _ (X i)) (Ideal.Quotient.mk _ (X j)) =
      Ideal.Quotient.mk _ (slTable i j)) ∧
    ∀ χ χ', χ' ∈ Q.symplecticLeaf χ ↔
      ((∀ i, χ' (Ideal.Quotient.mk _ (X i)) = 0) ↔ ∀ i, χ (Ideal.Quotient.mk _ (X i)) = 0) := by
  obtain ⟨P, hP⟩ := exists_slTwo
  set I := Ideal.span {(X 1 ^ 2 + C 4 * (X 0 * X 2) : MvPolynomial (Fin 3) ℂ)}
  have hI : ∀ a, ∀ b ∈ I, P.bracket a b ∈ I := fun a b hb =>
    PoissonPlane.bracket_mem_right P (PoissonPlane.bracket_mem_span P fun s hs b => by
      rw [mem_singleton_iff.1 hs, casimir_bracket P hP]
      exact Ideal.zero_mem _) hb a
  refine ⟨FurtherTheory.PoissonLeaf.quotient P I hI, fun i j => ?_, fun χ χ' => ?_⟩
  · rw [FurtherTheory.PoissonLeaf.quotient_bracket_mk, hP]
  · have hker : RingHom.ker (Ideal.Quotient.mkₐ ℂ I) = I := Ideal.Quotient.mkₐ_ker ℂ I
    rw [← FurtherTheory.PoissonLeaf.comp_mem_symplecticLeaf_iff P _ (Ideal.Quotient.mkₐ ℂ I)
      Ideal.Quotient.mk_surjective (by rw [hker]; exact Submodule.fg_span_singleton _)
      (FurtherTheory.PoissonLeaf.quotient_bracket_mk P I hI), mem_leaf_slTwo_iff P hP]
    have hcas : ∀ ψ : (MvPolynomial (Fin 3) ℂ ⧸ I) →ₐ[ℂ] ℂ,
        (ψ.comp (Ideal.Quotient.mkₐ ℂ I)) (X 1) ^ 2 + 4 * ((ψ.comp (Ideal.Quotient.mkₐ ℂ I)) (X 0) *
          (ψ.comp (Ideal.Quotient.mkₐ ℂ I)) (X 2)) = 0 := fun ψ => by
      have h : (ψ.comp (Ideal.Quotient.mkₐ ℂ I)) (X 1 ^ 2 + C 4 * (X 0 * X 2)) = 0 :=
        (congrArg ψ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))).trans
          (map_zero ψ)
      rwa [map_add, map_mul, map_mul, map_pow, show (C 4 : MvPolynomial (Fin 3) ℂ) = 4 from
        map_ofNat C 4, map_ofNat] at h
    rw [hcas, hcas]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

end PoissonAlgebraSymplecticLeafSanity

end
