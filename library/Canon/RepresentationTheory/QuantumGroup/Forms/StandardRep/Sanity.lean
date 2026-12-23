import Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

namespace QuantumGroup.StandardRepSanity

open QuantumGroup Uqsl2

universe u

section Ring

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The representation on a generator is multiplication by its matrix. -/
theorem standardRep_gen (g : Gen Unit) (v : Fin 2 → k) :
    standardRep q (UqAt.gen _ 1 q g) v = (standardMatrix q g).mulVec v := by
  simp [standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `K v₀ = q v₀`. -/
theorem standardRep_K_v0 :
    standardRep q (UqAt.gen _ 1 q (.K ())) ![1, 0] = (q : k) • ![1, 0] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `K v₁ = q⁻¹ v₁`. -/
theorem standardRep_K_v1 :
    standardRep q (UqAt.gen _ 1 q (.K ())) ![0, 1] = ((q⁻¹ : kˣ) : k) • ![0, 1] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `K⁻¹ v₀ = q⁻¹ v₀`. -/
theorem standardRep_Kinv_v0 :
    standardRep q (UqAt.gen _ 1 q (.Kinv ())) ![1, 0] = ((q⁻¹ : kˣ) : k) • ![1, 0] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `K⁻¹ v₁ = q v₁`. -/
theorem standardRep_Kinv_v1 :
    standardRep q (UqAt.gen _ 1 q (.Kinv ())) ![0, 1] = (q : k) • ![0, 1] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `E v₀ = 0`. -/
theorem standardRep_E_v0 : standardRep q (UqAt.gen _ 1 q (.E ())) ![1, 0] = 0 := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `E v₁ = v₀`. -/
theorem standardRep_E_v1 : standardRep q (UqAt.gen _ 1 q (.E ())) ![0, 1] = ![1, 0] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `F v₀ = v₁`. -/
theorem standardRep_F_v0 : standardRep q (UqAt.gen _ 1 q (.F ())) ![1, 0] = ![0, 1] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- `F v₁ = 0`. -/
theorem standardRep_F_v1 : standardRep q (UqAt.gen _ 1 q (.F ())) ![0, 1] = 0 := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- A general vector `(a, b)`: `E (a, b) = (b, 0)`. -/
theorem standardRep_E_apply (a b : k) :
    standardRep q (UqAt.gen _ 1 q (.E ())) ![a, b] = ![b, 0] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- A general vector `(a, b)`: `F (a, b) = (0, a)`. -/
theorem standardRep_F_apply (a b : k) :
    standardRep q (UqAt.gen _ 1 q (.F ())) ![a, b] = ![0, a] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- The commutator `EF - FE` acts as `diag(1, -1)`, the classical `H`. -/
theorem standardRep_commutator (a b : k) :
    standardRep q (UqAt.gen _ 1 q (.E ()) * UqAt.gen _ 1 q (.F ()) -
      UqAt.gen _ 1 q (.F ()) * UqAt.gen _ 1 q (.E ())) ![a, b] = ![a, -b] := by
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    standardRep_F_apply, standardRep_E_apply, standardRep_E_apply, standardRep_F_apply]
  ext i
  fin_cases i <;> simp

/-- A general vector `(a, b)`: `K (a, b) = (q a, q⁻¹ b)`. -/
theorem standardRep_K_apply (a b : k) :
    standardRep q (UqAt.gen _ 1 q (.K ())) ![a, b] = ![(q : k) * a, ((q⁻¹ : kˣ) : k) * b] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- A general vector `(a, b)`: `K⁻¹ (a, b) = (q⁻¹ a, q b)`. -/
theorem standardRep_Kinv_apply (a b : k) :
    standardRep q (UqAt.gen _ 1 q (.Kinv ())) ![a, b] = ![((q⁻¹ : kˣ) : k) * a, (q : k) * b] := by
  rw [standardRep_gen]
  ext i
  fin_cases i <;> simp [standardMatrix, Matrix.mulVec, dotProduct]

/-- The Casimir element, with denominators cleared, `(q - q⁻¹)² E F + q⁻¹ K + q K⁻¹`, acts on
`V` as the scalar `q² + q⁻²`. -/
theorem standardRep_casimir (a b : k) :
    standardRep q (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 •
        (UqAt.gen _ 1 q (.E ()) * UqAt.gen _ 1 q (.F ())) +
      ((q⁻¹ : kˣ) : k) • UqAt.gen _ 1 q (.K ()) + (q : k) • UqAt.gen _ 1 q (.Kinv ()))
      ![a, b] = ((q : k) ^ 2 + ((q⁻¹ : kˣ) : k) ^ 2) • ![a, b] := by
  have h1 : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_mul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Module.End.mul_apply, standardRep_F_apply, standardRep_E_apply, standardRep_K_apply,
    standardRep_Kinv_apply]
  ext i
  fin_cases i
  · simp
    linear_combination (-2 * a) * h1
  · simp
    ring

/-- Over a nontrivial ring `E` does not act by zero: `V` is not a sum of characters. -/
theorem standardRep_E_ne_zero [Nontrivial k] : standardRep q (UqAt.gen _ 1 q (.E ())) ≠ 0 := by
  intro h
  have h1 := standardRep_E_v1 q
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one (congrFun h1 0)

end Ring

section Field

variable {K : Type u} [Field K] (q : Kˣ)

/-- Over a field `V` is irreducible: a subspace stable under `U_q(sl₂)` is `0` or `V`. -/
theorem standardRep_irreducible (W : Submodule K (Fin 2 → K))
    (hW : ∀ (x : Uqsl2 q), ∀ w ∈ W, standardRep q x w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 h
  have hw' : w = ![w 0, w 1] := by
    ext i
    fin_cases i <;> rfl
  have hv0 : (![1, 0] : Fin 2 → K) ∈ W := by
    by_cases hb : w 1 = 0
    · have ha : w 0 ≠ 0 := by
        intro ha
        apply hw0
        rw [hw', ha, hb]
        ext i
        fin_cases i <;> rfl
      have h2 : (w 0)⁻¹ • w ∈ W := W.smul_mem _ hw
      convert h2 using 1
      rw [hw', hb]
      ext i
      fin_cases i <;> simp [ha]
    · have hE := hW (UqAt.gen _ 1 q (.E ())) w hw
      rw [hw', standardRep_E_apply] at hE
      have h2 : (w 1)⁻¹ • ![w 1, 0] ∈ W := W.smul_mem _ hE
      convert h2 using 1
      ext i
      fin_cases i <;> simp [hb]
  have hv1 : (![0, 1] : Fin 2 → K) ∈ W := by
    have h2 := hW (UqAt.gen _ 1 q (.F ())) _ hv0
    rwa [standardRep_F_v0] at h2
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  exact W.add_mem (W.smul_mem _ hv0) (W.smul_mem _ hv1)

/-- The line spanned by `v₀` is stable under `E` and `K` but not under `F`: the irreducibility
needs both nilpotent generators. -/
theorem span_v0_not_stable :
    ¬ ∀ w ∈ Submodule.span K {(![1, 0] : Fin 2 → K)},
      standardRep q (UqAt.gen _ 1 q (.F ())) w ∈ Submodule.span K {(![1, 0] : Fin 2 → K)} := by
  intro h
  have h1 := h _ (Submodule.mem_span_singleton_self _)
  rw [standardRep_F_v0, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrFun hc 1
  simp at this

/-- Up to isomorphism `V` is the only two-dimensional module on which `K` has the eigenvalues `q`
and `q⁻¹`. Let `U_q(sl₂)` act on a two-dimensional space `W` over a field in which `q⁴ ≠ 1`, as
when `q` is not a root of unity, and let `K` have an eigenvector with the eigenvalue `q` and one
with the eigenvalue `q⁻¹`. Then there is a linear isomorphism of `V` onto `W` that commutes with
the action of every element. Irreducibility of `W` is not asked: it follows. -/
theorem exists_linearEquiv_standardRep {W : Type*} [AddCommGroup W] [Module K W]
    (hW : Module.finrank K W = 2) (hq : (q : K) ^ 4 ≠ 1)
    (ρ : Uqsl2 q →ₐ[K] Module.End K W)
    (h0 : ∃ w, w ≠ 0 ∧ ρ (UqAt.gen _ 1 q (.K ())) w = (q : K) • w)
    (h1 : ∃ w, w ≠ 0 ∧ ρ (UqAt.gen _ 1 q (.K ())) w = ((q⁻¹ : Kˣ) : K) • w) :
    ∃ e : (Fin 2 → K) ≃ₗ[K] W, ∀ (x : Uqsl2 q) (v : Fin 2 → K),
      e (standardRep q x v) = ρ x (e v) := by
  obtain ⟨w₀, hw₀, hKw₀⟩ := h0
  obtain ⟨u, hu, hKu⟩ := h1
  have hfin : Module.Finite K W := Module.finite_of_finrank_pos (by omega)
  have hqq : (q : K) * ((q⁻¹ : Kˣ) : K) = 1 := q.mul_inv
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hq2 : (q : K) ^ 2 ≠ 1 := fun h => hq (by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, one_pow])
  have hne : (q : K) ≠ ((q⁻¹ : Kˣ) : K) := fun h => hq2 (by
    rw [pow_two]
    nth_rewrite 2 [h]
    exact hqq)
  -- the relations of the algebra, in the endomorphisms of `W`
  have rKE : ρ (UqAt.gen _ 1 q (.K ())) * ρ (UqAt.gen _ 1 q (.E ())) =
      ((q : K) ^ 2) • (ρ (UqAt.gen _ 1 q (.E ())) * ρ (UqAt.gen _ 1 q (.K ()))) := by
    have h := congrArg ρ (RingQuot.mkAlgHom_rel K (UqAt.Rel.K_E (k := K)
      (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) () ()))
    simp only [map_mul, map_smul] at h
    simpa [UqAt.gen] using h
  have rKF : ρ (UqAt.gen _ 1 q (.K ())) * ρ (UqAt.gen _ 1 q (.F ())) =
      (((q⁻¹ : Kˣ) : K) ^ 2) • (ρ (UqAt.gen _ 1 q (.F ())) * ρ (UqAt.gen _ 1 q (.K ()))) := by
    have h := congrArg ρ (RingQuot.mkAlgHom_rel K (UqAt.Rel.K_F (k := K)
      (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) () ()))
    simp only [map_mul, map_smul] at h
    simpa [UqAt.gen] using h
  have rEF : ((q : K) - ((q⁻¹ : Kˣ) : K)) •
        (ρ (UqAt.gen _ 1 q (.E ())) * ρ (UqAt.gen _ 1 q (.F ())) -
          ρ (UqAt.gen _ 1 q (.F ())) * ρ (UqAt.gen _ 1 q (.E ()))) =
      ρ (UqAt.gen _ 1 q (.K ())) - ρ (UqAt.gen _ 1 q (.Kinv ())) := by
    have h := congrArg ρ (RingQuot.mkAlgHom_rel K (UqAt.Rel.E_F (k := K)
      (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ()))
    simp only [map_mul, map_smul, map_sub] at h
    simpa [UqAt.gen] using h
  have rKiK : ρ (UqAt.gen _ 1 q (.Kinv ())) * ρ (UqAt.gen _ 1 q (.K ())) = 1 := by
    have h := congrArg ρ (RingQuot.mkAlgHom_rel K (UqAt.Rel.Kinv_K (k := K)
      (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ()))
    simp only [map_mul, map_one] at h
    simpa [UqAt.gen] using h
  -- a vector on which `K` acts by a scalar other than `q` and `q⁻¹` is zero
  have noThird : ∀ (μ : K) (x : W), ρ (UqAt.gen _ 1 q (.K ())) x = μ • x → μ ≠ (q : K) →
      μ ≠ ((q⁻¹ : Kˣ) : K) → x = 0 := by
    intro μ x hx hμ0 hμ1
    by_contra hx0
    have hinj : Function.Injective ![(q : K), ((q⁻¹ : Kˣ) : K), μ] := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hμ0
      · exact absurd hij.symm hne
      · rfl
      · exact absurd hij.symm hμ1
      · exact absurd hij hμ0
      · exact absurd hij hμ1
      · rfl
    have hli := Module.End.eigenvectors_linearIndependent' (ρ (UqAt.gen _ 1 q (.K ())))
      ![(q : K), ((q⁻¹ : Kˣ) : K), μ] hinj ![w₀, u, x] (fun i => by
        fin_cases i
        · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hKw₀, hw₀⟩
        · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hKu, hu⟩
        · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hx, hx0⟩)
    have h3 := hli.fintype_card_le_finrank
    rw [hW, Fintype.card_fin] at h3
    omega
  -- the action on `w₀` and on `w₁ = F w₀`
  have hEw₀ : ρ (UqAt.gen _ 1 q (.E ())) w₀ = 0 := by
    refine noThird ((q : K) ^ 2 * q) _ ?_ ?_ ?_
    · have h := LinearMap.congr_fun rKE w₀
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hKw₀, map_smul,
        smul_smul] at h
      exact h
    · intro h
      apply hq2
      have h' : (q : K) ^ 2 * q = 1 * q := by rw [h, one_mul]
      exact mul_right_cancel₀ hq0 h'
    · intro h
      apply hq
      calc (q : K) ^ 4 = (q : K) ^ 2 * q * q := by ring
        _ = 1 := by rw [h, mul_comm]; exact hqq
  have hKw₁ : ρ (UqAt.gen _ 1 q (.K ())) (ρ (UqAt.gen _ 1 q (.F ())) w₀) =
      ((q⁻¹ : Kˣ) : K) • ρ (UqAt.gen _ 1 q (.F ())) w₀ := by
    have h := LinearMap.congr_fun rKF w₀
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hKw₀, map_smul,
      smul_smul] at h
    rw [h]
    congr 1
    calc ((q⁻¹ : Kˣ) : K) ^ 2 * q = ((q⁻¹ : Kˣ) : K) * ((q : K) * ((q⁻¹ : Kˣ) : K)) := by ring
      _ = ((q⁻¹ : Kˣ) : K) := by rw [hqq, mul_one]
  have hKiw₀ : ρ (UqAt.gen _ 1 q (.Kinv ())) w₀ = ((q⁻¹ : Kˣ) : K) • w₀ := by
    have h := LinearMap.congr_fun rKiK w₀
    rw [Module.End.mul_apply, hKw₀, map_smul, Module.End.one_apply] at h
    calc ρ (UqAt.gen _ 1 q (.Kinv ())) w₀
        = ((q⁻¹ : Kˣ) : K) • ((q : K) • ρ (UqAt.gen _ 1 q (.Kinv ())) w₀) := by
          rw [smul_smul, mul_comm, hqq, one_smul]
      _ = ((q⁻¹ : Kˣ) : K) • w₀ := by rw [h]
  have hEw₁ : ρ (UqAt.gen _ 1 q (.E ())) (ρ (UqAt.gen _ 1 q (.F ())) w₀) = w₀ := by
    have h := LinearMap.congr_fun rEF w₀
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, hEw₀, map_zero, sub_zero, hKw₀, hKiw₀, ← sub_smul] at h
    exact smul_right_injective W (sub_ne_zero.2 hne) h
  have hw₁ : ρ (UqAt.gen _ 1 q (.F ())) w₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hEw₁
    exact hw₀ hEw₁.symm
  have hFw₁ : ρ (UqAt.gen _ 1 q (.F ())) (ρ (UqAt.gen _ 1 q (.F ())) w₀) = 0 := by
    refine noThird (((q⁻¹ : Kˣ) : K) ^ 2 * ((q⁻¹ : Kˣ) : K)) _ ?_ ?_ ?_
    · have h := LinearMap.congr_fun rKF (ρ (UqAt.gen _ 1 q (.F ())) w₀)
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hKw₁, map_smul,
        smul_smul] at h
      exact h
    · intro h
      apply hq
      calc (q : K) ^ 4 = (q : K) ^ 3 * (((q⁻¹ : Kˣ) : K) ^ 2 * ((q⁻¹ : Kˣ) : K)) := by
            rw [h]; ring
        _ = ((q : K) * ((q⁻¹ : Kˣ) : K)) ^ 3 := by ring
        _ = 1 := by rw [hqq, one_pow]
    · intro h
      apply hq2
      calc (q : K) ^ 2 = (q : K) ^ 3 * ((q⁻¹ : Kˣ) : K) := by
            rw [show (q : K) ^ 3 * ((q⁻¹ : Kˣ) : K) = (q : K) ^ 2 * ((q : K) * ((q⁻¹ : Kˣ) : K)) by
              ring, hqq, mul_one]
        _ = (q : K) ^ 3 * (((q⁻¹ : Kˣ) : K) ^ 2 * ((q⁻¹ : Kˣ) : K)) := by rw [h]
        _ = ((q : K) * ((q⁻¹ : Kˣ) : K)) ^ 3 := by ring
        _ = 1 := by rw [hqq, one_pow]
  -- `w₀` and `w₁` form a basis of `W`
  have hinj2 : Function.Injective ![(q : K), ((q⁻¹ : Kˣ) : K)] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have hli2 := Module.End.eigenvectors_linearIndependent' (ρ (UqAt.gen _ 1 q (.K ())))
    ![(q : K), ((q⁻¹ : Kˣ) : K)] hinj2 ![w₀, ρ (UqAt.gen _ 1 q (.F ())) w₀] (fun i => by
      fin_cases i
      · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hKw₀, hw₀⟩
      · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hKw₁, hw₁⟩)
  let b : Module.Basis (Fin 2) K W :=
    basisOfLinearIndependentOfCardEqFinrank hli2 (by rw [hW, Fintype.card_fin])
  have hb : ∀ v : Fin 2 → K,
      b.equivFun.symm v = v 0 • w₀ + v 1 • ρ (UqAt.gen _ 1 q (.F ())) w₀ := by
    intro v
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp [b]
  have hv : ∀ v : Fin 2 → K, v = ![v 0, v 1] := by
    intro v
    ext i
    fin_cases i <;> rfl
  have hKiw₁ : ρ (UqAt.gen _ 1 q (.Kinv ())) (ρ (UqAt.gen _ 1 q (.F ())) w₀) =
      (q : K) • ρ (UqAt.gen _ 1 q (.F ())) w₀ := by
    have h := LinearMap.congr_fun rKiK (ρ (UqAt.gen _ 1 q (.F ())) w₀)
    rw [Module.End.mul_apply, hKw₁, map_smul, Module.End.one_apply] at h
    calc ρ (UqAt.gen _ 1 q (.Kinv ())) (ρ (UqAt.gen _ 1 q (.F ())) w₀)
        = (q : K) • (((q⁻¹ : Kˣ) : K) • ρ (UqAt.gen _ 1 q (.Kinv ()))
            (ρ (UqAt.gen _ 1 q (.F ())) w₀)) := by
          rw [smul_smul, hqq, one_smul]
      _ = (q : K) • ρ (UqAt.gen _ 1 q (.F ())) w₀ := by rw [h]
  refine ⟨b.equivFun.symm, fun x v => ?_⟩
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K _ x
  induction a generalizing v with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | grade1 g =>
    change b.equivFun.symm (standardRep q (UqAt.gen _ 1 q g) v) =
      ρ (UqAt.gen _ 1 q g) (b.equivFun.symm v)
    rw [hb, hb, map_add, map_smul, map_smul, hv v]
    cases g with
    | E i =>
      rw [standardRep_E_apply, hEw₀, hEw₁]
      simp
    | F i =>
      rw [standardRep_F_apply, hFw₁]
      simp
    | K i =>
      rw [standardRep_K_apply, hKw₀, hKw₁]
      simp [smul_smul, mul_comm]
    | Kinv i =>
      rw [standardRep_Kinv_apply, hKiw₀, hKiw₁]
      simp [smul_smul, mul_comm]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]

end Field

end QuantumGroup.StandardRepSanity
