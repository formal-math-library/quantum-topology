import Canon.Published3.Hopf.NegligibleRep
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.SweedlerRep

/-!
# Tests for negligible representations

* A representation all of whose endomorphisms are scalars is negligible exactly when its quantum
  dimension is zero.
* A direct summand of a negligible representation is negligible.
* The trivial representation is not negligible.
* For Sweedler's algebra and its pivotal element `g` the indecomposable representation of rank two
  is negligible. The direct sum of the two characters has quantum dimension zero, too, but is not
  negligible.
-/

namespace Published3.NegligibleRepSanity

open Hopf

section General

variable {R A V W : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] [AddCommGroup W] [Module R W] [Module.Free R W]
  [Module.Finite R W]

/-- A representation whose endomorphisms are scalars, for instance an irreducible one over an
algebraically closed field, is negligible exactly when its quantum dimension is zero. -/
theorem iff_quantumDim_eq_zero {ρ : A →ₐ[R] Module.End R V} (g : A)
    (hρ : ∀ f : Module.End R V, IsRepHom ρ ρ f → ∃ c : R, f = c • LinearMap.id) :
    IsNegligibleRep ρ g ↔ quantumDim ρ g = 0 := by
  refine ⟨fun h => h _ fun a => rfl, fun h f hf => ?_⟩
  obtain ⟨c, rfl⟩ := hρ f hf
  rw [quantumTrace_smul, ← quantumDim, h, mul_zero]

/-- A direct summand of a negligible representation is negligible. -/
theorem of_retract {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W} {g : A}
    (h : IsNegligibleRep σ g) {i : V →ₗ[R] W} {p : W →ₗ[R] V} (hi : IsRepHom ρ σ i)
    (hp : IsRepHom σ ρ p) (hpi : p ∘ₗ i = LinearMap.id) : IsNegligibleRep ρ g := by
  intro f hf
  have h1 := h (i ∘ₗ f ∘ₗ p) (hi.comp (hf.comp hp))
  have h2 : LinearMap.trace R W (σ g ∘ₗ i ∘ₗ f ∘ₗ p) = LinearMap.trace R V (ρ g ∘ₗ f) := by
    rw [← LinearMap.comp_assoc, ← hi g, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, LinearMap.comp_assoc, hpi, LinearMap.comp_id]
  exact h2.symm.trans h1

end General

/-- The trivial representation of a Hopf algebra is not negligible. -/
theorem not_trivialRep {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [HopfAlgebra R A] {g : A}
    (hg : IsPivotalElem R g) : ¬ IsNegligibleRep (trivialRep R A) g := by
  intro h
  have h1 := h LinearMap.id (IsRepHom.id _)
  rw [quantumTrace_trivialRep, hg.counit_eq_one] at h1
  simp at h1

section Sweedler

open Hopf.Sweedler

/-- The element `g` of Sweedler's algebra is pivotal. -/
theorem sweedler_isPivotalElem : IsPivotalElem ℚ (g : Hopf.Sweedler ℚ) :=
  ⟨isGroupLikeElem_g, antipode_antipode_eq_conj⟩

/-- The indecomposable representation of rank two of Sweedler's algebra, `g ↦ diag(1, -1)` and
`x ↦ E₁₂`, is negligible. -/
theorem sweedler_rep : IsNegligibleRep (rep : Hopf.Sweedler ℚ →ₐ[ℚ] _) g := by
  refine (iff_quantumDim_eq_zero g fun f hf => ?_).2 (by rw [quantumDim_eq_trace, trace_rep_g])
  obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective f
  have hM : ∀ a : Hopf.Sweedler ℚ, M * repMatrix a = repMatrix a * M := fun a =>
    Matrix.toLin'.injective (by simpa [Matrix.toLin'_mul, rep_eq_toLin'] using hf a)
  have h1 := congrFun₂ (hM g) 0 1
  have h2 := congrFun₂ (hM g) 1 0
  have h3 := congrFun₂ (hM x) 0 1
  simp [repMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  refine ⟨M 0 0, ?_⟩
  rw [← Matrix.toLin'_one, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The direct sum of the two characters `g ↦ 1` and `g ↦ -1` of Sweedler's algebra has quantum
dimension zero, but is not negligible. -/
theorem sweedler_sum :
    quantumDim (prodRep (trivialRep ℚ (Hopf.Sweedler ℚ)) (scalarRep 1 signChar)) g = 0 ∧
      ¬ IsNegligibleRep (prodRep (trivialRep ℚ (Hopf.Sweedler ℚ)) (scalarRep 1 signChar)) g := by
  refine ⟨?_, fun h => not_trivialRep sweedler_isPivotalElem
    (of_retract h (isRepHom_inl _ _) (isRepHom_fst _ _) (LinearMap.fst_comp_inl _ _ _))⟩
  rw [quantumDim_prodRep, quantumDim_trivialRep, quantumDim_eq_trace, trace_scalarRep]
  simp

end Sweedler

end Published3.NegligibleRepSanity
