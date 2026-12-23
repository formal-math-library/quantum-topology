/-
Tests for the coexact forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Decomposition
import Canon.Published3.Manifold.CoexactForm
import Canon.Published3.Manifold.Codifferential.Sanity

/-!
# Tests for `Published3.coexactForms`

The coexact forms are the codifferentials of smooth forms.  On a closed manifold every smooth form
is the sum of a harmonic, an exact and a coexact form, and no form but zero is both closed and
coexact.  On Euclidean space the constant one is coexact.
-/

namespace Published3.CoexactFormSanity

open Manifold
open scoped Manifold ContDiff

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M} {k : ℕ}

/-- The coexact forms are exactly the codifferentials of the smooth forms. -/
theorem mem_coexactForms_iff {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} :
    α ∈ coexactForms g o k ↔ ∃ η, IsSmoothForm (𝓡 n) η ∧ codifferential g o η = α := by
  refine ⟨fun h => ?_, fun ⟨η, hη, h⟩ => Submodule.subset_span ⟨η, hη, h⟩⟩
  obtain ⟨L, hL⟩ := exists_linearMap_codifferential (k := k) g o
  refine Submodule.span_induction (fun α h => h) ⟨0, isSmoothForm_zero, ?_⟩
    (fun α β _ _ ⟨η, hη, ha⟩ ⟨ζ, hζ, hb⟩ => ⟨η + ζ, hη.add hζ, ?_⟩)
    (fun c α _ ⟨η, hη, ha⟩ => ⟨c • η, hη.const_smul c, ?_⟩) h
  · exact (hL 0).symm.trans (congrArg Subtype.val L.map_zero)
  · rw [← hL ⟨η + ζ, hη.add hζ⟩, ← ha, ← hb, ← hL ⟨η, hη⟩, ← hL ⟨ζ, hζ⟩]
    exact congrArg Subtype.val (L.map_add ⟨η, hη⟩ ⟨ζ, hζ⟩)
  · rw [← hL ⟨c • η, hη.const_smul c⟩, ← ha, ← hL ⟨η, hη⟩]
    exact congrArg Subtype.val (L.map_smul c ⟨η, hη⟩)

section Closed

variable [T2Space M] [CompactSpace M]

variable (g o) in
/-- The Hodge decomposition: on a closed manifold every smooth form is the sum of a harmonic form,
an exact form and a coexact form. -/
theorem exists_decomposition {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) :
    ∃ h ∈ harmonicForms g o k, ∃ e ∈ exactForms (𝓡 n) M k, ∃ c ∈ coexactForms g o k,
      α = h + e + c := by
  obtain ⟨h, hh, e, he, β, hβ, rfl⟩ := exists_hodge_decomposition g o hα
  exact ⟨h, hh, e, he, _, mem_coexactForms_iff.2 ⟨β, hβ, codifferential_eq_codiff g o β⟩, rfl⟩

/-- On a closed manifold a closed coexact form is zero.  For instance no other constant function is
coexact. -/
theorem eq_zero_of_extDeriv_eq_zero {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : α ∈ coexactForms g o k) (hd : extDeriv (𝓡 n) α = 0) : α = 0 := by
  obtain ⟨β, hβ, rfl⟩ := mem_coexactForms_iff.1 hα
  rw [codifferential_eq_codiff] at hd ⊢
  refine eq_zero_of_formInner_self (g := g) (o := o) hβ.codiff ?_
  rw [← formInner_extDeriv_left hβ.codiff hβ, hd, formInner_zero_left]

end Closed

/-- Example. On Euclidean three-space the constant one is coexact: it is `δ(-x₁ dx₁)`. -/
theorem one_mem_coexactForms :
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1 :
      (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ) ∈
        coexactForms (Riemannian.flatMetric _) (Manifold.Orientation.euclidean 3) 0 := by
  let η : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    -x 0 • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
      (EuclideanSpace.proj 0)
  have hη : IsSmoothForm (𝓡 3) η :=
    (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) η).2
      ((-EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.smul contDiff_const)
  refine mem_coexactForms_iff.2 ⟨η, hη, funext fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
  rw [Subsingleton.elim v ![], codifferential_one_form hη, Fin.sum_univ_three]
  have h (i : Fin 3) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      η y ![EuclideanSpace.single i 1]) x (EuclideanSpace.single i 1) =
        if i = 0 then -1 else 0 := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (-EuclideanSpace.single i (1 : ℝ) 0) • EuclideanSpace.proj 0
    have h1 : (fun y : EuclideanSpace ℝ (Fin 3) => η y ![EuclideanSpace.single i 1]) = L := by
      ext y
      change -y 0 * EuclideanSpace.single i (1 : ℝ) 0 = -EuclideanSpace.single i (1 : ℝ) 0 * y 0
      ring
    rw [h1, L.fderiv]
    fin_cases i <;> simp [L]
  simp [h]

end Published3.CoexactFormSanity
