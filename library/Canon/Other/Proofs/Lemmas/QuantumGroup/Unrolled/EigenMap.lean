import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# Functions of an endomorphism on its eigenvectors

For an endomorphism of a finite-dimensional space and a function of the scalar, an endomorphism
that multiplies each eigenvector by the value of the function at its eigenvalue; and a criterion
for a family of subspaces of eigenspaces to exhaust them.
-/

noncomputable section

open Polynomial

namespace Canon

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The endomorphism that multiplies an eigenvector of `f` with eigenvalue `μ` by `c μ`: the
interpolation polynomial of `c` on the eigenvalues of `f`, evaluated at `f`. -/
def eigenMap (f : Module.End k V) (c : k → k) : Module.End k V :=
  letI := Classical.decEq k
  aeval f (Lagrange.interpolate (Module.End.finite_hasEigenvalue f).toFinset id c)

lemma eigenMap_apply {f : Module.End k V} {μ : k} {v : V} (hv : f v = μ • v) (c : k → k) :
    eigenMap f c v = c μ • v := by
  classical
  by_cases h0 : v = 0
  · simp [h0]
  · have hv' : f.HasEigenvector μ v := ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩
    rw [eigenMap, Module.End.aeval_apply_of_hasEigenvector hv',
      ← id_eq μ, Lagrange.eval_interpolate_at_node c (Function.injective_id.injOn) ?_]
    · rfl
    · simpa using Module.End.hasEigenvalue_of_hasEigenvector hv'

omit [FiniteDimensional k V] in
/-- Two maps that agree on a family of spanning subspaces are equal. -/
lemma linearMap_ext_of_iSup {ι : Type*} {W : Type*} [AddCommGroup W] [Module k W]
    {p : ι → Submodule k V} (hp : ⨆ i, p i = ⊤) {f g : V →ₗ[k] W}
    (h : ∀ i, ∀ v ∈ p i, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hle : (⊤ : Submodule k V) ≤ LinearMap.eqLocus f g := hp ▸ iSup_le fun i v hv => h i v hv
  exact hle (Submodule.mem_top (x := v))

omit [FiniteDimensional k V] in
/-- A family of subspaces of the eigenspaces that spans everything consists of the whole
eigenspaces. -/
lemma eigenspace_eq_of_iSup_eq_top {f : Module.End k V} {W : k → Submodule k V}
    (hle : ∀ μ, W μ ≤ f.eigenspace μ) (htop : ⨆ μ, W μ = ⊤) (μ : k) : f.eigenspace μ = W μ := by
  refine le_antisymm ?_ (hle μ)
  have hdisj : f.eigenspace μ ⊓ ⨆ ν ≠ μ, W ν = ⊥ := by
    refine le_bot_iff.1 (le_trans (inf_le_inf_left _ (iSup₂_mono fun ν _ => hle ν)) ?_)
    exact ((Module.End.eigenspaces_iSupIndep f) μ).le_bot
  calc f.eigenspace μ = f.eigenspace μ ⊓ (W μ ⊔ ⨆ ν ≠ μ, W ν) := by
        rw [← iSup_split_single W μ, htop, inf_top_eq]
    _ = W μ ⊔ f.eigenspace μ ⊓ ⨆ ν ≠ μ, W ν := by
        rw [inf_comm, sup_inf_assoc_of_le _ (hle μ), inf_comm]
    _ ≤ W μ := by rw [hdisj, sup_bot_eq]

/-- When the eigenvectors span, the functions of `f` that are `1` at one eigenvalue and `0`
elsewhere sum to the identity. -/
lemma sum_eigenMap_single {f : Module.End k V} (hf : ⨆ μ, f.eigenspace μ = ⊤) [DecidableEq k] :
    ∑ μ ∈ (Module.End.finite_hasEigenvalue f).toFinset,
      eigenMap f (fun ν => if ν = μ then 1 else 0) = 1 := by
  refine linearMap_ext_of_iSup hf fun ν v hv => ?_
  rw [LinearMap.sum_apply,
    Finset.sum_congr rfl fun μ _ => eigenMap_apply (Module.End.mem_eigenspace_iff.1 hv) _]
  by_cases h0 : v = 0
  · simp [h0]
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ; simp [Ne.symm hμ]
    · intro hν
      exact absurd (by simpa using Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, h0⟩) hν

end Canon
