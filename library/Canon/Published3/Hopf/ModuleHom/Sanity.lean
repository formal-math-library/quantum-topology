/-
Tests for the internal hom of modules over a Hopf algebra.
-/
import Canon.Published3.Hopf.HomRep.Sanity
import Canon.Published3.Hopf.ModuleHom
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the internal hom of modules over a Hopf algebra

* The Hopf algebra acts through its coproduct and antipode, and homomorphisms act by composition.
* The invariant elements are the homomorphisms of modules.
* The modules `Hom(k, N)` and `Hom(M, k)`, and the action of a group algebra.
-/

namespace Published3.ModuleHomSanity

universe u

open Bialgebra Coalgebra CategoryTheory HopfAlgebra TensorProduct
open scoped ModuleCat

section

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The action of `a`, for an expression `Δ a = ∑ lᵢ ⊗ rᵢ` of the coproduct. -/
theorem moduleHomEquiv_smul (M N : ModuleCat.{u} H) {a : H} {ι : Type*} {s : Finset ι}
    {l r : ι → H} (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) (f : (moduleHom k M).obj N) (m : M) :
    moduleHomEquiv M N (a • f) m =
      ∑ i ∈ s, l i • moduleHomEquiv M N f (antipode k (r i) • m) := by
  refine (LinearMap.congr_fun (homRep_apply (moduleRep M) (moduleRep N) h
    (moduleHomEquiv M N f)) m).trans ?_
  simp [moduleRep]

/-- A homomorphism acts by composition. -/
theorem moduleHomEquiv_map (M : ModuleCat.{u} H) {N N' : ModuleCat.{u} H} (g : N ⟶ N')
    (f : (moduleHom k M).obj N) (m : M) :
    moduleHomEquiv M N' ((moduleHom k M).map g f) m = g (moduleHomEquiv M N f m) :=
  rfl

/-- Evaluation at `1` is an isomorphism of modules `Hom(k, N) ≅ N`. -/
theorem moduleHomEquiv_smul_one (N : ModuleCat.{u} H) (a : H)
    (f : (moduleHom k (trivialModule k H)).obj N) :
    moduleHomEquiv _ N (a • f) ((trivialModuleEquiv k H).symm 1) =
      a • moduleHomEquiv _ N f ((trivialModuleEquiv k H).symm 1) := by
  have h (b : H) : b • (trivialModuleEquiv k H).symm 1 =
      counit (R := k) b • (trivialModuleEquiv k H).symm 1 :=
    (trivialModuleEquiv k H).injective (by simp [trivialModuleEquiv_smul])
  have h1 := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k a))
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h1
  refine (moduleHomEquiv_smul _ _ (ℛ k a).eq _ _).trans (Eq.trans ?_
    (congrArg (· • moduleHomEquiv _ N f ((trivialModuleEquiv k H).symm 1)) h1))
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, map_smul, counit_antipode, smul_assoc, smul_comm]

/-- On linear forms `a` acts through its antipode. -/
theorem moduleHomEquiv_smul_trivialModule (M : ModuleCat.{u} H) (a : H)
    (f : (moduleHom k M).obj (trivialModule k H)) (m : M) :
    moduleHomEquiv M _ (a • f) m = moduleHomEquiv M _ f (antipode k a • m) := by
  apply (trivialModuleEquiv k H).injective
  have h := congrArg (fun b => trivialModuleEquiv k H (moduleHomEquiv M _ f (antipode k b • m)))
    (sum_counit_smul (ℛ k a))
  rw [moduleHomEquiv_smul _ _ (ℛ k a).eq]
  simpa [trivialModuleEquiv_smul, Finset.sum_smul] using h

/-- The invariant elements are the homomorphisms of modules. -/
theorem forall_smul_eq_iff (M N : ModuleCat.{u} H) (f : (moduleHom k M).obj N) :
    (∀ a : H, a • f = counit (R := k) a • f) ↔ ∃ g : M ⟶ N, ∀ m, moduleHomEquiv M N f m = g m := by
  have h := HomRepSanity.forall_homRep_eq_iff (moduleRep M) (moduleRep N) (moduleHomEquiv M N f)
  refine Iff.trans ⟨fun H a => ?_, fun H a => ?_⟩ (h.trans ⟨fun H => ?_, ?_⟩)
  · exact (congrArg (moduleHomEquiv M N) (H a)).trans (map_smul _ _ _)
  · exact (moduleHomEquiv M N).injective ((H a).trans (map_smul _ _ _).symm)
  · exact ⟨ModuleCat.ofHom { moduleHomEquiv M N f with map_smul' := H.apply }, fun _ => rfl⟩
  · rintro ⟨g, hg⟩ a
    ext m
    simp [moduleRep, hg]

end

/-- For a group algebra the group acts by conjugation. -/
theorem moduleHomEquiv_of_smul {k G : Type u} [Field k] [Group G]
    (M N : ModuleCat.{u} (MonoidAlgebra k G)) (g : G) (f : (moduleHom k M).obj N) (m : M) :
    moduleHomEquiv M N (MonoidAlgebra.of k G g • f) m =
      MonoidAlgebra.of k G g • moduleHomEquiv M N f (MonoidAlgebra.of k G g⁻¹ • m) := by
  rw [moduleHomEquiv_smul M N (s := {()}) (l := fun _ => .of k G g) (r := fun _ => .of k G g)
    (by simp)]
  simp

end Published3.ModuleHomSanity
