/-
Tests for the bilinear form of a Coxeter group and the reflections of its roots.
-/
import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Published3.Coxeter.BilinearForm

/-!
# Tests for the bilinear form and the reflections

* The form has the values `-cos (π / m_st)` on the simple roots, is symmetric and invariant under
  the group.
* The reflection of the root `w e_s` is `w s w⁻¹`.  It acts by `v ↦ v - 2 ⟨f, v⟩ f`.
* Opposite roots have the same reflection, and every reflection belongs to a root.
-/

namespace Published3.BilinearFormSanity

open Published3.Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

theorem bilinearForm_eq (v w : B → ℝ) :
    bilinearForm M v w = 1 / 2 * GarsideBaxter.cartanForm M v w := by
  simp only [bilinearForm, GarsideBaxter.cartanForm, Matrix.toBilin'_apply, Finset.mul_sum,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem root_eq (w : M.Group) (s : B) : root M w s = M.titsRepresentation w (Pi.single s 1) := by
  unfold root
  congr!

theorem titsRepresentation_reflection {f : B → ℝ} (hf : f ∈ rootSystem M) :
    M.titsRepresentation (reflection M f) = GarsideBaxter.rootReflection M f := by
  have hf' : ∃ w s, root M w s = f := hf
  rw [reflection, dif_pos hf']
  conv_rhs =>
    rw [← hf'.choose_spec.choose_spec, root_eq, GarsideBaxter.rootReflection_titsRepresentation]
  rw [map_mul, map_mul, GarsideBaxter.titsRepresentation_simple]

/-- Value. The form on two simple roots. -/
theorem bilinearForm_single (s t : B) : bilinearForm M (Pi.single s 1) (Pi.single t 1) =
    if M s t = 0 then -1 else -Real.cos (Real.pi / M s t) := by
  rw [bilinearForm_eq, GarsideBaxter.cartanForm_single, CoxeterMatrix.geometricCartanMatrix,
    Matrix.of_apply]
  split_ifs <;> ring

/-- Property. The form is symmetric. -/
theorem bilinearForm_comm (v w : B → ℝ) : bilinearForm M v w = bilinearForm M w v := by
  rw [bilinearForm_eq, bilinearForm_eq, GarsideBaxter.cartanForm_comm]

/-- Property. The Coxeter group preserves the form. -/
theorem bilinearForm_titsRepresentation (g : M.Group) (v w : B → ℝ) :
    bilinearForm M (M.titsRepresentation g v) (M.titsRepresentation g w) = bilinearForm M v w := by
  rw [bilinearForm_eq, bilinearForm_eq, GarsideBaxter.cartanForm_titsRepresentation]

/-- Property. The reflection of a root `f` acts by `v ↦ v - 2 ⟨f, v⟩ f`. -/
theorem reflection_apply {f : B → ℝ} (hf : f ∈ rootSystem M) (v : B → ℝ) :
    M.titsRepresentation (reflection M f) v = v - (2 * bilinearForm M f v) • f := by
  rw [titsRepresentation_reflection M hf, GarsideBaxter.rootReflection_apply, bilinearForm_eq]
  ring_nf

/-- Property. The reflection of the root `w e_s` is `w s w⁻¹`, for all `w` and `s`. -/
theorem reflection_root (w : M.Group) (s : B) : reflection M (root M w s) = w * M.simple s * w⁻¹ :=
  GarsideBaxter.titsRepresentation_injective M <| by
    rw [titsRepresentation_reflection M ⟨w, s, rfl⟩, root_eq,
      GarsideBaxter.rootReflection_titsRepresentation, map_mul, map_mul,
      GarsideBaxter.titsRepresentation_simple]

/-- Property. Opposite roots have the same reflection. -/
theorem reflection_neg {f : B → ℝ} (hf : f ∈ rootSystem M) :
    reflection M (-f) = reflection M f := by
  obtain ⟨w, s, rfl⟩ := hf
  have h : -root M w s = root M (w * M.simple s) s := by
    have hs : M.titsRepresentation (M.simple s) (Pi.single s 1) = -Pi.single s 1 := by
      rw [GarsideBaxter.titsRepresentation_simple]
      exact GarsideBaxter.rootReflection_self (GarsideBaxter.isRoot_single M s)
    rw [root_eq, root_eq, map_mul, Module.End.mul_apply, hs, map_neg]
  have h' : M.simple s * M.simple s = 1 := by
    simpa only [M.toCoxeterSystem_simple] using M.toCoxeterSystem.simple_mul_simple_self s
  rw [h, reflection_root, reflection_root, mul_inv_rev, mul_assoc w, h', mul_one, ← mul_assoc,
    ← eq_inv_of_mul_eq_one_left h']

/-- Property. Every reflection of the group is the reflection of a root. -/
theorem exists_reflection_eq {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t) :
    ∃ f ∈ rootSystem M, reflection M f = t := by
  obtain ⟨w, s, rfl⟩ := ht
  exact ⟨root M w s, ⟨w, s, rfl⟩, by rw [reflection_root, M.toCoxeterSystem_simple]⟩

/-- Value. The zero vector is not a root, and its value is `1`. -/
theorem reflection_zero : reflection M 0 = 1 :=
  dif_neg fun ⟨w, s, h⟩ => GarsideBaxter.IsRoot.ne_zero (M := M) ⟨w, s, (root_eq M w s).symm⟩ h

/-- Value. Simple roots have length `1`. -/
theorem bilinearForm_A₂ : bilinearForm (CoxeterMatrix.A 2) (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  simp [bilinearForm_single]

/-- Value. In type `A₁` the reflection of the negative root is the simple reflection. -/
theorem reflection_A₁ :
    reflection (CoxeterMatrix.A 1) (-Pi.single 0 1) = (CoxeterMatrix.A 1).simple 0 := by
  have h : root (CoxeterMatrix.A 1) 1 0 = Pi.single 0 1 := by simp [root_eq]
  rw [← h, reflection_neg _ ⟨1, 0, rfl⟩, reflection_root, one_mul, inv_one, mul_one]

end Published3.BilinearFormSanity
