/-
Tests of the adjunction between induction and restriction of p-DG modules.
-/
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Published3.PDG.InductionAdjunction

/-!
# Tests of the adjunction between induction and restriction

* The bijection and its inverse on elements, and the unit and the counit.
* Morphisms out of the free module `A ⊗_B B` are the elements `m = φ 1 • m` of degree zero with
  `∂ m = 0`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.PDG.InductionAdjunctionSanity

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (φ : AlgHom B A)

/-- A morphism `f : A ⊗_B N → M` corresponds to `n ↦ f (1 ⊗ n)`. -/
theorem homEquiv_apply {N : Mod B} {M : Mod A} (f : (inductionTensor φ).obj N ⟶ M) (n : N.carrier) :
    (((inductionAdjunction φ).homEquiv N M f).toLinearMap n).1 =
      f.toLinearMap (N.inductionMk φ (1 ⊗ₜ[k] n)) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- A morphism `g : N → φ 1 • M` corresponds to `a ⊗ n ↦ a • g n`. -/
theorem homEquiv_symm_apply {N : Mod B} {M : Mod A} (g : N ⟶ (restrictMod φ).obj M) (a : A.carrier)
    (n : N.carrier) : (((inductionAdjunction φ).homEquiv N M).symm g).toLinearMap
      (N.inductionMk φ (a ⊗ₜ[k] n)) = a • (g.toLinearMap n).1 := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- The unit is `n ↦ 1 ⊗ n`. -/
theorem unit_app_apply (N : Mod B) (n : N.carrier) :
    (((inductionAdjunction φ).unit.app N).toLinearMap n).1 = N.inductionMk φ (1 ⊗ₜ[k] n) :=
  rfl

/-- The counit is `a ⊗ m ↦ a • m`. -/
theorem counit_app_apply (M : Mod A) (a : A.carrier) (m : ((restrictMod φ).obj M).carrier) :
    ((inductionAdjunction φ).counit.app M).toLinearMap
      (((restrictMod φ).obj M).inductionMk φ (a ⊗ₜ[k] m)) = a • m.1 :=
  rfl

/-- The unit of `B` in the free module of rank one. -/
def one : (Mod.regular B).carrier :=
  (1 : B.carrier)

/-- The morphism out of the free module of rank one with a given value at `1`. -/
def ofElement {N : Mod B} (n : N.carrier) (h₀ : n ∈ N.grading 0) (h₁ : N.d n = 0) :
    Mod.regular B ⟶ N where
  toLinearMap := LinearMap.toSpanSingleton B.carrier N.carrier n
  map_mem i b hb := by
    have h := N.smul_mem (i := i) hb h₀
    rwa [add_zero] at h
  map_d b := by
    refine Eq.trans ?_ (N.leibniz b n).symm
    rw [h₁]
    exact ((congrArg (B.d b • n + ·) (smul_zero _)).trans (add_zero _)).symm

/-- The morphisms out of `A ⊗_B B` are the elements `m = φ 1 • m` of degree zero with `∂ m = 0`. -/
theorem existsUnique_of_regular {M : Mod A} (m : M.carrier) (hm : φ.toNonUnitalAlgHom 1 • m = m)
    (h₀ : m ∈ M.grading 0) (h₁ : M.d m = 0) :
    ∃! f : (inductionTensor φ).obj (Mod.regular B) ⟶ M,
      f.toLinearMap ((Mod.regular B).inductionMk φ (1 ⊗ₜ[k] one)) = m := by
  have h : (ofElement (N := (restrictMod φ).obj M) ⟨m, hm⟩ h₀ (Subtype.ext h₁)).toLinearMap one =
    ⟨m, hm⟩ := one_smul B.carrier (show ((restrictMod φ).obj M).carrier from ⟨m, hm⟩)
  refine ⟨((inductionAdjunction φ).homEquiv _ M).symm
    (ofElement (N := (restrictMod φ).obj M) ⟨m, hm⟩ h₀ (Subtype.ext h₁)), ?_, fun f hf => ?_⟩
  · exact (homEquiv_symm_apply φ _ 1 one).trans ((one_smul _ _).trans (congrArg Subtype.val h))
  · rw [Equiv.eq_symm_apply]
    exact Mod.Hom.ext (LinearMap.ext_ring (Subtype.ext
      ((homEquiv_apply φ f one).trans (hf.trans (congrArg Subtype.val h).symm))))

end Published3.PDG.InductionAdjunctionSanity

end
