import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic


universe u

namespace QuantumGroup

structure HqRep (k : Type u) [Field k] (q : kˣ) where
  V : Type u
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module k V]
  [instFiniteDimensional : FiniteDimensional k V]
  g : Module.End k V
  E : Module.End k V
  g_mul_E : g * E = (q : k) • (E * g)
  iSup_eigenspace : ⨆ m : ℤ, Module.End.eigenspace g ((q : k) ^ m) = ⊤

attribute [instance] HqRep.instAddCommGroup HqRep.instModule HqRep.instFiniteDimensional

namespace HqRep

variable {k : Type u} [Field k] (q : kˣ)

def block (b : ℤ) (d : ℕ) : HqRep k q where
  V := Fin d → k
  g :=
    { toFun := fun x i => (q : k) ^ (b + (i : ℕ)) * x i
      map_add' := fun x y => funext fun i => mul_add _ _ _
      map_smul' := fun c x => funext fun i => mul_left_comm _ _ _ }
  E :=
    { toFun := fun x i => if 0 < (i : ℕ) then x ⟨i - 1, (Nat.sub_le _ _).trans_lt i.2⟩ else 0
      map_add' := fun x y => funext fun i => by
        simp only [Pi.add_apply]; split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => funext fun i => by
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;>
          simp only [smul_eq_mul, mul_zero] }
  g_mul_E := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · have hi : b + (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = b + (i : ℕ) := by omega
      rw [← hi, zpow_add_one₀ q.ne_zero]
      ring
    · simp only [mul_zero]
  iSup_eigenspace := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (b + (i : ℕ)) ?_)
    rw [Module.End.mem_eigenspace_iff]
    funext j
    by_cases h : i = j
    · subst h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte, mul_zero, Pi.smul_apply,
        smul_eq_mul]

def jordanBlock (m₁ m₂ : ℤ) (_h : m₂ ≤ m₁) : HqRep k q :=
  block q m₂ ((m₁ - m₂).toNat + 1)

def rootOfUnitySimple (n : ℕ) (p : {p : Fin n × ℕ // ¬ n ∣ p.2}) : HqRep k q :=
  block q ((p.1.1 : ℕ) - (p.1.2 : ℤ) + 1) p.1.2

variable {q}

def Hom (X Y : HqRep k q) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | f ∘ₗ X.g = Y.g ∘ₗ f ∧ f ∘ₗ X.E = Y.E ∘ₗ f}
  add_mem' {f f'} hf hf' :=
    ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, hf.1, hf'.1],
      by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2, hf'.2]⟩
  zero_mem' := ⟨by rw [LinearMap.zero_comp, LinearMap.comp_zero],
    by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩
  smul_mem' c f hf := ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.1],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2]⟩

instance category : CategoryTheory.Category.{u} (HqRep k q) where
  Hom X Y := Hom X Y
  id X := ⟨LinearMap.id, by rw [LinearMap.id_comp, LinearMap.comp_id],
    by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp {X Y Z} f f' := ⟨f'.1 ∘ₗ f.1,
    by rw [LinearMap.comp_assoc, f.2.1, ← LinearMap.comp_assoc, f'.2.1, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, f.2.2, ← LinearMap.comp_assoc, f'.2.2, LinearMap.comp_assoc]⟩
  id_comp f := Subtype.ext (LinearMap.comp_id f.1)
  comp_id f := Subtype.ext (LinearMap.id_comp f.1)
  assoc f f' f'' := Subtype.ext (LinearMap.comp_assoc f.1 f'.1 f''.1).symm

instance preadditive : CategoryTheory.Preadditive (HqRep k q) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

instance linear : CategoryTheory.Linear k (HqRep k q) where
  homModule X Y := inferInstanceAs (Module k (Hom X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

end HqRep

end QuantumGroup
