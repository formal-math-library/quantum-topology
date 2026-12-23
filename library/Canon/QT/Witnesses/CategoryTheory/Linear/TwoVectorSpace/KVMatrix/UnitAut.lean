import Canon.CategoryTheory.Linear.TwoVectorSpace.KVMatrix
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVTensor
import Mathlib.Data.Complex.Basic

open CategoryTheory

namespace KV2Vect.MatrixWitness

/-- The ring `ℂ¹ = Fin 1 → ℂ` of the unit object. -/
abbrev R1 : Type := Fin 1 → ℂ

/-- The category `Mod_fd(ℂ¹)` underlying the unit object of `Vect₂` over `ℂ`. -/
abbrev C1 : Type 1 := (KV2Vect.tensorUnit ℂ).Carrier

/-- The regular module `ℂ¹` of the unit object. -/
abbrev reg1 : C1 := FGModuleCat.of R1 R1

/-- Multiplication by `r ∈ ℂ¹`, a natural endomorphism of the identity functor of `Mod_fd(ℂ¹)`. -/
noncomputable def scalar (r : R1) : 𝟭 C1 ⟶ 𝟭 C1 where
  app W := FGModuleCat.ofHom (r • LinearMap.id)
  naturality W W' f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    show r • f.hom.hom w = f.hom.hom (r • w)
    exact (map_smul f.hom.hom r w).symm

/-- The value `η(1) ∈ ℂ¹` of a natural endomorphism `η` of the identity at `1` of the regular
module. -/
noncomputable def val (η : 𝟭 C1 ⟶ 𝟭 C1) : R1 := (η.app reg1).hom.hom (1 : R1)

/-- A natural endomorphism of the identity of `Mod_fd(ℂ¹)` is multiplication by its value. -/
theorem app_apply (η : 𝟭 C1 ⟶ 𝟭 C1) (W : C1) (w : W) :
    (η.app W).hom.hom w = val η • w := by
  have h := congrArg (fun f : reg1 ⟶ W => f.hom.hom (1 : R1))
    (η.naturality (FGModuleCat.ofHom (LinearMap.toSpanSingleton R1 W w) : reg1 ⟶ W))
  change (η.app W).hom.hom ((1 : R1) • w) = val η • w at h
  rwa [one_smul] at h

/-- The value of the inverse times the value of an automorphism is `1`. -/
theorem val_inv_mul_val_hom (e : Aut (𝟭 C1)) : val e.inv 0 * val e.hom 0 = 1 := by
  have h1 := congrArg (fun α : 𝟭 C1 ⟶ 𝟭 C1 => (α.app reg1).hom.hom (1 : R1)) e.hom_inv_id
  change (e.inv.app reg1).hom.hom (val e.hom) = (1 : R1) at h1
  rw [app_apply] at h1
  exact congrFun h1 0

/-- The value of an automorphism times the value of its inverse is `1`. -/
theorem val_hom_mul_val_inv (e : Aut (𝟭 C1)) : val e.hom 0 * val e.inv 0 = 1 := by
  have h1 := congrArg (fun α : 𝟭 C1 ⟶ 𝟭 C1 => (α.app reg1).hom.hom (1 : R1)) e.inv_hom_id
  change (e.hom.app reg1).hom.hom (val e.inv) = (1 : R1) at h1
  rw [app_apply] at h1
  exact congrFun h1 0

/-- Multiplication by a unit `c ∈ ℂˣ`, a natural automorphism of the identity of `Mod_fd(ℂ¹)`. -/
noncomputable def scalarIso (c : ℂˣ) : Aut (𝟭 C1) where
  hom := scalar (fun _ => (c : ℂ))
  inv := scalar (fun _ => ((c⁻¹ : ℂˣ) : ℂ))
  hom_inv_id := by
    apply NatTrans.ext
    funext W
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    show (fun _ => ((c⁻¹ : ℂˣ) : ℂ) : R1) • (fun _ => (c : ℂ) : R1) • w = w
    rw [smul_smul]
    convert one_smul R1 w
    funext i
    simp
  inv_hom_id := by
    apply NatTrans.ext
    funext W
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    show (fun _ => (c : ℂ) : R1) • (fun _ => ((c⁻¹ : ℂˣ) : ℂ) : R1) • w = w
    rw [smul_smul]
    convert one_smul R1 w
    funext i
    simp

/-- The natural automorphisms of the identity functor of `Mod_fd(ℂ¹)` are the units of `ℂ`. -/
noncomputable def autIdEquiv : Aut (𝟭 C1) ≃* ℂˣ where
  toFun e := ⟨val e.hom 0, val e.inv 0, val_hom_mul_val_inv e, val_inv_mul_val_hom e⟩
  invFun c := scalarIso c
  left_inv e := by
    apply Iso.ext
    apply NatTrans.ext
    funext W
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    show (fun _ => val e.hom 0 : R1) • w = (e.hom.app W).hom.hom w
    rw [app_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  right_inv c := by
    apply Units.ext
    show ((fun _ => (c : ℂ) : R1) • (1 : R1)) 0 = (c : ℂ)
    simp
  map_mul' e f := by
    apply Units.ext
    show ((e.hom.app reg1).hom.hom (val f.hom)) 0 = val e.hom 0 * val f.hom 0
    rw [app_apply]
    rfl

/-- The 2-automorphisms of the identity 1-morphism of the unit object are the natural
automorphisms of the identity functor of its category. -/
def autBridge : Aut (𝟙 (KV2Vect.tensorUnit ℂ)) ≃* Aut (𝟭 C1) where
  toFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  invFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The group of 2-automorphisms of the
identity 1-morphism of the unit object of `Vect₂` over `ℂ` is `ℂˣ`. -/
theorem aut_unit_mulEquiv_units : Nonempty (Aut (𝟙 (KV2Vect.tensorUnit ℂ)) ≃* ℂˣ) :=
  ⟨autBridge.trans autIdEquiv⟩

end KV2Vect.MatrixWitness
