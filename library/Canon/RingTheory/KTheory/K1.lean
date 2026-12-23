import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

universe u v

open CategoryTheory
noncomputable section

namespace Matrix.GeneralLinearGroup
variable (R : Type u) [Ring R]

def stabilizeSucc (n : ℕ) : GL (Fin n) R →* GL (Fin (n + 1)) R :=
  Units.map
    { toFun := fun A => Matrix.of fun i j => Fin.lastCases (motive := fun _ => R)
        (Fin.lastCases (motive := fun _ => R) 1 (fun _ => 0) j)
        (fun i' => Fin.lastCases (motive := fun _ => R) 0 (fun j' => A i' j') j) i
      map_one' := by
        ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · simp only [Matrix.of_apply, Fin.lastCases_last, Matrix.one_apply_eq]
        · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
            ne_eq, (Fin.castSucc_ne_last _).symm, not_false_eq_true, Matrix.one_apply_ne]
        · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
            ne_eq, Fin.castSucc_ne_last, not_false_eq_true, Matrix.one_apply_ne]
        · simp only [Matrix.one_apply, Matrix.of_apply, Fin.lastCases_castSucc, Fin.castSucc_inj]
      map_mul' := fun A B => by
        ext i k; induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
          simp only [Matrix.mul_apply, Matrix.of_apply, Fin.lastCases_last,
            Fin.lastCases_castSucc, Fin.sum_univ_castSucc, mul_zero, zero_mul,
            Finset.sum_const_zero, mul_one, zero_add, add_zero] }

def stabilize (n m : ℕ) (h : n ≤ m) : GL (Fin n) R →* GL (Fin m) R where
  toFun A := Nat.leRecOn (C := fun k => GL (Fin k) R) h (fun {k} B => stabilizeSucc R k B) A
  map_one' := by induction m, h using Nat.le_induction with
    | base => rw [Nat.leRecOn_self]
    | succ k hk ih => rw [Nat.leRecOn_succ hk, ih, map_one]
  map_mul' A B := by induction m, h using Nat.le_induction with
    | base => rw [Nat.leRecOn_self, Nat.leRecOn_self, Nat.leRecOn_self]
    | succ k hk ih =>
      rw [Nat.leRecOn_succ hk, Nat.leRecOn_succ hk, Nat.leRecOn_succ hk, ih, map_mul]

instance directedSystem :
    DirectedSystem (fun n : ℕ => GL (Fin n) R) (fun n m h => ⇑(stabilize R n m h)) where
  map_self _ A := Nat.leRecOn_self (C := fun k => GL (Fin k) R)
    (next := fun {k} B => stabilizeSucc R k B) A
  map_map _ _ _ hij hjk A := (Nat.leRecOn_trans (C := fun k => GL (Fin k) R)
    (next := fun {k} B => stabilizeSucc R k B) hij hjk A).symm

def elementary {R : Type u} [Ring R] {n : ℕ} (i j : Fin n) (h : i ≠ j) (r : R) : GL (Fin n) R where
  val := 1 + Matrix.single i j r
  inv := 1 - Matrix.single i j r
  val_inv := by
    simp only [mul_sub, mul_one, add_mul, one_mul, ne_eq, h.symm, not_false_eq_true,
      Matrix.single_mul_single_of_ne, add_zero, add_sub_cancel_right]
  inv_val := by
    simp only [mul_add, mul_one, sub_mul, one_mul, ne_eq, h.symm, not_false_eq_true,
      Matrix.single_mul_single_of_ne, sub_zero, sub_add_cancel]

end Matrix.GeneralLinearGroup

namespace Matrix
open GeneralLinearGroup
variable (R : Type u) [Ring R]

abbrev StableGeneralLinearGroup : Type u := DirectLimit (fun n : ℕ => GL (Fin n) R) (stabilize R)

namespace StableGeneralLinearGroup
def of (n : ℕ) : GL (Fin n) R →* StableGeneralLinearGroup R where
  toFun A := ⟦⟨n, A⟩⟧
  map_one' := (DirectLimit.one_def (f := stabilize R) n).symm
  map_mul' A B := (DirectLimit.mul_def (f := stabilize R) n A B).symm

def ofUnit : Rˣ →* StableGeneralLinearGroup R :=
  (of R 1).comp (Units.map (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom)

def elementarySubgroup : Subgroup (StableGeneralLinearGroup R) :=
  Subgroup.closure
    {g | ∃ (n : ℕ) (i j : Fin n) (hij : i ≠ j) (r : R), of R n (elementary i j hij r) = g}

end StableGeneralLinearGroup
end Matrix

namespace AlgebraicKTheory
open Matrix Matrix.StableGeneralLinearGroup
open Matrix.GeneralLinearGroup (stabilizeSucc stabilize elementary)
variable (R : Type u) [Ring R]

abbrev K₁ : Type u :=
  StableGeneralLinearGroup R ⧸ Subgroup.normalClosure (elementarySubgroup R : Set _)

abbrev ReducedK₁ : Type u :=
  K₁ R ⧸ Subgroup.normalClosure {(QuotientGroup.mk (ofUnit R (-1)) : K₁ R)}

variable {R} in
def K₁.map {S : Type v} [Ring S] (f : R →+* S) : K₁ R →* K₁ S :=
  have succ (n : ℕ) (A : GL (Fin n) R) : Units.map f.mapMatrix.toMonoidHom (stabilizeSucc R n A) =
      stabilizeSucc S n (Units.map f.mapMatrix.toMonoidHom A) := by
    ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [RingHom.toMonoidHom_eq_coe, stabilizeSucc, Units.coe_map, MonoidHom.coe_mk,
        OneHom.coe_mk, MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, map_one, map_zero]
  have stab (n m : ℕ) (h : n ≤ m) (A : GL (Fin n) R) :
      Units.map f.mapMatrix.toMonoidHom (stabilize R n m h A) =
        stabilize S n m h (Units.map f.mapMatrix.toMonoidHom A) := by
    simp only [stabilize, MonoidHom.coe_mk, OneHom.coe_mk]
    induction m, h using Nat.le_induction with
    | base => rw [Nat.leRecOn_self, Nat.leRecOn_self]
    | succ k hk ih => rw [Nat.leRecOn_succ hk, Nat.leRecOn_succ hk, succ, ih]
  let g : StableGeneralLinearGroup R →* StableGeneralLinearGroup S :=
    { toFun := DirectLimit.lift _ (fun n A => of S n (Units.map f.mapMatrix.toMonoidHom A))
        fun n m h A => by rw [stab]; exact (DirectLimit.mk_apply n m _ h).symm
      map_one' := by
        rw [DirectLimit.one_def (G := fun n : ℕ => GL (Fin n) R) (f := stabilize R) 0]
        exact ((of S 0).comp (Units.map f.mapMatrix.toMonoidHom)).map_one
      map_mul' := fun x y => DirectLimit.induction₂ _ (fun i a b => by
        rw [DirectLimit.mul_def (G := fun n : ℕ => GL (Fin n) R) (f := stabilize R)]
        exact ((of S i).comp (Units.map f.mapMatrix.toMonoidHom)).map_mul a b) x y }
  QuotientGroup.map _ _ g <| Subgroup.normalClosure_le_normal fun x hx =>
    (Subgroup.closure_le _).2 (by
      rintro _ ⟨n, i, j, hij, r, rfl⟩
      have he : Units.map f.mapMatrix.toMonoidHom (elementary i j hij r) =
          elementary i j hij (f r) :=
        Units.ext <| show f.mapMatrix (1 + Matrix.single i j r) = 1 + Matrix.single i j (f r) by
          rw [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single]
      exact Subgroup.subset_normalClosure
        (Subgroup.subset_closure ⟨n, i, j, hij, f r, (congrArg (of S n) he).symm⟩)) hx

end AlgebraicKTheory

structure BasedModule (R : Type u) [Ring R] : Type (max u (v + 1)) where
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module Rᵐᵒᵖ carrier]
  rank : ℕ
  basis : Module.Basis (Fin rank) Rᵐᵒᵖ carrier

attribute [instance] BasedModule.addCommGroup BasedModule.module
namespace BasedModule
variable {R : Type u} [Ring R]

def toMatrix {ι κ X Y : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis κ Rᵐᵒᵖ Y) (f : X →ₗ[Rᵐᵒᵖ] Y) : Matrix κ ι R :=
  Matrix.of fun i j => MulOpposite.unop (b'.repr (f (b j)) i)

def k1Class (M M' : BasedModule.{u, v} R) (f : M.carrier ≃ₗ[Rᵐᵒᵖ] M'.carrier)
    (h : M.rank = M'.rank) : AlgebraicKTheory.K₁ R :=
  have key : ∀ {X Y : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
      (b : Module.Basis (Fin M.rank) Rᵐᵒᵖ X) (b' : Module.Basis (Fin M.rank) Rᵐᵒᵖ Y)
      (e : X ≃ₗ[Rᵐᵒᵖ] Y), toMatrix b b' e.toLinearMap * toMatrix b' b e.symm.toLinearMap = 1 := by
    intro X Y _ _ _ _ b b' e
    ext i k
    have hk : b'.repr (e (∑ j, b.repr (e.symm (b' k)) j • b j)) i = b'.repr (b' k) i := by
      rw [b.sum_repr, e.apply_symm_apply]
    have hk' := congrArg MulOpposite.unop hk
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finset.unop_sum, MulOpposite.unop_mul,
      Finsupp.single_apply] at hk'
    simp only [Matrix.mul_apply, toMatrix, Matrix.of_apply, Matrix.one_apply, LinearEquiv.coe_coe]
    rw [hk']
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, MulOpposite.unop_one]
    · simp only [Ne.symm hik, ↓reduceIte, MulOpposite.unop_zero, hik]
  let b' := M'.basis.reindex (finCongr h.symm)
  QuotientGroup.mk <| Matrix.StableGeneralLinearGroup.of R M.rank
    ⟨toMatrix M.basis b' f.toLinearMap, toMatrix b' M.basis f.symm.toLinearMap,
      key M.basis b' f, by simpa only [LinearEquiv.symm_symm] using key b' M.basis f.symm⟩

end BasedModule

def MonoidAlgebra.trivialUnits (π : Type u) [Group π] : Subgroup (MonoidAlgebra ℤ π)ˣ :=
  (Units.map (Int.castRingHom (MonoidAlgebra ℤ π)).toMonoidHom).range ⊔
    (MonoidAlgebra.of ℤ π).toHomUnits.range

abbrev WhiteheadGroup (π : Type u) [Group π] : Type u :=
  AlgebraicKTheory.K₁ (MonoidAlgebra ℤ π) ⧸ Subgroup.normalClosure
    ((QuotientGroup.mk' _).comp (Matrix.StableGeneralLinearGroup.ofUnit (MonoidAlgebra ℤ π)) ''
      (MonoidAlgebra.trivialUnits π : Set (MonoidAlgebra ℤ π)ˣ))

def WhiteheadGroup.map {π : Type u} [Group π] {π' : Type v} [Group π'] (φ : π →* π') :
    WhiteheadGroup π →* WhiteheadGroup π' :=
  have triv : MonoidAlgebra.trivialUnits π ≤ (MonoidAlgebra.trivialUnits π').comap
      (Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom) := sup_le
    (by
      rintro _ ⟨v, rfl⟩
      exact Subgroup.mem_sup_left
        ⟨v, Units.ext (map_intCast (MonoidAlgebra.mapDomainRingHom ℤ φ) (v : ℤ)).symm⟩)
    (by
      rintro _ ⟨g, rfl⟩
      exact Subgroup.mem_sup_right ⟨φ g, Units.ext (MonoidAlgebra.mapDomain_single (R := ℤ)).symm⟩)
  QuotientGroup.map _ _ (AlgebraicKTheory.K₁.map (MonoidAlgebra.mapDomainRingHom ℤ φ)) <|
    Subgroup.normalClosure_le_normal <| by
      rintro _ ⟨u, hu, rfl⟩
      refine Subgroup.subset_normalClosure ⟨_, triv hu, congrArg (fun A => QuotientGroup.mk
        (Matrix.StableGeneralLinearGroup.of (MonoidAlgebra ℤ π') 1 A)) (Units.ext ?_)⟩
      ext i j
      obtain rfl := Subsingleton.elim i j
      simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_coe,
        MonoidAlgebra.mapDomainRingHom_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        MonoidAlgebra.coeff_mapDomain, RingHom.mapMatrix_apply, Matrix.map_apply]

end
