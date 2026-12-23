import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Canon.CategoryTheory.Monoidal.Braided.Coboundary.Sanity

noncomputable section

open scoped TensorProduct

example : CoboundaryLieQuasiBialgebra ℚ CoboundarySanity.So3 := CoboundarySanity.so3Volume

namespace QT.Witnesses.CategoryTheory.Monoidal.Braided.Coboundary

/-- The free two-step nilpotent Lie algebra on three generators, `k³ ⊕ k³` with
`⁅(a, b), (a', b')⁆ = (0, a × a')`. -/
def N (k : Type*) [Field k] : Type _ := (Fin 3 → k) × (Fin 3 → k)

namespace N

variable {k : Type*} [Field k]

instance : AddCommGroup (N k) := inferInstanceAs (AddCommGroup ((Fin 3 → k) × (Fin 3 → k)))
instance : Module k (N k) := inferInstanceAs (Module k ((Fin 3 → k) × (Fin 3 → k)))

/-- The `k³`-part spanned by the generators `eᵢ`. -/
def fst (x : N k) : Fin 3 → k := Prod.fst (α := Fin 3 → k) (β := Fin 3 → k) x

/-- An element from its two parts. -/
def mk (a b : Fin 3 → k) : N k := (a, b)

instance : Bracket (N k) (N k) := ⟨fun x y => mk 0 (crossProduct x.fst y.fst)⟩

theorem lie_def (x y : N k) : ⁅x, y⁆ = mk 0 (crossProduct x.fst y.fst) := rfl

@[simp] theorem fst_mk (a b : Fin 3 → k) : (mk a b).fst = a := rfl
@[simp] theorem fst_add (x y : N k) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem fst_smul (c : k) (x : N k) : (c • x).fst = c • x.fst := rfl

/-- The `k³`-part spanned by the central elements `fᵢ`. -/
def snd (x : N k) : Fin 3 → k := Prod.snd (α := Fin 3 → k) (β := Fin 3 → k) x

@[simp] theorem snd_mk (a b : Fin 3 → k) : (mk a b).snd = b := rfl
@[simp] theorem snd_add (x y : N k) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem snd_smul (c : k) (x : N k) : (c • x).snd = c • x.snd := rfl
@[simp] theorem mk_zero : (mk 0 0 : N k) = 0 := rfl
theorem mk_add (a b a' b' : Fin 3 → k) : mk a b + mk a' b' = mk (a + a') (b + b') := rfl
theorem smul_mk (c : k) (a b : Fin 3 → k) : c • mk a b = mk (c • a) (c • b) := rfl

instance : LieRing (N k) where
  add_lie x y z := by simp only [lie_def, fst_add, map_add, LinearMap.add_apply, mk_add, add_zero]
  lie_add x y z := by simp only [lie_def, fst_add, map_add, mk_add, add_zero]
  lie_self x := by simp only [lie_def, cross_self, mk_zero]
  leibniz_lie x y z := by simp only [lie_def, fst_mk, map_zero, LinearMap.zero_apply, mk_zero,
    add_zero]

instance : LieAlgebra k (N k) where
  lie_smul c x y := by simp only [lie_def, fst_smul, map_smul, smul_mk, smul_zero]

/-- The generator `eᵢ`. -/
def e (i : Fin 3) : N k := mk (Pi.single i 1) 0

/-- The central element `fᵢ`. -/
def f (i : Fin 3) : N k := mk 0 (Pi.single i 1)

@[simp] theorem fst_lie (x y : N k) : ⁅x, y⁆.fst = 0 := rfl

theorem lie_of_fst_eq_zero_left {z : N k} (hz : z.fst = 0) (x : N k) : ⁅z, x⁆ = 0 := by
  simp only [lie_def, hz, map_zero, LinearMap.zero_apply, mk_zero]

theorem lie_of_fst_eq_zero_right {z : N k} (hz : z.fst = 0) (x : N k) : ⁅x, z⁆ = 0 := by
  simp only [lie_def, hz, map_zero, mk_zero]

@[simp] theorem fst_f (i : Fin 3) : (f i : N k).fst = 0 := rfl

theorem mk_zero_eq (b : Fin 3 → k) : mk 0 b = b 0 • f 0 + b 1 • f 1 + b 2 • f 2 := by
  simp only [f, smul_mk, mk_add, smul_zero, add_zero]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The Casimir tensor `t = Σᵢ eᵢ ⊗ fᵢ + fᵢ ⊗ eᵢ` of the pairing `⟨eᵢ, fⱼ⟩ = δᵢⱼ`. -/
def t : N k ⊗[k] N k := ∑ i, (e i ⊗ₜ f i + f i ⊗ₜ e i)

theorem comm_t : TensorProduct.comm k (N k) (N k) t = t := by
  simp only [t, map_sum, map_add, TensorProduct.comm_tmul, add_comm]

theorem t_mem : t ∈ LieModule.maxTrivSubmodule k (N k) (N k ⊗[k] N k) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  simp only [t, lie_add, TensorProduct.LieModule.lie_tmul_right,
    lie_of_fst_eq_zero_right (fst_f _), TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    add_zero, zero_add, Fin.sum_univ_three, lie_def, mk_zero_eq, e, fst_mk, cross_apply,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  simp
  simp only [TensorProduct.neg_tmul]
  module

end N

open N

/-- The quasitriangular Lie quasi-bialgebra `(N k, t)`. -/
def nilCasimir (k : Type*) [Field k] : QuasitriangularLieQuasiBialgebra k (N k) :=
  ⟨t, comm_t, t_mem⟩

end QT.Witnesses.CategoryTheory.Monoidal.Braided.Coboundary

