import Canon.QuantumGroup.HadicWeightRep
import Canon.QuantumGroup.HadicWeightRepTensor
import Canon.Lemmas.Checks.QuantumGroupReps.RootDatumOfForm
import Canon.Lemmas.RefinedNotions.HadicWeightRep.BraidedForm
import Canon.Lemmas.QuantumGroup.GroupForm
import Canon.Lemmas.QuantumGroup.HadicB2Spin
import Canon.Lemmas.QuantumGroup.HadicGl3Square
import Canon.Lemmas.QuantumGroup.HadicGl3Vector
import Canon.Lemmas.QuantumGroup.HadicGroupCharacter
import Canon.Lemmas.QuantumGroup.HadicRescale
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.QuantumGroup.InvariantForm
import Canon.QuantumGroup.WeightLattice
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for weight representations of the h-adic quantum group

The fundamental representation of the quantum group of `sl₂` on `ℂ⟦X⟧²` is a weight
representation; its weights, its operators and its endomorphisms are computed.  The trivial
representation is an object for every datum.  For every object the operators `H x` depend
linearly on `x` and commute, the operators `K μ` are determined by them, they turn sums into
products, and they commute with `E i` and `F i` up to powers of `q`; the quantum Serre relations
take their usual form for two orthogonal simple roots and for two simple roots as in `sl₃`; the
weight spaces span and their weights lie in `Λ`; an
object has finitely many weights, and its operators `E i` and `F i` are nilpotent; morphisms
preserve weights and commute with the `K μ`, and composition is bilinear.  For the datum of `sl₂`
an object on which `E` vanishes has no nonzero weight, the weight of a vector killed by `E` is a
natural number, the endomorphisms of the fundamental representation are the scalars, a module
of rank one on which `ħ` is not invertible, and the fundamental representation is the vector
representation of the algebra `QuantumGroup.UhB`.  The endomorphisms of the trivial representation
of any datum are the scalars.  A weight orthogonal to the simple roots has a character, a
representation of rank one; between the characters of two different weights every morphism is
zero, and on a character the scalar `q ^ (l, μ)` of the category is the operator `K μ`.  For
the datum of a Cartan matrix with symmetrizers, given by simple coroots in `𝔥`, every object is
a module over the algebra `QuantumGroup.UhB` of that Cartan datum, on which the generators act by
the operators of the object; when the coroots span `𝔥`, its morphisms are the linear maps that
commute with every element of that algebra.

The data of `QuantumGroup.IsCartanForm` have a generalized Cartan matrix: zero entries are
symmetric, the half square lengths symmetrize it and their ratios along its non-zero entries are
positive rationals; a Cartan datum realised by linearly independent roots and coroots gives such
data, as do `sl₂` at every non-zero scale, `GL₃` and a torus.  Each law can fail: a form that is
not symmetric, dependent roots, a root without a coroot, a root of length zero, and Cartan
numbers that are positive or not integers give none.  The data with positive integers as half
square lengths are those with a symmetrized Cartan matrix as values on the simple roots.  All others
are scaled from these, by one non-zero number for each connected component of the Dynkin diagram,
and multiplying the form by `c` replaces `ħ` by `c ħ` in all representations.  The weights of every
object are integral on the coroots.  On the vector representation of `GL₃` the two operators `E` do
not commute.  In type `B₂` the Serre relation of the long root has the parameter of the long root.

Every form is that of a reductive group: if `Λ` is finitely generated and the form has a
symmetrized Cartan matrix of finite type as its values on the simple roots, the weights that are
integral for it are the weight lattice of a root datum whose coroots the form gives, and the
category is that of this root datum; `Witnesses/LusztigForm` identifies it with the category of
representations of Lusztig's integral form.  For a connected reductive group with a maximal torus
the form induced by an invariant form gives the coroots of the group, every character of the group
is an object of rank one, in particular the determinant, and every object reduces modulo `ħ` to a
rational representation of the group.

The form enters through the coroots alone: two forms with the same coroots and square lengths have
the same representations.  A group that has a form with the values that the source asks for, which
are those on the simple roots, also has one that gives its own coroots.

A form gives the coroots of a group exactly when it is invariant under the Weyl group, and for `GL₂`
only such a form has a braiding.  The form with the matrix `(3, 1; 1, 1)` on the weights of the
diagonal torus has the right value on the root, but it is not invariant under the Weyl group of
`GL₂`: with it the same weights and the same root are the data of `PGL₂ × 𝔾_m`, whose representations
do not contain the determinant, and `GL₂` has no braiding with its values.

In general let `G` be a reductive group and let a form have the values on the simple roots that the
source asks for.  By `RefinedNotions.HadicForm.tfae_braiding_coroot_equivalence` the weight
representations for this form are those of `G` exactly when it braids the representations of `G`.
For a semisimple group every such form does; for `GL₂` the form `2 x₁ y₁` does not.
-/

namespace QuantumGroup.HadicWeightRep

noncomputable section

open PowerSeries CategoryTheory

/-- The form on the dual of the line `ℂ` with `(l, m) = l 1 * m 1 / 2`. -/
def sl2Form : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ) :=
  ((1 / 2 : ℂ) • LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (1 : ℂ)) (LinearMap.applyₗ (1 : ℂ))

theorem sl2Form_apply (l m : Module.Dual ℂ ℂ) : sl2Form l m = l 1 * m 1 / 2 := by
  simp [sl2Form]
  ring

/-- The simple root of `sl₂`: the linear form `x ↦ 2 x` on the line. -/
def sl2Root : Unit → Module.Dual ℂ ℂ := fun _ => (2 : ℂ) • LinearMap.id

/-- The weights of `sl₂`: the linear forms with integer value at `1`. -/
def sl2Lattice : AddSubgroup (Module.Dual ℂ ℂ) where
  carrier := {l | ∃ k : ℤ, l 1 = k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro l m ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro l ⟨a, ha⟩
    exact ⟨-a, by simp [ha]⟩

/-- The simple root of `sl₂` is an integral weight. -/
instance fact_sl2Root_mem : Fact (∀ i, sl2Root i ∈ sl2Lattice) :=
  ⟨fun _ => ⟨2, by simp [sl2Root]⟩⟩

/-- The operators of the fundamental representation on `ℂ⟦X⟧²`, as matrices. -/
def fundH (x : ℂ) : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![C x, 0; 0, -C x]

def fundE : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![0, 1; 0, 0]

def fundF : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![0, 0; 1, 0]

def fundK (μ : Module.Dual ℂ ℂ) : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) :=
  Matrix.toLin' !![(hadicPow (μ 1 / 2) : ℂ⟦X⟧), 0; 0, (hadicPow (-(μ 1 / 2)) : ℂ⟦X⟧)]

theorem fundH_apply (x : ℂ) (v : Fin 2 → ℂ⟦X⟧) : fundH x v = ![C x * v 0, -(C x * v 1)] := by
  ext i
  fin_cases i <;> simp [fundH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundE_apply (v : Fin 2 → ℂ⟦X⟧) : fundE v = ![v 1, 0] := by
  ext i
  fin_cases i <;> simp [fundE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundF_apply (v : Fin 2 → ℂ⟦X⟧) : fundF v = ![0, v 0] := by
  ext i
  fin_cases i <;> simp [fundF, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundK_apply (μ : Module.Dual ℂ ℂ) (v : Fin 2 → ℂ⟦X⟧) :
    fundK μ v = ![(hadicPow (μ 1 / 2) : ℂ⟦X⟧) * v 0, (hadicPow (-(μ 1 / 2)) : ℂ⟦X⟧) * v 1] := by
  ext i
  fin_cases i <;> simp [fundK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem dual_apply_eq (l : Module.Dual ℂ ℂ) (x : ℂ) : l x = x * l 1 := by
  have h := l.map_smul x 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h
  exact h

theorem mem_weightSpace_iff {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {M : Type*}
    [AddCommGroup M] [Module ℂ⟦X⟧ M] {H : 𝔥 → Module.End ℂ⟦X⟧ M} {l : Module.Dual ℂ 𝔥} {v : M} :
    v ∈ weightSpace H l ↔ ∀ x, H x v = C (l x) • v := by
  simp [weightSpace, Submodule.mem_iInf, sub_eq_zero]

theorem mem_weightSpace_fundH {l : Module.Dual ℂ ℂ} {v : Fin 2 → ℂ⟦X⟧} :
    v ∈ weightSpace fundH l ↔ (v 0 = 0 ∨ l 1 = 1) ∧ (v 1 = 0 ∨ l 1 = -1) := by
  rw [mem_weightSpace_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [fundH_apply] at h1
    have h0 := congrFun h1 0
    have h1' := congrFun h1 1
    simp only [map_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul] at h0 h1'
    constructor
    · by_cases hv : v 0 = 0
      · exact Or.inl hv
      · right
        have : (C (l 1) - 1) * v 0 = 0 := by rw [sub_mul, one_mul, ← h0, sub_self]
        have h2 := (mul_eq_zero.mp this).resolve_right hv
        have h3 : C (l 1) = (C 1 : ℂ⟦X⟧) := (sub_eq_zero.mp h2).trans (map_one C).symm
        exact PowerSeries.C_injective h3
    · by_cases hv : v 1 = 0
      · exact Or.inl hv
      · right
        have : (C (l 1) + 1) * v 1 = 0 := by rw [add_mul, one_mul, ← h1', neg_add_cancel]
        have h2 := (mul_eq_zero.mp this).resolve_right hv
        have h3 : C (l 1) = (C (-1) : ℂ⟦X⟧) :=
          (eq_neg_of_add_eq_zero_left h2).trans (by rw [map_neg C, map_one C])
        exact PowerSeries.C_injective h3
  · rintro ⟨h0, h1⟩ x
    rw [fundH_apply]
    ext i
    fin_cases i
    · rcases h0 with h0 | h0
      · simp [h0]
      · simp [dual_apply_eq l x, h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · simp [dual_apply_eq l x, h1]

theorem sl2Root_apply (i : Unit) (x : ℂ) : sl2Root i x = 2 * x := by
  simp [sl2Root]

theorem pairing_sl2Form (l m : Module.Dual ℂ ℂ) : pairing sl2Form l m = l 1 * m 1 / 2 := by
  rw [pairing, sl2Form_apply, sl2Form_apply]
  ring

/-- The datum of `sl₂` is that of the Cartan matrix `(2)`. -/
instance isCartanForm_sl2 : IsCartanForm sl2Form sl2Root where
  isSymm := ⟨fun l m => by rw [sl2Form_apply, sl2Form_apply, mul_comm]⟩
  linearIndependent := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := LinearMap.congr_fun hc (1 : ℂ)
    simpa [sl2Root_apply] using h
  root_self_ne_zero i := by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num
  exists_coroot i := exists_coroot_of_finiteDimensional _ (by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num)
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

/-- The fundamental representation of the h-adic quantum group of `sl₂` on `ℂ⟦X⟧²`: `H x` acts by
`diag (x, -x)`, `E` sends the second basis vector to the first, `F` the first to the second, and
`K μ` acts by `diag (q ^ (μ 1 / 2), q ^ (-(μ 1 / 2)))`. -/
def sl2Fund : HadicWeightRep sl2Lattice sl2Form sl2Root where
  M := Fin 2 → ℂ⟦X⟧
  H :=
    { toFun := fundH
      map_add' := fun x y => LinearMap.ext fun v => funext fun i => by
        fin_cases i <;> simp [fundH_apply, add_mul, add_comm]
      map_smul' := fun c x => LinearMap.ext fun v => funext fun i => by
        fin_cases i <;> simp [fundH_apply, mul_assoc] }
  E := fun _ => fundE
  F := fun _ => fundF
  K := fundK
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = ![v 0, 0] + ![0, v 1] := by
      funext i
      fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem LinearMap.id ?_)
      (Submodule.mem_iSup_of_mem (-LinearMap.id) ?_)
    · exact mem_weightSpace_fundH.mpr ⟨Or.inr rfl, Or.inl rfl⟩
    · exact mem_weightSpace_fundH.mpr ⟨Or.inl rfl, Or.inr (by simp)⟩
  mem_of_weightSpace_ne_bot := by
    intro l hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    obtain ⟨h0, h1⟩ := mem_weightSpace_fundH.mp hv
    by_cases hv00 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv0
        funext i
        fin_cases i
        · exact hv00
        · exact hv1
      exact ⟨-1, by rw [h1.resolve_left hv1]; simp⟩
    · exact ⟨1, by rw [h0.resolve_left hv00]; simp⟩
  K_apply := by
    intro μ l v hv
    obtain ⟨h0, h1⟩ := mem_weightSpace_fundH.mp hv
    rw [fundK_apply, pairing_sl2Form]
    funext i
    fin_cases i
    · rcases h0 with h0 | h0
      · simp [h0]
      · simp [h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · simp [h1, neg_div]
  lie_H_E := by
    intro x i
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, fundH_apply,
      fundE_apply, sl2Root_apply]
    have hC2 : (C : ℂ →+* ℂ⟦X⟧) 2 = 2 := map_ofNat C 2
    funext j
    fin_cases j
    · simp [hC2]
      ring
    · simp
  lie_H_F := by
    intro x i
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, fundH_apply, fundF_apply, sl2Root_apply]
    have hC2 : (C : ℂ →+* ℂ⟦X⟧) 2 = 2 := map_ofNat C 2
    funext j
    fin_cases j
    · simp
    · simp [hC2]
      ring
  lie_E_F := by
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    have hB : sl2Form (sl2Root i) (sl2Root i) / 2 = 1 := by
      rw [sl2Form_apply, sl2Root_apply]
      norm_num
    have h1 : sl2Root i 1 / 2 = 1 := by
      rw [sl2Root_apply]
      norm_num
    have h2 : (-sl2Root i) 1 / 2 = -1 := by
      rw [LinearMap.neg_apply, sl2Root_apply]
      norm_num
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, fundE_apply,
      fundF_apply, fundK_apply, hB, h1, h2, neg_neg]
    funext k
    fin_cases k
    · simp
      ring
    · simp
      ring
  serre_E := fun i j hij => absurd (Subsingleton.elim i j) hij
  serre_F := fun i j hij => absurd (Subsingleton.elim i j) hij


theorem sl2Fund_E_apply (v : Fin 2 → ℂ⟦X⟧) : sl2Fund.E () v = ![v 1, 0] :=
  fundE_apply v

theorem sl2Fund_F_apply (v : Fin 2 → ℂ⟦X⟧) : sl2Fund.F () v = ![0, v 0] :=
  fundF_apply v

theorem sl2Fund_H_apply (x : ℂ) (v : Fin 2 → ℂ⟦X⟧) :
    sl2Fund.H x v = ![C x * v 0, -(C x * v 1)] :=
  fundH_apply x v

/-- On the fundamental representation the element `K_α` acts by `diag (q, q⁻¹)`. -/
theorem sl2Fund_K_root_apply (v : Fin 2 → ℂ⟦X⟧) :
    sl2Fund.K (sl2Root ()) v = ![(hadicPow 1 : ℂ⟦X⟧) * v 0, (hadicPow (-1) : ℂ⟦X⟧) * v 1] := by
  have h1 : sl2Root () 1 / 2 = 1 := by
    rw [sl2Root_apply]
    norm_num
  change fundK (sl2Root ()) v = _
  rw [fundK_apply, h1]

/-- The weights of the fundamental representation are the two linear forms `x ↦ x` and
`x ↦ -x`. -/
theorem weightSpace_sl2Fund_ne_bot_iff (l : Module.Dual ℂ ℂ) :
    weightSpace sl2Fund.H l ≠ ⊥ ↔ l 1 = 1 ∨ l 1 = -1 := by
  constructor
  · intro hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    obtain ⟨h0, h1⟩ := mem_weightSpace_fundH.mp hv
    by_cases hv00 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv0
        funext i
        fin_cases i
        · exact hv00
        · exact hv1
      exact Or.inr (h1.resolve_left hv1)
    · exact Or.inl (h0.resolve_left hv00)
  · rintro (h | h)
    · refine (Submodule.ne_bot_iff _).mpr
        ⟨![1, 0], mem_weightSpace_fundH.mpr ⟨Or.inr h, Or.inl rfl⟩, ?_⟩
      intro h0
      have h00 : (![1, 0] : Fin 2 → ℂ⟦X⟧) 0 = (0 : Fin 2 → ℂ⟦X⟧) 0 := congrFun h0 0
      simp at h00
    · refine (Submodule.ne_bot_iff _).mpr
        ⟨![0, 1], mem_weightSpace_fundH.mpr ⟨Or.inl rfl, Or.inr h⟩, ?_⟩
      intro h0
      have h01 : (![0, 1] : Fin 2 → ℂ⟦X⟧) 1 = (0 : Fin 2 → ℂ⟦X⟧) 1 := congrFun h0 1
      simp at h01

/-! ### The series `q ^ c` -/

/-- The coefficients of `q ^ c = exp (c ħ)`. -/
theorem coeff_hadicPow (c : ℂ) (n : ℕ) :
    coeff n (hadicPow c : ℂ⟦X⟧) = c ^ n / (n.factorial : ℂ) := by
  change coeff n (rescale c (exp ℂ)) = _
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem hadicPow_coe_injective {a b : ℂ} (h : (hadicPow a : ℂ⟦X⟧) = (hadicPow b : ℂ⟦X⟧)) :
    a = b := by
  have h1 := congrArg (coeff 1) h
  rw [coeff_hadicPow, coeff_hadicPow] at h1
  simpa using h1

theorem hadicPow_zero_coe : (hadicPow 0 : ℂ⟦X⟧) = 1 := by
  change rescale 0 (exp ℂ) = 1
  rw [rescale_zero_apply, constantCoeff_exp, map_one]

theorem hadicPow_add_coe (a b : ℂ) :
    (hadicPow (a + b) : ℂ⟦X⟧) = (hadicPow a : ℂ⟦X⟧) * (hadicPow b : ℂ⟦X⟧) :=
  (exp_mul_exp_eq_exp_add a b).symm

/-! ### Consequences of the laws, for every object -/

section General

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- Two linear maps out of an object that agree on its weight vectors are equal: the weight
spaces span. -/
theorem linearMap_ext_weightSpace (M : HadicWeightRep Λ B α) {N : Type*} [AddCommGroup N]
    [Module ℂ⟦X⟧ N] {f g : M.M →ₗ[ℂ⟦X⟧] N} (h : ∀ l, ∀ v ∈ weightSpace M.H l, f v = g v) :
    f = g := by
  have hle : (⨆ l, weightSpace M.H l) ≤ LinearMap.eqLocus f g := iSup_le fun l v hv => h l v hv
  rw [M.iSup_weightSpace] at hle
  exact LinearMap.ext fun v => hle (Submodule.mem_top (x := v))

/-- `E i` raises the weight by the simple root `α i`. -/
theorem E_apply_mem_weightSpace (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥}
    {v : M.M} (hv : v ∈ weightSpace M.H l) : M.E i v ∈ weightSpace M.H (l + α i) := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro x
  have h := congrArg (fun f => f v) (M.lie_H_E x i)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [hv x, map_smul, sub_eq_iff_eq_add] at h
  rw [h, LinearMap.add_apply, map_add, add_smul, add_comm]

/-- `F i` lowers the weight by the simple root `α i`. -/
theorem F_apply_mem_weightSpace (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥}
    {v : M.M} (hv : v ∈ weightSpace M.H l) : M.F i v ∈ weightSpace M.H (l - α i) := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro x
  have h := congrArg (fun f => f v) (M.lie_H_F x i)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.neg_apply] at h
  rw [hv x, map_smul, sub_eq_iff_eq_add] at h
  rw [h, LinearMap.sub_apply, map_sub, sub_smul]
  abel

/-- The action of `𝔥` on an object is additive: `H (x + y) = H x + H y`. -/
theorem H_add_eq (M : HadicWeightRep Λ B α) (x y : 𝔥) : M.H (x + y) = M.H x + M.H y := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  rw [mem_weightSpace_iff] at hv
  rw [LinearMap.add_apply, hv, hv, hv, map_add, map_add, add_smul]

/-- The action of `𝔥` on an object is linear over `ℂ`: `H (c • x) = c • H x`. -/
theorem H_smul_eq (M : HadicWeightRep Λ B α) (c : ℂ) (x : 𝔥) : M.H (c • x) = C c • M.H x := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  rw [mem_weightSpace_iff] at hv
  rw [LinearMap.smul_apply, hv, hv, map_smul, smul_eq_mul, map_mul, mul_smul]

/-- The operators `H x` of an object commute with each other. -/
theorem H_mul_comm (M : HadicWeightRep Λ B α) (x y : 𝔥) : M.H x * M.H y = M.H y * M.H x := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  rw [mem_weightSpace_iff] at hv
  simp only [Module.End.mul_apply]
  rw [hv y, hv x, map_smul, map_smul, hv x, hv y, smul_comm]

/-- `K 0` is the identity. -/
theorem K_zero_eq_one (M : HadicWeightRep Λ B α) : M.K 0 = 1 := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  have h0 : pairing B l 0 = 0 := by simp [pairing]
  rw [M.K_apply 0 l v hv, h0, hadicPow_zero_coe, one_smul, Module.End.one_apply]

/-- `K` turns sums into products. -/
theorem K_add_eq_mul (M : HadicWeightRep Λ B α) (μ ν : Module.Dual ℂ 𝔥) :
    M.K (μ + ν) = M.K μ * M.K ν := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  have h0 : pairing B l (μ + ν) = pairing B l ν + pairing B l μ := by
    simp [pairing]
    ring
  simp only [Module.End.mul_apply]
  rw [M.K_apply (μ + ν) l v hv, M.K_apply ν l v hv, map_smul, M.K_apply μ l v hv, smul_smul,
    h0, hadicPow_add_coe, mul_comm]

/-- The operators `K μ` of an object are invertible, with inverse `K (-μ)`. -/
theorem K_mul_K_neg_eq_one (M : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥) :
    M.K μ * M.K (-μ) = 1 := by
  rw [← K_add_eq_mul, add_neg_cancel, K_zero_eq_one]

/-- `K μ` commutes with `E i` up to the power `q ^ (α i, μ)`. -/
theorem K_mul_E_eq_smul (M : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥) (i : ι) :
    M.K μ * M.E i = (hadicPow (pairing B (α i) μ) : ℂ⟦X⟧) • (M.E i * M.K μ) := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  have h0 : pairing B (l + α i) μ = pairing B (α i) μ + pairing B l μ := by
    simp [pairing]
    ring
  simp only [Module.End.mul_apply, LinearMap.smul_apply]
  rw [M.K_apply μ _ _ (E_apply_mem_weightSpace M i hv), M.K_apply μ l v hv, map_smul, smul_smul,
    h0, hadicPow_add_coe]

/-- `K μ` commutes with `F i` up to the power `q ^ (-(α i, μ))`. -/
theorem K_mul_F_eq_smul (M : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥) (i : ι) :
    M.K μ * M.F i = (hadicPow (-pairing B (α i) μ) : ℂ⟦X⟧) • (M.F i * M.K μ) := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  have h0 : pairing B (l - α i) μ = -pairing B (α i) μ + pairing B l μ := by
    simp [pairing]
    ring
  simp only [Module.End.mul_apply, LinearMap.smul_apply]
  rw [M.K_apply μ _ _ (F_apply_mem_weightSpace M i hv), M.K_apply μ l v hv, map_smul, smul_smul,
    h0, hadicPow_add_coe]

/-- The operators `K μ` are determined by the operators `H x`: any family of operators that
multiplies the vectors of weight `l` by `q ^ (l, μ)` is the family `K`. -/
theorem K_unique (M : HadicWeightRep Λ B α) (K' : Module.Dual ℂ 𝔥 → Module.End ℂ⟦X⟧ M.M)
    (hK' : ∀ (μ l : Module.Dual ℂ 𝔥), ∀ v ∈ weightSpace M.H l,
      K' μ v = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • v) : K' = M.K := by
  funext μ
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  rw [hK' μ l v hv, M.K_apply μ l v hv]

/-- The weight of a nonzero weight vector of an object lies in the group `Λ`. -/
theorem weight_mem_of_ne_zero (M : HadicWeightRep Λ B α) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (hv0 : v ≠ 0) : l ∈ Λ :=
  M.mem_of_weightSpace_ne_bot l fun h => hv0 ((Submodule.mem_bot _).mp (h ▸ hv))

/-- The quantum Serre element with exponent `1` is the commutator. -/
theorem qSerre_one_eq {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (v : ℂ⟦X⟧ˣ) (x y : A) :
    qSerre ℂ⟦X⟧ v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]

/-- The quantum Serre element with exponent `2` at `v = q ^ c`. -/
theorem qSerre_two_hadicPow {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (c : ℂ) (x y : A) :
    qSerre ℂ⟦X⟧ (hadicPow c) 2 x y =
      x ^ 2 * y - ((hadicPow c : ℂ⟦X⟧) + (hadicPow (-c) : ℂ⟦X⟧)) • (x * y * x) + y * x ^ 2 := by
  have h1 : qBinomial (hadicPow c) 2 1 = (hadicPow c : ℂ⟦X⟧) + (hadicPow (-c) : ℂ⟦X⟧) := by
    rw [qBinomial_one_right]
    exact qInt_two (hadicPow c)
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right,
    qBinomial_self, h1]
  simp only [pow_zero, pow_one, mul_one, one_mul, one_smul, zero_add, neg_mul, neg_smul,
    Nat.sub_zero, Nat.sub_self, Nat.reduceSub, even_two, Even.neg_pow, one_pow]
  abel

/-- The quantum Serre relation for two orthogonal simple roots: `E i` and `E j` commute. -/
theorem E_mul_E_comm_of_pairing_eq_zero (M : HadicWeightRep Λ B α) (i j : ι) (hij : i ≠ j)
    (h0 : pairing B (α i) (α j) = 0) :
    M.E i * M.E j = M.E j * M.E i := by
  have h := M.serre_E i j hij 1 (by rw [h0]; simp)
  rw [qSerre_one_eq] at h
  exact sub_eq_zero.mp h

/-- The quantum Serre relation for two orthogonal simple roots: `F i` and `F j` commute. -/
theorem F_mul_F_comm_of_pairing_eq_zero (M : HadicWeightRep Λ B α) (i j : ι) (hij : i ≠ j)
    (h0 : pairing B (α i) (α j) = 0) :
    M.F i * M.F j = M.F j * M.F i := by
  have h := M.serre_F i j hij 1 (by rw [h0]; simp)
  rw [qSerre_one_eq] at h
  exact sub_eq_zero.mp h

/-- The quantum Serre relation for two simple roots with `2 (α i, α j) = -(α i, α i)`, as for the
two simple roots of `sl₃`: `E_i² E_j - (q_i + q_i⁻¹) E_i E_j E_i + E_j E_i² = 0`. -/
theorem serre_E_of_two_mul_pairing_eq_neg (M : HadicWeightRep Λ B α) (i j : ι) (hij : i ≠ j)
    (h2 : 2 * pairing B (α i) (α j) = -B (α i) (α i)) :
    M.E i ^ 2 * M.E j - ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) +
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (M.E i * M.E j * M.E i) +
        M.E j * M.E i ^ 2 = 0 := by
  have hn : ((2 : ℕ) : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    rw [h2, neg_div, div_self (IsCartanForm.root_self_ne_zero i)]
    norm_num
  have h := M.serre_E i j hij 2 hn
  rw [qSerre_two_hadicPow] at h
  exact h

/-- The quantum Serre relation for two simple roots with `2 (α i, α j) = -(α i, α i)`:
`F_i² F_j - (q_i + q_i⁻¹) F_i F_j F_i + F_j F_i² = 0`. -/
theorem serre_F_of_two_mul_pairing_eq_neg (M : HadicWeightRep Λ B α) (i j : ι) (hij : i ≠ j)
    (h2 : 2 * pairing B (α i) (α j) = -B (α i) (α i)) :
    M.F i ^ 2 * M.F j - ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) +
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (M.F i * M.F j * M.F i) +
        M.F j * M.F i ^ 2 = 0 := by
  have hn : ((2 : ℕ) : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    rw [h2, neg_div, div_self (IsCartanForm.root_self_ne_zero i)]
    norm_num
  have h := M.serre_F i j hij 2 hn
  rw [qSerre_two_hadicPow] at h
  exact h

/-- The weight spaces of an object for different weights are independent. -/
theorem weightSpace_iSupIndep (M : HadicWeightRep Λ B α) :
    iSupIndep fun l : Module.Dual ℂ 𝔥 => weightSpace M.H l := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert l₀ s hl₀ ih =>
    intro v hv hsum
    have hs : ∀ l ∈ s, v l = 0 := by
      intro l hl
      have hne : l ≠ l₀ := fun h => hl₀ (h ▸ hl)
      obtain ⟨x, hx⟩ : ∃ x, l x ≠ l₀ x := by
        by_contra hcon
        push Not at hcon
        exact hne (LinearMap.ext hcon)
      have h2 : ∀ m ∈ insert l₀ s,
          (M.H x - C (l₀ x) • (1 : Module.End ℂ⟦X⟧ M.M)) (v m) = C (m x - l₀ x) • v m := by
        intro m hm
        have := mem_weightSpace_iff.mp (hv m hm) x
        simp [this, sub_smul]
      have h1 : (M.H x - C (l₀ x) • (1 : Module.End ℂ⟦X⟧ M.M)) (∑ m ∈ insert l₀ s, v m) = 0 := by
        rw [hsum, map_zero]
      rw [map_sum, Finset.sum_insert hl₀, h2 l₀ (Finset.mem_insert_self _ _), sub_self, map_zero,
        zero_smul, zero_add] at h1
      have key := ih (fun m => C (m x - l₀ x) • v m)
        (fun m hm => Submodule.smul_mem _ _ (hv m (Finset.mem_insert_of_mem hm)))
        (by
          rw [← h1]
          exact Finset.sum_congr rfl fun m hm => (h2 m (Finset.mem_insert_of_mem hm)).symm) l hl
      have hunit : IsUnit (C (l x - l₀ x) : ℂ⟦X⟧) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)).map C
      exact (hunit.smul_eq_zero).mp key
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [Finset.sum_insert hl₀, Finset.sum_eq_zero hs, add_zero] at hsum
      exact hsum
    · exact hs l hl

/-- An object has finitely many weights: it has finite rank. -/
theorem finite_setOf_weightSpace_ne_bot (M : HadicWeightRep Λ B α) :
    {l : Module.Dual ℂ 𝔥 | weightSpace M.H l ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (weightSpace_iSupIndep M)

/-- An operator on an object that shifts the weights by a nonzero linear form is nilpotent. -/
theorem exists_pow_eq_zero_of_shift (M : HadicWeightRep Λ B α) (T : Module.End ℂ⟦X⟧ M.M)
    (β : Module.Dual ℂ 𝔥) (hβ : β ≠ 0)
    (hT : ∀ (l : Module.Dual ℂ 𝔥) (v : M.M), v ∈ weightSpace M.H l →
      T v ∈ weightSpace M.H (l + β)) :
    ∃ n : ℕ, T ^ n = 0 := by
  classical
  have hW := finite_setOf_weightSpace_ne_bot M
  refine ⟨hW.toFinset.card, linearMap_ext_weightSpace M fun l v hv => ?_⟩
  rw [LinearMap.zero_apply]
  by_contra hne
  have hpow : ∀ k : ℕ, (T ^ k) v ∈ weightSpace M.H (l + k • β) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
      exact hT _ _ ih
  have hne' : ∀ k ∈ Finset.range (hW.toFinset.card + 1), (T ^ k) v ≠ 0 := by
    intro k hk h0
    apply hne
    have hk' : k ≤ hW.toFinset.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Nat.sub_add_cancel hk', pow_add, Module.End.mul_apply, h0, map_zero]
  have hmem : ∀ k ∈ Finset.range (hW.toFinset.card + 1), l + k • β ∈ hW.toFinset := by
    intro k hk
    rw [Set.Finite.mem_toFinset]
    intro hbot
    have h1 := hpow k
    rw [hbot] at h1
    exact hne' k hk ((Submodule.mem_bot _).mp h1)
  obtain ⟨x, hx⟩ : ∃ x, β x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hβ (LinearMap.ext hcon)
  have hinj : Set.InjOn (fun k : ℕ => l + k • β)
      (Finset.range (hW.toFinset.card + 1) : Set ℕ) := by
    intro a _ b _ hab
    have h1 : (a • β) x = (b • β) x := by
      have h2 : a • β = b • β := add_left_cancel hab
      rw [h2]
    simp only [LinearMap.smul_apply, nsmul_eq_mul] at h1
    exact Nat.cast_injective (mul_right_cancel₀ hx h1)
  have hcard := Finset.card_le_card_of_injOn _ hmem hinj
  rw [Finset.card_range] at hcard
  omega

/-- The operators `E i` of an object are nilpotent, for a nonzero simple root. -/
theorem exists_E_pow_eq_zero (M : HadicWeightRep Λ B α) (i : ι) (hα : α i ≠ 0) :
    ∃ n : ℕ, M.E i ^ n = 0 :=
  exists_pow_eq_zero_of_shift M (M.E i) (α i) hα fun _ _ hv => E_apply_mem_weightSpace M i hv

/-- The operators `F i` of an object are nilpotent, for a nonzero simple root: an object is an
integrable representation. -/
theorem exists_F_pow_eq_zero (M : HadicWeightRep Λ B α) (i : ι) (hα : α i ≠ 0) :
    ∃ n : ℕ, M.F i ^ n = 0 :=
  exists_pow_eq_zero_of_shift M (M.F i) (-α i) (neg_ne_zero.mpr hα) fun l v hv => by
    rw [← sub_eq_add_neg]
    exact F_apply_mem_weightSpace M i hv

/-- On a vector `v` of weight `l` killed by `E i`, the operator `E i * F i` acts by the quantum
number of `l`: `(q_i - q_i⁻¹) • E_i F_i v = (q ^ (l, α_i) - q ^ (-(l, α_i))) • v`. -/
theorem E_F_apply_of_E_apply_eq_zero (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥}
    {v : M.M} (hv : v ∈ weightSpace M.H l) (hE : M.E i v = 0) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        M.E i (M.F i v) =
      ((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) - (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧)) • v := by
  have h := congrArg (fun f => f v) (M.lie_E_F i i)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, if_true] at h
  rw [hE, map_zero, sub_zero, M.K_apply _ l v hv, M.K_apply _ l v hv, ← sub_smul] at h
  have hp : pairing B l (-α i) = -pairing B l (α i) := by
    simp only [pairing, map_neg, LinearMap.neg_apply]
    ring
  rw [hp] at h
  exact h

variable (Λ B α) in
/-- The trivial representation of the quantum group of any datum: the module `ℂ⟦X⟧` on which
the operators `H x`, `E i`, `F i` vanish and the operators `K μ` are the identity. -/
def trivialRep : HadicWeightRep Λ B α where
  M := ℂ⟦X⟧
  H := 0
  E := fun _ => 0
  F := fun _ => 0
  K := fun _ => 1
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => Submodule.mem_iSup_of_mem 0 ?_
    rw [mem_weightSpace_iff]
    intro x
    simp
  mem_of_weightSpace_ne_bot := by
    intro l hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    rw [mem_weightSpace_iff] at hv
    have hl0 : l = 0 := by
      refine LinearMap.ext fun x => ?_
      have h1 := hv x
      rw [LinearMap.zero_apply, LinearMap.zero_apply, eq_comm, smul_eq_mul, mul_eq_zero] at h1
      have h2 : (C (l x) : ℂ⟦X⟧) = C 0 := by rw [h1.resolve_right hv0, map_zero]
      exact PowerSeries.C_injective h2
    rw [hl0]
    exact zero_mem Λ
  K_apply := by
    intro μ l v hv
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, smul_zero]
    · rw [mem_weightSpace_iff] at hv
      have hl0 : l = 0 := by
        refine LinearMap.ext fun x => ?_
        have h1 := hv x
        rw [LinearMap.zero_apply, LinearMap.zero_apply, eq_comm, smul_eq_mul, mul_eq_zero] at h1
        have h2 : (C (l x) : ℂ⟦X⟧) = C 0 := by rw [h1.resolve_right hv0, map_zero]
        exact PowerSeries.C_injective h2
      have h0 : pairing B l μ = 0 := by simp [pairing, hl0]
      rw [h0, hadicPow_zero_coe, one_smul, Module.End.one_apply]
  lie_H_E := by
    intro x i
    simp
  lie_H_F := by
    intro x i
    simp
  lie_E_F := by
    intro i j
    simp
  serre_E := by
    intro i j _ n _
    simp [qSerre]
  serre_F := by
    intro i j _ n _
    simp [qSerre]

end General


/-! ### Objects of the datum of `sl₂` -/

/-- For the datum of `sl₂`, an object on which `E` vanishes has no weight except `0`: the
relation between `E`, `F` and `K` forces `K_α = K_α⁻¹` on it.  In particular the operators of the
fundamental representation with `E` and `F` replaced by `0` do not form an object. -/
theorem weight_eq_zero_of_E_eq_zero (M : HadicWeightRep sl2Lattice sl2Form sl2Root)
    (hE : M.E () = 0) (l : Module.Dual ℂ ℂ) (hl : weightSpace M.H l ≠ ⊥) : l 1 = 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
  have h := M.lie_E_F () ()
  rw [hE, zero_mul, mul_zero, sub_zero, smul_zero, if_pos rfl] at h
  have h1 := congrArg (fun f => f v) h
  simp only [LinearMap.zero_apply, LinearMap.sub_apply] at h1
  rw [M.K_apply _ l v hv, M.K_apply _ l v hv, ← sub_smul] at h1
  have hp1 : pairing sl2Form l (sl2Root ()) = l 1 := by
    rw [pairing_sl2Form, sl2Root_apply]
    ring
  have hp2 : pairing sl2Form l (-sl2Root ()) = -l 1 := by
    rw [pairing_sl2Form, LinearMap.neg_apply, sl2Root_apply]
    ring
  rw [hp1, hp2] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_right hv0
  have h3 := hadicPow_coe_injective (sub_eq_zero.mp h2)
  linear_combination h3 / 2

/-- The linear forms on the line with an even integer value at `1`: the root lattice of `sl₂`. -/
def sl2EvenLattice : AddSubgroup (Module.Dual ℂ ℂ) where
  carrier := {l | ∃ k : ℤ, l 1 = 2 * k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro l m ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb, mul_add]⟩
  neg_mem' := by
    rintro l ⟨a, ha⟩
    exact ⟨-a, by simp [ha]⟩

/-- The simple root of `sl₂` lies in the root lattice. -/
instance fact_sl2Root_mem_even : Fact (∀ i, sl2Root i ∈ sl2EvenLattice) :=
  ⟨fun _ => ⟨1, by simp [sl2Root]⟩⟩

/-- The group without nonzero forms is no lattice of weights for `sl₂`: it lacks the root. -/
theorem not_fact_sl2Root_mem_bot :
    ¬ Fact (∀ i, sl2Root i ∈ (⊥ : AddSubgroup (Module.Dual ℂ ℂ))) := fun h => by
  simpa [sl2Root_apply] using LinearMap.congr_fun (AddSubgroup.mem_bot.mp (h.out ())) 1

/-- The group `Λ` restricts the weights: an object with weights in the root lattice of `sl₂` has
no vector of the weight `x ↦ x` of the fundamental representation. -/
theorem weightSpace_eq_bot_of_evenLattice (M : HadicWeightRep sl2EvenLattice sl2Form sl2Root)
    (l : Module.Dual ℂ ℂ) (hl : l 1 = 1) : weightSpace M.H l = ⊥ := by
  by_contra h
  obtain ⟨k, hk⟩ := M.mem_of_weightSpace_ne_bot l h
  rw [hl] at hk
  have h2 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    exact hk.symm
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- The linear coefficient of `∑_{m < k} (q ^ (c - 2 m) - q ^ (-(c - 2 m)))` is
`2 k (c - (k - 1))`. -/
theorem coeff_one_sum_hadicPow_sub (c : ℂ) (k : ℕ) :
    coeff 1 (∑ m ∈ Finset.range k,
      ((hadicPow (c - 2 * m) : ℂ⟦X⟧) - (hadicPow (-(c - 2 * m)) : ℂ⟦X⟧))) =
      2 * k * (c - (k - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, map_add, ih, map_sub, coeff_hadicPow, coeff_hadicPow]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_add]
    ring

/-- For the datum of `sl₂`, a nonzero vector of weight `l` of an object that is killed by `E` has
a natural number as its weight: `l 1 = n` for some `n`, and `F ^ (n + 1)` kills it. -/
theorem weight_eq_natCast_of_E_apply_eq_zero (M : HadicWeightRep sl2Lattice sl2Form sl2Root)
    {l : Module.Dual ℂ ℂ} {v : M.M} (hv : v ∈ weightSpace M.H l) (hv0 : v ≠ 0)
    (hE : M.E () v = 0) : ∃ n : ℕ, l 1 = n ∧ (M.F () ^ (n + 1)) v = 0 := by
  have hB : sl2Form (sl2Root ()) (sl2Root ()) / 2 = 1 := by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num
  have hp : ∀ m : Module.Dual ℂ ℂ, pairing sl2Form m (sl2Root ()) = m 1 := by
    intro m
    rw [pairing_sl2Form, sl2Root_apply]
    ring
  have hpn : ∀ m : Module.Dual ℂ ℂ, pairing sl2Form m (-sl2Root ()) = -m 1 := by
    intro m
    rw [pairing_sl2Form, LinearMap.neg_apply, sl2Root_apply]
    ring
  have hF : ∀ k : ℕ, (M.F () ^ k) v ∈ weightSpace M.H (l - k • sl2Root ()) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
      exact F_apply_mem_weightSpace M () ih
  have hw : ∀ k : ℕ, (l - k • sl2Root ()) 1 = l 1 - 2 * k := by
    intro k
    rw [LinearMap.sub_apply, LinearMap.smul_apply, sl2Root_apply, nsmul_eq_mul]
    ring
  have key : ∀ k : ℕ, ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
      M.E () ((M.F () ^ (k + 1)) v) =
      (∑ m ∈ Finset.range (k + 1),
        ((hadicPow (l 1 - 2 * m) : ℂ⟦X⟧) - (hadicPow (-(l 1 - 2 * m)) : ℂ⟦X⟧))) •
        (M.F () ^ k) v := by
    intro k
    induction k with
    | zero =>
      have h := E_F_apply_of_E_apply_eq_zero M () hv hE
      rw [hB, hp] at h
      simpa using h
    | succ k ih =>
      have h := congrArg (fun f => f ((M.F () ^ (k + 1)) v)) (M.lie_E_F () ())
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, if_true] at h
      rw [M.K_apply _ _ _ (hF (k + 1)), M.K_apply _ _ _ (hF (k + 1)), hB, hp, hpn, hw] at h
      have h2 : M.F () ((M.F () ^ k) v) = (M.F () ^ (k + 1)) v := by
        rw [pow_succ' (M.F ()) k, Module.End.mul_apply]
      have e1 : ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
          M.E () (M.F () ((M.F () ^ (k + 1)) v)) =
          ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
            (M.E () (M.F () ((M.F () ^ (k + 1)) v)) - M.F () (M.E () ((M.F () ^ (k + 1)) v))) +
          M.F () (((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
            M.E () ((M.F () ^ (k + 1)) v)) := by
        rw [map_smul, smul_sub]
        abel
      rw [pow_succ' (M.F ()) (k + 1), Module.End.mul_apply, e1, h, ih, map_smul, h2,
        Finset.sum_range_succ _ (k + 1), add_smul, sub_smul]
      abel
  have hα : sl2Root () ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Module.Dual ℂ ℂ => f 1) h0
    simp only [sl2Root_apply, LinearMap.zero_apply] at h1
    norm_num at h1
  obtain ⟨N, hN⟩ := exists_F_pow_eq_zero M () hα
  have hex : ∃ k : ℕ, (M.F () ^ k) v = 0 := ⟨N, by rw [hN, LinearMap.zero_apply]⟩
  classical
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec hex
    rw [h0, pow_zero] at h1
    exact hv0 h1
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hj1 : (M.F () ^ (j + 1)) v = 0 := by
    have h1 := Nat.find_spec hex
    rwa [hj] at h1
  have hj0 : (M.F () ^ j) v ≠ 0 := Nat.find_min hex (by rw [hj]; exact Nat.lt_succ_self j)
  have h3 := key j
  rw [hj1, map_zero, smul_zero] at h3
  have h4 := (smul_eq_zero.mp h3.symm).resolve_right hj0
  have h5 := congrArg (coeff 1) h4
  rw [coeff_one_sum_hadicPow_sub, map_zero] at h5
  have hj2 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have h6 : l 1 - (((j + 1 : ℕ) : ℂ) - 1) = 0 := by
    rcases mul_eq_zero.mp h5 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact absurd h hj2
    · exact h
  refine ⟨j, ?_, hj1⟩
  push_cast at h6
  linear_combination h6

/-! ### Values on the fundamental representation -/

/-- On the fundamental representation `E F - F E` is `diag (1, -1)`. -/
theorem sl2Fund_E_mul_F_sub_apply (v : Fin 2 → ℂ⟦X⟧) :
    (sl2Fund.E () * sl2Fund.F () - sl2Fund.F () * sl2Fund.E ()) v = ![v 0, -v 1] := by
  change fundE (fundF v) - fundF (fundE v) = _
  rw [fundE_apply, fundF_apply, fundF_apply, fundE_apply]
  funext i
  fin_cases i <;> simp

/-- On the fundamental representation `E` has square zero. -/
theorem sl2Fund_E_mul_E : sl2Fund.E () * sl2Fund.E () = 0 := by
  refine LinearMap.ext fun (v : Fin 2 → ℂ⟦X⟧) => ?_
  change fundE (fundE v) = 0
  rw [fundE_apply, fundE_apply]
  funext i
  fin_cases i <;> simp

/-- On the fundamental representation `F` has square zero. -/
theorem sl2Fund_F_mul_F : sl2Fund.F () * sl2Fund.F () = 0 := by
  refine LinearMap.ext fun (v : Fin 2 → ℂ⟦X⟧) => ?_
  change fundF (fundF v) = 0
  rw [fundF_apply, fundF_apply]
  funext i
  fin_cases i <;> simp

/-- On the fundamental representation `K_α` is not the identity: it multiplies the first basis
vector by `q`. -/
theorem sl2Fund_K_root_ne_one : sl2Fund.K (sl2Root ()) ≠ 1 := by
  intro h
  have h1 : sl2Fund.K (sl2Root ()) ![1, 0] = (![1, 0] : Fin 2 → ℂ⟦X⟧) := by
    rw [h]
    rfl
  rw [sl2Fund_K_root_apply] at h1
  have h2 := congrFun h1 0
  simp only [Matrix.cons_val_zero, mul_one] at h2
  exact one_ne_zero (hadicPow_coe_injective (h2.trans hadicPow_zero_coe.symm))

/-! ### Morphisms -/

section Morphisms

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The identity morphism is the identity map. -/
theorem Hom.id_hom (M : HadicWeightRep Λ B α) : Hom.hom (𝟙 M) = LinearMap.id :=
  rfl

/-- Morphisms compose as linear maps. -/
theorem Hom.comp_hom {M N P : HadicWeightRep Λ B α} (f : M ⟶ N) (g : N ⟶ P) :
    Hom.hom (f ≫ g) = Hom.hom g ∘ₗ Hom.hom f :=
  rfl

/-- A morphism preserves weights. -/
theorem Hom.apply_mem_weightSpace {M N : HadicWeightRep Λ B α} (f : M ⟶ N)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    Hom.hom f v ∈ weightSpace N.H l := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro x
  have h := LinearMap.congr_fun (f.comm_H x) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv x, map_smul] at h
  exact h.symm

/-- A morphism commutes with the operators `K μ`. -/
theorem Hom.comp_K_eq {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (μ : Module.Dual ℂ 𝔥) :
    Hom.hom f ∘ₗ M.K μ = N.K μ ∘ₗ Hom.hom f := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, M.K_apply μ l v hv, map_smul,
    N.K_apply μ l _ (Hom.apply_mem_weightSpace f hv)]

/-- A morphism carries the vectors killed by `E i` to vectors killed by `E i`. -/
theorem Hom.E_apply_eq_zero {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (i : ι) {v : M.M}
    (hv : M.E i v = 0) : N.E i (Hom.hom f v) = 0 := by
  have h := LinearMap.congr_fun (f.comm_E i) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at h
  exact h.symm

/-- A morphism carries the vectors killed by `F i` to vectors killed by `F i`. -/
theorem Hom.F_apply_eq_zero {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (i : ι) {v : M.M}
    (hv : M.F i v = 0) : N.F i (Hom.hom f v) = 0 := by
  have h := LinearMap.congr_fun (f.comm_F i) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at h
  exact h.symm

/-- A morphism that kills a vector `v` kills `H x v`, `E i v` and `F i v`: its kernel is stable
under the operators. -/
theorem Hom.apply_eq_zero_of_apply_eq_zero {M N : HadicWeightRep Λ B α} (f : M ⟶ N) {v : M.M}
    (hv : Hom.hom f v = 0) (x : 𝔥) (i : ι) :
    Hom.hom f (M.H x v) = 0 ∧ Hom.hom f (M.E i v) = 0 ∧ Hom.hom f (M.F i v) = 0 := by
  have h1 := LinearMap.congr_fun (f.comm_H x) v
  have h2 := LinearMap.congr_fun (f.comm_E i) v
  have h3 := LinearMap.congr_fun (f.comm_F i) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The scalar `s` acts on the endomorphisms of an object as multiplication by `s`. -/
theorem linear_algebraMap_hom (M : HadicWeightRep Λ B α) (s : ℂ⟦X⟧) :
    Hom.hom (algebraMap ℂ⟦X⟧ (End M) s) = s • LinearMap.id :=
  rfl

/-- The scalars act faithfully on the endomorphisms of a nonzero object. -/
theorem linear_algebraMap_injective (M : HadicWeightRep Λ B α) (hM : Nontrivial M.M) :
    Function.Injective (algebraMap ℂ⟦X⟧ (End M)) := by
  intro s s' h
  obtain ⟨v, hv⟩ := exists_ne (0 : M.M)
  have h1 := LinearMap.congr_fun (congrArg Hom.hom h) v
  rw [linear_algebraMap_hom, linear_algebraMap_hom, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ← sub_eq_zero, ← sub_smul] at h1
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv)

/-- Composition is bilinear over `ℂ⟦X⟧`: scalars come out of both factors of a composite. -/
theorem linear_comp_smul_smul_hom {M N P : HadicWeightRep Λ B α} (s t : ℂ⟦X⟧) (f : M ⟶ N)
    (g : N ⟶ P) :
    Hom.hom (Linear.comp (S := ℂ⟦X⟧) M N P (s • f) (t • g)) =
      (s * t) • (Hom.hom g ∘ₗ Hom.hom f) := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_hom, mul_comm]
  rfl

variable (Λ B α) in
/-- The endomorphism ring of the trivial representation of any datum is the ring of scalars
`ℂ⟦X⟧`, through the linear structure of the category. -/
theorem linear_algebraMap_trivialRep_bijective :
    Function.Bijective (algebraMap ℂ⟦X⟧ (End (trivialRep Λ B α))) := by
  refine ⟨linear_algebraMap_injective (trivialRep Λ B α) ?_, fun f => ?_⟩
  · exact inferInstanceAs (Nontrivial ℂ⟦X⟧)
  · let g : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ := Hom.hom f
    have h : ∀ v : ℂ⟦X⟧, g 1 • v = g v := fun v => by
      rw [← mul_one v, ← smul_eq_mul v 1, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    exact ⟨g 1, Hom.ext (LinearMap.ext h)⟩

end Morphisms

/-! ### Characters -/

section Characters

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

theorem weightSpace_smul_one_self (l : Module.Dual ℂ 𝔥) :
    weightSpace (fun x : 𝔥 => C (l x) • (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) l = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_weightSpace_iff.mpr fun _ => rfl

theorem eq_of_mem_weightSpace_smul_one {l l' : Module.Dual ℂ 𝔥} {v : ℂ⟦X⟧}
    (hv : v ∈ weightSpace (fun x : 𝔥 => C (l x) • (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) l')
    (hv0 : v ≠ 0) : l' = l := by
  refine LinearMap.ext fun x => ?_
  have h := mem_weightSpace_iff.mp hv x
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] at h
  exact (PowerSeries.C_injective (mul_right_cancel₀ hv0 h)).symm

/-- The one-dimensional weight representation of weight `l`, for a weight `l` in `Λ` that is
orthogonal to every simple root: the module `ℂ⟦X⟧`, on which `x` in `𝔥` acts by the scalar
`l x`, the `E i` and `F i` act by zero and `K μ` acts by `q ^ (l, μ)`.  For a datum without
simple roots (a torus) every weight qualifies. -/
def charRep (l : Module.Dual ℂ 𝔥) (hl : l ∈ Λ) (hα : ∀ i, pairing B l (α i) = 0) :
    HadicWeightRep Λ B α where
  M := ℂ⟦X⟧
  H :=
    { toFun := fun x => C (l x) • 1
      map_add' := fun x y => by rw [map_add, map_add, add_smul]
      map_smul' := fun c x => by rw [map_smul, smul_eq_mul, map_mul, mul_smul] }
  E := fun _ => 0
  F := fun _ => 0
  K := fun μ => (hadicPow (pairing B l μ) : ℂ⟦X⟧) • 1
  iSup_weightSpace := eq_top_iff.mpr (le_iSup_of_le l (weightSpace_smul_one_self l).ge)
  mem_of_weightSpace_ne_bot := fun l' h => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
    rw [eq_of_mem_weightSpace_smul_one hv hv0]
    exact hl
  K_apply := fun μ l' v hv => by
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, smul_zero]
    · rw [eq_of_mem_weightSpace_smul_one hv hv0]
      rfl
  lie_H_E := fun _ _ => by simp
  lie_H_F := fun _ _ => by simp
  lie_E_F := fun i j => by
    have hp : pairing B l (-α i) = 0 := by
      have h := hα i
      simp only [pairing, map_neg, LinearMap.neg_apply] at h ⊢
      linear_combination -h
    rw [hp, hα i]
    simp
  serre_E := fun _ _ _ _ _ => by simp [qSerre]
  serre_F := fun _ _ _ _ _ => by simp [qSerre]

/-- Between the characters of two different weights every morphism is zero: a morphism commutes
with the operators `H x`, which act on the two characters by different scalars. -/
theorem charRep_hom_eq_zero {l l' : Module.Dual ℂ 𝔥} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (hα : ∀ i, pairing B l (α i) = 0) (hα' : ∀ i, pairing B l' (α i) = 0) (hne : l ≠ l')
    (f : (charRep l hl hα : HadicWeightRep Λ B α) ⟶ charRep l' hl' hα') : Hom.hom f = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, l x ≠ l' x := by
    by_contra h
    exact hne (LinearMap.ext fun x => not_not.mp fun hx => h ⟨x, hx⟩)
  have h1 : ∀ v : ℂ⟦X⟧, C (l x) • Hom.hom f v = C (l' x) • Hom.hom f v := fun v => by
    have h : Hom.hom f (C (l x) • v) = C (l' x) • Hom.hom f v :=
      LinearMap.congr_fun (f.comm_H x) v
    rw [← h]
    exact (map_smul (Hom.hom f) (C (l x)) v).symm
  refine LinearMap.ext fun v => ?_
  have h2 : (C (l x) - C (l' x)) • Hom.hom f v = 0 := by rw [sub_smul, h1 v, sub_self]
  have h3 : (C (l x) - C (l' x) : ℂ⟦X⟧) ≠ 0 := fun h =>
    hx (PowerSeries.C_injective (sub_eq_zero.mp h))
  exact (smul_eq_zero.mp h2).resolve_left h3

/-- For a torus, a datum without simple roots, every weight in `Λ` has a character, and between
the characters of two different weights every morphism is zero. -/
theorem charRep_hom_eq_zero_of_isEmpty [IsEmpty ι] {l l' : Module.Dual ℂ 𝔥} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (hne : l ≠ l')
    (f : (charRep l hl fun i => isEmptyElim i : HadicWeightRep Λ B α) ⟶
      charRep l' hl' fun i => isEmptyElim i) : Hom.hom f = 0 :=
  charRep_hom_eq_zero hl hl' _ _ hne f

/-- On the character of weight `l` the scalar `q ^ (l, μ)` of the linear structure of the
category is the operator `K μ`: the variable of the ring of scalars is the variable `X` of
`q = exp X`. -/
theorem linear_algebraMap_charRep_hom (l : Module.Dual ℂ 𝔥) (hl : l ∈ Λ)
    (hα : ∀ i, pairing B l (α i) = 0) (μ : Module.Dual ℂ 𝔥) :
    Hom.hom (algebraMap ℂ⟦X⟧ (End (charRep l hl hα : HadicWeightRep Λ B α))
      (hadicPow (pairing B l μ) : ℂ⟦X⟧)) = (charRep l hl hα : HadicWeightRep Λ B α).K μ :=
  rfl

end Characters

/-! ### Endomorphisms of the fundamental representation -/

theorem eq_zero_of_eq_neg_self {a : ℂ⟦X⟧} (h : a = -a) : a = 0 := by
  have h2 : (C (2 : ℂ) : ℂ⟦X⟧) * a = 0 := by
    rw [map_ofNat C 2]
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (PowerSeries.C_injective (h3.trans (map_zero C).symm)) two_ne_zero
  · exact h3

/-- A linear map of `ℂ⟦X⟧²` that commutes with `diag (1, -1)` and with the operator `E` of the
fundamental representation multiplies every vector by one scalar. -/
theorem eq_smul_of_comm_fundH_fundE (g : (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (hH : ∀ v, g (fundH 1 v) = fundH 1 (g v)) (hE : ∀ v, g (fundE v) = fundE (g v))
    (v : Fin 2 → ℂ⟦X⟧) : g v = (g ![1, 0] 0) • v := by
  have e1 : fundH 1 ![0, 1] = -(![0, 1] : Fin 2 → ℂ⟦X⟧) := by
    rw [fundH_apply]
    funext i
    fin_cases i <;> simp
  have e2 : fundE ![0, 1] = (![1, 0] : Fin 2 → ℂ⟦X⟧) := by
    rw [fundE_apply]
    funext i
    fin_cases i <;> simp
  have h1 := hH ![0, 1]
  have h2 := hE ![0, 1]
  rw [e1, map_neg, fundH_apply] at h1
  rw [e2, fundE_apply] at h2
  have hc : g ![1, 0] 1 = 0 := by
    have h3 := congrFun h2 1
    simpa using h3
  have hb : g ![0, 1] 0 = 0 := by
    have h3 := congrFun h1 0
    simp only [Pi.neg_apply, Matrix.cons_val_zero, map_one, one_mul] at h3
    exact eq_zero_of_eq_neg_self h3.symm
  have hd : g ![0, 1] 1 = g ![1, 0] 0 := by
    have h3 := congrFun h2 0
    simpa using h3.symm
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℂ⟦X⟧) + v 1 • (![0, 1] : Fin 2 → ℂ⟦X⟧) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  funext i
  fin_cases i
  · simp [hb, mul_comm]
  · simp [hc, hd, mul_comm]

/-- Schur's lemma for the fundamental representation: a morphism from it to itself multiplies
every vector by one scalar, the coefficient of the first basis vector in its image. -/
theorem sl2Fund_hom_apply (f : sl2Fund ⟶ sl2Fund) (v : Fin 2 → ℂ⟦X⟧) :
    Hom.hom f v = (Hom.hom f ![1, 0] 0) • v :=
  eq_smul_of_comm_fundH_fundE (Hom.hom f) (fun w => LinearMap.congr_fun (f.comm_H 1) w)
    (fun w => LinearMap.congr_fun (f.comm_E ()) w) v

/-- Every morphism from the fundamental representation to itself is a scalar multiple of the
identity, for exactly one scalar. -/
theorem sl2Fund_hom_eq_smul_id (f : sl2Fund ⟶ sl2Fund) : ∃! s : ℂ⟦X⟧, f = s • 𝟙 sl2Fund := by
  refine ⟨Hom.hom f ![1, 0] 0, ?_, ?_⟩
  · apply Hom.ext
    refine LinearMap.ext fun (v : Fin 2 → ℂ⟦X⟧) => ?_
    rw [sl2Fund_hom_apply f v]
    rfl
  · intro s hs
    subst hs
    change s = (s • (![1, 0] : Fin 2 → ℂ⟦X⟧)) 0
    simp

theorem toLin'_exchange_apply (v : Fin 2 → ℂ⟦X⟧) :
    Matrix.toLin' !![0, 1; 1, 0] v = ![v 1, v 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem toLin'_projection_apply (v : Fin 2 → ℂ⟦X⟧) :
    Matrix.toLin' !![1, 0; 0, 0] v = ![v 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The exchange of the two basis vectors is not a morphism of the fundamental
representation. -/
theorem sl2Fund_not_hom_exchange :
    ¬ ∃ f : sl2Fund ⟶ sl2Fund, Hom.hom f = Matrix.toLin' !![0, 1; 1, 0] := by
  rintro ⟨f, hf⟩
  have hg : ∀ v : Fin 2 → ℂ⟦X⟧, Matrix.toLin' (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) v =
      (Matrix.toLin' (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) ![1, 0] 0) • v := by
    intro v
    have h := sl2Fund_hom_apply f v
    rw [hf] at h
    exact h
  have h := congrFun (hg ![1, 0]) 1
  rw [toLin'_exchange_apply] at h
  simp at h

/-- The projection to the first coordinate is not a morphism of the fundamental
representation. -/
theorem sl2Fund_not_hom_projection :
    ¬ ∃ f : sl2Fund ⟶ sl2Fund, Hom.hom f = Matrix.toLin' !![1, 0; 0, 0] := by
  rintro ⟨f, hf⟩
  have hg : ∀ v : Fin 2 → ℂ⟦X⟧, Matrix.toLin' (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) v =
      (Matrix.toLin' (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) ![1, 0] 0) • v := by
    intro v
    have h := sl2Fund_hom_apply f v
    rw [hf] at h
    exact h
  have h := congrFun (hg ![0, 1]) 1
  rw [toLin'_projection_apply, toLin'_projection_apply] at h
  simp at h

/-- The endomorphism ring of the fundamental representation is the ring of scalars `ℂ⟦X⟧`,
through the linear structure of the category. -/
theorem linear_algebraMap_sl2Fund_bijective :
    Function.Bijective (algebraMap ℂ⟦X⟧ (End sl2Fund)) := by
  refine ⟨linear_algebraMap_injective sl2Fund ?_, fun f => ?_⟩
  · exact inferInstanceAs (Nontrivial (Fin 2 → ℂ⟦X⟧))
  · obtain ⟨s, hs, -⟩ := sl2Fund_hom_eq_smul_id f
    exact ⟨s, hs.symm⟩

/-- The series `ħ` acts on the endomorphisms of the fundamental representation neither as zero
nor as the identity. -/
theorem linear_algebraMap_X_ne : algebraMap ℂ⟦X⟧ (End sl2Fund) X ≠ 0 ∧
    algebraMap ℂ⟦X⟧ (End sl2Fund) X ≠ 1 := by
  have hinj := linear_algebraMap_sl2Fund_bijective.1
  constructor
  · intro h
    exact X_ne_zero (hinj (h.trans (map_zero _).symm))
  · intro h
    have h1 : (X : ℂ⟦X⟧) = 1 := hinj (h.trans (map_one _).symm)
    have h2 := congrArg (coeff 0) h1
    simp at h2

/-- The endomorphisms of the fundamental representation form a module of rank one over
`ℂ⟦X⟧`. -/
theorem linear_finrank_end_sl2Fund : Module.finrank ℂ⟦X⟧ (End sl2Fund) = 1 := by
  have e : ℂ⟦X⟧ ≃ₗ[ℂ⟦X⟧] End sl2Fund :=
    LinearEquiv.ofBijective (Algebra.linearMap ℂ⟦X⟧ (End sl2Fund))
      linear_algebraMap_sl2Fund_bijective
  rw [← e.finrank_eq, Module.finrank_self]

/-- The series `ħ` is not invertible on the fundamental representation: the category is linear
over the power series and not over the Laurent series. -/
theorem linear_not_isUnit_algebraMap_X : ¬ IsUnit (algebraMap ℂ⟦X⟧ (End sl2Fund) X) := by
  rintro ⟨u, hu⟩
  obtain ⟨t, ht⟩ := linear_algebraMap_sl2Fund_bijective.2 (↑u⁻¹ : End sl2Fund)
  have h1 : algebraMap ℂ⟦X⟧ (End sl2Fund) (X * t) = algebraMap ℂ⟦X⟧ (End sl2Fund) 1 := by
    rw [map_mul, map_one, ht, ← hu, Units.mul_inv]
  have h2 : (X : ℂ⟦X⟧) * t = 1 := linear_algebraMap_sl2Fund_bijective.1 h1
  have h3 := congrArg (coeff 0) h2
  simp at h3

/-! ### The fundamental representation and the algebra `U_h(sl₂)` -/

/-- The series `q = exp ħ` is the unit `q` of the h-adic quantum group at the parameter `1`. -/
theorem hadicPow_one_eq_q : (hadicPow 1 : ℂ⟦X⟧) = (UhB.q ℂ 1 : ℂ⟦X⟧ˣ) := by
  change rescale (1 : ℂ) (exp ℂ) = (exp ℂ).subst (X * 1)
  rw [rescale_eq_subst, one_smul, mul_one]

/-- The inverse of `q = exp ħ` is the inverse of the unit `q` of the h-adic quantum group. -/
theorem hadicPow_neg_one_eq_q_inv :
    (hadicPow (-1) : ℂ⟦X⟧) = ((UhB.q ℂ 1)⁻¹ : ℂ⟦X⟧ˣ) := by
  have h : hadicPow 1 = UhB.q ℂ 1 := Units.ext hadicPow_one_eq_q
  rw [← h]
  rfl

/-- The fundamental representation is the vector representation of the h-adic quantum group
`U_h(sl₂)` at `q = exp ħ`: its operators `E`, `F`, `H 1` and `K_α` are the matrices of the
generators `E`, `F`, `H` and of the element `K` of that algebra. -/
theorem sl2Fund_eq_rankOneRep :
    sl2Fund.E () = Matrix.toLin' (UhB.rankOneRep ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1
      (UhB.E ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1 ())) ∧
    sl2Fund.F () = Matrix.toLin' (UhB.rankOneRep ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1
      (UhB.F ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1 ())) ∧
    sl2Fund.H 1 = Matrix.toLin' (UhB.rankOneRep ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1
      (UhB.H ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1 ())) ∧
    sl2Fund.K (sl2Root ()) = Matrix.toLin' (UhB.rankOneRep ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1
      (UhB.K ℂ (CartanDatum.rankOne 1 Nat.one_pos) 1 ())) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [UhB.rankOneRep_E]
    rfl
  · rw [UhB.rankOneRep_F]
    rfl
  · rw [UhB.rankOneRep_H]
    change fundH 1 = _
    rw [fundH, map_one]
  · rw [UhB.rankOneRep_K]
    change fundK (sl2Root ()) = _
    have h1 : sl2Root () 1 / 2 = 1 := by
      rw [sl2Root_apply]
      norm_num
    have hd : (CartanDatum.rankOne 1 Nat.one_pos).d () = 1 := rfl
    rw [fundK, h1, hd, pow_one, hadicPow_one_eq_q, hadicPow_neg_one_eq_q_inv]

/-! ### Weight representations are modules over the algebra `U_h(𝔤)` -/

section UhModule

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

theorem isAdicComplete_carrier (M : HadicWeightRep Λ B α) :
    IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) M.M := by
  have : IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)})
      (Module.Free.ChooseBasisIndex ℂ⟦X⟧ M.M → ℂ⟦X⟧) :=
    Hadic.isAdicComplete_pi (X : ℂ⟦X⟧) (M := ℂ⟦X⟧) _
  exact Hadic.isAdicComplete_of_linearEquiv (X : ℂ⟦X⟧)
    (Module.Free.chooseBasis ℂ⟦X⟧ M.M).equivFun.symm

theorem isAdicComplete_end (M : HadicWeightRep Λ B α) :
    IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) (Module.End ℂ⟦X⟧ M.M) := by
  classical
  exact Hadic.isAdicComplete_of_linearEquiv (X : ℂ⟦X⟧)
    (LinearMap.toMatrix (Module.Free.chooseBasis ℂ⟦X⟧ M.M)
      (Module.Free.chooseBasis ℂ⟦X⟧ M.M)).symm

theorem hadicPow_nat_mul_coe (n : ℕ) (a : ℂ) :
    (hadicPow (n * a) : ℂ⟦X⟧) = (hadicPow a : ℂ⟦X⟧) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, hadicPow_zero_coe, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadicPow_add_coe, ih, pow_succ]

theorem exp_subst_C_mul_X (c : ℂ) : (exp ℂ).subst (C c * X) = (hadicPow c : ℂ⟦X⟧) := by
  change _ = rescale c (exp ℂ)
  rw [rescale_eq_subst, smul_eq_C_mul]

theorem exp_subst_neg_C_mul_X (c : ℂ) :
    (exp ℂ).subst (-(C c * X)) = (hadicPow (-c) : ℂ⟦X⟧) := by
  rw [← exp_subst_C_mul_X, map_neg, neg_mul]

section Realization

variable (M : HadicWeightRep Λ B α) (D : CartanDatum ι) (hc : ι → 𝔥) (τ : ℂ)

attribute [local instance] isAdicComplete_carrier isAdicComplete_end

theorem cartanEval_H_exp
    (hB : ∀ i (l : Module.Dual ℂ 𝔥), pairing B l (α i) = τ * D.d i * l (hc i)) (i : ι) :
    UhB.cartanEval ℂ (M.H (hc i))
        ((exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (D.d i • (C τ : ℂ⟦X⟧)))) = M.K (α i) ∧
      UhB.cartanEval ℂ (M.H (hc i))
        ((exp (Polynomial ℂ)).subst (-UhB.cartanArg ℂ (D.d i • (C τ : ℂ⟦X⟧)))) = M.K (-α i) := by
  have key : ∀ (P : (Polynomial ℂ)⟦X⟧) (l : Module.Dual ℂ 𝔥) (v : M.M),
      v ∈ weightSpace M.H l → UhB.cartanEval ℂ (M.H (hc i)) P v =
        PowerSeries.map (Polynomial.evalRingHom (l (hc i))) P • v := by
    intro P l v hv
    have h1 : (AlgHom.id ℂ⟦X⟧ (Module.End ℂ⟦X⟧ M.M)) (M.H (hc i)) v = C (l (hc i)) • v :=
      mem_weightSpace_iff.mp hv (hc i)
    have h2 := UhB.cartanEval_apply_eq_smul (AlgHom.id ℂ⟦X⟧ (Module.End ℂ⟦X⟧ M.M)) h1 P
    have h3 := UhB.cartanEval_algebraMap (B := ℂ⟦X⟧) (l (hc i)) P
    rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at h3
    rw [← h3]
    exact h2
  have hs : ∀ l : Module.Dual ℂ 𝔥,
      (C ((Polynomial.evalRingHom (l (hc i))) Polynomial.X) : ℂ⟦X⟧) *
        (X * PowerSeries.map ((Polynomial.evalRingHom (l (hc i))).comp Polynomial.C)
          (D.d i • (C τ : ℂ⟦X⟧))) = C (pairing B l (α i)) * X := by
    intro l
    have h0 : (Polynomial.evalRingHom (l (hc i))).comp Polynomial.C = RingHom.id ℂ := by
      ext c
      simp
    rw [hB i l, h0, PowerSeries.map_id, id_eq, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, nsmul_eq_mul, map_mul, map_mul, map_natCast]
    ring
  constructor
  · refine linearMap_ext_weightSpace M fun l v hv => ?_
    rw [key _ l v hv, M.K_apply (α i) l v hv, UhB.map_exp_subst_cartanArg, hs, exp_subst_C_mul_X]
  · refine linearMap_ext_weightSpace M fun l v hv => ?_
    have hneg : pairing B l (-α i) = -pairing B l (α i) := by
      simp [pairing]
      ring
    rw [key _ l v hv, M.K_apply (-α i) l v hv, UhB.map_exp_subst_neg_cartanArg, hs,
      exp_subst_neg_C_mul_X, hneg]

/-- **Weight representations are modules over the h-adic quantum group.** Let `D` be a Cartan
datum with Cartan matrix `a` and symmetrizers `d`, let `hc i` be elements of `𝔥`, the simple
coroots, with `α j (hc i) = a i j`, and let `τ ≠ 0` be a scale with `(l, α i) = τ d_i l (hc i)`
for every linear form `l`. Then the operators `E i`, `F i` and `H (hc i)` of a weight
representation satisfy the defining relations of the algebra `QuantumGroup.UhB ℂ D (C τ)`, the
h-adic quantum group at `q = exp (τ ħ)`: there is an algebra homomorphism from it to the
endomorphisms of the representation that sends the generators `E i`, `F i`, `H i` to these
operators, and it sends the element `K_i = exp (τ d_i ħ H_i)` to `K (α i)`. -/
theorem exists_algHom_uh (hτ : τ ≠ 0) (hα : ∀ i j, α j (hc i) = D.cartan i j)
    (hB : ∀ i (l : Module.Dual ℂ 𝔥), pairing B l (α i) = τ * D.d i * l (hc i)) :
    ∃ ρ : UhB ℂ D (C τ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M,
      (∀ i, ρ (UhB.E ℂ D (C τ) i) = M.E i) ∧ (∀ i, ρ (UhB.F ℂ D (C τ) i) = M.F i) ∧
        (∀ i, ρ (UhB.H ℂ D (C τ) i) = M.H (hc i)) ∧
          ∀ i, ρ (UhB.K ℂ D (C τ) i : UhB ℂ D (C τ)) = M.K (α i) := by
  have hd : ∀ i, B (α i) (α i) / 2 = τ * D.d i := by
    intro i
    have h := hB i (α i)
    have h0 : pairing B (α i) (α i) = B (α i) (α i) := by
      simp [pairing]
    rw [h0, hα i i, D.cartan_diag] at h
    rw [h]
    push_cast
    ring
  have hd0 : ∀ i, τ * (D.d i : ℂ) ≠ 0 := fun i =>
    mul_ne_zero hτ (Nat.cast_ne_zero.mpr (D.d_pos i).ne')
  have hq : ∀ i, UhB.q ℂ (C τ) ^ D.d i = hadicPow (B (α i) (α i) / 2) := by
    intro i
    refine Units.ext ?_
    rw [hd, mul_comm, hadicPow_nat_mul_coe, Units.val_pow_eq_pow_val]
    congr 1
    change (exp ℂ).subst (X * C τ) = _
    rw [mul_comm, exp_subst_C_mul_X]
  have hr : ∀ i, ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) ≠ 0 := by
    intro i h
    have h1 := congrArg (coeff 1) h
    rw [map_sub, coeff_hadicPow, coeff_hadicPow, map_zero, hd] at h1
    refine hd0 i ?_
    have h2 : τ * (D.d i : ℂ) + τ * (D.d i : ℂ) = 0 := by simpa using h1
    linear_combination h2 / 2
  have tf : ∀ (r : ℂ⟦X⟧) (T : Module.End ℂ⟦X⟧ M.M), r ≠ 0 → r • T = 0 → T = 0 := by
    intro r T hr0 h
    refine LinearMap.ext fun v => ?_
    have h1 := LinearMap.congr_fun h v
    rw [LinearMap.smul_apply, LinearMap.zero_apply] at h1
    exact (smul_eq_zero.mp h1).resolve_left hr0
  have hhe : ∀ i j, M.H (hc i) * M.E j - M.E j * M.H (hc i) = D.cartan i j • M.E j := by
    intro i j
    rw [M.lie_H_E, hα, map_intCast, Int.cast_smul_eq_zsmul]
  have hhf : ∀ i j, M.H (hc i) * M.F j - M.F j * M.H (hc i) = -(D.cartan i j • M.F j) := by
    intro i j
    rw [M.lie_H_F, hα, map_intCast, Int.cast_smul_eq_zsmul]
  have hef' : ∀ i j, i ≠ j → M.E i * M.F j = M.F j * M.E i := by
    intro i j hij
    have h := M.lie_E_F i j
    rw [if_neg hij] at h
    exact sub_eq_zero.mp (tf _ _ (hr i) h)
  have hef : ∀ i, M.E i * M.F i - M.F i * M.E i =
      UhB.cartanEval ℂ (M.H (hc i)) (UhB.cartanSeries ℂ (D.d i • (C τ : ℂ⟦X⟧))) := by
    intro i
    have h := M.lie_E_F i i
    rw [if_pos rfl] at h
    have h2 := UhB.smul_cartanEval_cartanSeries (D.d i • (C τ : ℂ⟦X⟧)) (M.H (hc i))
    rw [(cartanEval_H_exp M D hc τ hB i).1, (cartanEval_H_exp M D hc τ hB i).2] at h2
    have hs : (X : ℂ⟦X⟧) * (D.d i • (C τ : ℂ⟦X⟧)) = C (B (α i) (α i) / 2) * X := by
      rw [hd, nsmul_eq_mul, map_mul, map_natCast]
      ring
    rw [hs, exp_subst_C_mul_X, exp_subst_neg_C_mul_X] at h2
    refine sub_eq_zero.mp (tf _ _ (hr i) ?_)
    rw [smul_sub, h, h2, sub_self]
  have hn : ∀ i j, i ≠ j → B (α i) (α i) ≠ 0 ∧
      (D.serreExp i j : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    intro i j hij
    have h3 : B (α i) (α i) = 2 * (τ * D.d i) := by
      rw [← hd]
      ring
    have h30 : B (α i) (α i) ≠ 0 := by
      rw [h3]
      exact mul_ne_zero two_ne_zero (hd0 i)
    refine ⟨h30, ?_⟩
    have h1 : pairing B (α i) (α j) = τ * D.d i * D.cartan i j := by
      rw [hB j (α i), hα j i]
      have h2 : ((D.d i : ℤ) : ℂ) * (D.cartan i j : ℂ) =
          ((D.d j : ℤ) : ℂ) * (D.cartan j i : ℂ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (D.symm i j)
      push_cast at h2
      linear_combination (-τ) * h2
    have h4 : (D.serreExp i j : ℂ) = 1 - D.cartan i j := by
      have hnn : 0 ≤ 1 - D.cartan i j := by
        have := D.cartan_nonpos i j hij
        omega
      have h5 : ((1 - D.cartan i j).toNat : ℤ) = 1 - D.cartan i j := Int.toNat_of_nonneg hnn
      have h6 := congrArg (Int.cast : ℤ → ℂ) h5
      push_cast at h6
      exact h6
    have hdi : (D.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.d_pos i).ne'
    rw [h4, h1, h3]
    field_simp
  have hse : ∀ i j, i ≠ j →
      qSerre ℂ⟦X⟧ (UhB.q ℂ (C τ) ^ D.d i) (D.serreExp i j) (M.E i) (M.E j) = 0 := by
    intro i j hij
    rw [hq]
    exact M.serre_E i j hij _ (hn i j hij).2
  have hsf : ∀ i j, i ≠ j →
      qSerre ℂ⟦X⟧ (UhB.q ℂ (C τ) ^ D.d i) (D.serreExp i j) (M.F i) (M.F j) = 0 := by
    intro i j hij
    rw [hq]
    exact M.serre_F i j hij _ (hn i j hij).2
  have hrel := UhB.preEval_eq_zero_of_relations (C := D) (t := (C τ : ℂ⟦X⟧)) M.E M.F
    (fun i => M.H (hc i)) (fun i j => H_mul_comm M (hc i) (hc j)) hhe hhf hef hef' hse hsf
  refine ⟨UhB.lift ℂ D (C τ) M.E M.F (fun i => M.H (hc i)) hrel, fun i => UhB.lift_E _ _ _ hrel i,
    fun i => UhB.lift_F _ _ _ hrel i, fun i => UhB.lift_H _ _ _ hrel i, fun i => ?_⟩
  rw [UhB.K_val, UhB.map_cartan, UhB.lift_H]
  exact (cartanEval_H_exp M D hc τ hB i).1

/-- The morphisms are the intertwiners of the quantum group. If the coroots `hc i` span `𝔥`, as
for a semisimple Lie algebra, and `ρ`, `σ` are actions of `QuantumGroup.UhB ℂ D (C τ)` on two
representations whose generators act by their operators, a linear map over `ℂ⟦X⟧` underlies a
morphism exactly when it commutes with the action of every element of the algebra. -/
theorem exists_hom_iff_intertwines {M N : HadicWeightRep Λ B α}
    (hspan : Submodule.span ℂ (Set.range hc) = ⊤)
    (ρ : UhB ℂ D (C τ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M)
    (σ : UhB ℂ D (C τ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N.M)
    (hρE : ∀ i, ρ (UhB.E ℂ D (C τ) i) = M.E i) (hρF : ∀ i, ρ (UhB.F ℂ D (C τ) i) = M.F i)
    (hρH : ∀ i, ρ (UhB.H ℂ D (C τ) i) = M.H (hc i))
    (hσE : ∀ i, σ (UhB.E ℂ D (C τ) i) = N.E i) (hσF : ∀ i, σ (UhB.F ℂ D (C τ) i) = N.F i)
    (hσH : ∀ i, σ (UhB.H ℂ D (C τ) i) = N.H (hc i))
    (f : M.M →ₗ[ℂ⟦X⟧] N.M) :
    (∃ g : M ⟶ N, g.hom = f) ↔ ∀ u, f ∘ₗ ρ u = σ u ∘ₗ f := by
  constructor
  · rintro ⟨g, rfl⟩ u
    let P : Module.End ℂ⟦X⟧ (M.M × N.M) :=
      LinearMap.inr ℂ⟦X⟧ M.M N.M ∘ₗ g.hom ∘ₗ LinearMap.fst ℂ⟦X⟧ M.M N.M
    have hP : P * P = 0 :=
      LinearMap.ext fun v => Prod.ext rfl (map_zero g.hom)
    let φ : UhB ℂ D (C τ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (M.M × N.M) :=
      (LinearMap.prodMapAlgHom ℂ⟦X⟧ M.M N.M).comp (ρ.prod σ)
    let w : (Module.End ℂ⟦X⟧ (M.M × N.M))ˣ :=
      { val := 1 + P
        inv := 1 - P
        val_inv := by
          rw [mul_sub, mul_one, add_mul, one_mul, hP, add_zero, add_sub_cancel_right]
        inv_val := by
          rw [sub_mul, one_mul, mul_add, mul_one, hP, add_zero, add_sub_cancel_right] }
    let ψ : UhB ℂ D (C τ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (M.M × N.M) :=
      (MulSemiringAction.toAlgHom ℂ⟦X⟧ (Module.End ℂ⟦X⟧ (M.M × N.M)) (ConjAct.toConjAct w)).comp φ
    have hψ : ∀ u, ψ u = φ u ↔ P * φ u = φ u * P := fun u => by
      change (w : Module.End ℂ⟦X⟧ (M.M × N.M)) * φ u * ((w⁻¹ : _ˣ) : Module.End _ _) = φ u ↔ _
      rw [Units.mul_inv_eq_iff_eq_mul]
      change (1 + P) * φ u = φ u * (1 + P) ↔ _
      rw [add_mul, one_mul, mul_add, mul_one]
      exact add_right_inj _
    have hcomm : ∀ u, P * φ u = φ u * P ↔ g.hom ∘ₗ ρ u = σ u ∘ₗ g.hom := fun u => by
      refine ⟨fun h => LinearMap.ext fun v => congrArg Prod.snd (LinearMap.congr_fun h (v, 0)),
        fun h => LinearMap.ext fun v => Prod.ext ?_ ?_⟩
      · exact (map_zero (ρ u)).symm
      · exact LinearMap.congr_fun h v.1
    have : IsHausdorff (Ideal.span {(X : ℂ⟦X⟧)}) (Module.End ℂ⟦X⟧ (M.M × N.M)) := by
      classical
      have := Hadic.isAdicComplete_of_linearEquiv (X : ℂ⟦X⟧)
        (LinearMap.toMatrix (Module.Free.chooseBasis ℂ⟦X⟧ (M.M × N.M))
          (Module.Free.chooseBasis ℂ⟦X⟧ (M.M × N.M))).symm
      infer_instance
    have e : ψ = φ := UhB.hom_ext
      (fun i => (hψ _).2 ((hcomm _).2 (by rw [hρE, hσE]; exact g.comm_E i)))
      (fun i => (hψ _).2 ((hcomm _).2 (by rw [hρF, hσF]; exact g.comm_F i)))
      (fun i => (hψ _).2 ((hcomm _).2 (by rw [hρH, hσH]; exact g.comm_H (hc i))))
    exact (hcomm u).1 ((hψ u).1 (AlgHom.congr_fun e u))
  · intro h
    refine ⟨⟨f, fun x => ?_, fun i => ?_, fun i => ?_⟩, rfl⟩
    · have hx : x ∈ Submodule.span ℂ (Set.range hc) := hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [← hρH, ← hσH]
        exact h _
      | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add y z _ _ hy hz =>
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hz]
      | smul c y _ hy =>
        rw [map_smulₛₗ, map_smulₛₗ, LinearMap.comp_smul, LinearMap.smul_comp, hy]
    · rw [← hρE, ← hσE]
      exact h _
    · rw [← hρF, ← hσF]
      exact h _

end Realization

/-- For the datum of `sl₂` every weight representation is a module over the algebra
`U_h(sl₂)` at `q = exp ħ`, the h-adic quantum group of the Cartan matrix `(2)`: its generators
`E`, `F`, `H` act by the operators `E`, `F`, `H 1`, and its element `K` by `K_α`. -/
theorem exists_algHom_uh_sl2 (M : HadicWeightRep sl2Lattice sl2Form sl2Root) :
    ∃ ρ : UhB ℂ (CartanDatum.rankOne 1 Nat.one_pos) (C 1) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M,
      ρ (UhB.E ℂ (CartanDatum.rankOne 1 Nat.one_pos) (C 1) ()) = M.E () ∧
        ρ (UhB.F ℂ (CartanDatum.rankOne 1 Nat.one_pos) (C 1) ()) = M.F () ∧
          ρ (UhB.H ℂ (CartanDatum.rankOne 1 Nat.one_pos) (C 1) ()) = M.H 1 ∧
            ρ (UhB.K ℂ (CartanDatum.rankOne 1 Nat.one_pos) (C 1) () :
              UhB ℂ (CartanDatum.rankOne 1 Nat.one_pos) (C 1)) = M.K (sl2Root ()) := by
  obtain ⟨ρ, hE, hF, hH, hK⟩ := exists_algHom_uh M (CartanDatum.rankOne 1 Nat.one_pos)
    (fun _ => (1 : ℂ)) 1 one_ne_zero
    (fun i j => by
      rw [sl2Root_apply]
      change (2 : ℂ) * 1 = ((2 : ℤ) : ℂ)
      norm_num)
    (fun i l => by
      rw [pairing_sl2Form, sl2Root_apply]
      change l 1 * (2 * 1) / 2 = 1 * ((1 : ℕ) : ℂ) * l 1
      push_cast
      ring)
  exact ⟨ρ, hE (), hF (), hH (), hK ()⟩

end UhModule

/-- The weight `x ↦ x` of `sl₂` occurs in some object: `F` lowers weights where `E` raises them,
so that `[E, F]` preserves them and can be `(K - K⁻¹) / (q - q⁻¹)`. -/
theorem exists_weightSpace_id_ne_bot :
    ∃ M : HadicWeightRep sl2Lattice sl2Form sl2Root,
      weightSpace M.H (LinearMap.id : Module.Dual ℂ ℂ) ≠ ⊥ :=
  ⟨sl2Fund, (weightSpace_sl2Fund_ne_bot_iff LinearMap.id).mpr (Or.inl rfl)⟩

/-! ### The weights, form and simple roots -/

section CartanForm

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥}

/-- For a symmetric form the symmetric pairing is the form. -/
theorem pairing_eq_form [IsCartanForm B α] (l m : Module.Dual ℂ 𝔥) : pairing B l m = B l m := by
  rw [pairing, (IsCartanForm.isSymm (B := B) (α := α)).eq m l]
  ring

/-- The Cartan numbers of the simple roots are the entries of a generalized Cartan matrix: `2` on
the diagonal, integers `≤ 0` off it. -/
theorem cartanNumber_root_spec [IsCartanForm B α] (i j : ι) :
    2 * B (α i) (α i) / B (α i) (α i) = 2 ∧
      (i ≠ j → ∃ a : ℤ, a ≤ 0 ∧ 2 * B (α i) (α j) / B (α i) (α i) = a) := by
  refine ⟨mul_div_cancel_right₀ 2 (IsCartanForm.root_self_ne_zero i), fun hij => ?_⟩
  obtain ⟨m, hm⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) i j hij
  exact ⟨-m, by omega, by rw [hm]; push_cast; ring⟩

/-- The zero entries of the Cartan matrix lie symmetrically, and the half square lengths
symmetrize it: `d_i a_ij = d_j a_ji`. -/
theorem cartanNumber_root_symm [IsCartanForm B α] (i j : ι) :
    (2 * B (α i) (α j) / B (α i) (α i) = 0 ↔ 2 * B (α j) (α i) / B (α j) (α j) = 0) ∧
      B (α i) (α i) / 2 * (2 * B (α i) (α j) / B (α i) (α i)) =
        B (α j) (α j) / 2 * (2 * B (α j) (α i) / B (α j) (α j)) := by
  have hi := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
  have hj := IsCartanForm.root_self_ne_zero (B := B) (α := α) j
  have hs : B (α j) (α i) = B (α i) (α j) :=
    (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
  rw [hs]
  refine ⟨by simp [hi, hj], ?_⟩
  field_simp

/-- Along a non-zero entry of the Cartan matrix the ratio of two square lengths is a positive
rational number: the matrix has positive symmetrizers. -/
theorem exists_pos_ratio_of_form_ne_zero [IsCartanForm B α] {i j : ι} (hij : i ≠ j)
    (h : B (α i) (α j) ≠ 0) :
    ∃ p r : ℕ, 0 < p ∧ 0 < r ∧ (p : ℂ) * B (α i) (α i) = r * B (α j) (α j) := by
  obtain ⟨m, hm⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) i j hij
  obtain ⟨n, hn⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) j i hij.symm
  have hs : B (α j) (α i) = B (α i) (α j) :=
    (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
  have h1 := (div_eq_iff (IsCartanForm.root_self_ne_zero (B := B) (α := α) i)).mp hm
  have h2 := (div_eq_iff (IsCartanForm.root_self_ne_zero (B := B) (α := α) j)).mp hn
  rw [hs] at h2
  refine ⟨m, n, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, by linear_combination h1 - h2⟩
  · rintro rfl
    exact h (by simpa using h1)
  · rintro rfl
    exact h (by simpa using h2)

/-- A Cartan datum realised in `𝔥` by coroots and linearly independent roots, with a
symmetric form of scale `τ ≠ 0` in which the coroots are those of the roots, gives such data. -/
theorem isCartanForm_of_cartanDatum (D : CartanDatum ι) (hc : ι → 𝔥) {τ : ℂ} (hτ : τ ≠ 0)
    (hs : B.IsSymm) (hli : LinearIndependent ℂ α)
    (hα : ∀ i j, α j (hc i) = D.cartan i j)
    (hB : ∀ i (l : Module.Dual ℂ 𝔥), B l (α i) = τ * D.d i * l (hc i)) :
    IsCartanForm B α := by
  have hii : ∀ i, B (α i) (α i) = 2 * (τ * D.d i) := fun i => by
    rw [hB, hα, D.cartan_diag]
    push_cast
    ring
  have hne : ∀ i, τ * (D.d i : ℂ) ≠ 0 := fun i =>
    mul_ne_zero hτ (Nat.cast_ne_zero.mpr (D.d_pos i).ne')
  refine ⟨hs, hli, fun i => by rw [hii]; exact mul_ne_zero two_ne_zero (hne i),
    fun i => ⟨hc i, fun l => by rw [← hs.eq, hB, hii]; ring⟩,
    fun i j hij => ⟨(-D.cartan i j).toNat, ?_⟩⟩
  have hn : (((-D.cartan i j).toNat : ℤ) : ℂ) = -(D.cartan i j : ℂ) := by
    rw [Int.toNat_of_nonneg (by have := D.cartan_nonpos i j hij; omega), Int.cast_neg]
  rw [Int.cast_natCast] at hn
  rw [hn, hii, ← hs.eq (α j), hB, hα, neg_neg, div_eq_iff (mul_ne_zero two_ne_zero (hne i))]
  ring

/-- The source's case: a symmetric form whose values on the simple roots are the entries
`d_i a_ij` of the symmetrized Cartan matrix gives such data, and its Cartan numbers are the
`a_ij`. -/
theorem isCartanForm_of_symmetrized [FiniteDimensional ℂ 𝔥] (D : CartanDatum ι) (hs : B.IsSymm)
    (hli : LinearIndependent ℂ α)
    (hB : ∀ i j, B (α i) (α j) = (D.d i : ℂ) * D.cartan i j) :
    IsCartanForm B α ∧ ∀ i j, 2 * B (α i) (α j) / B (α i) (α i) = D.cartan i j := by
  have hd : ∀ i, (D.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (D.d_pos i).ne'
  have hc : ∀ i j, 2 * B (α i) (α j) / B (α i) (α i) = D.cartan i j := fun i j => by
    rw [hB, hB, D.cartan_diag, div_eq_iff (mul_ne_zero (hd i) (by norm_num))]
    push_cast
    ring
  have hne : ∀ i, B (α i) (α i) ≠ 0 := fun i => by
    rw [hB, D.cartan_diag]
    exact mul_ne_zero (hd i) (by norm_num)
  refine ⟨⟨hs, hli, hne, fun i => exists_coroot_of_finiteDimensional B (hne i),
    fun i j hij => ⟨(-D.cartan i j).toNat, ?_⟩⟩, hc⟩
  · have hn : (((-D.cartan i j).toNat : ℤ) : ℂ) = -(D.cartan i j : ℂ) := by
      rw [Int.toNat_of_nonneg (by have := D.cartan_nonpos i j hij; omega), Int.cast_neg]
    rw [Int.cast_natCast] at hn
    rw [hc, hn, neg_neg]

/-- The data have a generalized Cartan matrix `a` with integer entries, `2` on the diagonal and
`≤ 0` off it, and the form on the simple roots is its symmetrization. -/
theorem exists_cartanMatrix [IsCartanForm B α] :
    ∃ a : ι → ι → ℤ, (∀ i, a i i = 2) ∧ (∀ i j, i ≠ j → a i j ≤ 0) ∧
      ∀ i j, B (α i) (α j) = B (α i) (α i) / 2 * a i j := by
  classical
  choose m hm using fun i j (h : i ≠ j) =>
    IsCartanForm.cartan_nonpos (B := B) (α := α) i j h
  refine ⟨fun i j => if h : i = j then 2 else -(m i j h : ℤ), fun i => by simp,
    fun i j h => by simp [h], fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    simp
  · have h1 := (div_eq_iff (IsCartanForm.root_self_ne_zero (B := B) (α := α) i)).mp
      (hm i j h)
    simp only [dif_neg h]
    push_cast
    linear_combination h1 / 2

/-- **The source's data are those with positive integers as half square lengths**: then the values
of the form on the simple roots are the entries `d_i a_ij` of a symmetrized Cartan matrix. -/
theorem isCartanForm_and_natCast_iff [FiniteDimensional ℂ 𝔥] :
    (IsCartanForm B α ∧ ∀ i, ∃ d : ℕ, B (α i) (α i) = 2 * d) ↔
      B.IsSymm ∧ LinearIndependent ℂ α ∧
        ∃ D : CartanDatum ι, ∀ i j, B (α i) (α j) = D.pairing i j := by
  constructor
  · rintro ⟨h, hd⟩
    choose d hd using hd
    obtain ⟨a, ha, ha', hB⟩ := exists_cartanMatrix (B := B) (α := α)
    have hB' : ∀ i j, B (α i) (α j) = d i * a i j := fun i j => by
      rw [hB, hd, mul_div_cancel_left₀ _ two_ne_zero]
    have hd0 : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero fun h0 =>
      h.root_self_ne_zero i (by rw [hd, h0, Nat.cast_zero, mul_zero])
    refine ⟨h.isSymm, h.linearIndependent, ⟨a, d, ha, ha', hd0, fun i j => ?_⟩, fun i j => ?_⟩
    · have h1 := h.isSymm.eq (α j) (α i)
      rw [hB', hB'] at h1
      exact_mod_cast h1.symm
    · rw [hB', CartanDatum.pairing]
      push_cast
      rfl
  · rintro ⟨hs, hli, D, hB⟩
    have hB' : ∀ i j, B (α i) (α j) = (D.d i : ℂ) * D.cartan i j := fun i j => by
      rw [hB, CartanDatum.pairing]
      push_cast
      rfl
    refine ⟨(isCartanForm_of_symmetrized D hs hli hB').1, fun i => ⟨D.d i, ?_⟩⟩
    rw [hB', D.cartan_diag, mul_comm]
    push_cast
    rfl

/-- Simple roots in the same connected component of the Dynkin diagram have square lengths with a
positive rational ratio. -/
theorem exists_pos_ratio_of_eqvGen [IsCartanForm B α] {i j : ι}
    (h : Relation.EqvGen (fun i j => B (α i) (α j) ≠ 0) i j) :
    ∃ p r : ℕ, 0 < p ∧ 0 < r ∧ (p : ℂ) * B (α i) (α i) = r * B (α j) (α j) := by
  induction h with
  | refl => exact ⟨1, 1, one_pos, one_pos, rfl⟩
  | rel i j h =>
    obtain rfl | hne := eq_or_ne i j
    · exact ⟨1, 1, one_pos, one_pos, rfl⟩
    · exact exists_pos_ratio_of_form_ne_zero hne h
  | symm i j _ ih =>
    obtain ⟨p, r, hp, hr, h1⟩ := ih
    exact ⟨r, p, hr, hp, h1.symm⟩
  | trans i j k _ _ ih ih' =>
    obtain ⟨p, r, hp, hr, h1⟩ := ih
    obtain ⟨p', r', hp', hr', h2⟩ := ih'
    refine ⟨p' * p, r * r', Nat.mul_pos hp' hp, Nat.mul_pos hr hr', ?_⟩
    push_cast
    linear_combination (p' : ℂ) * h1 + r * h2

/-- **All data are the source's up to a rescaling of the quantum parameter.**  For finitely many
simple roots there are a Cartan datum and for every simple root a non-zero number `c i`, the same
on each connected component of the Dynkin diagram, such that the values of the form on the simple
roots are `c i` times the entries of the symmetrized Cartan matrix. -/
theorem exists_form_eq_mul_pairing [Finite ι] [IsCartanForm B α] :
    ∃ (D : CartanDatum ι) (c : ι → ℂˣ), (∀ i j, B (α i) (α j) ≠ 0 → c i = c j) ∧
      ∀ i j, B (α i) (α j) = c i * D.pairing i j := by
  classical
  have := Fintype.ofFinite ι
  have hs : ∀ i j, B (α i) (α j) = B (α j) (α i) := fun i j =>
    (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
  have hne : ∀ i, B (α i) (α i) ≠ 0 := IsCartanForm.root_self_ne_zero (B := B) (α := α)
  let S : Setoid ι := Relation.EqvGen.setoid fun i j => B (α i) (α j) ≠ 0
  let o : ι → ι := fun i => (Quotient.mk S i).out
  choose p r hp hr hpr using fun i => exists_pos_ratio_of_eqvGen (B := B) (α := α)
    (S.symm (Quotient.mk_out (s := S) i))
  obtain ⟨a, ha, ha', hB⟩ := exists_cartanMatrix (B := B) (α := α)
  let P : ℕ := ∏ i, p i
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne')
  let d : ι → ℕ := fun i => r i * ∏ j ∈ Finset.univ.erase i, p j
  let c : ι → ℂˣ := fun i => Units.mk0 (B (α (o i)) (α (o i)) / (2 * P))
    (div_ne_zero (hne _) (mul_ne_zero two_ne_zero hP))
  have hc : ∀ i j, B (α i) (α j) ≠ 0 → c i = c j := fun i j h => by
    have h1 : o i = o j := congrArg Quotient.out (Quotient.sound (s := S) (.rel i j h))
    exact Units.ext (by simp only [c, h1])
  have hd : ∀ i, B (α i) (α i) / 2 = c i * d i := fun i => by
    have h1 : p i * ∏ j ∈ Finset.univ.erase i, p j = P :=
      Finset.mul_prod_erase _ p (Finset.mem_univ i)
    change _ = B (α (o i)) (α (o i)) / (2 * P) * ((r i * ∏ j ∈ Finset.univ.erase i, p j : ℕ) : ℂ)
    rw [div_mul_eq_mul_div, div_eq_div_iff two_ne_zero (mul_ne_zero two_ne_zero hP), ← h1]
    push_cast
    linear_combination 2 * (∏ j ∈ Finset.univ.erase i, (p j : ℂ)) * hpr i
  have hcB : ∀ i j, B (α i) (α j) = c i * (d i * a i j : ℤ) := fun i j => by
    rw [hB, hd, mul_assoc]
    push_cast
    rfl
  refine ⟨⟨a, d, ha, ha', fun i => Nat.mul_pos (hr i) (Finset.prod_pos fun j _ => hp j),
    fun i j => ?_⟩, c, hc, hcB⟩
  have h1 := hs i j
  by_cases h0 : B (α i) (α j) = 0
  · rw [h0, hcB] at h1
    rw [hcB] at h0
    have h2 := (mul_eq_zero.1 h0).resolve_left (c i).ne_zero
    have h3 := (mul_eq_zero.1 h1.symm).resolve_left (c j).ne_zero
    exact_mod_cast h2.trans h3.symm
  · rw [hcB, hcB, hc i j h0] at h1
    exact_mod_cast mul_left_cancel₀ (c j).ne_zero h1

/-- The vector of the axiom is determined by the root, and it is its coroot: the root takes the
value `2` on it, and the reflection `γ ↦ γ - γ h • α i` preserves the form. -/
theorem coroot_spec [IsCartanForm B α] (i : ι) {h : 𝔥}
    (hh : ∀ γ : Module.Dual ℂ 𝔥, B (α i) γ = B (α i) (α i) / 2 * γ h) :
    α i h = 2 ∧
      (∀ γ δ : Module.Dual ℂ 𝔥, B (γ - γ h • α i) (δ - δ h • α i) = B γ δ) ∧
      ∀ h' : 𝔥, (∀ γ : Module.Dual ℂ 𝔥, B (α i) γ = B (α i) (α i) / 2 * γ h') → h' = h := by
  have hne := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
  have hd : B (α i) (α i) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  have h2 : α i h = 2 := by
    refine mul_left_cancel₀ hd ?_
    rw [← hh, div_mul_cancel₀ _ two_ne_zero]
  refine ⟨h2, fun γ δ => ?_, fun h' hh' => ?_⟩
  · have hγ : B γ (α i) = B (α i) (α i) / 2 * γ h := by
      rw [(IsCartanForm.isSymm (B := B) (α := α)).eq, hh]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hγ,
      hh δ]
    ring
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun γ => ?_)
    rw [map_sub, sub_eq_zero]
    exact mul_left_cancel₀ hd ((hh' γ).symm.trans (hh γ))

/-- A nondegenerate such form whose values on the simple roots are
`d_i a_ij`, on a space of dimension `2 |I| - rank A`, is an invariant form of a realization of
`A` with these simple roots. -/
theorem exists_realization [Fintype ι] [FiniteDimensional ℂ 𝔥] [IsCartanForm B α]
    (D : CartanDatum ι) (hB : ∀ i j, B (α i) (α j) = (D.d i : ℂ) * D.cartan i j)
    (hnd : B.Nondegenerate)
    (hdim : Module.finrank ℂ 𝔥 + (D.cartan.map (Int.cast : ℤ → ℂ)).rank = 2 * Fintype.card ι) :
    ∃ Rz : Realization D 𝔥, ∃ Bf : Rz.InvariantForm, Rz.root = α ∧ Bf.form = B := by
  choose hc hhc using fun i => IsCartanForm.exists_coroot (B := B) (α := α) i
  have hd : ∀ i, (D.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (D.d_pos i).ne'
  have hroot : ∀ i (γ : Module.Dual ℂ 𝔥), B (α i) γ = (D.d i : ℂ) * γ (hc i) := fun i γ => by
    rw [hhc i, hB i i, D.cartan_diag]
    push_cast
    ring
  have hval : ∀ i j, α j (hc i) = (D.cartan i j : ℂ) := fun i j =>
    mul_left_cancel₀ (hd i) (by rw [← hroot, hB])
  have hli : LinearIndependent ℂ hc := by
    refine Fintype.linearIndependent_iff.mpr fun c hsum i => ?_
    have hz : ∑ j, (c j / D.d j) • α j = 0 := hnd.1 _ fun γ => by
      calc B (∑ j, (c j / D.d j) • α j) γ = ∑ j, c j * γ (hc j) := by
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              hroot]
            exact Finset.sum_congr rfl fun j _ => by field_simp [hd j]
        _ = γ (∑ j, c j • hc j) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = 0 := by rw [hsum, map_zero]
    have := Fintype.linearIndependent_iff.mp
      (IsCartanForm.linearIndependent (B := B) (α := α)) _ hz i
    exact (div_eq_zero_iff.mp this).resolve_right (hd i)
  refine ⟨⟨α, hc, IsCartanForm.linearIndependent (B := B), hli, hval, ?_⟩,
    ⟨B, hroot, fun i => (coroot_spec i (hhc i)).2.1,
      IsCartanForm.isSymm (α := α), hnd⟩, rfl, rfl⟩
  rw [← Module.finrank_eq_rank, ← Nat.cast_add, hdim]

/-- Conversely the weight lattice, an invariant form and the simple roots of a realization give
such data, with Cartan numbers `a_ij` and with the simple coroots as the vectors of the axiom. -/
theorem isCartanForm_of_realization [Fintype ι] {D : CartanDatum ι} (Rz : Realization D 𝔥)
    (Bf : Rz.InvariantForm) :
    IsCartanForm Bf.form Rz.root ∧
      ∀ i j, 2 * Bf.form (Rz.root i) (Rz.root j) / Bf.form (Rz.root i) (Rz.root i) =
        D.cartan i j := by
  have hd : ∀ i, (D.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (D.d_pos i).ne'
  have hB : ∀ i j, Bf.form (Rz.root i) (Rz.root j) = (D.d i : ℂ) * D.cartan i j := fun i j => by
    rw [Bf.form_root, Rz.root_coroot]
  have hc : ∀ i j, 2 * Bf.form (Rz.root i) (Rz.root j) / Bf.form (Rz.root i) (Rz.root i) =
      D.cartan i j := fun i j => by
    rw [hB, hB, D.cartan_diag, div_eq_iff (mul_ne_zero (hd i) (by norm_num))]
    push_cast
    ring
  refine ⟨⟨Bf.isSymm, Rz.linearIndependent_root, fun i => ?_, fun i => ⟨Rz.coroot i, fun γ => ?_⟩,
    fun i j hij => ⟨(-D.cartan i j).toNat, ?_⟩⟩, hc⟩
  · rw [hB, D.cartan_diag]
    exact mul_ne_zero (hd i) (by norm_num)
  · rw [Bf.form_root, hB, D.cartan_diag]
    push_cast
    ring
  · have hn : (((-D.cartan i j).toNat : ℤ) : ℂ) = -(D.cartan i j : ℂ) := by
      rw [Int.toNat_of_nonneg (by have := D.cartan_nonpos i j hij; omega), Int.cast_neg]
    rw [Int.cast_natCast] at hn
    rw [hc, hn, neg_neg]

variable [DecidableEq ι] [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The linear coefficient of `∑_{m < k} (q ^ (c - 2 m d) - q ^ (-(c - 2 m d)))` is
`2 k (c - (k - 1) d)`. -/
theorem coeff_one_sum_hadicPow_sub_mul (c d : ℂ) (k : ℕ) :
    coeff 1 (∑ m ∈ Finset.range k,
      ((hadicPow (c - 2 * m * d) : ℂ⟦X⟧) - (hadicPow (-(c - 2 * m * d)) : ℂ⟦X⟧))) =
      2 * k * (c - (k - 1) * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, map_add, ih, map_sub, coeff_hadicPow, coeff_hadicPow]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_add]
    ring

/-- A nonzero vector killed by `E i` of an object has a weight whose value on the simple coroot,
`2 (l, α i) / (α i, α i)`, is a natural number. -/
theorem exists_nat_two_mul_form_of_E_apply_eq_zero (M : HadicWeightRep Λ B α) (i : ι)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) (hv0 : v ≠ 0)
    (hE : M.E i v = 0) : ∃ n : ℕ, 2 * B l (α i) = n * B (α i) (α i) := by
  set d := B (α i) (α i) / 2 with hd
  have hsymm : ∀ m n : Module.Dual ℂ 𝔥, B m n = B n m :=
    (IsCartanForm.isSymm (B := B) (α := α)).eq
  have hF : ∀ k : ℕ, (M.F i ^ k) v ∈ weightSpace M.H (l - k • α i) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
      exact F_apply_mem_weightSpace M i ih
  have hp : ∀ k : ℕ, pairing B (l - k • α i) (α i) = B l (α i) - 2 * k * d := by
    intro k
    rw [pairing_eq_form (α := α), map_sub, LinearMap.sub_apply, map_nsmul,
      LinearMap.smul_apply, nsmul_eq_mul, hd]
    ring
  have hpn : ∀ k : ℕ, pairing B (l - k • α i) (-α i) = -(B l (α i) - 2 * k * d) := by
    intro k
    rw [pairing_eq_form (α := α), map_neg, ← pairing_eq_form (α := α), hp]
  have key : ∀ k : ℕ, ((hadicPow d : ℂ⟦X⟧) - (hadicPow (-d) : ℂ⟦X⟧)) •
      M.E i ((M.F i ^ (k + 1)) v) =
      (∑ m ∈ Finset.range (k + 1), ((hadicPow (B l (α i) - 2 * m * d) : ℂ⟦X⟧) -
        (hadicPow (-(B l (α i) - 2 * m * d)) : ℂ⟦X⟧))) • (M.F i ^ k) v := by
    intro k
    induction k with
    | zero =>
      have h := E_F_apply_of_E_apply_eq_zero M i hv hE
      rw [← hd, pairing_eq_form (α := α)] at h
      simpa using h
    | succ k ih =>
      have h := congrArg (fun f => f ((M.F i ^ (k + 1)) v)) (M.lie_E_F i i)
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, if_true] at h
      rw [M.K_apply _ _ _ (hF (k + 1)), M.K_apply _ _ _ (hF (k + 1)), ← hd, hp, hpn] at h
      have h2 : M.F i ((M.F i ^ k) v) = (M.F i ^ (k + 1)) v := by
        rw [pow_succ' (M.F i) k, Module.End.mul_apply]
      have e1 : ((hadicPow d : ℂ⟦X⟧) - (hadicPow (-d) : ℂ⟦X⟧)) •
          M.E i (M.F i ((M.F i ^ (k + 1)) v)) =
          ((hadicPow d : ℂ⟦X⟧) - (hadicPow (-d) : ℂ⟦X⟧)) •
            (M.E i (M.F i ((M.F i ^ (k + 1)) v)) - M.F i (M.E i ((M.F i ^ (k + 1)) v))) +
          M.F i (((hadicPow d : ℂ⟦X⟧) - (hadicPow (-d) : ℂ⟦X⟧)) •
            M.E i ((M.F i ^ (k + 1)) v)) := by
        rw [map_smul, smul_sub]
        abel
      rw [pow_succ' (M.F i) (k + 1), Module.End.mul_apply, e1, h, ih, map_smul, h2,
        Finset.sum_range_succ _ (k + 1), add_smul, sub_smul]
      abel
  have hα : α i ≠ 0 := (IsCartanForm.linearIndependent (B := B) (α := α)).ne_zero i
  obtain ⟨N, hN⟩ := exists_F_pow_eq_zero M i hα
  have hex : ∃ k : ℕ, (M.F i ^ k) v = 0 := ⟨N, by rw [hN, LinearMap.zero_apply]⟩
  classical
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have h1 := Nat.find_spec hex
    rw [h0, pow_zero] at h1
    exact hv0 h1
  have hj1 : (M.F i ^ (j + 1)) v = 0 := hj ▸ Nat.find_spec hex
  have hj0 : (M.F i ^ j) v ≠ 0 := Nat.find_min hex (by omega)
  have h3 := key j
  rw [hj1, map_zero, smul_zero] at h3
  have h4 := congrArg (coeff 1) ((smul_eq_zero.mp h3.symm).resolve_right hj0)
  rw [coeff_one_sum_hadicPow_sub_mul, map_zero] at h4
  have hj2 : (2 : ℂ) * (j + 1 : ℕ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
  have h5 := (mul_eq_zero.mp h4).resolve_left hj2
  refine ⟨j, ?_⟩
  rw [hd] at h5
  push_cast at h5
  linear_combination 2 * h5

/-- Integrality on the coroots follows from finite rank: every weight `l` of an object has an
integer value `2 (l, α i) / (α i, α i)` on each simple coroot, whatever the group `Λ`. -/
theorem exists_int_two_mul_form_of_weight (M : HadicWeightRep Λ B α) (i : ι)
    {l : Module.Dual ℂ 𝔥} (hl : weightSpace M.H l ≠ ⊥) :
    ∃ z : ℤ, 2 * B l (α i) = z * B (α i) (α i) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
  have hEk : ∀ k : ℕ, (M.E i ^ k) v ∈ weightSpace M.H (l + k • α i) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
      exact E_apply_mem_weightSpace M i ih
  have hα : α i ≠ 0 := (IsCartanForm.linearIndependent (B := B) (α := α)).ne_zero i
  obtain ⟨N, hN⟩ := exists_E_pow_eq_zero M i hα
  have hex : ∃ k : ℕ, (M.E i ^ k) v = 0 := ⟨N, by rw [hN, LinearMap.zero_apply]⟩
  classical
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have h1 := Nat.find_spec hex
    rw [h0, pow_zero] at h1
    exact hv0 h1
  have hj1 : (M.E i ^ (j + 1)) v = 0 := hj ▸ Nat.find_spec hex
  have hj0 : (M.E i ^ j) v ≠ 0 := Nat.find_min hex (by omega)
  rw [pow_succ', Module.End.mul_apply] at hj1
  obtain ⟨n, hn⟩ := exists_nat_two_mul_form_of_E_apply_eq_zero M i (hEk j) hj0 hj1
  refine ⟨(n : ℤ) - 2 * j, ?_⟩
  rw [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at hn
  push_cast
  linear_combination hn

/-- Hence a weight of an object is an integer on every coroot: whatever `Λ` allows, it lies in
the weight lattice. -/
theorem exists_int_apply_coroot_of_weight (M : HadicWeightRep Λ B α) (i : ι) {h : 𝔥}
    (hh : ∀ γ : Module.Dual ℂ 𝔥, B (α i) γ = B (α i) (α i) / 2 * γ h)
    {l : Module.Dual ℂ 𝔥} (hl : weightSpace M.H l ≠ ⊥) : ∃ z : ℤ, l h = z := by
  obtain ⟨z, hz⟩ := exists_int_two_mul_form_of_weight M i hl
  refine ⟨z, mul_left_cancel₀ (IsCartanForm.root_self_ne_zero (B := B) (α := α) i) ?_⟩
  rw [(IsCartanForm.isSymm (B := B) (α := α)).eq l, hh l] at hz
  linear_combination hz

/-- **Multiplying the form by a non-zero number is rescaling `ħ`.**  The form `c B` has the Cartan
matrix of `B`, and its weight representations are those for `B` with `ħ` replaced by `c ħ`, on
which the elements of `𝔥` and the generators act by the same maps. -/
theorem exists_isEquivalence_smul (c : ℂˣ) :
    ∃ (_ : IsCartanForm ((c : ℂ) • B) α)
      (Φ : HadicWeightRep Λ B α ⥤ HadicWeightRep Λ ((c : ℂ) • B) α)
      (e : ∀ M : HadicWeightRep Λ B α, M.M →ₛₗ[rescale (c : ℂ)] (Φ.obj M).M),
      Φ.IsEquivalence ∧ ∀ M, Function.Bijective (e M) ∧
        (∀ x v, e M (M.H x v) = (Φ.obj M).H x (e M v)) ∧
        (∀ i v, e M (M.E i v) = (Φ.obj M).E i (e M v)) ∧
        ∀ i v, e M (M.F i v) = (Φ.obj M).F i (e M v) := by
  have := isCartanForm_smul (B := B) (α := α) c.ne_zero
  exact ⟨this, rescaleFunctor c fun _ _ => rfl, fun M => toRescaled c M.M,
    isEquivalence_rescaleFunctor c fun _ _ => rfl, fun M => ⟨⟨fun _ _ h => h, fun v => ⟨v, rfl⟩⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

end CartanForm

/-- The form of `sl₂` may be scaled by any complex number other than zero. -/
theorem isCartanForm_smul_sl2 {c : ℂ} (hc : c ≠ 0) :
    IsCartanForm (c • sl2Form) sl2Root := by
  refine ⟨⟨fun l m => ?_⟩, IsCartanForm.linearIndependent (B := sl2Form), fun i => ?_,
    fun i => exists_coroot_of_finiteDimensional _ (by simp [sl2Form_apply, sl2Root_apply, hc]),
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  · simp [sl2Form_apply, mul_comm]
  · simp [sl2Form_apply, sl2Root_apply, hc]

/-- A torus, with no simple roots and any symmetric form, gives such data. -/
theorem isCartanForm_torus {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    (hB : B.IsSymm) : IsCartanForm B fun i : Empty => i.elim :=
  ⟨hB, linearIndependent_empty_type, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

/-- In infinite dimension a root of non-zero square length need not have a coroot: on the space
of sequences with finitely many non-zero terms a functional on the dual takes the value `1` on
every coordinate, and no vector does. -/
theorem not_isCartanForm_no_coroot :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (ℕ →₀ ℂ)), B.IsSymm ∧
      B (Finsupp.lapply 0) (Finsupp.lapply 0) ≠ 0 ∧
      ¬ IsCartanForm B
        fun _ : Unit => (Finsupp.lapply 0 : Module.Dual ℂ (ℕ →₀ ℂ)) := by
  classical
  have hli : LinearIndependent ℂ
      (fun n => Finsupp.lapply n : ℕ → Module.Dual ℂ (ℕ →₀ ℂ)) := by
    refine linearIndependent_iff'.mpr fun s g hg n hn => ?_
    simpa [Finsupp.single_apply, hn] using LinearMap.congr_fun hg (Finsupp.single n 1)
  obtain ⟨φ, hφ⟩ :=
    ((Finsupp.linearCombination ℂ fun _ : ℕ => (1 : ℂ)).comp hli.repr).exists_extend
  have h1 : ∀ n, φ (Finsupp.lapply n) = 1 := fun n => by
    have := LinearMap.congr_fun hφ ⟨Finsupp.lapply n, Submodule.subset_span ⟨n, rfl⟩⟩
    simpa [LinearMap.comp_apply, hli.repr_eq_single n] using this
  refine ⟨(LinearMap.mul ℂ ℂ).compl₁₂ φ φ, ⟨fun l m => by simp [mul_comm]⟩, by simp [h1],
    fun hf => ?_⟩
  obtain ⟨h, hh⟩ := hf.exists_coroot ()
  obtain ⟨n, hn⟩ := h.support.exists_notMem
  simpa [h1, Finsupp.notMem_support_iff.mp hn] using hh (Finsupp.lapply n)

/-- The form zero gives no data: the square length of the root vanishes. -/
theorem not_isCartanForm_form_zero : ¬ IsCartanForm 0 sl2Root :=
  fun h => h.root_self_ne_zero () rfl

/-- The root `α` and its negative have the Cartan numbers `-2`, but they are dependent. -/
theorem not_isCartanForm_dependent :
    ¬ IsCartanForm sl2Form (![sl2Root (), -sl2Root ()]) := by
  intro h
  have h1 := Fintype.linearIndependent_iff.mp h.linearIndependent ![1, 1] (by simp) 0
  simp at h1

/-- The coordinate forms of `ℂ²`. -/
def planeCoord (i : Fin 2) : Module.Dual ℂ (Fin 2 → ℂ) :=
  LinearMap.proj i

/-- The standard form on the dual of `ℂ²`. -/
def planeForm : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 2 → ℂ)) :=
  ∑ k : Fin 2, (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (Pi.single k 1))
    (LinearMap.applyₗ (Pi.single k 1))

theorem planeForm_apply (l m : Module.Dual ℂ (Fin 2 → ℂ)) :
    planeForm l m = l (Pi.single 0 1) * m (Pi.single 0 1) +
      l (Pi.single 1 1) * m (Pi.single 1 1) := by
  simp [planeForm, Fin.sum_univ_two]

/-- Two roots at an acute angle, with the Cartan number `2`, give no data. -/
theorem not_isCartanForm_cartan_pos :
    ¬ IsCartanForm planeForm
      ![planeCoord 0, planeCoord 0 + planeCoord 1] := by
  intro h
  obtain ⟨m, hm⟩ := h.cartan_nonpos 0 1 (by decide)
  simp [planeForm_apply, planeCoord] at hm
  have h1 : ((m + 2 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
    push_cast
    linear_combination hm
  have h2 := Nat.cast_injective h1
  omega

/-- Two roots with the Cartan number `-1/2`, which is not an integer, give no data. -/
theorem not_isCartanForm_cartan_nonintegral :
    ¬ IsCartanForm planeForm
      ![(2 : ℂ) • planeCoord 0, (-(1 / 2) : ℂ) • planeCoord 0 + planeCoord 1] := by
  intro h
  obtain ⟨m, hm⟩ := h.cartan_nonpos 0 1 (by decide)
  simp [planeForm_apply, planeCoord] at hm
  have h1 : ((2 * m : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    push_cast
    linear_combination 2 * hm
  have h2 := Nat.cast_injective h1
  omega

/-- The bilinear form on the dual of `ℂ²` with `(l, m) = l e₀ m e₀ + l e₀ m e₁`, which is not
symmetric. -/
def planeSkewForm : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 2 → ℂ)) :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (Pi.single 0 1))
    (LinearMap.applyₗ (Pi.single 0 1) + LinearMap.applyₗ (Pi.single 1 1))

/-- A form that is not symmetric gives no data, even for one root of non-zero length. -/
theorem not_isCartanForm_not_isSymm :
    ¬ IsCartanForm planeSkewForm
      (fun _ : Unit => planeCoord 0) := by
  intro h
  have h1 := h.isSymm.eq (planeCoord 0) (planeCoord 1)
  simp [planeSkewForm, planeCoord] at h1

/-- The empty family of simple roots on the line, the root datum of a torus. -/
def torusNoRoot : Empty → Module.Dual ℂ ℂ := fun i => i.elim

/-- For the torus `ℂ` with no weight but `0` every object is trivial: the weight spaces span and
their weights lie in `Λ`, so `H x` vanishes. -/
theorem H_eq_zero_of_torus_bot [IsCartanForm 0 torusNoRoot]
    [Fact (∀ i, torusNoRoot i ∈ (⊥ : AddSubgroup (Module.Dual ℂ ℂ)))]
    (M : HadicWeightRep (⊥ : AddSubgroup (Module.Dual ℂ ℂ)) 0 torusNoRoot) : M.H 1 = 0 := by
  refine linearMap_ext_weightSpace M fun l v hv => ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hl : l = 0 := AddSubgroup.mem_bot.mp (weight_mem_of_ne_zero M hv hv0)
    simp [mem_weightSpace_iff.mp hv 1, hl]

/-- On a vector `v` of weight `x ↦ x` killed by `E`, of any object of the datum of `sl₂`, `E F v`
is `v` itself: the commutator of `E` and `F` is `(K - K⁻¹) / (q - q⁻¹)`, which is `1` there. -/
theorem sl2_E_F_apply_eq_self (M : HadicWeightRep sl2Lattice sl2Form sl2Root) (v : M.M)
    (hv : v ∈ weightSpace M.H (LinearMap.id : Module.Dual ℂ ℂ)) (hE : M.E () v = 0) :
    M.E () (M.F () v) = v := by
  have h := E_F_apply_of_E_apply_eq_zero M () hv hE
  have hB : sl2Form (sl2Root ()) (sl2Root ()) / 2 = 1 := by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num
  have hp : pairing sl2Form (LinearMap.id : Module.Dual ℂ ℂ) (sl2Root ()) = 1 := by
    rw [pairing_sl2Form, sl2Root_apply]
    simp
  rw [hB, hp, ← sub_eq_zero, ← smul_sub] at h
  refine sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left fun hq => ?_)
  have h1 := hadicPow_coe_injective (sub_eq_zero.mp hq)
  norm_num at h1

/-- On the vector representation of the quantum group of `GL₃` the operators of the two simple
roots do not commute, as their roots are not orthogonal: `E_0 E_1 ≠ E_1 E_0`. -/
theorem gl3Vector_E_zero_mul_E_one_ne :
    gl3Vector.E 0 * gl3Vector.E 1 ≠ gl3Vector.E 1 * gl3Vector.E 0 := by
  intro h
  have h1 : gl3E 0 (gl3E 1 ![0, 0, 1]) = gl3E 1 (gl3E 0 ![0, 0, 1]) :=
    LinearMap.congr_fun h ![0, 0, 1]
  rw [gl3E_apply, gl3E_apply, gl3E_apply, gl3E_apply] at h1
  simp at h1

/-- Some representation of the quantum group of `GL₃` has non-commuting `E_0`, `E_1`, so the
exponent of their quantum Serre relation is not `1`. -/
theorem exists_gl3_E_mul_E_ne :
    ∃ M : HadicWeightRep gl3Lattice gl3Form gl3Root, M.E 0 * M.E 1 ≠ M.E 1 * M.E 0 :=
  ⟨gl3Vector, gl3Vector_E_zero_mul_E_one_ne⟩

/-- For type `B₂` the exponent of the Serre relation of the short root `α_0` and `α_1` is `3`,
not `2`: an object has `E_0² = 0` and `E_0 E_1 E_0 ≠ 0`. -/
theorem exists_b2_E_mul_E_mul_E_ne :
    ∃ M : HadicWeightRep ⊤ b2Form b2Root, M.E 0 * M.E 0 = 0 ∧ M.E 0 * M.E 1 * M.E 0 ≠ 0 :=
  ⟨b2Spin, b2Spin_E_zero_mul_self, b2Spin_E_zero_one_zero_ne⟩

/-- The middle coefficient of the Serre relation of two roots as in `sl₃` is `q + q⁻¹`: on some
vector of an object it links two terms that are not zero, for the `E`s. -/
theorem exists_gl3_E_serre_coefficient :
    ∃ (M : HadicWeightRep gl3Lattice gl3Form gl3Root) (v : M.M), M.E 0 v = 0 ∧
      M.E 0 (M.E 1 (M.E 1 v)) = ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        M.E 1 (M.E 0 (M.E 1 v)) ∧
      M.E 1 (M.E 0 (M.E 1 v)) ≠ 0 :=
  exists_gl3_E_serre_ne_zero

/-- The same for the `F`s. -/
theorem exists_gl3_F_serre_coefficient :
    ∃ (M : HadicWeightRep gl3Lattice gl3Form gl3Root) (v : M.M), M.F 1 v = 0 ∧
      M.F 1 (M.F 0 (M.F 0 v)) = ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        M.F 0 (M.F 1 (M.F 0 v)) ∧
      M.F 0 (M.F 1 (M.F 0 v)) ≠ 0 :=
  exists_gl3_F_serre_ne_zero

/-! ### The parameters of the Serre relations in type `B₂` -/

section TypeB2

open TensorProduct

/-- The tensor product of two basis vectors of the spin representation of type `B₂`. -/
def b2Pair (a b : Fin 4) : (Fin 4 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 4 → ℂ⟦X⟧) :=
  Pi.single a 1 ⊗ₜ Pi.single b 1

/-- The operator of the spin representation for the linear form `μ`. -/
def b2K (μ : Module.Dual ℂ (Fin 2 → ℂ)) : Module.End ℂ⟦X⟧ (Fin 4 → ℂ⟦X⟧) :=
  diagEnd fun s => (hadicPow (pairing b2Form (b2Weight s) μ) : ℂ⟦X⟧)

theorem b2K_single (μ : Module.Dual ℂ (Fin 2 → ℂ)) (a : Fin 4) :
    b2K μ (Pi.single a 1) = (hadicPow (b2Form (b2Weight a) μ) : ℂ⟦X⟧) • Pi.single a 1 := by
  ext b
  by_cases h : b = a
  · subst h
    simp [b2K, diagEnd_apply, pairing_b2Form]
  · simp [b2K, diagEnd_apply, h]

/-- The raising operators of the square of the spin representation. -/
def b2SquareE (i : Fin 2) : Module.End ℂ⟦X⟧ ((Fin 4 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 4 → ℂ⟦X⟧)) :=
  TensorProduct.map (b2E i) (b2K (b2Root i)) + TensorProduct.map 1 (b2E i)

/-- The lowering operators of the square of the spin representation. -/
def b2SquareF (i : Fin 2) : Module.End ℂ⟦X⟧ ((Fin 4 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 4 → ℂ⟦X⟧)) :=
  TensorProduct.map (b2F i) 1 + TensorProduct.map (b2K (-b2Root i)) (b2F i)

theorem b2Form_b2Weight_b2Root (s : Fin 4) (i : Fin 2) :
    b2Form (b2Weight s) (b2Root i) = ![![2⁻¹, -2⁻¹, 2⁻¹, -2⁻¹], ![0, 1, -1, 0]] i s := by
  fin_cases i <;> fin_cases s <;> simp [b2Form_apply, b2Weight_apply, b2Root_apply] <;> norm_num

theorem b2SquareE_pair (i : Fin 2) (a b : Fin 4) :
    b2SquareE i (b2Pair a b) =
      (hadicPow (b2Form (b2Weight b) (b2Root i)) : ℂ⟦X⟧) •
          ![![0, b2Pair 0 b, 0, b2Pair 2 b], ![0, 0, b2Pair 1 b, 0]] i a +
        ![![0, b2Pair a 0, 0, b2Pair a 2], ![0, 0, b2Pair a 1, 0]] i b := by
  have h (a : Fin 4) : b2E i (Pi.single a 1) =
      ![![0, Pi.single 0 1, 0, Pi.single 2 1], ![0, 0, Pi.single 1 1, 0]] i a := by
    rw [b2E_apply]
    fin_cases i <;> fin_cases a <;> ext b <;> fin_cases b <;> simp
  show (b2E i (Pi.single a 1)) ⊗ₜ[ℂ⟦X⟧] (b2K (b2Root i) (Pi.single b 1)) +
    (Pi.single a 1 : Fin 4 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (b2E i (Pi.single b 1)) = _
  rw [h, h, b2K_single, TensorProduct.tmul_smul]
  congr 1
  · fin_cases i <;> fin_cases a <;> simp [b2Pair]
  · fin_cases i <;> fin_cases b <;> simp [b2Pair]

theorem b2SquareF_pair (i : Fin 2) (a b : Fin 4) :
    b2SquareF i (b2Pair a b) =
      ![![b2Pair 1 b, 0, b2Pair 3 b, 0], ![0, b2Pair 2 b, 0, 0]] i a +
        (hadicPow (-b2Form (b2Weight a) (b2Root i)) : ℂ⟦X⟧) •
          ![![b2Pair a 1, 0, b2Pair a 3, 0], ![0, b2Pair a 2, 0, 0]] i b := by
  have h (a : Fin 4) : b2F i (Pi.single a 1) =
      ![![Pi.single 1 1, 0, Pi.single 3 1, 0], ![0, Pi.single 2 1, 0, 0]] i a := by
    rw [b2F_apply]
    fin_cases i <;> fin_cases a <;> ext b <;> fin_cases b <;> simp
  show (b2F i (Pi.single a 1)) ⊗ₜ[ℂ⟦X⟧] (Pi.single b 1 : Fin 4 → ℂ⟦X⟧) +
    (b2K (-b2Root i) (Pi.single a 1)) ⊗ₜ[ℂ⟦X⟧] (b2F i (Pi.single b 1)) = _
  rw [h, h, b2K_single, ← TensorProduct.smul_tmul', map_neg]
  congr 1
  · fin_cases i <;> fin_cases a <;> simp [b2Pair]
  · fin_cases i <;> fin_cases b <;> simp [b2Pair]

theorem b2Pair_add_smul_ne_zero (c : ℂ⟦X⟧) {a b a' b' : Fin 4} (h : (a, b) ≠ (a', b')) :
    c • b2Pair a b + b2Pair a' b' ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => ((Pi.basisFun ℂ⟦X⟧ (Fin 4)).tensorProduct
    (Pi.basisFun ℂ⟦X⟧ (Fin 4))).repr x (a', b')) h0
  simp only [b2Pair, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, smul_eq_mul,
    Pi.single_eq_same, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rcases not_and_or.mp (mt Prod.ext_iff.mpr h) with hne | hne <;>
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at h1

theorem hadicPow_neg_half : (hadicPow (-2⁻¹) : ℂ⟦X⟧) = hadicPow (-1) * hadicPow 2⁻¹ := by
  rw [← Units.val_mul, ← hadicPow_add]
  norm_num

/-- For type `B₂` the middle coefficient of the Serre relation of the long root `α_1` and the short
root `α_0` is `q_1 + q_1⁻¹` with `q_1 = q`, not `q_0 + q_0⁻¹` with `q_0 = q ^ (1/2)`: on some vector
of an object it links two terms that are not zero, for the `E`s. -/
theorem exists_b2_E_serre_coefficient :
    ∃ (M : HadicWeightRep ⊤ b2Form b2Root) (v : M.M), M.E 0 v = 0 ∧
      M.E 0 (M.E 1 (M.E 1 v)) = ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        M.E 1 (M.E 0 (M.E 1 v)) ∧
      M.E 1 (M.E 0 (M.E 1 v)) ≠ 0 := by
  have h0 : b2SquareE 1 (b2SquareE 0 (b2SquareE 1 (b2Pair 2 2))) =
      (hadicPow (-2⁻¹) : ℂ⟦X⟧) • b2Pair 0 1 + b2Pair 1 0 := by
    simp [b2SquareE_pair, b2Form_b2Weight_b2Root, hadicPow_zero, hadicPow_neg_half, mul_smul]
  have h1 : b2SquareE 0 (b2Pair 2 2) = 0 := by simp [b2SquareE_pair]
  have h2 : b2SquareE 0 (b2SquareE 1 (b2SquareE 1 (b2Pair 2 2))) =
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        b2SquareE 1 (b2SquareE 0 (b2SquareE 1 (b2Pair 2 2))) := by
    rw [h0]
    simp [b2SquareE_pair, b2Form_b2Weight_b2Root, add_smul]
    abel
  exact ⟨tensorObj b2Spin b2Spin, b2Pair 2 2, h1, h2,
    fun h => b2Pair_add_smul_ne_zero _ (by decide) (h0.symm.trans h)⟩

/-- The same for the `F`s. -/
theorem exists_b2_F_serre_coefficient :
    ∃ (M : HadicWeightRep ⊤ b2Form b2Root) (v : M.M), M.F 0 v = 0 ∧
      M.F 0 (M.F 1 (M.F 1 v)) = ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        M.F 1 (M.F 0 (M.F 1 v)) ∧
      M.F 1 (M.F 0 (M.F 1 v)) ≠ 0 := by
  have h0 : b2SquareF 1 (b2SquareF 0 (b2SquareF 1 (b2Pair 1 1))) =
      (hadicPow (-2⁻¹) : ℂ⟦X⟧) • b2Pair 2 3 + b2Pair 3 2 := by
    simp [b2SquareF_pair, b2Form_b2Weight_b2Root, hadicPow_zero, hadicPow_neg_half, mul_smul]
    abel
  have h1 : b2SquareF 0 (b2Pair 1 1) = 0 := by simp [b2SquareF_pair]
  have h2 : b2SquareF 0 (b2SquareF 1 (b2SquareF 1 (b2Pair 1 1))) =
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        b2SquareF 1 (b2SquareF 0 (b2SquareF 1 (b2Pair 1 1))) := by
    rw [h0]
    simp [b2SquareF_pair, b2Form_b2Weight_b2Root, add_smul]
    abel
  exact ⟨tensorObj b2Spin b2Spin, b2Pair 1 1, h1, h2,
    fun h => b2Pair_add_smul_ne_zero _ (by decide) (h0.symm.trans h)⟩

end TypeB2

/-! ### The data as the root datum of a reductive group -/

section RootDatum

open Checks.QuantumGroupReps

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]

/-- A simple root is orthogonal exactly to the linear forms that vanish on its coroot: the roots are
orthogonal to the characters of the centre. -/
theorem form_root_eq_zero_iff (i : ι) {h : 𝔥}
    (hh : ∀ γ : Module.Dual ℂ 𝔥, B (α i) γ = B (α i) (α i) / 2 * γ h) (l : Module.Dual ℂ 𝔥) :
    B (α i) l = 0 ↔ l h = 0 := by
  simp [hh l, IsCartanForm.root_self_ne_zero (B := B) (α := α) i]

/-- **Every form is that of a reductive group.**  If `Λ` is finitely generated and the form takes
the values `α_i · α_j = d_i a_ij` of a symmetrized Cartan matrix of finite type on the simple roots,
the elements of `Λ` that are integral for the form are the weight lattice `X` of a reductive group
`G` with the simple roots `α i` and with the coroots that the form gives them.  The weight
representations are those of the quantum group of `G`, with the Lie algebra `X →+ ℂ` of its maximal
torus and a form with the values `d_i ⟨x, α_i^∨⟩`. -/
theorem exists_reductiveDatum [Fintype ι] [DecidableEq ι] [Fact (∀ i, α i ∈ Λ)] (hΛ : Λ.FG)
    {D : CartanDatum ι} (hD : D.IsFiniteType) (hn : D.IsNormalized)
    (hB : ∀ i j, B (α i) (α j) = D.pairing i j) :
    ∃ (X : AddSubgroup (Module.Dual ℂ 𝔥)) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (G : ReductiveDatum ι X),
      (∀ l, l ∈ X ↔ l ∈ Λ ∧ ∀ i, ∃ k : ℤ, 2 / B (α i) (α i) * B (α i) l = k) ∧ G.cartan = D ∧
        (∀ i, G.root i = α i) ∧ (∀ i (l : X), B (α i) l = G.rootPairing i l) ∧
        ∃ (B' : LinearMap.BilinForm ℂ (Module.Dual ℂ (X →+ ℂ))) (_ : IsRootForm G B')
          (Φ : HadicWeightRep Λ B α ⥤ HadicWeightRep (weightForm (Λ := X)).range B' (simpleRoot G)),
          Φ.IsEquivalence ∧ ∀ M, (Φ.obj M).M = M.M := by
  obtain ⟨hfree, hfin, G, hG, h⟩ := exists_hasRootDatum (B := B) (α := α) hΛ hD hn hB
  obtain ⟨B', hB'⟩ := exists_isRootForm_of_isFiniteType G
  exact ⟨integralWeights Λ B α, hfree, hfin, G, fun _ => Iff.rfl, hG, h.apply_root, h.form_root, B',
    hB', h.functor (hasRootDatum_weightForm G B'), inferInstance, fun _ => rfl⟩

end RootDatum

section ReductiveGroup

open LinearAlgebraicGroup

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}

/-- **The data of a connected reductive group**: with the form induced by a nondegenerate invariant
form on its Lie algebra the simple roots are such data, they lie in the character lattice of the
maximal torus, and the coroots that the form gives them are those of the group. -/
theorem isGroupData_dualForm (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    {e f : ι → lieAlgebra G} (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) :
    IsCartanForm ((lieSubalgebra G T).dualForm κ) α ∧ (∀ i, α i ∈ characterLattice G T) ∧
      IsGroupData G T ((lieSubalgebra G T).dualForm κ) α e f :=
  ⟨hT.isCartanForm_dualForm hG hκ hsymm hinv hef.1, hT.root_mem hef.1,
    hT.isGroupData hG hconn hκ hsymm hinv hef⟩

variable [IsCartanForm ((lieSubalgebra G T).dualForm κ) α]
  [Fact (∀ i, α i ∈ characterLattice G T)]

/-- **Every character of a reductive group is an object**, of rank one: the Lie algebra of the
torus acts on it by the differential `l` of the character. -/
theorem exists_finrank_eq_one_of_character (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) (χ : G →* ℂˣ) {f : GL n ℂ → ℂ}
    (hf : f ∈ regularFunctions n ℂ) (hχ : ∀ g : G, f g = χ g) :
    ∃ l : lieAlgebra G →ₗ[ℂ] ℂ,
      (∀ (x : lieAlgebra G) (g : G),
        ((g : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (x : Matrix n n ℂ) →
          (χ g : ℂ) = Complex.exp (l x)) ∧
      ∃ M : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
        Module.finrank ℂ⟦X⟧ M.M = 1 ∧ ∀ (x : lieSubalgebra G T) (v : M.M), M.H x v = C (l x) • v :=
  exists_of_character hG hT hκ hsymm hinv hα χ hf hχ

/-- **The determinant is an object**, of rank one with the trace as its weight. -/
theorem exists_finrank_eq_one_trace (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) :
    ∃ M : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
      Module.finrank ℂ⟦X⟧ M.M = 1 ∧ ∀ (x : lieSubalgebra G T) (v : M.M),
        M.H x v = C ((x : lieAlgebra G) : Matrix n n ℂ).trace • v :=
  exists_det hG hT hκ hsymm hinv hα

/-- **Every object integrates to the group**: it reduces modulo `ħ` to a rational representation of
the connected reductive group `G`. -/
theorem exists_representation (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    {e f : ι → lieAlgebra G} (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    (M : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (R : Representation ℂ G V)
      (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsClassicalLimit G T e f R π := by
  obtain ⟨C, rfl, rfl⟩ := DefectTQFT.FockRosly.exists_chevalley_of_isChevalleyGenerators
    (hT.isDatum hG hκ hsymm hinv) hef.1 hef
  exact DefectTQFT.FockRosly.exists_classicalLimit C hG hconn hT le_rfl M

end ReductiveGroup

/-- The root of `GL₂` for the diagonal torus. -/
def gl2Root (_ : Unit) : Module.Dual ℂ (Fin 2 → ℂ) := planeCoord 0 - planeCoord 1

/-- The root of `GL₂` with the standard form of the diagonal torus gives such data. -/
instance isCartanForm_gl2 : IsCartanForm planeForm gl2Root where
  isSymm := ⟨fun l m => by rw [planeForm_apply, planeForm_apply]; ring⟩
  linearIndependent := linearIndependent_unique_iff.mpr fun h0 => by
    simpa [gl2Root, planeCoord] using LinearMap.congr_fun h0 (Pi.single 0 1)
  root_self_ne_zero _ := by simp [planeForm_apply, gl2Root, planeCoord]
  exists_coroot _ := exists_coroot_of_finiteDimensional _ (by
    simp [planeForm_apply, gl2Root, planeCoord])
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

/-- **The determinant of `GL₂` is an object**, of rank one, on which a diagonal matrix of the Lie
algebra with the entries `x 0` and `x 1` acts by its trace. -/
theorem exists_gl2_det {Λ : AddSubgroup (Module.Dual ℂ (Fin 2 → ℂ))} [Fact (∀ i, gl2Root i ∈ Λ)]
    (hΛ : planeCoord 0 + planeCoord 1 ∈ Λ) :
    ∃ M : HadicWeightRep Λ planeForm gl2Root, Module.finrank ℂ⟦X⟧ M.M = 1 ∧
      ∀ x v, M.H x v = C (x 0 + x 1) • v :=
  ⟨charRep (planeCoord 0 + planeCoord 1) hΛ fun _ => by
    simp [pairing, planeForm_apply, gl2Root, planeCoord], Module.finrank_self _, fun _ _ => rfl⟩

/-! ### The coroots of the form -/

section Coroots

open TensorProduct

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥}

/-- **A form gives the simple roots the coroots of a group exactly when it is invariant under the
Weyl group.**  Let `h i` be the simple coroots of the group, so that `α i (h i) = 2` and the simple
reflections are `l ↦ l - l (h i) • α i`.  They preserve the form if and only if `h i` is the coroot
that the form gives to `α i`, for every `i`. -/
theorem reflection_invariant_iff (hB : B.IsSymm) (h : ι → 𝔥) (hh : ∀ i, α i (h i) = 2) :
    (∀ (i : ι) (l m : Module.Dual ℂ 𝔥),
      B (l - l (h i) • α i) (m - m (h i) • α i) = B l m) ↔
      ∀ (i : ι) (l : Module.Dual ℂ 𝔥), B (α i) l = B (α i) (α i) / 2 * l (h i) := by
  refine ⟨fun H i l => ?_, fun H i l m => ?_⟩
  · have h1 := H i (α i) l
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hh] at h1
    linear_combination -h1 / 2
  · have h1 := H i l
    have h2 := H i m
    have h3 := hB.eq (α i) l
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (-l (h i)) * h2 - m (h i) * h1 + m (h i) * h3

/-- **A group has a form with its own coroots as soon as it has one as in the source**, which asks
for the values on the simple roots only.  Let `h i` be the simple coroots of the group, with an
invertible Cartan matrix.  If `B` has the values `(α i, α j) = d i * α j (h i)`, some form with the
same values on the simple roots gives them the coroots `h i`. -/
theorem exists_form_of_coroot [Fintype ι] [DecidableEq ι] [IsCartanForm B α] (h : ι → 𝔥)
    (hA : (Matrix.of fun i j => α j (h i)).det ≠ 0)
    (hB : ∀ i j, B (α i) (α j) = B (α i) (α i) / 2 * α j (h i)) :
    ∃ B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥), IsCartanForm B' α ∧
      (∀ i j, B' (α i) (α j) = B (α i) (α j)) ∧
        ∀ i l, B' (α i) l = B' (α i) (α i) / 2 * l (h i) := by
  let A : Matrix ι ι ℂ := Matrix.of fun i j => α j (h i)
  let c : Module.Dual ℂ 𝔥 →ₗ[ℂ] ι → ℂ :=
    A⁻¹.mulVecLin ∘ₗ LinearMap.pi fun i => Module.Dual.eval ℂ 𝔥 (h i)
  let P : Module.End ℂ (Module.Dual ℂ 𝔥) := Fintype.linearCombination ℂ α ∘ₗ c
  have hP (l : Module.Dual ℂ 𝔥) : P l = ∑ j, c l j • α j := rfl
  have hc (l : Module.Dual ℂ 𝔥) (i : ι) : ∑ j, c l j * α j (h i) = l (h i) := by
    have h1 : A.mulVec (c l) = fun i => l (h i) := by
      change A.mulVec (A⁻¹.mulVec fun i => l (h i)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (congrFun h1 i)
  have hPα (i : ι) : P (α i) = α i := by
    have h1 : c (α i) = Pi.single i 1 := by
      change A⁻¹.mulVec (fun k => A k i) = _
      have h2 : (fun k => A k i) = A.mulVec (Pi.single i 1) := (A.mulVec_single_one i).symm
      rw [h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec]
    rw [hP, h1]
    simp [Pi.single_apply]
  let B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥) := B.compl₁₂ P P + B.compl₁₂ (1 - P) (1 - P)
  have hs := IsCartanForm.isSymm (B := B) (α := α)
  have hB' (i : ι) (l : Module.Dual ℂ 𝔥) : B' (α i) l = B (α i) (α i) / 2 * l (h i) := by
    change B (P (α i)) (P l) + B (α i - P (α i)) (l - P l) = _
    rw [hPα, sub_self, map_zero, LinearMap.zero_apply, add_zero, hP, map_sum, ← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hB, smul_eq_mul]; ring
  have hBα (i j : ι) : B' (α i) (α j) = B (α i) (α j) := (hB' i _).trans (hB i j).symm
  refine ⟨B', ⟨⟨fun l m => ?_⟩, IsCartanForm.linearIndependent B, fun i => ?_,
    fun i => ⟨h i, fun l => by rw [hB', hBα]⟩, fun i j hij => ?_⟩, hBα, fun i l => by rw [hB', hBα]⟩
  · exact congrArg₂ (· + ·) (hs.eq _ _) (hs.eq _ _)
  · rw [hBα]
    exact IsCartanForm.root_self_ne_zero i
  · rw [hBα, hBα]
    exact IsCartanForm.cartan_nonpos i j hij

variable [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ Λ)]

/-- **The form enters through the coroots alone.**  Two forms with the same values on a simple root
and any other linear form, so with the same `d i` and the same simple coroots, have the same weight
representations: the modules and the operators `H x`, `E i` and `F i` are the same. -/
theorem exists_isEquivalence_of_form_root {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    [IsCartanForm B' α] (h : ∀ i l, B (α i) l = B' (α i) l) :
    ∃ Φ : HadicWeightRep Λ B α ⥤ HadicWeightRep Λ B' α, Φ.IsEquivalence ∧
      ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).M, (∀ x v, e (M.H x v) = (Φ.obj M).H x (e v)) ∧
        (∀ i v, e (M.E i v) = (Φ.obj M).E i (e v)) ∧
          ∀ i v, e (M.F i v) = (Φ.obj M).F i (e v) := by
  have h₁ : HasRootDatum Λ B α Λ.subtype (fun i => ⟨α i, Fact.out (p := ∀ i, α i ∈ Λ) i⟩)
      fun i l => B (α i) l :=
    ⟨Subtype.val_injective, fun l => l.2, fun _ => rfl, fun _ _ => rfl,
      fun M l hl => ⟨⟨l, M.mem_of_weightSpace_ne_bot l hl⟩, rfl⟩⟩
  have h₂ : HasRootDatum Λ B' α Λ.subtype (fun i => ⟨α i, Fact.out (p := ∀ i, α i ∈ Λ) i⟩)
      fun i l => B (α i) l :=
    ⟨Subtype.val_injective, fun l => l.2, fun _ => rfl, fun i l => (h i l).symm,
      fun M l hl => ⟨⟨l, M.mem_of_weightSpace_ne_bot l hl⟩, rfl⟩⟩
  refine ⟨h₁.functor h₂, inferInstance, fun M => ⟨LinearEquiv.refl ℂ⟦X⟧ M.M, fun x => ?_,
    fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hx : M.H x = h₁.changeH Λ.subtype M x := h₁.linearMap_ext M fun l v hv =>
    (mem_weightSpace_iff.mp hv x).trans (h₁.changeH_apply x hv).symm
  exact fun v => LinearMap.congr_fun hx v

/-- The weight of a nonzero vector that `E i` and `F i` kill is orthogonal to `α i`. -/
theorem form_root_eq_zero_of_E_F_apply_eq_zero (M : HadicWeightRep Λ B α) {i : ι}
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) (hv0 : v ≠ 0)
    (hE : M.E i v = 0) (hF : M.F i v = 0) : B (α i) l = 0 := by
  have h := LinearMap.congr_fun (M.lie_E_F i i) v
  rw [if_pos rfl, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, hE, hF, map_zero, map_zero, sub_zero, smul_zero, LinearMap.sub_apply,
    M.K_apply _ l v hv, M.K_apply _ l v hv, ← sub_smul] at h
  have h1 := hadicPow_coe_injective
    (sub_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right hv0))
  rw [pairing_eq_form (α := α), pairing_eq_form (α := α), map_neg] at h1
  rw [(IsCartanForm.isSymm (B := B) (α := α)).eq (α i)]
  linear_combination h1 / 2

/-- The tensor of two nonzero vectors of two objects is not zero. -/
theorem tmul_ne_zero {M N : HadicWeightRep Λ B α} {v : M.M} {w : N.M} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[ℂ⟦X⟧] w ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ⟦X⟧ M.M, φ v ≠ 0 := by
    by_contra! h0
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ⟦X⟧ v).mp h0)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ⟦X⟧ N.M, ψ w ≠ 0 := by
    by_contra! h0
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ⟦X⟧ w).mp h0)
  have h1 := congrArg (LinearMap.mul' ℂ⟦X⟧ ℂ⟦X⟧ ∘ₗ TensorProduct.map φ ψ) h
  simp [hφ, hψ] at h1

/-- **A braiding needs a form for which the characters of the group are orthogonal to the roots.**
Let `l` be the weight of a vector `v` that every `E i` and `F i` kills, as for a character of the
group.  If a morphism `L ⊗ N ⟶ N ⊗ L` sends `v ⊗ w` to `q ^ B' (l, m) • w ⊗ v` for `w` of weight
`m`, for some form `B'`, and `F i` does not vanish on `N`, then `B' (l, α i) = 0`. -/
theorem form_root_eq_zero_of_braiding (B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    {L N : HadicWeightRep Λ B α} {l : Module.Dual ℂ 𝔥} {v : L.M} (hv : v ∈ weightSpace L.H l)
    (hv0 : v ≠ 0) {i : ι} (hE : L.E i v = 0) (hF : L.F i v = 0) (hN : N.F i ≠ 0)
    (c : Hom (tensorObj L N) (tensorObj N L))
    (hc : ∀ (m : Module.Dual ℂ 𝔥) (w : N.M), w ∈ weightSpace N.H m →
      c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) :
    B' l (α i) = 0 := by
  obtain ⟨m, w, hw, hw0⟩ : ∃ (m : Module.Dual ℂ 𝔥) (w : N.M), w ∈ weightSpace N.H m ∧
      N.F i w ≠ 0 := by
    by_contra! h
    exact hN (linearMap_ext_weightSpace N fun m w hw => h m w hw)
  have hK : L.K (-α i) v = v := by
    rw [L.K_apply _ l v hv, pairing_eq_form (α := α), map_neg,
      (IsCartanForm.isSymm (B := B) (α := α)).eq,
      form_root_eq_zero_of_E_F_apply_eq_zero L hv hv0 hE hF, neg_zero, hadicPow_zero_coe, one_smul]
  have h1 : (tensorObj L N).F i (v ⊗ₜ[ℂ⟦X⟧] w) = v ⊗ₜ[ℂ⟦X⟧] N.F i w := by
    change L.F i v ⊗ₜ[ℂ⟦X⟧] w + L.K (-α i) v ⊗ₜ[ℂ⟦X⟧] N.F i w = _
    rw [hF, hK, zero_tmul, zero_add]
  have h2 : (tensorObj N L).F i ((hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) =
      (hadicPow (B' l m) : ℂ⟦X⟧) • (N.F i w ⊗ₜ[ℂ⟦X⟧] v) := by
    refine (map_smul ((tensorObj N L).F i) _ _).trans (congrArg _ ?_)
    change N.F i w ⊗ₜ[ℂ⟦X⟧] v + N.K (-α i) w ⊗ₜ[ℂ⟦X⟧] L.F i v = _
    rw [hF, tmul_zero, add_zero]
  have h3 : c.hom ((tensorObj L N).F i (v ⊗ₜ[ℂ⟦X⟧] w)) =
      (tensorObj N L).F i (c.hom (v ⊗ₜ[ℂ⟦X⟧] w)) := LinearMap.congr_fun (c.comm_F i) _
  rw [h1, hc _ _ (F_apply_mem_weightSpace N i hw), hc m w hw, h2] at h3
  have h4 := hadicPow_coe_injective (smul_left_injective ℂ⟦X⟧ (tmul_ne_zero hw0 hv0) h3)
  simpa using h4

end Coroots

/-! ### The forms of `GL₂` and of `PGL₂ × 𝔾_m` -/

section Gl2

open TensorProduct

variable {Λ : AddSubgroup (Module.Dual ℂ (Fin 2 → ℂ))} [Fact (∀ i, gl2Root i ∈ Λ)]

/-- The value of the root of `GL₂` on a diagonal matrix. -/
theorem gl2Root_apply (i : Unit) (x : Fin 2 → ℂ) : gl2Root i x = x 0 - x 1 :=
  rfl

/-- The vector representation of the quantum group of `GL₂`. -/
def gl2Vector (hΛ : ∀ j, planeCoord j ∈ Λ) : HadicWeightRep Λ planeForm gl2Root where
  M := Fin 2 → ℂ⟦X⟧
  H :=
    { toFun := fun x => LinearMap.pi fun j => C (x j) • LinearMap.proj j
      map_add' := fun x y => LinearMap.ext fun v => funext fun j => by simp [add_mul]
      map_smul' := fun c x => LinearMap.ext fun v => funext fun j => by simp [mul_assoc] }
  E := fun _ => fundE
  F := fun _ => fundF
  K := fun μ => LinearMap.pi fun j => (hadicPow (μ (Pi.single j 1)) : ℂ⟦X⟧) • LinearMap.proj j
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (planeCoord j) ?_
    refine mem_weightSpace_iff.mpr fun x => funext fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp [planeCoord]
    · simp [planeCoord, Pi.single_eq_of_ne hk]
  mem_of_weightSpace_ne_bot := by
    intro l hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv0 (funext h)
    have h1 : l = planeCoord j := LinearMap.ext fun x =>
      (PowerSeries.C_injective
        (mul_right_cancel₀ hj (congrFun (mem_weightSpace_iff.mp hv x) j))).symm
    rw [h1]
    exact hΛ j
  K_apply := by
    intro μ l v hv
    refine funext fun j => ?_
    by_cases hj : v j = 0
    · simp [hj]
    have h1 : l = planeCoord j := LinearMap.ext fun x =>
      (PowerSeries.C_injective
        (mul_right_cancel₀ hj (congrFun (mem_weightSpace_iff.mp hv x) j))).symm
    have h2 : pairing planeForm l μ = μ (Pi.single j 1) := by
      rw [pairing_eq_form (α := gl2Root), planeForm_apply, h1]
      fin_cases j <;> simp [planeCoord]
    rw [h2]
    rfl
  lie_H_E := by
    intro x i
    refine LinearMap.ext fun v => funext fun j => ?_
    fin_cases j <;> simp [fundE_apply, gl2Root_apply, sub_mul]
  lie_H_F := by
    intro x i
    refine LinearMap.ext fun v => funext fun j => ?_
    fin_cases j <;> simp [fundF_apply, gl2Root_apply, sub_mul]
  lie_E_F := by
    intro i j
    have hB : planeForm (gl2Root i) (gl2Root i) / 2 = 1 := by simp [planeForm_apply, gl2Root_apply]
    rw [if_pos (Subsingleton.elim i j)]
    refine LinearMap.ext fun v => funext fun k => ?_
    fin_cases k <;> simp [fundE_apply, fundF_apply, hB, gl2Root_apply, sub_mul]
  serre_E := fun i j hij => absurd (Subsingleton.elim i j) hij
  serre_F := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- **A braiding on the representations of `GL₂` needs a form with the coroot of `GL₂`.**  Suppose
that for a symmetric form `B'` and all objects there is a morphism `M ⊗ N ⟶ N ⊗ M` that sends
`v ⊗ w` to `q ^ B' (l, m) • w ⊗ v` when `v` has weight `l` and is killed by `E`, and `w` has weight
`m`.  Then `B'` gives the root of `GL₂` the coroot `e₀ - e₁`. -/
theorem gl2_form_root_apply_of_braiding (hΛ : ∀ j, planeCoord j ∈ Λ)
    {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 2 → ℂ))} (hB' : B'.IsSymm)
    (hc : ∀ M N : HadicWeightRep Λ planeForm gl2Root, ∃ c : Hom (tensorObj M N) (tensorObj N M),
      ∀ (l m : Module.Dual ℂ (Fin 2 → ℂ)) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
        (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
          c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    (i : Unit) (l : Module.Dual ℂ (Fin 2 → ℂ)) :
    B' (gl2Root i) l = B' (gl2Root i) (gl2Root i) / 2 * l (Pi.single 0 1 - Pi.single 1 1) := by
  let D : HadicWeightRep Λ planeForm gl2Root :=
    charRep (planeCoord 0 + planeCoord 1) (add_mem (hΛ 0) (hΛ 1)) fun _ => by
      simp [pairing, planeForm_apply, gl2Root, planeCoord]
  obtain ⟨c, h⟩ := hc D (gl2Vector hΛ)
  have h0 : B' (planeCoord 0 + planeCoord 1) (gl2Root i) = 0 := by
    refine form_root_eq_zero_of_braiding (L := D) B' (v := (1 : ℂ⟦X⟧)) (i := i)
      (mem_weightSpace_iff.mpr fun x => rfl) (one_ne_zero (α := ℂ⟦X⟧)) rfl rfl (fun h0 => ?_) c
      fun m w hw => h _ m _ w (mem_weightSpace_iff.mpr fun x => rfl) (fun _ => rfl) hw
    have h1 : fundF ![1, 0] = 0 := LinearMap.congr_fun h0 _
    rw [fundF_apply] at h1
    exact one_ne_zero (congrFun h1 1)
  have h1 : l = (l (Pi.single 0 1 - Pi.single 1 1) / 2) • gl2Root i +
      (l (Pi.single 0 1 + Pi.single 1 1) / 2) • (planeCoord 0 + planeCoord 1) := by
    refine (Pi.basisFun ℂ (Fin 2)).ext fun j => ?_
    fin_cases j <;> simp [gl2Root_apply, planeCoord] <;> ring
  have h2 := congrArg (B' (gl2Root i)) h1
  have h3 := hB'.eq (gl2Root i) (planeCoord 0 + planeCoord 1)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  linear_combination h2 + l (Pi.single 0 1 + Pi.single 1 1) / 2 * (h3 + h0)

/-- The form on the dual of `ℂ²` with the matrix `(3, 1; 1, 1)` in the coordinates. -/
def pgl2Form : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 2 → ℂ)) :=
  (2 : ℂ) • (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (Pi.single 0 1))
    (LinearMap.applyₗ (Pi.single 0 1)) +
      (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ 1) (LinearMap.applyₗ 1)

/-- The values of the form. -/
theorem pgl2Form_apply (l m : Module.Dual ℂ (Fin 2 → ℂ)) :
    pgl2Form l m = 2 * (l (Pi.single 0 1) * m (Pi.single 0 1)) + l 1 * m 1 :=
  rfl

/-- The matrix of the form. -/
theorem pgl2Form_planeCoord (i j : Fin 2) :
    pgl2Form (planeCoord i) (planeCoord j) = !![3, 1; 1, 1] i j := by
  fin_cases i <;> fin_cases j <;> simp [pgl2Form_apply, planeCoord]
  norm_num

/-- This form gives the root twice the first basis vector as its coroot. -/
theorem pgl2Form_root_apply (i : Unit) (l : Module.Dual ℂ (Fin 2 → ℂ)) :
    pgl2Form (gl2Root i) l = l ((2 : ℂ) • Pi.single 0 1) := by
  simp [pgl2Form_apply, gl2Root_apply]

/-- The root of `GL₂` with this form gives data too. -/
instance isCartanForm_pgl2 : IsCartanForm pgl2Form gl2Root where
  isSymm := ⟨fun l m => by rw [pgl2Form_apply, pgl2Form_apply]; ring⟩
  linearIndependent := IsCartanForm.linearIndependent planeForm
  root_self_ne_zero _ := by simp [pgl2Form_root_apply, gl2Root_apply]
  exists_coroot _ := ⟨(2 : ℂ) • Pi.single 0 1, fun γ => by
    simp [pgl2Form_root_apply, gl2Root_apply]⟩
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

/-- For this form the determinant of `GL₂` is not the weight of an object on which `E` and `F`
vanish: it is not orthogonal to the root. -/
theorem eq_zero_of_mem_weightSpace_det (M : HadicWeightRep Λ pgl2Form gl2Root) {v : M.M}
    (hv : v ∈ weightSpace M.H (planeCoord 0 + planeCoord 1)) (hE : M.E () v = 0)
    (hF : M.F () v = 0) : v = 0 := by
  by_contra hv0
  have h := form_root_eq_zero_of_E_F_apply_eq_zero M hv hv0 hE hF
  simp [pgl2Form_root_apply, planeCoord] at h

/-- **There is no braiding with the values of this form on the representations of `GL₂`.** -/
theorem not_exists_braiding_pgl2Form (hΛ : ∀ j, planeCoord j ∈ Λ) :
    ¬ ∀ M N : HadicWeightRep Λ planeForm gl2Root, ∃ c : Hom (tensorObj M N) (tensorObj N M),
      ∀ (l m : Module.Dual ℂ (Fin 2 → ℂ)) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
        (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
          c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pgl2Form l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := fun h => by
  have h1 := gl2_form_root_apply_of_braiding hΛ (isCartanForm_pgl2).isSymm h () (planeCoord 0)
  simp [pgl2Form_root_apply, gl2Root_apply, planeCoord] at h1

/-- The weights of the diagonal torus of `GL₂`, the integral combinations of the coordinates. -/
def gl2Lattice : AddSubgroup (Module.Dual ℂ (Fin 2 → ℂ)) :=
  AddSubgroup.closure (Set.range planeCoord)

/-- The coordinates are weights. -/
theorem planeCoord_mem_gl2Lattice (j : Fin 2) : planeCoord j ∈ gl2Lattice :=
  AddSubgroup.subset_closure ⟨j, rfl⟩

/-- The root is a weight. -/
instance fact_gl2Root_mem : Fact (∀ i, gl2Root i ∈ gl2Lattice) :=
  ⟨fun _ => sub_mem (planeCoord_mem_gl2Lattice 0) (planeCoord_mem_gl2Lattice 1)⟩

/-- **The form is one of `PGL₂ × 𝔾_m`.**  On the weights `ℤ²` the data are those of the reductive
group with the root `e₀ - e₁` and the coroot `l ↦ 2 l e₀`, which is divisible by two as for `PGL₂`,
and the weight representations are those of the quantum group of this group. -/
theorem exists_reductiveDatum_pgl2 :
    ∃ (X : AddSubgroup (Module.Dual ℂ (Fin 2 → ℂ))) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (G : ReductiveDatum Unit X), X = gl2Lattice ∧ (∀ i, G.root i = gl2Root i) ∧
        (∀ i (l : X), (G.coroot i l : ℂ) = 2 * (l : Module.Dual ℂ (Fin 2 → ℂ)) (Pi.single 0 1)) ∧
        ∃ (B' : LinearMap.BilinForm ℂ (Module.Dual ℂ (X →+ ℂ)))
          (_ : Checks.QuantumGroupReps.IsRootForm G B')
          (Φ : HadicWeightRep gl2Lattice pgl2Form gl2Root ⥤
            HadicWeightRep (Checks.QuantumGroupReps.weightForm (Λ := X)).range B'
              (Checks.QuantumGroupReps.simpleRoot G)), Φ.IsEquivalence := by
  let D : CartanDatum Unit :=
    { cartan := fun _ _ => 2
      d := fun _ => 1
      cartan_diag := fun _ => rfl
      cartan_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
      d_pos := fun _ => one_pos
      symm := fun _ _ => rfl }
  have hD : D.IsFiniteType := fun β hβ => by
    have h : β () ≠ 0 := fun h => hβ (funext fun _ => h)
    have e : D.rootNorm β = 2 * β () ^ 2 := by
      simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight,
        CartanDatum.simpleRoot, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply,
        smul_eq_mul, D, PUnit.default_eq_unit]
      push_cast
      ring
    rw [e]
    positivity
  have hB : ∀ i j, pgl2Form (gl2Root i) (gl2Root j) = D.pairing i j := fun i j => by
    simp [pgl2Form_root_apply, gl2Root_apply, CartanDatum.pairing, D]
  have hfg : gl2Lattice.FG := ⟨(Set.finite_range planeCoord).toFinset, by
    rw [Set.Finite.coe_toFinset]; rfl⟩
  have hint : ∀ l ∈ gl2Lattice, ∃ k : ℤ, l (Pi.single 0 1) = k := fun l hl => by
    induction hl using AddSubgroup.closure_induction with
    | mem l hl =>
      obtain ⟨j, rfl⟩ := hl
      exact ⟨if j = 0 then 1 else 0, by fin_cases j <;> simp [planeCoord]⟩
    | zero => exact ⟨0, by simp⟩
    | add l m _ _ h1 h2 =>
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb, Int.cast_add]⟩
    | neg l _ h1 =>
      obtain ⟨a, ha⟩ := h1
      exact ⟨-a, by rw [LinearMap.neg_apply, ha, Int.cast_neg]⟩
  obtain ⟨X, hfree, hfin, G, hX, hG, hroot, hco, B', hB', Φ, hΦ, -⟩ :=
    exists_reductiveDatum (B := pgl2Form) (α := gl2Root) hfg hD (by decide) hB
  refine ⟨X, hfree, hfin, G, ?_, hroot, fun i l => ?_, B', hB', Φ, hΦ⟩
  · refine AddSubgroup.ext fun l => (hX l).trans ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
    obtain ⟨k, hk⟩ := hint l h
    refine ⟨2 * k, ?_⟩
    simp [pgl2Form_root_apply, gl2Root_apply, hk]
  · have h := hco i l
    rw [ReductiveDatum.rootPairing, hG, pgl2Form_root_apply] at h
    simpa [D] using h.symm

end Gl2

end

end QuantumGroup.HadicWeightRep

namespace RefinedNotions.HadicForm

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep QuantumGroup.ReductiveDatum Checks.QuantumGroupReps

/-! ### The forms of the source -/

/-- **For a semisimple group every form of the source gives the braided category of the group.**
Let `G` be a reductive group for which a multiple of every weight is a sum of simple roots, and let
`B` be a symmetric form on the weights with values in `(1/d) ℤ`, given by `b = d B`, and with the
values `α_i · α_j` on the simple roots, as on page 9 of the source.  Then the weight representations
for `B`, with the braiding of the R-matrix, are the category `Rep_ħ^fd(G)`, with the braiding of
`q ^ B`: the equivalence is braided and keeps the modules and the weights. -/
theorem exists_equivalence_of_semisimple {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : ReductiveDatum ι X)
    (hG : ∀ x : X, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range G.root)) {d : ℤ}
    (hd : d ≠ 0) {b : X →+ X →+ ℤ} (hsymm : ∀ x y, b x y = b y x)
    (hroot : ∀ i j, b (G.root i) (G.root j) = d * G.cartan.pairing i j)
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (X →+ ℂ))}
    (hB : ∀ x y, d * B (weightForm x) (weightForm y) = b x y) :
    ∃ (_ : IsCartanForm B (simpleRoot G))
      (_ : BraidedCategory (HadicWeightRep (weightForm (Λ := X)).range B (simpleRoot G)))
      (_ : BraidedCategory (FormalLusztigRep G))
      (Φ : HadicWeightRep (weightForm (Λ := X)).range B (simpleRoot G) ⥤ FormalLusztigRep G),
      (∀ M N : HadicWeightRep (weightForm (Λ := X)).range B (simpleRoot G),
        IsRMatrixBraiding (β_ M N).hom) ∧
      (∀ (V W : FormalLusztigRep G) (x y : X) (v : V.obj.V) (w : W.obj.V),
        v ∈ V.obj.weight x → w ∈ W.obj.weight y →
        (∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.E G.latticeDatum _ _ i n) v = 0) →
        (β_ V W).hom.hom.1 (v ⊗ₜ w) = ((formalRoot d ^ b x y : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • w ⊗ₜ v) ∧
      Nonempty Φ.Braided ∧ Φ.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V, ∀ x : X,
        (weightSpace M.H (weightForm x)).map e.toLinearMap = (Φ.obj M).obj.weight x := by
  refine exists_braided_equivalence G hd hsymm (fun i x => ?_) hB
  obtain ⟨n, hn, hx⟩ := hG x
  have key : Set.EqOn (b.flip (G.root i)) (d • G.rootPairing i : X →+ ℤ)
      (AddSubgroup.closure (Set.range G.root)) := by
    refine AddMonoidHom.eqOn_closure ?_
    rintro _ ⟨j, rfl⟩
    rw [AddMonoidHom.flip_apply, AddMonoidHom.smul_apply, G.rootPairing_root, hsymm, hroot,
      smul_eq_mul]
    rfl
  have h1 := key hx
  rw [map_zsmul, map_zsmul] at h1
  exact smul_right_injective ℤ hn h1

/-- **The form `B (x, y) = 2 x₁ y₁` on the weights of `GL₂`** has the value `α · α = 2` on the
simple root `α = (1, -1)`, which is all that the source asks for.  But `Rep_ħ^fd(GL₂)` has no
braiding with the values `q ^ B`, and it is not the category of weight representations for this
form. -/
theorem gl2_not_exists_braiding :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (ℤ × ℤ →+ ℂ)),
      (∀ x y : ℤ × ℤ, B (weightForm x) (weightForm y) = 2 * x.1 * y.1) ∧
      B (simpleRoot gl2 0) (simpleRoot gl2 0) = 2 ∧
      (¬ ∃ _ : BraidedCategory (FormalLusztigRep gl2), ∀ (V W : FormalLusztigRep gl2)
        (x y : ℤ × ℤ) (v : V.obj.V) (w : W.obj.V), v ∈ V.obj.weight x → w ∈ W.obj.weight y →
        (∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.E gl2.latticeDatum _ _ i n) v = 0) →
        (β_ V W).hom.hom.1 (v ⊗ₜ w) =
          ((formalParameter ^ (2 * x.1 * y.1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • w ⊗ₜ v) ∧
      ∃ _ : IsCartanForm B (simpleRoot gl2),
        ¬ ∃ Φ : HadicWeightRep (weightForm (Λ := ℤ × ℤ)).range B (simpleRoot gl2) ⥤
            FormalLusztigRep gl2, Φ.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V,
          ∀ x, (weightSpace M.H (weightForm x)).map e.toLinearMap = (Φ.obj M).obj.weight x := by
  let b : ℤ × ℤ →+ ℤ × ℤ →+ ℤ := AddMonoidHom.mk' (fun x => (2 * x.1) • AddMonoidHom.fst ℤ ℤ)
    fun x y => by rw [Prod.fst_add, mul_add, add_smul]
  let e : Module.Dual ℂ (Module.Dual ℂ (ℤ × ℤ →+ ℂ)) :=
    Module.Dual.eval ℂ _ ((Int.castAddHom ℂ).comp (AddMonoidHom.fst ℤ ℤ))
  let B : LinearMap.BilinForm ℂ (Module.Dual ℂ (ℤ × ℤ →+ ℂ)) :=
    (2 : ℂ) • (LinearMap.mul ℂ ℂ).compl₁₂ e e
  have hB (x y : ℤ × ℤ) : B (weightForm x) (weightForm y) = 2 * x.1 * y.1 := (mul_assoc _ _ _).symm
  obtain ⟨hBα, h⟩ := tfae_braiding_coroot_equivalence gl2 (d := 1) (b := b)
    (B := B) one_ne_zero (fun x y => mul_right_comm 2 x.1 y.1) (by decide) fun x y => by
      rw [hB, Int.cast_one, one_mul, show b x y = 2 * x.1 * y.1 from rfl]
      push_cast
      rfl
  have h2 : ¬ ∀ i x, b x (gl2.root i) = 1 * gl2.rootPairing i x := fun h =>
    absurd (h 0 (0, 1)) (by decide)
  have hq : formalParameter = formalRoot 1 := (formalRoot_zpow one_ne_zero).symm.trans (zpow_one _)
  refine ⟨B, hB, ?_, fun h1 => h2 ((h.out 0 1).mp (by rwa [← hq])), hBα,
    fun h3 => h2 ((h.out 2 1).mp h3)⟩
  rw [simpleRoot, hB]
  norm_num [gl2]

end

end RefinedNotions.HadicForm
