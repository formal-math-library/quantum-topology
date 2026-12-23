import Canon.Lemmas.ComplementaryLemmas.StableMultiplicity
import Canon.RepresentationTheory.Endoscopy.SpectralTransfer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace Endoscopy.SpectralTransferSanity

open Endoscopy

/-- `W = L = ℤ`, written multiplicatively. -/
abbrev Z : Type := Multiplicative ℤ

/-- `μ₂ = {±1} ≤ GL_1(ℂ)`. -/
abbrev mu2 : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := Subgroup.zpowers (-1)

/-- `-1 ∈ μ₂`. -/
def negOne2 : mu2 := ⟨-1, Subgroup.mem_zpowers _⟩

theorem mu2_comm (a b : mu2) : a * b = b * a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
  exact Subtype.ext ((Commute.refl _).zpow_zpow i j).eq

theorem one_ne_negOne2 : (1 : mu2) ≠ negOne2 := fun h => by
  have hc := congrArg (fun g : mu2 =>
    ((g : Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  norm_num [negOne2] at hc

/-- `Ĝ = GL₂(ℂ)`, as the top subgroup of itself. -/
abbrev GL2hat : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) := ⊤

/-- The unipotent `u = [[1, 1], [0, 1]] ∈ GL_2(ℂ)`. -/
def unipotent : GL2hat :=
  ⟨⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩, Subgroup.mem_top _⟩

theorem not_isSemisimple_unipotent :
    ¬ Module.End.IsSemisimple (Matrix.toLin' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have hN : Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.toLin' !![1, 1; 0, 1] - algebraMap ℂ (Module.End ℂ (Fin 2 → ℂ)) 1 := by
    rw [map_one, Module.End.one_eq_id, ← Matrix.toLin'_one, ← map_sub, Matrix.one_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hs : Module.End.IsSemisimple
      (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hN]; exact Module.End.isSemisimple_sub_algebraMap_iff.mpr h
  have hNN : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hn : IsNilpotent (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) :=
    ⟨2, by rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hNN, map_zero]⟩
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hn hs
  have := congrFun (congrFun (Matrix.toLin'.map_eq_zero_iff.mp h0) 0) 1
  simp at this

theorem diag_one_neg_one_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

/-- `diag(1, -1) ∈ GL₂(ℂ)`. -/
def sDiag : GL2hat :=
  ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], diag_one_neg_one_mul_self, diag_one_neg_one_mul_self⟩,
    Subgroup.mem_top _⟩

theorem sDiag_mul_self : sDiag * sDiag = 1 := Subtype.ext (Units.ext diag_one_neg_one_mul_self)

theorem isSemisimple_sDiag : Module.End.IsSemisimple (Matrix.toLin'
    ((sDiag : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree ?_
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
  change Matrix.toLin' (!![1, 0; 0, -1] * !![1, 0; 0, -1]) - 1 = 0
  rw [diag_one_neg_one_mul_self, Matrix.toLin'_one, Module.End.one_eq_id, sub_self]

/-- `(a, b) ↦ diag(a, b)`, `ℂˣ × ℂˣ → GL₂(ℂ)`. -/
def diagUnit (p : ℂˣ × ℂˣ) : GL2hat :=
  ⟨⟨!![(p.1 : ℂ), 0; 0, p.2], !![((p.1⁻¹ : ℂˣ) : ℂ), 0; 0, (p.2⁻¹ : ℂˣ)],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩, Subgroup.mem_top _⟩

theorem continuous_diagUnit : Continuous diagUnit := by
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := simp)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := simp)

/-- `t ↦ 1 + t i ∈ ℂˣ`. -/
def pathUnit (t : ℝ) : ℂˣ :=
  Units.mk0 (1 + t * Complex.I) fun h => by simpa using congrArg Complex.re h

theorem continuous_pathUnit : Continuous pathUnit := by
  have hc : Continuous fun t : ℝ => (1 + (t : ℂ) * Complex.I) := by fun_prop
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  exact hc.inv₀ fun t h => by simpa using congrArg Complex.re h

/-- `t ↦ diag(1 + t i, 1) ∈ GL_2(ℂ)`. -/
def diagPath (t : ℝ) : GL2hat := diagUnit (pathUnit t, 1)

theorem continuous_diagPath : Continuous diagPath :=
  continuous_diagUnit.comp (continuous_pathUnit.prodMk continuous_const)

theorem diagPath_zero : diagPath 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagPath, diagUnit, pathUnit]

/-- `diag(c, 1)` is semisimple (`(X - c)(X - 1)` kills it, and is squarefree for `c ≠ 1`). -/
theorem isSemisimple_diag (c : ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  by_cases hc : c = 1
  · subst hc
    rw [← Matrix.one_fin_two, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C 1))
    (Polynomial.separable_X_sub_C.mul Polynomial.separable_X_sub_C
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hc).isUnit)).squarefree ?_
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  ext v i
  fin_cases v <;> fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

/-- `(a, b) ↦ diag(a, b)`, `ℂˣ × ℂˣ → GL₂(ℂ)`, as a homomorphism. -/
def diagHom : ℂˣ × ℂˣ →* GL2hat where
  toFun := diagUnit
  map_one' := by
    apply Subtype.ext; apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagUnit]
  map_mul' p q := by
    apply Subtype.ext; apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagUnit, Matrix.mul_apply, Fin.sum_univ_two]

/-- `2 ∈ ℂˣ`. -/
def twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

/-- `diag(2, 1) ∈ GL₂(ℂ)`. -/
def diagTwo : GL2hat := diagHom (twoUnit, 1)

theorem diagTwo_zpow_val (k : ℤ) :
    (((diagTwo ^ k : GL2hat) : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(2 : ℂ) ^ k, 0; 0, 1] := by
  rw [diagTwo, ← map_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagHom, diagUnit, twoUnit, Units.val_zpow_eq_zpow_val]

/-- `g ↦ Re tr g` on `GL₂(ℂ)`: continuous and conjugation-invariant. -/
def reTrace (g : GL2hat) : ℝ :=
  (Matrix.trace ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).re

theorem continuous_reTrace : Continuous reTrace :=
  Complex.continuous_re.comp ((Units.continuous_val.comp continuous_subtype_val).matrix_trace)

theorem reTrace_conj (g a : GL2hat) : reTrace (g * a * g⁻¹) = reTrace a := by
  simp only [reTrace, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  rw [Matrix.trace_units_conj]

theorem reTrace_diagTwo_pow (n : ℕ) : reTrace (diagTwo ^ (n : ℤ)) = 2 ^ n + 1 := by
  rw [reTrace, diagTwo_zpow_val, Matrix.trace_fin_two]
  simp
  exact_mod_cast Complex.ofReal_re ((2 : ℝ) ^ n)

/-- `A ↦ A₀₀ · 1₂` on `1 × 1` matrices. -/
def scalarMat : Matrix (Fin 1) (Fin 1) ℂ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := Matrix.scalar (Fin 2) (A 0 0)
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_apply]

theorem continuous_scalarMat : Continuous scalarMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [scalarMat] <;> fun_prop

/-- The central cocharacter `z ↦ z · 1₂`, `GL_1(ℂ) → GL_2(ℂ)` (dual to `det : GL_2 → GL_1`). -/
def scalarHom : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) →* GL2hat where
  toFun h := ⟨Units.map scalarMat (h : Matrix.GeneralLinearGroup (Fin 1) ℂ), Subgroup.mem_top _⟩
  map_one' := Subtype.ext (map_one (Units.map scalarMat))
  map_mul' a b := Subtype.ext (map_mul (Units.map scalarMat) a.1 b.1)

theorem continuous_scalarHom : Continuous scalarHom :=
  ((Continuous.units_map scalarMat continuous_scalarMat).comp continuous_subtype_val).subtype_mk _

/-- `φ_A : k ↦ (A^k, k)` into `G ⋊ ℤ` with the trivial action. -/
def unr {G : Type*} [Group G] (A : G) : Z →* G ⋊[(1 : Z →* MulAut G)] Z where
  toFun k := ⟨A ^ Multiplicative.toAdd k, k⟩
  map_one' := SemidirectProduct.ext (by simp) rfl
  map_mul' k l := SemidirectProduct.ext
    (show A ^ Multiplicative.toAdd (k * l) = A ^ Multiplicative.toAdd k * A ^ Multiplicative.toAdd l
      by rw [toAdd_mul, zpow_add]) rfl

@[simp] theorem unr_left {G : Type*} [Group G] (A : G) (k : Z) :
    (unr A k).left = A ^ Multiplicative.toAdd k := rfl

@[simp] theorem unr_right {G : Type*} [Group G] (A : G) (k : Z) : (unr A k).right = k := rfl

theorem unr_injective {G : Type*} [Group G] (A : G) : Function.Injective (unr A) :=
  fun _ _ h => congrArg SemidirectProduct.right h

theorem zpow_eq_one_or_self {G : Type*} [Group G] {A : G} (h : A * A = 1) (k : ℤ) :
    A ^ k = 1 ∨ A ^ k = A := by
  have h2 : A ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]

/-- The coordinate forms `f ↦ f(i)` on `ℂ²`. -/
def fG2 : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ) := fun i => (Pi.basisFun ℂ (Fin 2)).coord i

theorem linearIndependent_fG2 : LinearIndependent ℂ fG2 := by
  have := (Pi.basisFun ℂ (Fin 2)).dualBasis.linearIndependent
  rwa [Module.Basis.coe_dualBasis] at this

/-- `f'(φ') = 3 f_G(τ₀) - f_G(τ₁)`. -/
def tr2 : Unit → Module.Dual ℂ (Fin 2 → ℂ) := fun _ => (3 : ℂ) • fG2 0 - fG2 1

theorem tr2_mem_span (u : Unit) : tr2 u ∈ Submodule.span ℂ (Set.range fG2) :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.subset_span ⟨1, rfl⟩)

/-- The trivial extension `1 → 1 → ℤ → ℤ → 1` (`Ĝ' = 1 ≤ GL_1(ℂ)`). -/
def trivExt : GroupExtension (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) Z Z where
  inl := 1
  rightHom := MonoidHom.id Z
  inl_injective := fun _ _ _ => Subsingleton.elim _ _
  range_inl_eq_ker_rightHom := by ext x; simp
  rightHom_surjective := Function.surjective_id

/-- The section `id` of `trivExt`. -/
def trivSec : trivExt.Section := ⟨id, fun _ => rfl⟩

/-- `G'^ = ℤ` embeds over `W` into `ᴸG'⁺ = μ₂ × ℤ`. -/
theorem heTriv : ∃ ψ : Z →* mu2 ⋊[(1 : Z →* MulAut mu2)] Z,
    Function.Injective ψ ∧ ∀ x, (ψ x).right = trivExt.rightHom x :=
  ⟨unr 1, unr_injective 1, fun _ => rfl⟩

/-- `(g, w) ↦ (g, 1)` on `μ₂ × ℤ`: a homomorphism not over `W`. -/
def forgetW : mu2 ⋊[(1 : Z →* MulAut mu2)] Z →* mu2 ⋊[(1 : Z →* MulAut mu2)] Z where
  toFun x := ⟨x.left, 1⟩
  map_one' := rfl
  map_mul' _ _ := SemidirectProduct.ext rfl (mul_one 1).symm

theorem det_ne_zero_GL (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

/-- `N(T) ≤ GL_2(ℂ)`: the monomial matrices (diagonal or antidiagonal). -/
def monomial : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := {g |
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) ∨
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0)}
  mul_mem' := by
    rintro a b (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩) (⟨hb1, hb2⟩ | ⟨hb1, hb2⟩) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]
  one_mem' := Or.inl ⟨by simp, by simp⟩
  inv_mem' := by
    rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, h1, h2]

/-- The diagonal torus `T ⊴ N(T)`. -/
def diagN : Subgroup monomial where
  carrier := {g | ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    simp [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, h1, h2]

instance diagN_normal : diagN.Normal where
  conj_mem k hk n := by
    obtain ⟨hk1, hk2⟩ := hk
    rcases n.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [diagN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.coe_units_inv, Matrix.inv_def,
        Matrix.adjugate_fin_two, h1, h2, hk1, hk2]

/-- The swap `w = [[0, 1], [1, 0]] ∈ N(T)`. -/
def swapN : monomial :=
  ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- `diag(1, -1) ∈ N(T)`. -/
def sDiagN : monomial := ⟨sDiag.1, Or.inl ⟨by simp [sDiag], by simp [sDiag]⟩⟩

/-- `t ↦ diag(1 + t i, 1) ∈ T ≤ N(T)`. -/
def diagPathN (t : ℝ) : monomial := ⟨(diagPath t).1, Or.inl ⟨by simp [diagPath, diagUnit],
  by simp [diagPath, diagUnit]⟩⟩

theorem continuous_diagPathN : Continuous diagPathN :=
  (continuous_subtype_val.comp continuous_diagPath).subtype_mk _

theorem diagPathN_zero : diagPathN 0 = 1 :=
  Subtype.ext (by simpa [diagPathN] using congrArg Subtype.val diagPath_zero)

/-- `φ = φ_1` for `Ĝ = N(T)` with the trivial action. -/
abbrev phiN : Z →* monomial ⋊[(1 : Z →* MulAut monomial)] Z := unr 1

/-- `H° ≤ T` for every `H ≤ N(T)`: `T ∩ H` is clopen in `H` (closed: the off-diagonal entries
vanish; open: the `(0, 0)` entry is nonzero). -/
theorem connectedComponentOfOne_le_diagN (H : Subgroup monomial) :
    Subgroup.connectedComponentOfOne H ≤ diagN.comap H.subtype := by
  have hent : ∀ i j : Fin 2, Continuous fun s : H =>
      (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    fun i j => (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem i j
  intro s hs
  have hopen : (diagN.comap H.subtype : Set H) = {s : H |
      (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0} := by
    ext s
    have hd := det_ne_zero_GL ((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    rw [Matrix.det_fin_two] at hd
    rcases (s : monomial).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Subgroup.mem_comap, Subgroup.coe_subtype]
      refine ⟨fun _ h => ?_, fun _ => ⟨h1, h2⟩⟩
      simp [h, h1] at hd
    · simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Subgroup.mem_comap, Subgroup.coe_subtype]
      refine ⟨fun h => ?_, fun h => absurd h1 h⟩
      simp [h.1, h1, h2] at hd
  have hcl : IsClopen (diagN.comap H.subtype : Set H) := by
    refine ⟨?_, ?_⟩
    · exact (isClosed_eq (hent 0 1) continuous_const).inter
        (isClosed_eq (hent 1 0) continuous_const)
    · rw [hopen]
      exact isOpen_ne_fun (hent 0 0) continuous_const
  exact hcl.connectedComponent_subset (one_mem _) hs

/-- `s w s⁻¹ = -w ∈ N(T)`, `s = diag(1, -1)`. -/
def negSwapN : monomial := sDiagN * swapN * sDiagN⁻¹

theorem unr_swapN_ne_unr_negSwapN : unr swapN ≠ unr negSwapN := by
  intro h
  have h1 := congrArg (fun φ : Z →* monomial ⋊[(1 : Z →* MulAut monomial)] Z =>
    (((φ (Multiplicative.ofAdd 1)).left : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp [negSwapN, swapN, sDiagN, sDiag, Matrix.mul_apply, Fin.sum_univ_two] at h1
  norm_num at h1

/-- A polynomial in `z`, `z⁻¹` is complex-differentiable at `1`. -/
theorem differentiableAt_eval_inv (P : MvPolynomial (Option (Fin 1 × Fin 1)) ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => MvPolynomial.eval (fun o => o.elim z⁻¹ fun _ => z) P) 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact DifferentiableAt.add hp hq
  | mul_X p o hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine DifferentiableAt.mul hp ?_
    cases o with
    | none => exact differentiableAt_inv one_ne_zero
    | some k => exact differentiableAt_id

/-- `z ↦ z̄` is not complex-differentiable at `1` (slope `1` along `ℝ`, `-1` along `i ℝ`). -/
theorem not_differentiableAt_conj : ¬ DifferentiableAt ℂ (starRingEnd ℂ) 1 := by
  intro h
  have hd := h.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => starRingEnd ℂ (y : ℂ)) (deriv (starRingEnd ℂ) 1) 1 :=
    HasDerivAt.comp_ofReal (by simpa using hd)
  have h1' : HasDerivAt (fun y : ℝ => starRingEnd ℂ (y : ℂ)) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp
  have hl : HasDerivAt (fun w : ℂ => 1 + w * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_const_add_iff 1).2
      (HasDerivAt.mul_const (hasDerivAt_id (0 : ℂ)) Complex.I)
  have h2 : HasDerivAt (fun y : ℝ => starRingEnd ℂ (1 + (y : ℂ) * Complex.I))
      (deriv (starRingEnd ℂ) 1 * Complex.I) 0 :=
    HasDerivAt.comp_ofReal (e := fun w => starRingEnd ℂ (1 + w * Complex.I))
      (HasDerivAt.comp (0 : ℂ) (by simpa using hd) hl)
  have h2' : HasDerivAt (fun y : ℝ => starRingEnd ℂ (1 + (y : ℂ) * Complex.I)) (-Complex.I) 0 := by
    have := (hasDerivAt_const_add_iff 1).2
      (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))) (-Complex.I))
    have hf : (fun y : ℝ => starRingEnd ℂ (1 + (y : ℂ) * Complex.I)) =
        fun x => 1 + ((id x : ℝ) : ℂ) * -Complex.I := by
      funext y; simp
    rw [hf]; simpa using this
  have e1 := h1.unique h1'
  have e2 := h2.unique h2'
  rw [e1, one_mul] at e2
  have := congrArg Complex.im e2
  norm_num at this

/-- `GL_1(ℂ)`, as the top subgroup of itself. -/
abbrev GL1hat : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := ⊤

/-- Entrywise complex conjugation on `1 × 1` matrices. -/
def conjMat : Matrix (Fin 1) (Fin 1) ℂ →* Matrix (Fin 1) (Fin 1) ℂ :=
  (starRingEnd ℂ).mapMatrix.toMonoidHom

/-- `z ↦ z̄` on `GL_1(ℂ)`. -/
def conjHom : GL1hat →* GL1hat where
  toFun h := ⟨Units.map conjMat (h : Matrix.GeneralLinearGroup (Fin 1) ℂ), Subgroup.mem_top _⟩
  map_one' := Subtype.ext (map_one (Units.map conjMat))
  map_mul' a b := Subtype.ext (map_mul (Units.map conjMat) a.1 b.1)

/-- `ρ(z, w) = (z̄, w)` on `ᴸGL_1 = GL_1(ℂ) × ℤ` (trivial action). -/
def conjEmb : GL1hat ⋊[(1 : Z →* MulAut GL1hat)] Z →* GL1hat ⋊[(1 : Z →* MulAut GL1hat)] Z :=
  SemidirectProduct.map conjHom (MonoidHom.id Z) fun _ => MonoidHom.ext fun _ => rfl

/-- `z ∈ ℂˣ` as a point of `GL_1(ℂ)`. -/
def unit1 (z : ℂˣ) : GL1hat :=
  ⟨⟨Matrix.of fun _ _ => (z : ℂ), Matrix.of fun _ _ => ((z⁻¹ : ℂˣ) : ℂ),
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩, Subgroup.mem_top _⟩

/-- The L-homomorphism `ᴸGL_1 → ᴸGL_2`, `(z, w) ↦ (z · 1₂, w)`, dual to
`det : GL_2 → GL_1` (`P_{ii} = X_{00}`, `P_{01} = P_{10} = 0`). -/
def scalarLHom : LHomomorphism (1 : Z →* MulAut GL2hat)
    (1 : Z →* MulAut (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ))) where
  toHom := SemidirectProduct.map scalarHom (MonoidHom.id Z) fun _ => MonoidHom.ext fun _ => rfl
  right_toHom _ := rfl
  continuous_toHom := (continuous_scalarHom.comp continuous_fst).prodMk continuous_snd
  isRegular := ⟨fun i j => if i = j then MvPolynomial.X (some (0, 0)) else 0, fun h i j => by
    fin_cases i <;> fin_cases j <;> simp [scalarHom, scalarMat]⟩

/-- Non-instance: a homomorphism not commuting with the projections to `W` is no L-homomorphism;
fails if the condition ⸢over `W`⸣ is dropped.
Catalogue: nt-def-langlands-functoriality-l-homomorphism-of-l-groups. -/
theorem not_exists_lHomomorphism_forgetW :
    ¬ ∃ ρ : LHomomorphism (1 : Z →* MulAut mu2) (1 : Z →* MulAut mu2), ρ.toHom = forgetW := by
  rintro ⟨ρ, hρ⟩
  have h := ρ.right_toHom (SemidirectProduct.inr (Multiplicative.ofAdd 1))
  rw [hρ] at h
  change (1 : Z) = Multiplicative.ofAdd 1 at h
  exact absurd (congrArg Multiplicative.toAdd h) (by simp)

/-- `φ_A` is a Langlands parameter for `A` a semisimple involution (or `1`).
Catalogue: nt-def-langlands-parameter. -/
theorem isLanglandsParameter_unr {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {A : Ghat} (h : A * A = 1) (hA : Module.End.IsSemisimple
      (Matrix.toLin' ((A : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))) :
    IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr A) := by
  refine ⟨continuous_of_discreteTopology, fun _ => rfl, fun x _ => ?_, fun M hM => by simp at hM⟩
  rw [unr_left]
  rcases zpow_eq_one_or_self h (Multiplicative.toAdd x) with h' | h' <;> rw [h']
  · simp
  · exact hA

theorem isLanglandsParameter_unr_sDiag : IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr sDiag) :=
  isLanglandsParameter_unr sDiag_mul_self isSemisimple_sDiag

theorem isLanglandsParameter_unr_one {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} :
    IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr (1 : Ghat)) :=
  isLanglandsParameter_unr (mul_one 1) (by simp)

/-- Test (Satake): for `G` split, unramified parameters are classified by the `Ĝ`-conjugacy class
of the image of Frobenius; fails if `Φ(G)` identifies `ψ = g · φ` instead of `g φ g⁻¹`.
Catalogue: nt-def-langlands-parameter. -/
theorem mk_unr_eq_mk_unr_iff {A B : GL2hat}
    (hA : IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr A))
    (hB : IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr B)) :
    (Quot.mk _ ⟨unr A, hA⟩ : LanglandsParameters 1 (MonoidHom.id Z) ∅) = Quot.mk _ ⟨unr B, hB⟩ ↔
      IsConj A B := by
  constructor
  · intro h
    have := congrArg (Quot.lift (fun φ : {φ // IsLanglandsParameter (1 : Z →* MulAut GL2hat)
        (MonoidHom.id Z) ∅ φ} => ConjClasses.mk (φ.1 (Multiplicative.ofAdd 1)).left)
      (fun a b (hab : ∃ g : GL2hat, ∀ x, b.1 x = .inl g * a.1 x * .inl g⁻¹) => by
        obtain ⟨g, hg⟩ := hab
        exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, by rw [hg]; simp⟩))) h
    simpa using ConjClasses.mk_eq_mk_iff_isConj.1 this
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    exact Quot.sound ⟨g, fun x => by ext <;> simp [← hg, conj_zpow]⟩

/-- `[φ_{diag(1,-1)}] ≠ [φ_1]` in `Φ(GL_2)` (a quotient identifying all parameters fails).
Catalogue: nt-def-langlands-parameter. -/
theorem mk_unr_sDiag_ne_mk_unr_one :
    (Quot.mk _ ⟨unr sDiag, isLanglandsParameter_unr_sDiag⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ≠
      Quot.mk _ ⟨unr 1, isLanglandsParameter_unr_one⟩ := by
  intro h
  have h1 := isConj_one_right.1 (((mk_unr_eq_mk_unr_iff (A := sDiag) (B := 1) _ _).1 h).symm)
  have hc := congrArg (fun g : GL2hat =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h1
  norm_num [sDiag] at hc

/-- Non-instance: a unipotent Frobenius image `[[1,1],[0,1]]` is not semisimple; fails if
semisimplicity is dropped. Catalogue: nt-def-langlands-parameter. -/
theorem not_isLanglandsParameter_unipotent :
    ¬ IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr unipotent) := by
  rintro ⟨-, -, hss, -⟩
  have := hss (Multiplicative.ofAdd 1) rfl
  simp only [unr_left, toAdd_ofAdd, zpow_one] at this
  exact not_isSemisimple_unipotent this

/-- Non-instance: if `ᴸG` itself is irrelevant, nothing is a parameter; fails if relevance is
dropped. Catalogue: nt-def-langlands-parameter. -/
theorem not_isLanglandsParameter_top (φ : Z →* GL2hat ⋊[(1 : Z →* MulAut GL2hat)] Z) :
    ¬ IsLanglandsParameter 1 (MonoidHom.id Z) {⊤} φ :=
  fun h => h.2.2.2 ⊤ rfl le_top

/-- Agreement: for the trivial action `Z(Ĝ)^Γ = Z(Ĝ)` (Mathlib's `Subgroup.center`); fails if the
centre is dropped (`Ĝ^Γ = Ĝ`). Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem invariantCenter_one {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} :
    invariantCenter (1 : Z →* MulAut Ghat) = Subgroup.center Ghat := by
  ext z
  exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_iInf.2 fun _ => rfl⟩⟩

/-- `Z(Ĝ)^Γ ⊆ S_φ` for every `φ`; fails if `Γ`-invariance is dropped.
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem invariantCenter_le_parameterCentralizer {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρ : Z →* MulAut Ghat}
    (φ : Z →* Ghat ⋊[ρ] Z) : invariantCenter ρ ≤ parameterCentralizer φ := by
  intro z hz
  refine Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)
  rintro _ ⟨x, rfl⟩
  have h1 : ρ (φ x).right z = z := Subgroup.mem_iInf.1 hz.2 (φ x).right
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, h1]
    exact Subgroup.mem_center_iff.1 hz.1 _
  · simp

/-- `S_{φ_A} = Cent(A, Ĝ)` (Mathlib's `Subgroup.centralizer`); fails if only `φ(1)` is
centralised. Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem parameterCentralizer_unr {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (A : Ghat) : parameterCentralizer (unr A) = Subgroup.centralizer {A} := by
  ext g
  simp only [parameterCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
    Set.forall_mem_range, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    simpa using congrArg SemidirectProduct.left (h (Multiplicative.ofAdd 1))
  · intro h x
    refine SemidirectProduct.ext ?_ ?_
    · simpa using (Commute.zpow_left h (Multiplicative.toAdd x)).eq
    · simp

/-- `u ∉ S_{φ_{diag(1,-1)}}`. Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem unipotent_not_mem_parameterCentralizer : unipotent ∉ parameterCentralizer (unr sDiag) := by
  rw [parameterCentralizer_unr, Subgroup.mem_centralizer_singleton_iff]
  intro h
  have hc := congrArg (fun g : GL2hat =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  norm_num [unipotent, sDiag, Matrix.mul_apply, Fin.sum_univ_two] at hc

/-- `S̄_φ` is trivial when `Ĝ` is commutative with trivial action (`S_φ ⊆ Z(Ĝ)^Γ`); fails if the
quotient by `Z(Ĝ)^Γ` is dropped. Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem subsingleton_parameterComponentGroup_of_comm {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} (hc : ∀ a b : Ghat, a * b = b * a)
    (φ : Z →* Ghat ⋊[(1 : Z →* MulAut Ghat)] Z) : Subsingleton (ParameterComponentGroup φ) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine QuotientGroup.eq.2 (Subgroup.subset_normalClosure (Or.inr ?_))
  rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, invariantCenter_one]
  exact Subgroup.mem_center_iff.2 fun g => hc g _

/-- `S̄_φ = 1` for `Ĝ = μ₂` (finite, so `π₀(S_φ) = μ₂`: the quotient by `Z(Ĝ)^Γ` kills it).
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem subsingleton_parameterComponentGroup_mu2 :
    Subsingleton (ParameterComponentGroup (unr (1 : mu2))) :=
  subsingleton_parameterComponentGroup_of_comm mu2_comm _

/-- `R_φ = 1` when `S_φ°` is trivial (every component acts innerly on the trivial group); fails if
the inner-automorphism quotient is dropped. Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem subsingleton_rGroup_of_connectedComponent_eq_bot {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρ : Z →* MulAut Ghat}
    (φ : Z →* Ghat ⋊[ρ] Z) (h : Subgroup.connectedComponentOfOne (parameterCentralizer φ) = ⊥) :
    Subsingleton (RGroup φ) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨1, Subgroup.one_mem _, fun x hx => ?_⟩)
  rw [h, Subgroup.mem_bot] at hx
  subst hx
  simp

/-- `R_φ = 1` for `Ĝ = μ₂` (commutative: every component acts trivially).
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem subsingleton_rGroup_mu2 : Subsingleton (RGroup (unr (1 : mu2))) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨1, Subgroup.one_mem _, fun x _ => ?_⟩)
  have hx : (a⁻¹ * b) * x * (a⁻¹ * b)⁻¹ = x := by
    rw [mul_inv_eq_iff_eq_mul]; exact Subtype.ext (mu2_comm _ _)
  rw [hx]
  simp

theorem mem_parameterCentralizer_phiN (g : monomial) : g ∈ parameterCentralizer phiN := by
  rw [parameterCentralizer_unr, Subgroup.mem_centralizer_singleton_iff, mul_one, one_mul]

/-- The torus `T ≤ S_φ = N(T)`. -/
abbrev torusS : Subgroup (parameterCentralizer phiN) :=
  diagN.comap (parameterCentralizer phiN).subtype

theorem continuous_entryS (i j : Fin 2) : Continuous fun s : parameterCentralizer phiN =>
    (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem i j

/-- `S_φ° ≤ T` for `Ĝ = N(T)`: `T` is clopen in `N(T)` (closed: the off-diagonal entries vanish;
open: the `(0, 0)` entry is nonzero). -/
theorem connectedComponentOfOne_le_torusS :
    Subgroup.connectedComponentOfOne (parameterCentralizer phiN) ≤ torusS := by
  intro s hs
  have hopen : (torusS : Set (parameterCentralizer phiN)) = {s : parameterCentralizer phiN |
      (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0} := by
    ext s
    have hd := det_ne_zero_GL ((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    rw [Matrix.det_fin_two] at hd
    rcases (s : monomial).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Subgroup.mem_comap, Subgroup.coe_subtype]
      refine ⟨fun _ h => ?_, fun _ => ⟨h1, h2⟩⟩
      simp [h, h1] at hd
    · simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Subgroup.mem_comap, Subgroup.coe_subtype]
      refine ⟨fun h => ?_, fun h => absurd h1 h⟩
      simp [h.1, h1, h2] at hd
  have hcl : IsClopen (torusS : Set (parameterCentralizer phiN)) := by
    refine ⟨?_, ?_⟩
    · exact (isClosed_eq (continuous_entryS 0 1) continuous_const).inter
        (isClosed_eq (continuous_entryS 1 0) continuous_const)
    · rw [hopen]
      exact isOpen_ne_fun (continuous_entryS 0 0) continuous_const
  exact hcl.connectedComponent_subset (one_mem torusS) hs

/-- `Z(Ĝ)^Γ ∩ S_φ ≤ T` for `Ĝ = N(T)`: a central element commutes with `diag(1, -1)`. -/
theorem invariantCenter_subgroupOf_le_torusS :
    (invariantCenter (1 : Z →* MulAut monomial)).subgroupOf (parameterCentralizer phiN) ≤
      torusS := by
  intro s hs
  rw [Subgroup.mem_subgroupOf, invariantCenter_one] at hs
  have h := congrArg (fun g : monomial =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    (Subgroup.mem_center_iff.1 hs sDiagN)
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [sDiagN, sDiag, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  rw [Subgroup.mem_comap]
  simp only [Subgroup.coe_subtype]
  exact ⟨by linear_combination h01 / 2, by linear_combination -h10 / 2⟩

/-- The swap, as an element of `S_φ = N(T)`. -/
def swapS : parameterCentralizer phiN := ⟨swapN, mem_parameterCentralizer_phiN _⟩

theorem swapS_not_mem_torusS : swapS ∉ torusS := fun h => by
  have h1 := h.1
  simp [swapS, swapN] at h1

/-- `diag(1 + i, 1) ∈ S_φ°`. -/
def xS : parameterCentralizer phiN := ⟨diagPathN 1, mem_parameterCentralizer_phiN _⟩

theorem xS_mem_connectedComponentOfOne :
    xS ∈ Subgroup.connectedComponentOfOne (parameterCentralizer phiN) := by
  let γ : ℝ → parameterCentralizer phiN := fun t => ⟨diagPathN t, mem_parameterCentralizer_phiN _⟩
  have hγ : Continuous γ := continuous_diagPathN.subtype_mk _
  exact (isPreconnected_range hγ).subset_connectedComponent
    ⟨0, Subtype.ext diagPathN_zero⟩ ⟨1, rfl⟩

theorem torusS_comm {a b : parameterCentralizer phiN} (ha : a ∈ torusS) (hb : b ∈ torusS) :
    a * b = b * a := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only [Subgroup.coe_subtype] at ha1 ha2 hb1 hb2
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2, mul_comm]

/-- For `Ĝ = N(T) ≤ GL_2(ℂ)` (monomial matrices), trivial action, `φ = φ_1`: `S_φ = N(T)`,
`S_φ° = T`, `Z(Ĝ)^Γ` the scalars, so the swap `w` is nontrivial in `S̄_φ = N(T)/T ≅ ℤ/2`; fails if
`S̄_φ` is the quotient by all of `S_φ`. Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem mk_swap_ne_one_parameterComponentGroup :
    (QuotientGroup.mk swapS : ParameterComponentGroup phiN) ≠ 1 := by
  intro h
  refine swapS_not_mem_torusS
    (Subgroup.normalClosure_le_normal ?_ ((QuotientGroup.eq_one_iff _).1 h))
  rintro s (hs | hs)
  · exact connectedComponentOfOne_le_torusS hs
  · exact invariantCenter_subgroupOf_le_torusS hs

/-- In the same model the swap is nontrivial in `R_φ ≅ ℤ/2`: for
`x = diag(1 + i, 1) ∈ S_φ°`, `(w x w⁻¹)⁻¹ x = diag(1 + i, (1 + i)⁻¹)` is not scalar, while `Int(t)`,
`t ∈ S_φ° = T`, is trivial on `T`; fails if `R_φ` is the quotient by all of `S_φ`.
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
theorem mk_swap_ne_one_rGroup : (QuotientGroup.mk swapS : RGroup phiN) ≠ 1 := by
  intro h
  refine swapS_not_mem_torusS
    (Subgroup.normalClosure_le_normal ?_ ((QuotientGroup.eq_one_iff _).1 h))
  rintro s ⟨t, ht, hx⟩
  by_contra hs
  have hxT := connectedComponentOfOne_le_torusS xS_mem_connectedComponentOfOne
  have hz := hx xS xS_mem_connectedComponentOfOne
  have hc : Commute t xS := torusS_comm (connectedComponentOfOne_le_torusS ht) hxT
  rw [hc.mul_inv_cancel, invariantCenter_one] at hz
  have hy : s * xS * s⁻¹ ∈ torusS := Subgroup.Normal.conj_mem inferInstance xS hxT s
  have e1 : s * xS * s⁻¹ * s = s * xS := inv_mul_cancel_right _ _
  have e2 : s * xS * s⁻¹ * ((s * xS * s⁻¹)⁻¹ * xS) = xS := mul_inv_cancel_left _ _
  have e3 := Subgroup.mem_center_iff.1 hz swapN
  generalize (s * xS * s⁻¹)⁻¹ * xS = z at hz e2 e3
  generalize s * xS * s⁻¹ = y at hy e1 e2
  obtain ⟨hy1, hy2⟩ := hy
  simp only [Subgroup.coe_subtype] at hy1 hy2
  have hsa : (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ∧
      (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 :=
    (s : monomial).2.resolve_left fun hd => hs hd
  have hd := det_ne_zero_GL ((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ)
  rw [Matrix.det_fin_two, hsa.1, hsa.2] at hd
  have hs01 : (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := fun h0 => hd (by simp [h0])
  have hs10 : (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := fun h0 => hd (by simp [h0])
  have M := fun (a b c : parameterCentralizer phiN) (e : a * b = c) => congrArg (fun g :
    parameterCentralizer phiN => (((g : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) e
  have E1 := M _ _ _ e1
  have E2 := M _ _ _ e2
  have E3 := congrArg (fun g : monomial =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) e3
  have a1 := congrFun (congrFun E1 0) 1
  have a2 := congrFun (congrFun E1 1) 0
  have a3 := congrFun (congrFun E2 0) 0
  have a4 := congrFun (congrFun E2 1) 1
  have a5 := congrFun (congrFun E3 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, hy1, hy2, hsa.1, hsa.2, xS, diagPathN, diagPath,
    diagUnit, pathUnit, swapN] at a1 a2 a3 a4 a5
  rw [mul_right_cancel₀ hs01 (a1.trans (one_mul _).symm), one_mul] at a3
  rw [mul_right_cancel₀ hs10 (a2.trans (mul_comm _ _)), a5, a3] at a4
  simp [Complex.ext_iff] at a4

/-- Every parameter of a commutative `Ĝ` with trivial action is elliptic.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem isEllipticHom_of_comm {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (hc : ∀ a b : Ghat, a * b = b * a) (φ : Z →* Ghat ⋊[(1 : Z →* MulAut Ghat)] Z) :
    IsEllipticHom φ := by
  intro s _
  rw [invariantCenter_one]
  exact Subgroup.mem_center_iff.2 fun g => hc g s

/-- Non-instance: a parameter trivial on `Ĝ = GL_2(ℂ)` is not elliptic (`S_φ° = GL_2(ℂ)`; the
path `diag(1 + t i, 1)` leaves the centre); fails if the inclusion is reversed.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem not_isEllipticHom_of_left_eq_one (φ : Z →* GL2hat ⋊[(1 : Z →* MulAut GL2hat)] Z)
    (h : ∀ x, (φ x).left = 1) : ¬ IsEllipticHom φ := by
  intro hell
  have hmem : ∀ g : GL2hat, g ∈ parameterCentralizer φ := fun g =>
    Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 (by
      rintro _ ⟨x, rfl⟩
      ext <;> simp [h]))
  let γ : ℝ → parameterCentralizer φ := fun t => ⟨diagPath t, hmem _⟩
  have hγ : Continuous γ := continuous_diagPath.subtype_mk _
  have h1 : γ 1 ∈ Subgroup.connectedComponentOfOne (parameterCentralizer φ) :=
    (isPreconnected_range hγ).subset_connectedComponent
      ⟨0, Subtype.ext diagPath_zero⟩ ⟨1, rfl⟩
  have hz := (hell _ h1).1
  have hc := congrArg (fun g : GL2hat =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (Subgroup.mem_center_iff.1 hz unipotent)
  simp [γ, diagPath, diagUnit, pathUnit, unipotent, Matrix.mul_apply, Fin.sum_univ_two] at hc

/-- The trivial unramified parameter of `GL_2` is not elliptic.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem not_isEllipticHom_unr_one : ¬ IsEllipticHom (unr (1 : GL2hat)) :=
  not_isEllipticHom_of_left_eq_one _ fun x => by simp

/-- `φ_A`, `A` an involution, has finite image, so is tempered.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem mk_unr_mem_temperedParameters {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {A : Ghat} (h : A * A = 1)
    (hA : IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr A)) :
    (Quot.mk _ ⟨unr A, hA⟩ : LanglandsParameters 1 (MonoidHom.id Z) ∅) ∈
      temperedParameters 1 (MonoidHom.id Z) ∅ := by
  refine ⟨_, rfl, ?_⟩
  show IsCompact (closure (Set.range fun x => (unr A x).left))
  have hsub : Set.range (fun x => (unr A x).left) ⊆ {1, A} := by
    rintro _ ⟨x, rfl⟩
    rcases zpow_eq_one_or_self h (Multiplicative.toAdd x) with h' | h' <;> simp [h']
  have hf := (Set.toFinite ({1, A} : Set Ghat)).subset hsub
  rw [hf.isClosed.closure_eq]
  exact hf.isCompact

/-- `φ_{diag(1,-1)} ∈ Φ_temp(GL_2)` (its image in `ᴸG`, unlike its projection to `Ĝ`, is
not relatively compact). Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem mk_unr_sDiag_mem_temperedParameters :
    (Quot.mk _ ⟨unr sDiag, isLanglandsParameter_unr_sDiag⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∈ temperedParameters 1 (MonoidHom.id Z) ∅ :=
  mk_unr_mem_temperedParameters sDiag_mul_self _

/-- `φ_{diag(2,1)}` is a Langlands parameter of `GL_2`: every `diag(2^k, 1)` is semisimple.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem isLanglandsParameter_unr_diagTwo :
    IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr diagTwo) := by
  refine ⟨continuous_of_discreteTopology, fun _ => rfl, fun x _ => ?_, fun M hM => by simp at hM⟩
  rw [unr_left, diagTwo_zpow_val]
  exact isSemisimple_diag _

/-- `[φ_{diag(2,1)}] ∉ Φ_temp(GL_2)`: on every representative `tr φ(Frob^n) = 2^n + 1` is
unbounded, so no projection to `Ĝ` has compact closure; fails if the compactness clause is dropped
(`Φ_temp = Φ`). Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem mk_unr_diagTwo_not_mem_temperedParameters :
    (Quot.mk _ ⟨unr diagTwo, isLanglandsParameter_unr_diagTwo⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∉ temperedParameters 1 (MonoidHom.id Z) ∅ := by
  rintro ⟨ψ, hψ, hK⟩
  have htr := congrArg (Quot.lift (fun φ : {φ // IsLanglandsParameter (1 : Z →* MulAut GL2hat)
      (MonoidHom.id Z) ∅ φ} => fun x => reTrace (φ.1 x).left)
    (fun a b (hab : ∃ g : GL2hat, ∀ x, b.1 x = .inl g * a.1 x * .inl g⁻¹) => by
      obtain ⟨g, hg⟩ := hab
      funext x
      rw [hg]
      simpa using (reTrace_conj g (a.1 x).left).symm)) hψ
  obtain ⟨C, hC⟩ := (hK.image continuous_reTrace).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hmem : reTrace (ψ.1 (Multiplicative.ofAdd (n : ℤ))).left ∈
      reTrace '' closure (Set.range fun x => (ψ.1 x).left) :=
    ⟨_, subset_closure ⟨_, rfl⟩, rfl⟩
  have hval : reTrace (ψ.1 (Multiplicative.ofAdd (n : ℤ))).left = 2 ^ n + 1 := by
    have := congrFun htr (Multiplicative.ofAdd (n : ℤ))
    simp only at this
    rw [this, unr_left, toAdd_ofAdd, reTrace_diagTwo_pow]
  have := hC hmem
  rw [hval] at this
  linarith

/-- For `Ĝ = μ₂` every parameter is discrete; fails if ellipticity is inverted.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem mk_unr_one_mem_discreteParameters_mu2 :
    (Quot.mk _ ⟨unr (1 : mu2), isLanglandsParameter_unr_one⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∈ discreteParameters 1 (MonoidHom.id Z) ∅ :=
  ⟨_, rfl, isEllipticHom_of_comm mu2_comm _⟩

/-- The trivial unramified parameter of `GL_2` is not discrete.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
theorem mk_unr_one_not_mem_discreteParameters :
    (Quot.mk _ ⟨unr (1 : GL2hat), isLanglandsParameter_unr_one⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∉ discreteParameters 1 (MonoidHom.id Z) ∅ := by
  rintro ⟨ψ, hψ, hell⟩
  refine not_isEllipticHom_of_left_eq_one ψ.1 ?_ hell
  have := congrArg (Quot.lift (fun φ : {φ // IsLanglandsParameter (1 : Z →* MulAut GL2hat)
      (MonoidHom.id Z) ∅ φ} => ∀ x, (φ.1 x).left = 1)
    (fun a b (hab : ∃ g : GL2hat, ∀ x, b.1 x = .inl g * a.1 x * .inl g⁻¹) => by
      obtain ⟨g, hg⟩ := hab
      exact propext ⟨fun ha x => by rw [hg]; simp [ha], fun hb x => by
        have hx := hb x
        rw [hg] at hx
        simpa using hx⟩)) hψ
  have h2 : ∀ x, ((unr (1 : GL2hat)) x).left = 1 := fun x => by simp
  exact cast this.symm h2

/-- `f'(φ') = 3 f_G(τ₀) - f_G(τ₁)` gives `Δ(φ', τ₀) = 3`, `Δ(φ', τ₁) = -1`; fails under a
sign flip. Catalogue: nt-def-spectral-transfer-factor. -/
theorem spectralTransferFactor_tr2 :
    spectralTransferFactor fG2 linearIndependent_fG2 tr2 tr2_mem_span () 0 = 3 ∧
      spectralTransferFactor fG2 linearIndependent_fG2 tr2 tr2_mem_span () 1 = -1 := by
  have h : spectralTransferFactor fG2 linearIndependent_fG2 tr2 tr2_mem_span () =
      Finsupp.single 0 3 - Finsupp.single 1 1 :=
    linearIndependent_fG2.repr_eq (by simp [tr2])
  rw [h]
  simp

/-- `f'_gr(φ') = f'(φ')` on `H_cusp(G, ζ)` when `Δ` is the elliptic spectral transfer factor; fails
under a sign flip of `Δ` or with the coefficient dropped from `f'_gr`.
Catalogue: nt-con-the-spectral-transfer-f-gr-of-a-general-function-f. -/
theorem gradedTransfer_spectralTransferFactor {V Φ' T : Type*} [AddCommGroup V] [Module ℂ V]
    (fG : T → Module.Dual ℂ V) (hfG : LinearIndependent ℂ fG) (tr : Φ' → Module.Dual ℂ V)
    (htr : ∀ φ', tr φ' ∈ Submodule.span ℂ (Set.range fG)) (f : V) (φ' : Φ') :
    gradedTransfer (spectralTransferFactor fG hfG tr htr) fG f φ' = tr φ' f := by
  have h : Finsupp.linearCombination ℂ fG (hfG.repr ⟨tr φ', htr φ'⟩) = tr φ' :=
    hfG.linearCombination_repr _
  rw [gradedTransfer, spectralTransferFactor]
  conv_rhs => rw [← h, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

/-- `Δ = 2·[τ₀]`, `f = (3, 5)`: `f'_gr(φ') = 2 · 3 = 6` (not `3` without the coefficient).
Catalogue: nt-con-the-spectral-transfer-f-gr-of-a-general-function-f. -/
theorem gradedTransfer_example :
    gradedTransfer (fun _ : Unit => Finsupp.single (0 : Fin 2) (2 : ℂ)) fG2 ![3, 5] () = 6 := by
  norm_num [gradedTransfer, fG2]

/-- Degenerate: `Δ_{G'}(φ', τ) = 0` when `M'₀` is not an endoscopic group of `M`.
Catalogue: nt-def-spectral-transfer-factor. -/
theorem spectralTransferFactorExt_none {ℳ' ℳ : Type*} {E : ℳ' → ℳ → Type*} {Φ₂ : ℳ' → Type*}
    {T₂ W₂ : ℳ → Type*} [∀ M, Group (W₂ M)] [∀ M, Fintype (W₂ M)] [∀ M, MulAction (W₂ M) (T₂ M)]
    (ΔM : ∀ {M' M}, E M' M → Φ₂ M' → T₂ M → ℂ) (φ' : Σ M', Φ₂ M') (τ : Σ M, T₂ M) :
    spectralTransferFactorExt (E := E) (Φ₂ := Φ₂) (T₂ := T₂) (W₂ := W₂)
      (fun _ _ => none) ΔM φ' τ = 0 := rfl

/-- With `W(M) = S_2` and `Δ_M ≡ 1`, `Δ_{G'}(φ', τ) = |W(M)| = 2`; fails if the Weyl sum
is dropped. Catalogue: nt-def-spectral-transfer-factor. -/
theorem spectralTransferFactorExt_perm :
    spectralTransferFactorExt (ℳ' := Unit) (ℳ := Unit) (E := fun _ _ => Unit)
      (Φ₂ := fun _ => Unit) (T₂ := fun _ => Fin 2) (W₂ := fun _ => Equiv.Perm (Fin 2))
      (fun _ _ => some ()) (fun _ _ _ => 1) ⟨(), ()⟩ ⟨(), 0⟩ = 2 := by
  simp [spectralTransferFactorExt, Fintype.card_perm]

/-- `Δ(s, π) = 6`, `Δ(s, π₁) = 2` give `⟨s, π⟩_{π₁} = 3`; fails if the ratio is inverted.
Catalogue: nt-def-langlands-shelstad-packet-character-correspondence. -/
theorem packetPairing_example :
    packetPairing (φ := unr (1 : mu2)) (fun _ π => if π = (0 : Fin 2) then (2 : ℂ) else 6) 0 1 1 =
      3 := by
  norm_num [packetPairing]

/-- The base point pairs to `1`: `⟨s, π₁⟩_{π₁} = 1`.
Catalogue: nt-def-langlands-shelstad-packet-character-correspondence. -/
theorem packetPairing_self {Pt : Type*} {φ : Z →* mu2 ⋊[(1 : Z →* MulAut mu2)] Z}
    (Δ : ParameterComponentGroup φ → Pt → ℂ) (π₁ : Pt) (s : ParameterComponentGroup φ)
    (h : Δ s π₁ ≠ 0) : packetPairing Δ π₁ s π₁ = 1 :=
  mul_inv_cancel₀ h

/-- Agreement: an elliptic L-embedding is injective (`Function.Injective`); fails if injectivity
is dropped. Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem injective_of_isEllipticLEmbedding {m : ℕ}
    {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)} {E : Type*} [Group E]
    {e : GroupExtension Hhat E Z} {σ : e.Section} {ρ : E →* mu2 ⋊[(1 : Z →* MulAut mu2)] Z}
    (h : IsEllipticLEmbedding e σ ρ) : Function.Injective ρ :=
  h.1

/-- `w ↦ (a^w, w)`, `a ∈ μ₂`, is an elliptic L-embedding of `G'^ = ℤ` (`Ĝ' = 1`).
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem isEllipticLEmbedding_unr (a : mu2) : IsEllipticLEmbedding trivExt trivSec (unr a) := by
  refine ⟨unr_injective a, ?_, fun _ => rfl, isEllipticHom_of_comm mu2_comm _,
    ⟨fun _ _ => 1, fun h i j => ?_⟩⟩
  · have hf : (fun x : (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) × Z =>
        ((unr a (trivExt.inl x.1 * trivSec x.2)).left,
          (unr a (trivExt.inl x.1 * trivSec x.2)).right)) =
        (fun w : Z => ((unr a w).left, (unr a w).right)) ∘ Prod.snd :=
      funext fun x => by simp [trivExt]; exact ⟨rfl, rfl⟩
    rw [hf]
    exact continuous_of_discreteTopology.comp continuous_snd
  · fin_cases i; fin_cases j; simp [trivExt]

/-- For `Ĝ = μ₂`, `Ĝ'` trivial, `w ↦ (1, w)` and `w ↦ ((-1)^w, w)` are distinct classes
in (A.1)* (conjugation in `μ₂` is trivial); fails if the projection `G'^ → W` is not the
extension's. Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem mk_unr_one_ne_mk_unr_negOne2 :
    (Quot.mk _ ⟨unr 1, isEllipticLEmbedding_unr 1⟩ :
      EllipticLEmbeddings (1 : Z →* MulAut mu2) trivExt trivSec heTriv) ≠
      Quot.mk _ ⟨unr negOne2, isEllipticLEmbedding_unr negOne2⟩ := by
  intro h
  have := congrArg (Quot.lift (fun ρ : {ρ : Z →* mu2 ⋊[(1 : Z →* MulAut mu2)] Z //
      IsEllipticLEmbedding trivExt trivSec ρ} => (ρ.1 (Multiplicative.ofAdd 1)).left)
    (fun a b (hab : ∃ g : mu2, ∀ x, b.1 x = .inl g * a.1 x * .inl g⁻¹) => by
      obtain ⟨g, hg⟩ := hab
      rw [hg]
      show _ = g * (a.1 _).left * g⁻¹
      rw [mu2_comm g, mul_inv_cancel_right])) h
  exact one_ne_negOne2 (by simpa using this)

/-- Non-instance: `(a, w) ↦ (1, w)` on `ᴸμ₂ = μ₂ × ℤ` is not injective.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem not_isEllipticLEmbedding_snd :
    ¬ IsEllipticLEmbedding (SemidirectProduct.toGroupExtension (1 : Z →* MulAut mu2))
      (SemidirectProduct.inr_splitting _).toSection
      ((unr (1 : mu2)).comp SemidirectProduct.rightHom) := by
  rintro ⟨hinj, -⟩
  have := @hinj (SemidirectProduct.inl negOne2) 1 (by simp)
  exact one_ne_negOne2 (by simpa using (congrArg SemidirectProduct.left this).symm)

/-- Non-instance: the L-embedding `w ↦ (1, w)` into `ᴸGL_2` is not elliptic.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem not_isEllipticLEmbedding_GL2 : ¬ IsEllipticLEmbedding trivExt trivSec (unr (1 : GL2hat)) :=
  fun h => not_isEllipticHom_unr_one h.2.2.2.1

/-- Non-instance: `ρ(z, w) = (z̄, w)` on `ᴸGL_1` (injective, continuous, over `W`, elliptic since
`GL_1` is commutative) is not an L-embedding: `z̄` is no polynomial in `z`, `z⁻¹` (those are
complex-differentiable at `1`, `z ↦ z̄` is not); fails if algebraicity on `Ĝ'` is dropped.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem not_isEllipticLEmbedding_conj :
    ¬ IsEllipticLEmbedding (ρG := (1 : Z →* MulAut GL1hat))
      (SemidirectProduct.toGroupExtension (1 : Z →* MulAut GL1hat))
      (SemidirectProduct.inr_splitting _).toSection conjEmb := by
  rintro ⟨-, -, -, -, P, hP⟩
  have key : ∀ z : ℂ, z ≠ 0 →
      MvPolynomial.eval (fun o => o.elim z⁻¹ fun _ => z) (P 0 0) = starRingEnd ℂ z := by
    intro z hz
    have h := hP (unit1 (Units.mk0 z hz)) 0 0
    have hf : (fun o : Option (Fin 1 × Fin 1) => o.elim
        (((Matrix.GeneralLinearGroup.det ((unit1 (Units.mk0 z hz) : GL1hat) :
          Matrix.GeneralLinearGroup (Fin 1) ℂ))⁻¹ : ℂˣ) : ℂ)
        fun k => (((unit1 (Units.mk0 z hz) : GL1hat) : Matrix.GeneralLinearGroup (Fin 1) ℂ) :
          Matrix (Fin 1) (Fin 1) ℂ) k.1 k.2) = fun o => o.elim z⁻¹ fun _ => z := by
      funext o
      rcases o with _ | ⟨i, j⟩
      · simp [unit1, Matrix.GeneralLinearGroup.val_det_apply]
      · simp [unit1]
    rw [hf] at h
    rw [← h]
    simp [conjEmb, conjHom, conjMat, unit1, SemidirectProduct.toGroupExtension_inl]
  apply not_differentiableAt_conj
  refine (differentiableAt_eval_inv (P 0 0)).congr_of_eventuallyEq ?_
  exact (eventually_ne_nhds one_ne_zero).mono fun z hz => (key z hz).symm

/-- Characterisation: for `G'^ = ᴸG'` with the section `inr` (the product topology of `Ĝ' × W`),
the elliptic L-embeddings of (A.1)* are exactly the injective elliptic L-homomorphisms
`ᴸG' → ᴸG` of (A.1); fails if injectivity, the projection or algebraicity is changed.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem isEllipticLEmbedding_toGroupExtension_iff {W : Type*} [Group W] [TopologicalSpace W]
    {n m : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)} {ρG : W →* MulAut Ghat}
    {ρH : W →* MulAut Hhat} (ρ : Hhat ⋊[ρH] W →* Ghat ⋊[ρG] W) :
    IsEllipticLEmbedding (SemidirectProduct.toGroupExtension ρH)
        (SemidirectProduct.inr_splitting ρH).toSection ρ ↔
      Function.Injective ρ ∧ IsEllipticHom ρ ∧ ∃ L : LHomomorphism ρG ρH, L.toHom = ρ := by
  have hmk : ∀ x : Hhat × W, (SemidirectProduct.toGroupExtension ρH).inl x.1 *
      (SemidirectProduct.inr_splitting ρH).toSection x.2 = ⟨x.1, x.2⟩ := fun x =>
    SemidirectProduct.inl_left_mul_inr_right ⟨x.1, x.2⟩
  simp only [IsEllipticLEmbedding, hmk]
  constructor
  · rintro ⟨hinj, hc, hr, hell, hP⟩
    exact ⟨hinj, hell, ⟨⟨ρ, hr, hc, hP⟩, rfl⟩⟩
  · rintro ⟨hinj, hell, L, rfl⟩
    exact ⟨hinj, L.continuous_toHom, L.right_toHom, hell, L.isRegular⟩

/-- For `Ĝ = N(T)` with trivial action, `φ_A` is elliptic when `A₀₁ ≠ 0`: `S_φ° ≤ T`, and a diagonal
matrix commuting with `A` is scalar, hence central (for `A = w`, `S_φ = {a, a w}`).
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem isEllipticHom_unr_monomial {A : monomial}
    (hA : ((A : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0) :
    IsEllipticHom (unr A) := by
  intro s hs
  rw [invariantCenter_one]
  obtain ⟨h01, h10⟩ := connectedComponentOfOne_le_diagN _ hs
  simp only [Subgroup.coe_subtype] at h01 h10
  have hc := Subgroup.mem_centralizer_singleton_iff.1
    ((parameterCentralizer_unr A).le (s : parameterCentralizer (unr A)).2)
  have e := congrFun (congrFun (congrArg (fun g : monomial =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) hc) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01] at e
  have h11 : (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (((s : monomial) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    mul_left_cancel₀ hA (e.symm.trans (mul_comm _ _))
  refine Subgroup.mem_center_iff.2 fun g => ?_
  apply Subtype.ext; apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h11, mul_comm]

/-- `φ_w` is elliptic for `Ĝ = N(T)`, `w` the swap.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem isEllipticHom_unr_swapN : IsEllipticHom (unr swapN) :=
  isEllipticHom_unr_monomial (by simp [swapN])

/-- `φ_{s w s⁻¹}` is elliptic for `Ĝ = N(T)`.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem isEllipticHom_unr_negSwapN : IsEllipticHom (unr negSwapN) :=
  isEllipticHom_unr_monomial (by
    simp [negSwapN, swapN, sDiagN, sDiag, Matrix.mul_apply, Fin.sum_univ_two])

/-- `φ_A : w ↦ (A^w, w)` is an elliptic L-embedding of `G'^ = ℤ` (`Ĝ' = 1`) whenever it is
elliptic. Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem isEllipticLEmbedding_unr_of_isEllipticHom {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {A : Ghat}
    (h : IsEllipticHom (unr A)) : IsEllipticLEmbedding trivExt trivSec (unr A) := by
  refine ⟨unr_injective A, ?_, fun _ => rfl, h,
    ⟨fun i j => MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j), fun h i j => ?_⟩⟩
  · have hf : (fun x : (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) × Z =>
        ((unr A (trivExt.inl x.1 * trivSec x.2)).left,
          (unr A (trivExt.inl x.1 * trivSec x.2)).right)) =
        (fun w : Z => ((unr A w).left, (unr A w).right)) ∘ Prod.snd :=
      funext fun x => by simp [trivExt]; exact ⟨rfl, rfl⟩
    rw [hf]
    exact continuous_of_discreteTopology.comp continuous_snd
  · simp [trivExt]

theorem isEllipticLEmbedding_unr_swapN : IsEllipticLEmbedding trivExt trivSec (unr swapN) :=
  isEllipticLEmbedding_unr_of_isEllipticHom isEllipticHom_unr_swapN

theorem isEllipticLEmbedding_unr_negSwapN :
    IsEllipticLEmbedding trivExt trivSec (unr negSwapN) :=
  isEllipticLEmbedding_unr_of_isEllipticHom isEllipticHom_unr_negSwapN

/-- For `Ĝ = N(T)` with trivial action and `G'^ = ℤ`, the elliptic L-embeddings `φ_w` and
`φ_{s w s⁻¹}` (`s = diag(1, -1)`) are distinct homomorphisms with the same class in (A.1)*; fails
if the `Ĝ`-orbit relation is replaced by equality.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
theorem mk_unr_swapN_eq_mk_unr_negSwapN :
    unr swapN ≠ unr negSwapN ∧
      (Quot.mk _ ⟨unr swapN, isEllipticLEmbedding_unr_swapN⟩ :
        EllipticLEmbeddings (1 : Z →* MulAut monomial) trivExt trivSec heTriv) =
        Quot.mk _ ⟨unr negSwapN, isEllipticLEmbedding_unr_negSwapN⟩ :=
  ⟨unr_swapN_ne_unr_negSwapN,
    Quot.sound ⟨sDiagN, fun x => SemidirectProduct.ext (by simp [negSwapN, conj_zpow]) (by simp)⟩⟩

end Endoscopy.SpectralTransferSanity

namespace ComplementaryLemmas.StableMultiplicity

open Endoscopy Endoscopy.SpectralTransferSanity Matrix

section General

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
  {L : Type*} [Group L] [TopologicalSpace L] {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))}
  {X : Set (LanglandsParameters ρG pr irr)} {Pt Γr : Type*} {Pt₂ : Set Pt} {Θ : Pt → Γr → ℂ}
  {st : Γr → Γr → Prop}

theorem mem_lPacket {m : StableMultiplicity X Pt₂ Θ st} {φ π} : π ∈ m.lPacket φ ↔ 0 < m.d φ π := by
  rw [StableMultiplicity.lPacket, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

/-- The multiplicities, as complex coefficients, are a stable combination. -/
theorem stable_cast (m : StableMultiplicity X Pt₂ Θ st) (φ) {γ γ' : Γr} (h : st γ γ') :
    (((m.d φ).mapRange ((↑) : ℕ → ℂ) Nat.cast_zero).sum fun π z => z * Θ π γ) =
      ((m.d φ).mapRange ((↑) : ℕ → ℂ) Nat.cast_zero).sum fun π z => z * Θ π γ' := by
  rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
  exact m.stable φ γ γ' h

/-- A packet for some multiplicities that meets a packet for others lies in it. -/
theorem lPacket_subset {m m' : StableMultiplicity X Pt₂ Θ st} {φ φ' π} (h : π ∈ m.lPacket φ)
    (h' : π ∈ m'.lPacket φ') : m.lPacket φ ⊆ m'.lPacket φ' := fun π' hπ' => by
  obtain ⟨z, hz⟩ := m.minimal _ (fun _ _ => stable_cast m' φ') φ
  have h1 := hz π (mem_lPacket.1 h)
  have h2 := hz π' (mem_lPacket.1 hπ')
  rw [Finsupp.mapRange_apply] at h1 h2
  have h3 : (m'.d φ' π : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mem_lPacket.1 h').ne'
  have h4 : (m.d φ π' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mem_lPacket.1 hπ').ne'
  have hz0 : z ≠ 0 := fun h0 => h3 (by rw [h1, h0, zero_mul])
  exact Finsupp.mem_support_iff.2 fun h0 => mul_ne_zero hz0 h4 (by rw [← h2, h0, Nat.cast_zero])

/-- The set of packets does not depend on the multiplicities. -/
theorem range_lPacket (m m' : StableMultiplicity X Pt₂ Θ st) :
    Set.range m.lPacket = Set.range m'.lPacket := by
  have key : ∀ m m' : StableMultiplicity X Pt₂ Θ st,
      Set.range m.lPacket ⊆ Set.range m'.lPacket := by
    rintro m m' _ ⟨φ, rfl⟩
    obtain ⟨π, hπ⟩ := Finsupp.support_nonempty_iff.2 (m.ne_zero φ)
    obtain ⟨φ', hφ', -⟩ := m'.existsUnique π
    exact ⟨φ', (lPacket_subset (mem_lPacket.2 hφ') hπ).antisymm
      (lPacket_subset hπ (mem_lPacket.2 hφ'))⟩
  exact (key m m').antisymm (key m' m)

/-- If stable conjugacy is equality, as for `GL(n)`, then every packet has one member. -/
theorem exists_lPacket_eq (m : StableMultiplicity X Pt₂ Θ (· = ·)) (φ) :
    ∃ π, m.lPacket φ = {π} := by
  obtain ⟨π, hπ⟩ := Finsupp.support_nonempty_iff.2 (m.ne_zero φ)
  refine ⟨π, Finset.eq_singleton_iff_unique_mem.2 ⟨hπ, fun π' hπ' => ?_⟩⟩
  by_contra hne
  obtain ⟨z, hz⟩ := m.minimal (.single π 1) (fun γ γ' h => h ▸ rfl) φ
  have h1 := hz π (mem_lPacket.1 hπ)
  have h2 := hz π' (mem_lPacket.1 hπ')
  rw [Finsupp.single_eq_same] at h1
  rw [Finsupp.single_eq_of_ne hne] at h2
  rcases mul_eq_zero.1 h2.symm with h0 | h0
  · exact one_ne_zero (h1.trans (by rw [h0, zero_mul]))
  · exact (mem_lPacket.1 hπ').ne' (Nat.cast_eq_zero.1 h0)

end General

/-- `GL(1)` over `ℂ`: the tempered parameters are the unitary characters of `ℂˣ`, and the packet of
a parameter consists of its character. -/
theorem exists_glOne : ∃ m : StableMultiplicity (Set.univ : Set Params)
    (Set.univ : Set UnitaryCharacter) (fun χ z => (χ.1 z : ℂ)) (· = ·),
      ∀ φ, ∃ χ, m.lPacket φ = {χ} ∧ χ.1 = Params.char φ.1 :=
  ⟨glOne, fun φ => ⟨_, lPacket_glOne φ, rfl⟩⟩

/-- Two representations with unstable characters form a packet, with the multiplicities `1` and `2`,
if the second character must be counted twice to give a stable sum. -/
theorem exists_pair : ∃ m : StableMultiplicity (Set.univ : Set OneParam) Set.univ
    (![![0, 2], ![1, 0]] : Fin 2 → Fin 2 → ℂ) (fun _ _ => True),
      ∀ φ, m.lPacket φ = {0, 1} ∧ m.d φ 0 = 1 ∧ m.d φ 1 = 2 :=
  ⟨pair, fun φ => ⟨lPacket_pair φ, rfl, rfl⟩⟩

/-- Two characters of a torus, on which stable conjugacy is equality, form no packet. -/
theorem isEmpty_torus : IsEmpty (StableMultiplicity
    (Set.univ : Set (LanglandsParameters
      (1 : Unit →* MulAut (⊤ : Subgroup (GeneralLinearGroup (Fin 0) ℂ))) (MonoidHom.id Unit) ∅))
    Set.univ (![![1, 1], ![1, -1]] : Fin 2 → Fin 2 → ℂ) (· = ·)) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨π, hπ⟩ := exists_lPacket_eq m oneParam
  have h : ∀ i, i = π := fun i => by
    obtain ⟨φ, hφ, -⟩ := m.existsUnique i
    rw [eq_oneParam φ] at hφ
    simpa [hπ] using mem_lPacket.2 hφ
  exact zero_ne_one ((h 0).trans (h 1).symm)

/-- A packet has a member. -/
theorem isEmpty_of_empty : IsEmpty (StableMultiplicity
    (Set.univ : Set (LanglandsParameters
      (1 : Unit →* MulAut (⊤ : Subgroup (GeneralLinearGroup (Fin 0) ℂ))) (MonoidHom.id Unit) ∅))
    Set.univ (fun (_ : Empty) (_ : Unit) => (0 : ℂ)) (· = ·)) :=
  ⟨fun m => m.ne_zero oneParam (Subsingleton.elim _ _)⟩

/-- Two parameters do not share the trivial representation. -/
theorem isEmpty_shared : IsEmpty (StableMultiplicity
    (Set.univ : Set (LanglandsParameters
      (1 : Multiplicative ℤ →* MulAut (Subgroup.zpowers (-1 : GeneralLinearGroup (Fin 1) ℂ)))
      (MonoidHom.id (Multiplicative ℤ)) ∅))
    Set.univ (fun _ _ : Unit => (1 : ℂ)) (· = ·)) := by
  refine ⟨fun m => ?_⟩
  have hn : negOne2 * negOne2 = 1 := Subtype.ext ((neg_mul_neg 1 1).trans (mul_one 1))
  have h1 := isLanglandsParameter_unr (mul_one (1 : mu2)) (isSemisimple_one _)
  have h2 := isLanglandsParameter_unr hn (isSemisimple_one _)
  have hpos : ∀ φ, 0 < m.d φ () := fun φ => Nat.pos_of_ne_zero fun h0 =>
    m.ne_zero φ (Finsupp.ext fun _ => h0)
  obtain ⟨φ, -, hφ⟩ := m.existsUnique ()
  have h := (hφ ⟨_, mk_unr_mem_temperedParameters (mul_one 1) h1, trivial⟩ (hpos _)).trans
    (hφ ⟨_, mk_unr_mem_temperedParameters hn h2, trivial⟩ (hpos _)).symm
  have := congrArg (Quot.lift (fun ρ : {ρ : Z →* mu2 ⋊[(1 : Z →* MulAut mu2)] Z //
      IsLanglandsParameter 1 (MonoidHom.id Z) ∅ ρ} => (ρ.1 (Multiplicative.ofAdd 1)).left)
    (fun a b (hab : ∃ g : mu2, ∀ x, b.1 x = .inl g * a.1 x * .inl g⁻¹) => by
      obtain ⟨g, hg⟩ := hab
      rw [hg]
      show _ = g * (a.1 _).left * g⁻¹
      rw [mu2_comm g, mul_inv_cancel_right])) (congrArg Subtype.val h)
  exact one_ne_negOne2 (by simpa using this)

/-- The parameter of the trivial group is discrete, so its packet is square-integrable. -/
theorem isEmpty_discrete : IsEmpty (StableMultiplicity
    (Set.univ : Set (LanglandsParameters
      (1 : Unit →* MulAut (⊤ : Subgroup (GeneralLinearGroup (Fin 0) ℂ))) (MonoidHom.id Unit) ∅))
    ∅ (fun _ _ : Unit => (1 : ℂ)) (· = ·)) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨φ, hφ, -⟩ := m.existsUnique ()
  exact (m.mem_discreteParameters φ () hφ).1 (OneParam.mem_discreteParameters φ.1)

/-- The sign character of a group of order two is in no packet, if its two elements are stably
conjugate. -/
theorem isEmpty_unstable : IsEmpty (StableMultiplicity
    (Set.univ : Set (LanglandsParameters
      (1 : Unit →* MulAut (⊤ : Subgroup (GeneralLinearGroup (Fin 0) ℂ))) (MonoidHom.id Unit) ∅))
    Set.univ (![![1, 1], ![1, -1]] : Fin 2 → Fin 2 → ℂ) fun _ _ => True) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨φ, hφ, -⟩ := m.existsUnique 1
  have h := m.stable φ 0 1 trivial
  simp [Finsupp.sum_fintype, CharZero.eq_neg_self_iff] at h
  exact hφ.ne' h

end ComplementaryLemmas.StableMultiplicity

namespace ComplementaryLemmas.LMorphism

open Endoscopy

variable {W : Type*} [Group W] [TopologicalSpace W] {m n : ℕ}
  {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρH : W →* MulAut Hhat}
  {ρG : W →* MulAut Ghat}

/-- The restriction `Ĥ → Ĝ` of a homomorphism of L-groups over `W`. -/
def restriction (f : Hhat ⋊[ρH] W →* Ghat ⋊[ρG] W) (hf : ∀ x, (f x).right = x.right) :
    Hhat →* Ghat :=
  MonoidHom.mk' (fun h => (f (.inl h)).left) fun h h' => by
    rw [map_mul, map_mul, SemidirectProduct.mul_left, hf, SemidirectProduct.right_inl, map_one,
      MulAut.one_apply]

/-- An L-homomorphism is an L-morphism that extends its own restriction to `Ĥ`. -/
def ofLHomomorphism (ρ : LHomomorphism ρG ρH) :
    LMorphism ρH ρG (restriction ρ.toHom ρ.right_toHom) where
  toHom := ρ.toHom
  right_toHom := ρ.right_toHom
  toHom_inl _ := SemidirectProduct.ext rfl (ρ.right_toHom _)
  continuous_toHom := ρ.continuous_toHom

/-- An L-morphism extending `η` is an L-homomorphism exactly when `η` is algebraic, that is, when
the entries of `η h` are polynomials in the entries of `h` and `(det h)⁻¹`. -/
theorem exists_lHomomorphism_iff {η : Hhat →* Ghat} (φ : LMorphism ρH ρG η) :
    (∃ ρ : LHomomorphism ρG ρH, ρ.toHom = φ.toHom) ↔
      ∃ P : Fin n → Fin n → MvPolynomial (Option (Fin m × Fin m)) ℂ, ∀ h i j,
        ((η h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
          MvPolynomial.eval (fun o => o.elim
            (((Matrix.GeneralLinearGroup.det (h : Matrix.GeneralLinearGroup (Fin m) ℂ))⁻¹ : ℂˣ) : ℂ)
            fun k => ((h : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) k.1 k.2)
            (P i j) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨P, hP⟩ := ρ.isRegular
    refine ⟨P, fun h i j => ?_⟩
    rw [← hP h i j, hρ, φ.toHom_inl, SemidirectProduct.left_inl]
  · rintro ⟨P, hP⟩
    refine ⟨⟨φ.toHom, φ.right_toHom, φ.continuous_toHom, P, fun h i j => ?_⟩, rfl⟩
    rw [← hP h i j, φ.toHom_inl, SemidirectProduct.left_inl]

end ComplementaryLemmas.LMorphism
