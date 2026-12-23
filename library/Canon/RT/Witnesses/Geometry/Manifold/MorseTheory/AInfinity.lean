import Canon.Geometry.Manifold.MorseTheory.AInfinity
import Canon.Geometry.Manifold.MorseTheory.AInfinity.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic.Module

open Set Filter CategoryTheory Manifold Manifold.AInfinitySanity
open scoped Manifold Topology ContDiff
open TopologicalSpace (Opens)

universe v

noncomputable section

namespace RT.Witnesses.Geometry.Manifold.MorseTheory.AInfinity

/-- Inhabitant: the open half-line `((0, ∞), max(x, 0))` as an object of `Open(ℝ)` (`X = ℝ`, all
subsets): `max(x, 0)` is continuous, `≥ 0`, vanishes exactly on `(-∞, 0]` and equals `x` where
positive; `∂U = {0}`. -/
def openIoi : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioi 0
  mem_sets := trivial
  definingFunction x := max x 0
  isDefiningFunction := by
    refine ⟨fun x => le_max_right _ _, ?_⟩
    ext x
    simp only [mem_preimage, mem_singleton_iff, max_eq_right_iff, mem_compl_iff, mem_Ioi, not_lt]
  continuous_definingFunction := continuous_id.max continuous_const
  contMDiffOn_definingFunction := by
    refine contMDiffOn_iff_contDiffOn.2 fun x hx => ?_
    have hx : 0 < x := by
      rcases lt_max_iff.1 (show 0 < max x 0 from hx) with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    refine (contDiff_id.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact max_eq_left (le_of_lt hy)
  graph_mem_sets := trivial

/-- `a ∧ b` of two `0`-forms is the product `a · b`. -/
theorem wedgeAlt_zero_zero (a b : ℝ [⋀^Fin 0]→ₗ[ℝ] ℝ) (v : Fin (0 + 0) → ℝ) :
    wedgeAlt a b v = a Fin.elim0 * b Fin.elim0 := by
  have hu : ∀ σ : Equiv.Perm.ModSumCongr (Fin 0) (Fin 0), σ = Quotient.mk'' 1 := by
    intro σ
    induction σ using Quotient.inductionOn' with
    | h σ => exact congrArg _ (Subsingleton.elim _ _)
  let _ : Unique (Equiv.Perm.ModSumCongr (Fin 0) (Fin 0)) := ⟨⟨Quotient.mk'' 1⟩, hu⟩
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, Fintype.sum_unique]
  rw [show (default : Equiv.Perm.ModSumCongr (Fin 0) (Fin 0)) = Quotient.mk'' 1 from rfl,
    AlternatingMap.domCoprod.summand_mk'']
  simp [Subsingleton.elim (_ : Fin 0 → ℝ) Fin.elim0]

/-- The empty vector of arguments of a `0`-form. -/
abbrev e0 : Fin 0 → ℝ := Fin.elim0

/-- The smooth `k`-forms on `ℝ`. -/
def smoothForms (k : ℕ) : Submodule ℝ (ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | ContDiff ℝ ∞ σ}
  add_mem' {a b} ha hb := by
    show ContDiff ℝ ∞ (a + b)
    exact (show ContDiff ℝ ∞ a from ha).add (show ContDiff ℝ ∞ b from hb)
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ [⋀^Fin k]→L[ℝ] ℝ))
  smul_mem' c a ha := by
    show ContDiff ℝ ∞ (c • a)
    exact (show ContDiff ℝ ∞ a from ha).const_smul c

/-- Alternating maps of `≥ 2` arguments on the line vanish. -/
theorem alternatingMap_eq_zero {n : ℕ} (hn : 2 ≤ n) (f : ℝ [⋀^Fin n]→ₗ[ℝ] ℝ) : f = 0 := by
  refine AlternatingMap.ext fun v => ?_
  refine f.map_linearDependent v fun h => ?_
  have := h.fintype_card_le_finrank
  simp at this
  omega

/-- Continuous alternating maps of `≥ 2` arguments on the line vanish. -/
theorem subsingleton_forms {n : ℕ} (hn : 2 ≤ n) : Subsingleton (ℝ [⋀^Fin n]→L[ℝ] ℝ) :=
  ⟨fun a b => ContinuousAlternatingMap.toAlternatingMap_injective (by
    rw [alternatingMap_eq_zero hn a.toAlternatingMap,
      alternatingMap_eq_zero hn b.toAlternatingMap])⟩

instance (k : ℕ) : Subsingleton (ℝ [⋀^Fin (k + 2)]→L[ℝ] ℝ) := subsingleton_forms (by omega)

instance (k : ℕ) : Subsingleton (smoothForms (k + 2)) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

/-- `φ(∅) • 1 = φ` for a `0`-form `φ`. -/
theorem smul_one0 (φ : ℝ [⋀^Fin 0]→L[ℝ] ℝ) : φ e0 • one0 = φ := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [one0, Subsingleton.elim v e0]

/-- The product `a · b` of a `0`-form and a `k`-form. -/
def mul0 {k : ℕ} (a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) (b : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) :
    ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ :=
  fun x => a x e0 • b x

theorem contDiff_mul0 {k : ℕ} {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {b : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (mul0 a b) :=
  ((ContinuousAlternatingMap.apply ℝ ℝ ℝ e0).contDiff.comp ha).smul hb

section Mul0

variable {k : ℕ} (a a' : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) (b b' : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ)

theorem mul0_add_left : mul0 (a + a') b = mul0 a b + mul0 a' b := by
  funext x; simp [mul0, add_smul]

theorem mul0_add_right : mul0 a (b + b') = mul0 a b + mul0 a b' := by
  funext x; simp [mul0, smul_add]

theorem mul0_smul_left (r : ℝ) : mul0 (r • a) b = r • mul0 a b := by
  funext x; simp [mul0, smul_smul]

theorem mul0_smul_right (r : ℝ) : mul0 a (r • b) = r • mul0 a b := by
  funext x; simp [mul0, smul_comm (a x e0) r]

@[simp] theorem mul0_zero_left : mul0 0 b = 0 := by funext x; simp [mul0]

@[simp] theorem mul0_zero_right : mul0 a (0 : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  funext x; simp [mul0]

@[simp] theorem mul0_one_left : mul0 (fun _ => one0) b = b := by funext x; simp [mul0, one0]

theorem mul0_one_right : mul0 a (fun _ => one0) = a := by funext x; exact smul_one0 (a x)

theorem mul0_mul0 (a'' : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) :
    mul0 (mul0 a a'') b = mul0 a (mul0 a'' b) := by
  funext x; simp [mul0, smul_smul]

end Mul0

/-- The de Rham complex `Ω⁰(ℝ) ⊕ Ω¹(ℝ)` of smooth forms (forms of degree `≥ 2` vanish). -/
abbrev DR := smoothForms 0 × smoothForms 1

theorem DR.ext' {p q : DR} (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) : p = q :=
  Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- The graded-commutative product `(a₀, a₁)(b₀, b₁) = (a₀b₀, a₀b₁ + b₀a₁)` of `Ω•(ℝ)`. -/
def drMul (p q : DR) : DR :=
  (⟨mul0 p.1.1 q.1.1, contDiff_mul0 p.1.2 q.1.2⟩,
    ⟨mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1,
      (contDiff_mul0 p.1.2 q.2.2).add (contDiff_mul0 q.1.2 p.2.2)⟩)

/-- The unit `1 ∈ Ω⁰(ℝ)`. -/
def drOne : DR := (⟨fun _ => one0, (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => one0)⟩, 0)

theorem drMul_one_left (q : DR) : drMul drOne q = q :=
  DR.ext' (by simp [drMul, drOne]) (by simp [drMul, drOne])

theorem drMul_one_right (p : DR) : drMul p drOne = p :=
  DR.ext' (by simp [drMul, drOne, mul0_one_right]) (by simp [drMul, drOne])

theorem drMul_assoc (p q r : DR) : drMul (drMul p q) r = drMul p (drMul q r) := by
  refine DR.ext' (by simp [drMul, mul0_mul0]) ?_
  funext x
  simp only [drMul, mul0, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_add, smul_smul]
  module

theorem drMul_add_left (p p' q : DR) : drMul (p + p') q = drMul p q + drMul p' q := by
  refine DR.ext' (by simp [drMul, mul0_add_left]) ?_
  simp only [drMul, Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul0_add_left, mul0_add_right]
  abel

theorem drMul_add_right (p q q' : DR) : drMul p (q + q') = drMul p q + drMul p q' := by
  refine DR.ext' (by simp [drMul, mul0_add_right]) ?_
  simp only [drMul, Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul0_add_left, mul0_add_right]
  abel

theorem drMul_smul_left (r : ℝ) (p q : DR) : drMul (r • p) q = r • drMul p q := by
  refine DR.ext' (by simp [drMul, mul0_smul_left]) ?_
  simp only [drMul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, mul0_smul_left,
    mul0_smul_right, smul_add]

theorem drMul_smul_right (r : ℝ) (p q : DR) : drMul p (r • q) = r • drMul p q := by
  refine DR.ext' (by simp [drMul, mul0_smul_right]) ?_
  simp only [drMul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, mul0_smul_left,
    mul0_smul_right, smul_add]

@[simp] theorem drMul_zero_left (q : DR) : drMul 0 q = 0 := by
  simpa using drMul_smul_left 0 0 q

@[simp] theorem drMul_zero_right (p : DR) : drMul p 0 = 0 := by
  simpa using drMul_smul_right 0 p 0

/-- The exterior derivative `d : Ω⁰(ℝ) → Ω¹(ℝ)`. -/
def D0 (a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ := fun x => extDeriv a x

theorem contDiff_D0 {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (D0 a) := by
  change ContDiff ℝ ∞ ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℝ ℝ) ∘ fderiv ℝ a)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℝ ℝ).contDiff.comp
    (contDiff_infty_iff_fderiv.1 ha).2

theorem D0_apply (a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) (x : ℝ) (v : Fin 1 → ℝ) :
    D0 a x v = fderiv ℝ (fun y => a y e0) x (v 0) := by
  have ha : a = fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (a y e0) := by
    funext y; refine ContinuousAlternatingMap.ext fun w => ?_; simp [Subsingleton.elim w e0]
  conv_lhs => rw [ha]
  simp [D0, extDeriv_constOfIsEmpty]

theorem D0_const (c : ℝ [⋀^Fin 0]→L[ℝ] ℝ) : D0 (fun _ => c) = 0 := by
  funext x; refine ContinuousAlternatingMap.ext fun v => ?_; simp [D0_apply]

theorem D0_zero : D0 0 = 0 := D0_const 0

theorem differentiable_eval {k : ℕ} {a : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (w : Fin k → ℝ) : Differentiable ℝ fun y => a y w :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℝ w).differentiable.comp (ha.differentiable (by simp))

theorem D0_add {a b : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    D0 (a + b) = D0 a + D0 b := by
  funext x
  exact extDeriv_add ((ha.differentiable (by simp)) x) ((hb.differentiable (by simp)) x)

theorem D0_smul (r : ℝ) (a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) : D0 (r • a) = r • D0 a := by
  funext x
  exact extDeriv_smul r a

/-- The Leibniz rule `d(ab) = a db + b da` on `Ω⁰(ℝ)`. -/
theorem D0_mul0 {a b : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    D0 (mul0 a b) = mul0 a (D0 b) + mul0 b (D0 a) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, mul0,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, D0_apply]
  rw [fderiv_fun_mul (differentiable_eval ha e0 x) (differentiable_eval hb e0 x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- `d` on `Ω•(ℝ)`, `(a₀, a₁) ↦ (0, da₀)`. -/
def drD : DR →ₗ[ℝ] DR where
  toFun p := (0, ⟨D0 p.1.1, contDiff_D0 p.1.2⟩)
  map_add' p q := DR.ext' (by simp) (by simp [D0_add p.1.2 q.1.2])
  map_smul' r p := DR.ext' (by simp) (by simp [D0_smul])

theorem drD_fst (p : DR) : (drD p).1 = 0 := rfl

theorem drD_snd (p : DR) : (drD p).2.1 = D0 p.1.1 := rfl

/-- The grading `Ω⁰ ⊕ Ω¹ ⊕ 0 ⊕ ⋯`. -/
def drDeg : ℕ → Submodule ℝ DR
  | 0 => (⊤ : Submodule ℝ (smoothForms 0)).prod ⊥
  | 1 => (⊥ : Submodule ℝ (smoothForms 0)).prod ⊤
  | _ + 2 => ⊥

theorem mem_drDeg_zero {p : DR} : p ∈ drDeg 0 ↔ p.2 = 0 := by
  simp [drDeg, Submodule.mem_prod]

theorem mem_drDeg_one {p : DR} : p ∈ drDeg 1 ↔ p.1 = 0 := by
  simp [drDeg, Submodule.mem_prod]

theorem mem_drDeg_add_two {k : ℕ} {p : DR} : p ∈ drDeg (k + 2) ↔ p = 0 := by
  simp [drDeg]

instance (k : ℕ) : Subsingleton (drDeg (k + 2)) :=
  ⟨fun a b => Subtype.ext ((mem_drDeg_add_two.1 a.2).trans (mem_drDeg_add_two.1 b.2).symm)⟩

theorem drDeg_isInternal : DirectSum.IsInternal drDeg := by
  have h01 : Disjoint (drDeg 0) (drDeg 1) := by
    rw [Submodule.disjoint_def]
    intro p h0 h1
    exact Prod.ext (mem_drDeg_one.1 h1) (mem_drDeg_zero.1 h0)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R := ℝ) (M := DR) (ι := ℕ)
    ?_ ?_
  · intro i
    rcases i with _ | _ | i
    · refine h01.mono_right (iSup₂_le fun j hj => ?_)
      rcases j with _ | _ | j
      · exact absurd rfl hj
      · exact le_rfl
      · exact fun p hp => by rw [mem_drDeg_add_two.1 hp]; exact zero_mem _
    · refine h01.symm.mono_right (iSup₂_le fun j hj => ?_)
      rcases j with _ | _ | j
      · exact le_rfl
      · exact absurd rfl hj
      · exact fun p hp => by rw [mem_drDeg_add_two.1 hp]; exact zero_mem _
    · refine Submodule.disjoint_def.2 fun p hp _ => mem_drDeg_add_two.1 hp
  · refine eq_top_iff.2 fun p _ => ?_
    have hp : p = (p.1, 0) + (0, p.2) := by simp
    rw [hp]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 (mem_drDeg_zero.2 rfl))
      (Submodule.mem_iSup_of_mem 1 (mem_drDeg_one.2 rfl))

theorem drMul_mem {i j : ℕ} {p q : DR} (hp : p ∈ drDeg i) (hq : q ∈ drDeg j) :
    drMul p q ∈ drDeg (i + j) := by
  rcases i with _ | _ | i
  · rcases j with _ | _ | j
    · refine mem_drDeg_zero.2 (Subtype.ext ?_)
      simp [drMul, mem_drDeg_zero.1 hp, mem_drDeg_zero.1 hq]
    · refine mem_drDeg_one.2 (Subtype.ext ?_)
      simp [drMul, mem_drDeg_one.1 hq]
    · simp [mem_drDeg_add_two.1 hq]
  · rcases j with _ | _ | j
    · refine mem_drDeg_one.2 (Subtype.ext ?_)
      simp [drMul, mem_drDeg_one.1 hp]
    · refine mem_drDeg_add_two.2 (DR.ext' ?_ ?_) <;>
        simp [drMul, mem_drDeg_one.1 hp, mem_drDeg_one.1 hq]
    · simp [mem_drDeg_add_two.1 hq]
  · simp [mem_drDeg_add_two.1 hp]

theorem drD_mem {i : ℕ} {p : DR} (hp : p ∈ drDeg i) : drD p ∈ drDeg (i + 1) := by
  rcases i with _ | _ | i
  · exact mem_drDeg_one.2 rfl
  · refine mem_drDeg_add_two.2 (DR.ext' rfl ?_)
    simp [drD_snd, mem_drDeg_one.1 hp, D0_zero]
  · simp [mem_drDeg_add_two.1 hp]

theorem drD_drD (p : DR) : drD (drD p) = 0 :=
  DR.ext' rfl (by simp [drD_snd, drD_fst, D0_zero])

theorem drD_one : drD drOne = 0 :=
  DR.ext' rfl (by simp [drD_snd, drOne, D0_const])

theorem drD_mul (p : DR) {i : ℕ} {q : DR} (hq : q ∈ drDeg i) :
    drD (drMul p q) = drMul p (drD q) + (-1 : ℝ) ^ i • drMul (drD p) q := by
  rcases i with _ | _ | i
  · have h2 : q.2.1 = 0 := by rw [mem_drDeg_zero.1 hq]; rfl
    refine DR.ext' (by simp [drD_fst, drMul]) ?_
    simp only [drD_snd, drMul, drD_fst, h2, D0_mul0 p.1.2 q.1.2, pow_zero, one_smul,
      Prod.snd_add, Submodule.coe_add, ZeroMemClass.coe_zero, mul0_zero_left, mul0_zero_right,
      add_zero, zero_add]
  · have h1 : q.1.1 = 0 := by rw [mem_drDeg_one.1 hq]; rfl
    refine DR.ext' (by simp [drD_fst, drMul]) ?_
    simp [drD_snd, drMul, drD_fst, h1, D0_zero]
  · simp [mem_drDeg_add_two.1 hq]

section Cat

variable (C : Type*)

/-- Any type as a category with every hom `Ω•(ℝ)`, composition the product. -/
def drCategory : Category.{0} C where
  Hom _ _ := DR
  id _ := drOne
  comp f g := drMul f g
  id_comp := drMul_one_left
  comp_id := drMul_one_right
  assoc := drMul_assoc

/-- Its preadditive structure. -/
def drPreadditive : @Preadditive C (drCategory C) :=
  letI := drCategory C
  { homGroup := fun _ _ => inferInstanceAs (AddCommGroup DR)
    add_comp := fun _ _ _ f f' g => drMul_add_left f f' g
    comp_add := fun _ _ _ f g g' => drMul_add_right f g g' }

/-- Its `ℝ`-linear structure. -/
def drLinear : @Linear ℝ _ C (drCategory C) (drPreadditive C) :=
  letI := drCategory C
  letI := drPreadditive C
  { homModule := fun _ _ => inferInstanceAs (Module ℝ DR)
    smul_comp := fun _ _ _ r f g => drMul_smul_left r f g
    comp_smul := fun _ _ _ f r g => drMul_smul_right r f g }

/-- Its dg structure (`d` the exterior derivative, the grading by form degree). -/
def drDG : @DGCategory ℝ _ C (drCategory C) (drPreadditive C) (drLinear C) :=
  letI := drCategory C
  letI := drPreadditive C
  letI := drLinear C
  { homDeg := fun _ _ => drDeg
    isInternal := fun _ _ => drDeg_isInternal
    id_mem := fun _ => mem_drDeg_zero.2 rfl
    comp_mem := fun hf hg => drMul_mem hf hg
    d := fun _ _ => drD
    d_mem := fun hf => drD_mem hf
    d_d := fun f => drD_drD f
    d_id := fun _ => drD_one
    d_comp := fun f _ hg => drD_mul f hg }

end Cat

/-- `a ∧ b` of a `0`-form and a `1`-form is `a · b`. -/
theorem wedgeAlt_zero_one (a : ℝ [⋀^Fin 0]→ₗ[ℝ] ℝ) (b : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ)
    (v : Fin (0 + 1) → ℝ) : wedgeAlt a b v = a Fin.elim0 * b v := by
  have hs : Subsingleton (Fin 0 ⊕ Fin 1) :=
    ⟨by rintro (i | i) (j | j) <;> first | exact i.elim0 | exact j.elim0 |
      exact congrArg _ (Subsingleton.elim i j)⟩
  have hu : ∀ σ : Equiv.Perm.ModSumCongr (Fin 0) (Fin 1), σ = Quotient.mk'' 1 := by
    intro σ
    induction σ using Quotient.inductionOn' with
    | h σ => exact congrArg _ (Equiv.ext fun i => Subsingleton.elim _ _)
  let _ : Unique (Equiv.Perm.ModSumCongr (Fin 0) (Fin 1)) := ⟨⟨Quotient.mk'' 1⟩, hu⟩
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, Fintype.sum_unique]
  rw [show (default : Equiv.Perm.ModSumCongr (Fin 0) (Fin 1)) = Quotient.mk'' 1 from rfl,
    AlternatingMap.domCoprod.summand_mk'']
  simp [Subsingleton.elim (_ : Fin 0 → ℝ) Fin.elim0]
  left
  congr 1
  funext i
  congr 1
  exact Subsingleton.elim (α := Fin 1) _ _

/-- `a ∧ b` of a `1`-form and a `0`-form is `a · b`. -/
theorem wedgeAlt_one_zero (a : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) (b : ℝ [⋀^Fin 0]→ₗ[ℝ] ℝ)
    (v : Fin (1 + 0) → ℝ) : wedgeAlt a b v = a v * b Fin.elim0 := by
  have hs : Subsingleton (Fin 1 ⊕ Fin 0) :=
    ⟨by rintro (i | i) (j | j) <;> first | exact i.elim0 | exact j.elim0 |
      exact congrArg _ (Subsingleton.elim i j)⟩
  have hu : ∀ σ : Equiv.Perm.ModSumCongr (Fin 1) (Fin 0), σ = Quotient.mk'' 1 := by
    intro σ
    induction σ using Quotient.inductionOn' with
    | h σ => exact congrArg _ (Equiv.ext fun i => Subsingleton.elim _ _)
  let _ : Unique (Equiv.Perm.ModSumCongr (Fin 1) (Fin 0)) := ⟨⟨Quotient.mk'' 1⟩, hu⟩
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, Fintype.sum_unique]
  rw [show (default : Equiv.Perm.ModSumCongr (Fin 1) (Fin 0)) = Quotient.mk'' 1 from rfl,
    AlternatingMap.domCoprod.summand_mk'']
  simp [Subsingleton.elim (_ : Fin 0 → ℝ) Fin.elim0]
  left
  congr 1

/-- `Hom^k ≅ Ω^k(ℝ)` (both `0` for `k ≥ 2`). -/
def degEquiv : ∀ k, drDeg k ≃ₗ[ℝ] smoothForms k
  | 0 =>
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, 0), mem_drDeg_zero.2 rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Subtype.ext (Prod.ext rfl (mem_drDeg_zero.1 p.2).symm)
      right_inv := fun _ => rfl }
  | 1 =>
    { toFun := fun p => p.1.2
      invFun := fun a => ⟨(0, a), mem_drDeg_one.2 rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Subtype.ext (Prod.ext (mem_drDeg_one.1 p.2).symm rfl)
      right_inv := fun _ => rfl }
  | _ + 2 => LinearEquiv.ofSubsingleton _ _

/-- On `ℝ`, the relative forms `Ω(V ∪ Z, Z)` with `V = ℝ`, `Z = ∅` are the smooth forms. -/
theorem relativeDeRhamForms_univ {V Z : Set ℝ} (hV : V = univ) (hZ : Z = ∅) (k : ℕ) :
    relativeDeRhamForms 𝓘(ℝ, ℝ) V Z k = smoothForms k := by
  subst hV hZ
  rw [relativeDeRhamForms_real]
  ext σ
  exact ⟨fun h => contDiff_iff_contDiffAt.2 fun x => h.2.1 x trivial,
    fun (h : ContDiff ℝ ∞ σ) => ⟨fun x hx => (hx trivial).elim, fun x _ => h.contDiffAt,
      fun z hz => hz.elim⟩⟩

/-- On `ℝ`, `d` on `Ω(ℝ)` is `extDeriv`. -/
theorem relativeExtDeriv_univ {k : ℕ} (σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) :
    relativeExtDeriv 𝓘(ℝ, ℝ) univ σ = fun x => extDeriv σ x := by
  funext x
  simp [relativeExtDeriv, formInChart_real, extDerivWithin_univ, chartAt_self_eq]

theorem relativeExtDeriv_of_eq_univ {V : Set ℝ} (hV : V = univ) {k : ℕ}
    (σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) : relativeExtDeriv 𝓘(ℝ, ℝ) V σ = fun x => extDeriv σ x := by
  subst hV
  exact relativeExtDeriv_univ σ

/-- The objects `(U, m)` of `Open(ℝ)`, every open `U ⊆ ℝ` allowed. -/
abbrev OpenAll := OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ

/-- `Ω^k(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)`. -/
abbrev OH (U₀ U₁ : OpenAll) (k : ℕ) := openHomForms 𝓘(ℝ, ℝ) U₀.carrier U₁.carrier k

theorem mem_OH {U₀ U₁ : OpenAll} {k : ℕ} {σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} :
    σ ∈ OH U₀ U₁ k ↔ (∀ x ∉ U₀.carrier ∩ U₁.carrier, σ x = 0) ∧
      (∀ x ∈ U₀.carrier ∩ U₁.carrier, ContDiffAt ℝ ∞ σ x) ∧
      ∀ z ∈ frontier U₀.carrier ∩ U₁.carrier, ∀ᶠ y in 𝓝 z, σ y = 0 := by
  rw [OH, openHomForms, relativeDeRhamForms_real]
  exact Iff.rfl

theorem relativeExtDeriv_real (V : Set ℝ) (σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) :
    relativeExtDeriv 𝓘(ℝ, ℝ) V σ = V.indicator (D0 σ) := by
  funext x
  simp [relativeExtDeriv, formInChart_real, extDerivWithin_univ, chartAt_self_eq]
  rfl

theorem D0_congr {a b : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {x : ℝ} (h : a =ᶠ[𝓝 x] b) : D0 a x = D0 b x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [D0_apply, D0_apply]
  congr 1
  exact (h.fun_comp fun φ => φ e0).fderiv_eq

theorem D0_eq_zero {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {x : ℝ} (h : a =ᶠ[𝓝 x] 0) : D0 a x = 0 := by
  rw [D0_congr h, D0_zero]
  rfl

theorem contDiffAt_D0 {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {x : ℝ} (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (D0 a) x := by
  change ContDiffAt ℝ ∞ ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℝ ℝ) ∘
    fderiv ℝ a) x
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℝ ℝ).contDiff.contDiffAt.comp x
    (ha.fderiv_right (m := ∞) (by simp))

theorem differentiableAt_eval {k : ℕ} {a : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ ∞ a x) (w : Fin k → ℝ) : DifferentiableAt ℝ (fun y => a y w) x :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℝ w).differentiableAt.comp x
    (ha.differentiableAt (by simp))

theorem D0_add_at {a b : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {x : ℝ} (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) : D0 (a + b) x = D0 a x + D0 b x :=
  extDeriv_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))

theorem D0_mul0_at {a b : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {x : ℝ} (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) : D0 (mul0 a b) x = mul0 a (D0 b) x + mul0 b (D0 a) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.add_apply, mul0, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, D0_apply]
  rw [fderiv_fun_mul (differentiableAt_eval ha e0) (differentiableAt_eval hb e0)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- The pairing `(φ, ψ) ↦ φ(∅) ψ` of a `0`-form and a `k`-form. -/
def pair0 (k : ℕ) :
    (ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (ℝ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (ContinuousAlternatingMap.apply ℝ ℝ ℝ e0)

theorem mul0_mem {U₀ U₁ U₂ : OpenAll} {k : ℕ} {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ}
    {b : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} (ha : a ∈ OH U₀ U₁ 0) (hb : b ∈ OH U₁ U₂ k) :
    mul0 a b ∈ OH U₀ U₂ k :=
  bilin_mem_openHomForms (pair0 k) ha hb

theorem mul0_mem' {U₀ U₁ U₂ : OpenAll} {k : ℕ} {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ}
    {b : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} (hb : b ∈ OH U₀ U₁ k) (ha : a ∈ OH U₁ U₂ 0) :
    mul0 a b ∈ OH U₀ U₂ k :=
  bilin_mem_openHomForms (pair0 k).flip hb ha

theorem indicator_eventuallyEq {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U)
    {k : ℕ} (f : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) : U.indicator f =ᶠ[𝓝 x] f := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

theorem indicator_one_mem (U : OpenAll) : U.carrier.indicator (fun _ => one0) ∈ OH U U 0 := by
  have hU := isOpen_openCarrier U
  refine mem_OH.2 ⟨fun x hx => indicator_of_notMem (fun h => hx ⟨h, h⟩) _, fun x hx =>
    contDiffAt_const.congr_of_eventuallyEq (indicator_eventuallyEq hU hx.1 _), fun z hz => ?_⟩
  exact absurd hz.2 (hU.frontier_eq ▸ hz.1).2

theorem D0_indicator_mem {U₀ U₁ : OpenAll} {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (ha : a ∈ OH U₀ U₁ 0) :
    (U₀.carrier ∩ U₁.carrier).indicator (D0 a) ∈ OH U₀ U₁ 1 := by
  have hV := (isOpen_openCarrier U₀).inter (isOpen_openCarrier U₁)
  obtain ⟨h0, hs, hZ⟩ := mem_OH.1 ha
  refine mem_OH.2 ⟨fun x hx => indicator_of_notMem hx _, fun x hx =>
    (contDiffAt_D0 (hs x hx)).congr_of_eventuallyEq (indicator_eventuallyEq hV hx _),
    fun z hz => ?_⟩
  filter_upwards [(hZ z hz).eventually_nhds] with y hy
  by_cases h : y ∈ U₀.carrier ∩ U₁.carrier
  · rw [indicator_of_mem h, D0_eq_zero hy]
  · exact indicator_of_notMem h _

/-- The morphisms `Ω⁰ ⊕ Ω¹` of `Open(ℝ)` (forms of degree `≥ 2` vanish on `ℝ`). -/
abbrev OHom (U₀ U₁ : OpenAll) := OH U₀ U₁ 0 × OH U₀ U₁ 1

/-- The composition `(a₀, a₁)(b₀, b₁) = (a₀b₀, a₀b₁ + b₀a₁)` (the wedge). -/
def ocomp {U₀ U₁ U₂ : OpenAll} (p : OHom U₀ U₁) (q : OHom U₁ U₂) : OHom U₀ U₂ :=
  (⟨mul0 p.1.1 q.1.1, mul0_mem p.1.2 q.1.2⟩,
    ⟨mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1, add_mem (mul0_mem p.1.2 q.2.2) (mul0_mem' p.2.2 q.1.2)⟩)

/-- The identity `(1_U, 0)`. -/
def oid (U : OpenAll) : OHom U U := (⟨U.carrier.indicator fun _ => one0, indicator_one_mem U⟩, 0)

theorem OHom.ext' {U₀ U₁ : OpenAll} {p q : OHom U₀ U₁} (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) :
    p = q :=
  Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem mul0_indicator_left {U : Set ℝ} {k : ℕ} {b : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ}
    (hb : ∀ x ∉ U, b x = 0) : mul0 (U.indicator fun _ => one0) b = b := by
  funext x
  by_cases h : x ∈ U
  · simp [mul0, indicator_of_mem h, one0]
  · simp [mul0, indicator_of_notMem h, hb x h]

theorem mul0_indicator_right {U : Set ℝ} {a : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ}
    (ha : ∀ x ∉ U, a x = 0) : mul0 a (U.indicator fun _ => one0) = a := by
  funext x
  by_cases h : x ∈ U
  · simp only [mul0, indicator_of_mem h]
    exact smul_one0 (a x)
  · simp [mul0, indicator_of_notMem h, ha x h]

instance : Category.{0} OpenAll where
  Hom U₀ U₁ := OHom U₀ U₁
  id := oid
  comp := ocomp
  id_comp {U₀ U₁} q := OHom.ext' (mul0_indicator_left fun x hx =>
      (mem_OH.1 q.1.2).1 x fun h => hx h.1)
    (by
      show mul0 _ q.2.1 + mul0 q.1.1 0 = q.2.1
      rw [mul0_zero_right, add_zero]
      exact mul0_indicator_left fun x hx => (mem_OH.1 q.2.2).1 x fun h => hx h.1)
  comp_id {U₀ U₁} p := OHom.ext' (mul0_indicator_right fun x hx =>
      (mem_OH.1 p.1.2).1 x fun h => hx h.2)
    (by
      show mul0 p.1.1 0 + mul0 _ p.2.1 = p.2.1
      rw [mul0_zero_right, zero_add]
      exact mul0_indicator_left fun x hx => (mem_OH.1 p.2.2).1 x fun h => hx h.2)
  assoc p q r := OHom.ext' (mul0_mul0 _ _ _) (by
    funext x
    simp only [ocomp, mul0, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    module)

theorem comp_fst {U₀ U₁ U₂ : OpenAll} (p : U₀ ⟶ U₁) (q : U₁ ⟶ U₂) :
    (p ≫ q).1.1 = mul0 p.1.1 q.1.1 := rfl

theorem comp_snd {U₀ U₁ U₂ : OpenAll} (p : U₀ ⟶ U₁) (q : U₁ ⟶ U₂) :
    (p ≫ q).2.1 = mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1 := rfl

instance : Preadditive OpenAll where
  homGroup U₀ U₁ := inferInstanceAs (AddCommGroup (OHom U₀ U₁))
  add_comp _ _ _ p p' q := OHom.ext' (mul0_add_left _ _ _) (by
    show mul0 (p.1.1 + p'.1.1) q.2.1 + mul0 q.1.1 (p.2.1 + p'.2.1) =
      (mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1) + (mul0 p'.1.1 q.2.1 + mul0 q.1.1 p'.2.1)
    rw [mul0_add_left, mul0_add_right]
    abel)
  comp_add _ _ _ p q q' := OHom.ext' (mul0_add_right _ _ _) (by
    show mul0 p.1.1 (q.2.1 + q'.2.1) + mul0 (q.1.1 + q'.1.1) p.2.1 =
      (mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1) + (mul0 p.1.1 q'.2.1 + mul0 q'.1.1 p.2.1)
    rw [mul0_add_left, mul0_add_right]
    abel)

instance : Linear ℝ OpenAll where
  homModule U₀ U₁ := inferInstanceAs (Module ℝ (OHom U₀ U₁))
  smul_comp _ _ _ r p q := OHom.ext' (mul0_smul_left _ _ _) (by
    show mul0 (r • p.1.1) q.2.1 + mul0 q.1.1 (r • p.2.1) =
      r • (mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1)
    rw [mul0_smul_left, mul0_smul_right, smul_add])
  comp_smul _ _ _ p r q := OHom.ext' (mul0_smul_right _ _ _) (by
    show mul0 p.1.1 (r • q.2.1) + mul0 (r • q.1.1) p.2.1 =
      r • (mul0 p.1.1 q.2.1 + mul0 q.1.1 p.2.1)
    rw [mul0_smul_left, mul0_smul_right, smul_add])

/-- The Leibniz rule across boundaries: `d(f₀g₀) = f₀ dg₀ + g₀ df₀` on `Ω(Ū₀ ∩ U₂, ∂U₀ ∩ U₂)`. -/
theorem D0_mul0_indicator {U₀ U₁ U₂ : OpenAll} {a b : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ}
    (ha : a ∈ OH U₀ U₁ 0) (hb : b ∈ OH U₁ U₂ 0) :
    (U₀.carrier ∩ U₂.carrier).indicator (D0 (mul0 a b)) =
      mul0 a ((U₁.carrier ∩ U₂.carrier).indicator (D0 b)) +
        mul0 b ((U₀.carrier ∩ U₁.carrier).indicator (D0 a)) := by
  obtain ⟨ha0, has, -⟩ := mem_OH.1 ha
  obtain ⟨hb0, hbs, hbZ⟩ := mem_OH.1 hb
  funext x
  simp only [Pi.add_apply, mul0]
  by_cases h02 : x ∈ U₀.carrier ∩ U₂.carrier
  · rw [indicator_of_mem h02]
    by_cases h1 : x ∈ U₁.carrier
    · rw [indicator_of_mem (s := U₁.carrier ∩ U₂.carrier) ⟨h1, h02.2⟩,
        indicator_of_mem (s := U₀.carrier ∩ U₁.carrier) ⟨h02.1, h1⟩,
        D0_mul0_at (has x ⟨h02.1, h1⟩) (hbs x ⟨h1, h02.2⟩)]
      rfl
    · rw [indicator_of_notMem fun h => h1 h.1, indicator_of_notMem fun h => h1 h.2,
        smul_zero, smul_zero, add_zero]
      refine D0_eq_zero ?_
      by_cases hc : x ∈ closure U₁.carrier
      · have hfr : x ∈ frontier U₁.carrier := by
          rw [(isOpen_openCarrier U₁).frontier_eq]
          exact ⟨hc, h1⟩
        have hf : x ∈ frontier U₁.carrier ∩ U₂.carrier := ⟨hfr, h02.2⟩
        filter_upwards [hbZ x hf] with y hy
        simp [mul0, hy]
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
        have : a y = 0 := ha0 y fun h => hy (subset_closure h.2)
        simp [mul0, this]
  · rw [indicator_of_notMem h02]
    by_cases h0 : x ∈ U₀.carrier
    · have h2 : x ∉ U₂.carrier := fun h => h02 ⟨h0, h⟩
      rw [hb0 x fun h => h2 h.2,
        indicator_of_notMem (s := U₁.carrier ∩ U₂.carrier) fun h => h2 h.2]
      simp
    · rw [ha0 x fun h => h0 h.1,
        indicator_of_notMem (s := U₀.carrier ∩ U₁.carrier) fun h => h0 h.1]
      simp

/-- The grading `Ω⁰ ⊕ Ω¹ ⊕ 0 ⊕ ⋯` of the morphisms. -/
def ohomDeg (U₀ U₁ : OpenAll) : ℕ → Submodule ℝ (U₀ ⟶ U₁)
  | 0 => (⊤ : Submodule ℝ (OH U₀ U₁ 0)).prod ⊥
  | 1 => (⊥ : Submodule ℝ (OH U₀ U₁ 0)).prod ⊤
  | _ + 2 => ⊥

section Deg

variable {U₀ U₁ : OpenAll}

theorem mem_ohomDeg_zero {p : U₀ ⟶ U₁} : p ∈ ohomDeg U₀ U₁ 0 ↔ p.2 = 0 := by
  show p.1 ∈ (⊤ : Submodule ℝ (OH U₀ U₁ 0)) ∧ p.2 ∈ (⊥ : Submodule ℝ (OH U₀ U₁ 1)) ↔ _
  simp

theorem mem_ohomDeg_one {p : U₀ ⟶ U₁} : p ∈ ohomDeg U₀ U₁ 1 ↔ p.1 = 0 := by
  show p.1 ∈ (⊥ : Submodule ℝ (OH U₀ U₁ 0)) ∧ p.2 ∈ (⊤ : Submodule ℝ (OH U₀ U₁ 1)) ↔ _
  simp

theorem mem_ohomDeg_add_two {k : ℕ} {p : U₀ ⟶ U₁} : p ∈ ohomDeg U₀ U₁ (k + 2) ↔ p = 0 := by
  simp [ohomDeg]

instance (k : ℕ) : Subsingleton (ohomDeg U₀ U₁ (k + 2)) :=
  ⟨fun a b => Subtype.ext ((mem_ohomDeg_add_two.1 a.2).trans (mem_ohomDeg_add_two.1 b.2).symm)⟩

instance (k : ℕ) : Subsingleton (OH U₀ U₁ (k + 2)) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

theorem ohomDeg_isInternal : DirectSum.IsInternal (ohomDeg U₀ U₁) := by
  have h01 : Disjoint (ohomDeg U₀ U₁ 0) (ohomDeg U₀ U₁ 1) := by
    rw [Submodule.disjoint_def]
    intro p h0 h1
    exact Prod.ext (mem_ohomDeg_one.1 h1) (mem_ohomDeg_zero.1 h0)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R := ℝ) (M := U₀ ⟶ U₁)
    (ι := ℕ) ?_ ?_
  · intro i
    rcases i with _ | _ | i
    · refine h01.mono_right (iSup₂_le fun j hj => ?_)
      rcases j with _ | _ | j
      · exact absurd rfl hj
      · exact le_rfl
      · exact fun p hp => by rw [mem_ohomDeg_add_two.1 hp]; exact zero_mem _
    · refine h01.symm.mono_right (iSup₂_le fun j hj => ?_)
      rcases j with _ | _ | j
      · exact le_rfl
      · exact absurd rfl hj
      · exact fun p hp => by rw [mem_ohomDeg_add_two.1 hp]; exact zero_mem _
    · refine Submodule.disjoint_def.2 fun p hp _ => mem_ohomDeg_add_two.1 hp
  · refine eq_top_iff.2 fun p _ => ?_
    have hp : p = ((p.1, 0) : OHom U₀ U₁) + ((0, p.2) : OHom U₀ U₁) := by
      show p = (p.1 + 0, 0 + p.2)
      simp
    rw [hp]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 (mem_ohomDeg_zero.2 rfl))
      (Submodule.mem_iSup_of_mem 1 (mem_ohomDeg_one.2 rfl))

end Deg

/-- `d(a₀, a₁) = (0, da₀)`, `d` the exterior derivative on `Ū₀ ∩ U₁`. -/
def od (U₀ U₁ : OpenAll) : (U₀ ⟶ U₁) →ₗ[ℝ] (U₀ ⟶ U₁) where
  toFun p := ((0, ⟨(U₀.carrier ∩ U₁.carrier).indicator (D0 p.1.1), D0_indicator_mem p.1.2⟩) :
    OHom U₀ U₁)
  map_add' p q := by
    refine OHom.ext' (by
      show (0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) = (0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) + 0
      simp) ?_
    show (U₀.carrier ∩ U₁.carrier).indicator (D0 (p.1.1 + q.1.1)) =
      (U₀.carrier ∩ U₁.carrier).indicator (D0 p.1.1) +
        (U₀.carrier ∩ U₁.carrier).indicator (D0 q.1.1)
    funext x
    by_cases h : x ∈ U₀.carrier ∩ U₁.carrier
    · simp only [Pi.add_apply, indicator_of_mem h]
      exact D0_add_at ((mem_OH.1 p.1.2).2.1 x h) ((mem_OH.1 q.1.2).2.1 x h)
    · simp [indicator_of_notMem h]
  map_smul' r p := by
    refine OHom.ext' (by
      show (0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) = r • (0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ)
      simp) ?_
    show (U₀.carrier ∩ U₁.carrier).indicator (D0 (r • p.1.1)) =
      r • (U₀.carrier ∩ U₁.carrier).indicator (D0 p.1.1)
    rw [D0_smul]
    funext x
    by_cases h : x ∈ U₀.carrier ∩ U₁.carrier <;> simp [h]

theorem od_snd {U₀ U₁ : OpenAll} (p : U₀ ⟶ U₁) :
    (od U₀ U₁ p).2.1 = (U₀.carrier ∩ U₁.carrier).indicator (D0 p.1.1) := rfl

theorem od_fst {U₀ U₁ : OpenAll} (p : U₀ ⟶ U₁) : (od U₀ U₁ p).1.1 = 0 := rfl

theorem fst_eq_zero {U₀ U₁ : OpenAll} {p : U₀ ⟶ U₁} (h : p.1 = 0) : p.1.1 = 0 := by rw [h]; rfl

theorem snd_eq_zero {U₀ U₁ : OpenAll} {p : U₀ ⟶ U₁} (h : p.2 = 0) : p.2.1 = 0 := by rw [h]; rfl

theorem ohom_eq_zero {U₀ U₁ : OpenAll} {p : U₀ ⟶ U₁} (h1 : p.1.1 = 0) (h2 : p.2.1 = 0) : p = 0 :=
  OHom.ext' h1 h2

instance : DGCategory ℝ OpenAll where
  homDeg := ohomDeg
  isInternal _ _ := ohomDeg_isInternal
  id_mem _ := mem_ohomDeg_zero.2 rfl
  comp_mem {U₀ U₁ U₂ i j f g} hf hg := by
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · refine mem_ohomDeg_zero.2 (Subtype.ext ?_)
        show mul0 f.1.1 g.2.1 + mul0 g.1.1 f.2.1 = 0
        rw [snd_eq_zero (mem_ohomDeg_zero.1 hf), snd_eq_zero (mem_ohomDeg_zero.1 hg)]
        simp
      · refine mem_ohomDeg_one.2 (Subtype.ext ?_)
        show mul0 f.1.1 g.1.1 = 0
        rw [fst_eq_zero (mem_ohomDeg_one.1 hg)]
        simp
      · rw [mem_ohomDeg_add_two.1 hg, Limits.comp_zero]
        exact zero_mem _
    · rcases j with _ | _ | j
      · refine mem_ohomDeg_one.2 (Subtype.ext ?_)
        show mul0 f.1.1 g.1.1 = 0
        rw [fst_eq_zero (mem_ohomDeg_one.1 hf)]
        simp
      · refine mem_ohomDeg_add_two.2 (ohom_eq_zero ?_ ?_)
        · show mul0 f.1.1 g.1.1 = 0
          rw [fst_eq_zero (mem_ohomDeg_one.1 hf)]
          simp
        · show mul0 f.1.1 g.2.1 + mul0 g.1.1 f.2.1 = 0
          rw [fst_eq_zero (mem_ohomDeg_one.1 hf), fst_eq_zero (mem_ohomDeg_one.1 hg)]
          simp
      · rw [mem_ohomDeg_add_two.1 hg, Limits.comp_zero]
        exact zero_mem _
    · rw [mem_ohomDeg_add_two.1 hf, Limits.zero_comp]
      exact zero_mem _
  d := od
  d_mem {U₀ U₁ i f} hf := by
    rcases i with _ | _ | i
    · exact mem_ohomDeg_one.2 rfl
    · refine mem_ohomDeg_add_two.2 (ohom_eq_zero rfl ?_)
      rw [od_snd, fst_eq_zero (mem_ohomDeg_one.1 hf), D0_zero, indicator_zero']
    · rw [mem_ohomDeg_add_two.1 hf, map_zero]
      exact zero_mem _
  d_d {U₀ U₁} f := ohom_eq_zero rfl (by rw [od_snd, od_fst, D0_zero, indicator_zero'])
  d_id U := by
    refine ohom_eq_zero rfl ?_
    rw [od_snd]
    funext x
    by_cases h : x ∈ U.carrier ∩ U.carrier
    · rw [indicator_of_mem h]
      change D0 (U.carrier.indicator fun _ => one0) x =
        (0 : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) x
      rw [D0_congr (indicator_eventuallyEq (isOpen_openCarrier U) h.1 _), D0_const]
    · exact indicator_of_notMem h _
  d_comp {U₀ U₁ U₂ i} f g hg := by
    rcases i with _ | _ | i
    · refine OHom.ext' ?_ ?_
      · show (0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) = mul0 f.1.1 0 + (1 : ℝ) • mul0 0 g.1.1
        simp
      · show (U₀.carrier ∩ U₂.carrier).indicator (D0 (mul0 f.1.1 g.1.1)) =
          (mul0 f.1.1 ((U₁.carrier ∩ U₂.carrier).indicator (D0 g.1.1)) + mul0 0 f.2.1) +
            (1 : ℝ) • (mul0 0 g.2.1 + mul0 g.1.1 ((U₀.carrier ∩ U₁.carrier).indicator
              (D0 f.1.1)))
        rw [D0_mul0_indicator f.1.2 g.1.2]
        simp
    · have hg0 := fst_eq_zero (mem_ohomDeg_one.1 hg)
      refine OHom.ext' ?_ ?_
      · show (0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) = mul0 f.1.1 0 + (-1 : ℝ) ^ 1 • mul0 0 g.1.1
        simp
      · show (U₀.carrier ∩ U₂.carrier).indicator (D0 (mul0 f.1.1 g.1.1)) =
          (mul0 f.1.1 ((U₁.carrier ∩ U₂.carrier).indicator (D0 g.1.1)) + mul0 0 f.2.1) +
            (-1 : ℝ) ^ 1 • (mul0 0 g.2.1 + mul0 g.1.1 ((U₀.carrier ∩ U₁.carrier).indicator
              (D0 f.1.1)))
        rw [hg0]
        simp [D0_zero]
    · rw [mem_ohomDeg_add_two.1 hg]
      simp

/-- `Hom^k(U₀, U₁) ≅ Ω^k(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)` (both `0` for `k ≥ 2`). -/
def oiota (U₀ U₁ : OpenAll) : ∀ k, DGCategory.homDeg U₀ U₁ k ≃ₗ[ℝ] OH U₀ U₁ k
  | 0 =>
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨((a, 0) : OHom U₀ U₁), mem_ohomDeg_zero.2 rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Subtype.ext (Prod.ext rfl (mem_ohomDeg_zero.1 p.2).symm)
      right_inv := fun _ => rfl }
  | 1 =>
    { toFun := fun p => p.1.2
      invFun := fun a => ⟨((0, a) : OHom U₀ U₁), mem_ohomDeg_one.2 rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Subtype.ext (Prod.ext (mem_ohomDeg_one.1 p.2).symm rfl)
      right_inv := fun _ => rfl }
  | k + 2 => @LinearEquiv.ofSubsingleton ℝ _ _ _ _ _ _ _
      (inferInstanceAs (Subsingleton (ohomDeg U₀ U₁ (k + 2)))) _

/-- Inhabitant of `DGStructure`: `Open(ℝ)` over ALL open subsets `U ⊆ ℝ` (objects `(U, m)`, e.g.
`ℝ`, `(0, ∞)`, `∅`), with `hom(U₀, U₁) = Ω•(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)`, the relative smooth de Rham forms
(`Ω⁰ ⊕ Ω¹`, zero off `U₀ ∩ U₁`, smooth on it, vanishing near `∂U₀ ∩ U₁`), `d` the exterior
derivative on `U₀ ∩ U₁`, `𝟙_U = 1_U`, `f ≫ g = (-1)^{|f||g|} f ∧ g`. The Leibniz rule holds
across `∂U₁` because `g` vanishes near `∂U₁ ∩ U₂` and `f` off `Ū₁` (NZ §4.4, p. 16). -/
def openAllDGStructure :
    OpenWithDefiningFunction.DGStructure (S := allSets) (I := 𝓘(ℝ, ℝ)) (M := ℝ) where
  ι := oiota
  ι_d U₀ U₁ k f hf := by
    rcases k with _ | _ | k
    · show (U₀.carrier ∩ U₁.carrier).indicator (D0 f.1.1) = _
      rw [relativeExtDeriv_real]
      rfl
    · have := subsingleton_forms (n := 0 + 1 + 1) (by omega)
      exact funext fun _ => Subsingleton.elim _ _
    · have := subsingleton_forms (n := k + 2 + 1) (by omega)
      exact funext fun _ => Subsingleton.elim _ _
  ι_id U := rfl
  ι_comp {U₀ U₁ U₂ k l f g} hf hg x := by
    rcases k with _ | _ | k <;> rcases l with _ | _ | l
    · refine AlternatingMap.ext fun v => ?_
      show (mul0 f.1.1 g.1.1 x) v = _
      rw [pow_zero, one_smul, wedgeAlt_zero_zero]
      show f.1.1 x e0 * g.1.1 x v = f.1.1 x e0 * g.1.1 x e0
      rw [Subsingleton.elim (α := Fin 0 → ℝ) v e0]
    · refine AlternatingMap.ext fun v => ?_
      have h2 : g.1.1 = 0 := fst_eq_zero (mem_ohomDeg_one.1 hg)
      show (mul0 f.1.1 g.2.1 x + mul0 g.1.1 f.2.1 x) v = _
      rw [pow_zero, one_smul, wedgeAlt_zero_one, h2]
      show f.1.1 x e0 * g.2.1 x v + _ = f.1.1 x e0 * g.2.1 x v
      simp
    · exact (alternatingMap_eq_zero (by omega) _).trans (alternatingMap_eq_zero (by omega) _).symm
    · refine AlternatingMap.ext fun v => ?_
      have h1 : f.1.1 = 0 := fst_eq_zero (mem_ohomDeg_one.1 hf)
      show (mul0 f.1.1 g.2.1 x + mul0 g.1.1 f.2.1 x) v = _
      rw [pow_zero, one_smul, wedgeAlt_one_zero, h1]
      show _ + g.1.1 x e0 * f.2.1 x v = f.2.1 x v * g.1.1 x e0
      simp [mul_comm]
    · exact (alternatingMap_eq_zero (by omega) _).trans (alternatingMap_eq_zero (by omega) _).symm
    · exact (alternatingMap_eq_zero (by omega) _).trans (alternatingMap_eq_zero (by omega) _).symm
    · exact (alternatingMap_eq_zero (by omega) _).trans (alternatingMap_eq_zero (by omega) _).symm
    · exact (alternatingMap_eq_zero (by omega) _).trans (alternatingMap_eq_zero (by omega) _).symm
    · exact (alternatingMap_eq_zero (by omega) _).trans (alternatingMap_eq_zero (by omega) _).symm

end RT.Witnesses.Geometry.Manifold.MorseTheory.AInfinity
