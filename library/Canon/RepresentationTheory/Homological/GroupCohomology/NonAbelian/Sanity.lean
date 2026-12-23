import Canon.RepresentationTheory.Homological.GroupCohomology.NonAbelian
import Canon.RepresentationTheory.Semilinear.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open CategoryTheory TateSen groupCohomology

noncomputable section

namespace NonAbelianSanity

/-- The `2`-adic valuation on `ℚ` as a map to `ℝ ∪ {+∞}`. -/
def v2 (x : ℚ) : WithTop ℝ :=
  if x = 0 then ⊤ else (((padicValRat 2 x : ℤ) : ℝ) : WithTop ℝ)

/-- `v₂(0) = +∞`. -/
theorem v2_zero : v2 0 = ⊤ := if_pos rfl

/-- `v₂(1) = 0`. -/
theorem v2_one : v2 1 = ((0 : ℝ) : WithTop ℝ) := by
  rw [v2, if_neg one_ne_zero, padicValRat.one, Int.cast_zero]

/-- `v₂(2) = 1`. -/
theorem v2_two : v2 2 = ((1 : ℝ) : WithTop ℝ) := by
  have h : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [v2, if_neg two_ne_zero, h, Int.cast_one]

/-- `v₂(1/2) = -1`. -/
theorem v2_inv_two : v2 2⁻¹ = ((-1 : ℝ) : WithTop ℝ) := by
  have h : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [v2, if_neg (inv_ne_zero two_ne_zero), padicValRat.inv, h, Int.cast_neg, Int.cast_one]

section ProductTopology

variable {ι ι' Λ W : Type*} [Finite ι] [Finite ι'] [Semiring Λ] [TopologicalSpace Λ]
  [IsTopologicalSemiring Λ] [AddCommMonoid W] [Module Λ W]

/-- Agreement: the product topology of a basis is Mathlib's module topology. -/
theorem productTopology_eq_moduleTopology (b : Module.Basis ι Λ W) :
    b.productTopology = moduleTopology Λ W := by
  let _ : TopologicalSpace W := b.productTopology
  have hc : Continuous (b.equivFun.symm : (ι → Λ) → W) :=
    (continuous_induced_rng (f := ⇑b.equivFun) (g := ⇑b.equivFun.symm)).2
      (continuous_id.congr fun x : ι → Λ => (b.equivFun.apply_symm_apply x).symm)
  have hc' : Continuous (b.equivFun : W → ι → Λ) := continuous_induced_dom
  let e : (ι → Λ) ≃L[Λ] W :=
    { b.equivFun.symm with continuous_toFun := hc, continuous_invFun := hc' }
  have : IsModuleTopology Λ W := IsModuleTopology.iso e
  exact eq_moduleTopology Λ W

/-- Characterisation: the product topology does not depend on the basis. -/
theorem productTopology_indep (b : Module.Basis ι Λ W) (b' : Module.Basis ι' Λ W) :
    b.productTopology = b'.productTopology :=
  (productTopology_eq_moduleTopology b).trans (productTopology_eq_moduleTopology b').symm

end ProductTopology

/-- `v₂(2) = 1 ≥ 1`, so `2 ∈ ℚ_{≥1}` (the bound is not strict). -/
theorem two_mem_ringFiltration : (2 : ℚ) ∈ ringFiltration v2 1 := by
  show ((1 : ℝ) : WithTop ℝ) ≤ v2 2
  rw [v2_two]

/-- Non-instance: `v₂(1/2) = -1 < 0`, so `1/2 ∉ ℚ_{≥0}`. -/
theorem inv_two_not_mem_ringFiltration : (2⁻¹ : ℚ) ∉ ringFiltration v2 0 := by
  intro h
  have h' : ((0 : ℝ) : WithTop ℝ) ≤ v2 2⁻¹ := h
  rw [v2_inv_two, WithTop.coe_le_coe] at h'
  norm_num at h'

/-- Non-instance: `1 ∉ ℚ_{≥1}` for the basis `{1}` of `ℚ`. The literal `Λ̃_{≥1} · W` would contain
`1 = 2 · (1/2)`. -/
theorem one_not_mem_moduleFiltration :
    (1 : ℚ) ∉ moduleFiltration v2 (Module.Basis.singleton (Fin 1) ℚ) 1 := by
  intro h
  have h' : ((1 : ℝ) : WithTop ℝ) ≤ v2 ((Module.Basis.singleton (Fin 1) ℚ).repr 1 0) := h 0
  rw [Module.Basis.singleton_repr, v2_one, WithTop.coe_le_coe] at h'
  norm_num at h'

/-- Characterisation: in `ℚ²` with the standard basis, `(2, 2) ∈ W_{≥1}` but `(2, 1) ∉ W_{≥1}`:
every coordinate is tested. -/
theorem moduleFiltration_pi :
    (fun _ => 2 : Fin 2 → ℚ) ∈ moduleFiltration v2 (Pi.basisFun ℚ (Fin 2)) 1 ∧
      (fun i => if i = 1 then 1 else 2 : Fin 2 → ℚ) ∉
        moduleFiltration v2 (Pi.basisFun ℚ (Fin 2)) 1 := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · show ((1 : ℝ) : WithTop ℝ) ≤ v2 ((Pi.basisFun ℚ (Fin 2)).repr (fun _ => 2) i)
    rw [Pi.basisFun_repr, v2_two]
  · have h' : ((1 : ℝ) : WithTop ℝ) ≤ v2 ((Pi.basisFun ℚ (Fin 2)).repr
        (fun i => if i = 1 then 1 else 2 : Fin 2 → ℚ) 1) := h 1
    rw [Pi.basisFun_repr, if_pos rfl, v2_one, WithTop.coe_le_coe] at h'
    norm_num at h'

/-- The trivial action of `ℝ` (multiplicatively) on `ℝ` is continuous. -/
theorem trivial_continuous : Continuous fun p : Multiplicative ℝ × ℝ =>
    Representation.trivial ℝ (Multiplicative ℝ) ℝ p.1 p.2 := by
  simp only [Representation.trivial_apply]
  exact continuous_snd

/-- Characterisation: for `G = ℝ` (multiplicatively) acting trivially on `W = ℝ`, the `1`-cochains
are exactly the maps `G → ℝ` that are continuous for the real topology on `W`. -/
theorem moduleTopologyCochains_X_one (f : (Fin 1 → Multiplicative ℝ) → ℝ) :
    (∃ x : (ContinuousCohomology.moduleTopologyCochains ℝ
        (Representation.trivial ℝ (Multiplicative ℝ) ℝ) trivial_continuous).X 1,
        ⇑(show C(Fin 1 → Multiplicative ℝ, ℝ) from x) = f) ↔ Continuous f :=
  ⟨fun ⟨x, hx⟩ => hx ▸ (show C(Fin 1 → Multiplicative ℝ, ℝ) from x).continuous,
    fun hf => ⟨(⟨f, hf⟩ : C(Fin 1 → Multiplicative ℝ, ℝ)), rfl⟩⟩

/-- `ℝˣ` acting on `ℝ` by multiplication, as a representation. -/
abbrev unitsRep : Representation ℝ ℝˣ ℝ := Representation.ofDistribMulAction ℝ ℝˣ ℝ

/-- The multiplication action `ℝˣ × ℝ → ℝ` is continuous. -/
theorem unitsRep_continuous : Continuous fun p : ℝˣ × ℝ => unitsRep p.1 p.2 := by
  simp only [Representation.ofDistribMulAction_apply_apply, Units.smul_def, smul_eq_mul]
  exact (Units.continuous_val.comp continuous_fst).mul continuous_snd

/-- Characterisation: `∂⁰` sees the action. For `ℝˣ` acting on `ℝ` by multiplication,
`∂⁰(1)(g) = g · 1 - 1`, which is `-2 ≠ 0` at `g = -1`. -/
theorem moduleTopologyCochains_d_zero :
    ((ContinuousCohomology.moduleTopologyCochains ℝ unitsRep unitsRep_continuous).d 0 1).hom
      (show C(Fin 0 → ℝˣ, ℝ) from ContinuousMap.const _ 1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => (show C(Fin 1 → ℝˣ, ℝ) from f) (fun _ => -1)) h
  change unitsRep (-1) 1 + ∑ j : Fin 1, (-1 : ℝ) ^ ((j : ℕ) + 1) • (1 : ℝ) = 0 at h1
  rw [Fin.sum_univ_one, Representation.ofDistribMulAction_apply_apply, Units.smul_def] at h1
  norm_num at h1

/-- In the basis `{1}` of `ℚ`, the valuation of `x` is `v₂(x)`. -/
theorem basisVal_singleton (x : ℚ) :
    basisVal v2 (Module.Basis.singleton (Fin 1) ℚ) x = v2 x := by
  simp only [basisVal, Finset.univ_unique, Finset.inf_singleton, Module.Basis.singleton_repr]

/-- In `ℚ²` with the standard basis, `v((2, 1/2)) = min(1, -1) = -1`. -/
theorem basisVal_pi :
    basisVal v2 (Pi.basisFun ℚ (Fin 2)) (fun i => if i = 1 then 2⁻¹ else 2) =
      ((-1 : ℝ) : WithTop ℝ) := by
  refine le_antisymm ?_ (Finset.le_inf fun i _ => ?_)
  · refine (Finset.inf_le (Finset.mem_univ (1 : Fin 2))).trans (le_of_eq ?_)
    rw [Pi.basisFun_repr, if_pos rfl, v2_inv_two]
  · rw [Pi.basisFun_repr]
    split_ifs
    · rw [v2_inv_two]
    · rw [v2_two, WithTop.coe_le_coe]; norm_num

/-- The `1`-cochain `f : Bool → ℚ` with `f(true) = 1/2` and `f(false) = 2` has
`v(f) = inf(-1, 1) = -1`. -/
theorem cochainVal_bool :
    cochainVal v2 (Module.Basis.singleton (Fin 1) ℚ)
      (fun g : Fin 1 → Bool => if g 0 then (2⁻¹ : ℚ) else 2) = ((-1 : ℝ) : EReal) := by
  have e : basisVal v2 (Module.Basis.singleton (Fin 1) ℚ) 2⁻¹ = ((-1 : ℝ) : WithTop ℝ) := by
    rw [basisVal_singleton, v2_inv_two]
  refine le_antisymm (iInf_le_of_le (fun _ => true) (le_of_eq ?_)) (le_iInf fun g => ?_)
  · exact congrArg (fun t : WithTop ℝ => (WithBot.some t : EReal)) e
  · have h : ((-1 : ℝ) : WithTop ℝ) ≤ basisVal v2 (Module.Basis.singleton (Fin 1) ℚ)
        (if g 0 then (2⁻¹ : ℚ) else 2) := by
      rw [basisVal_singleton]
      split_ifs
      · rw [v2_inv_two]
      · rw [v2_two, WithTop.coe_le_coe]; norm_num
    exact WithBot.coe_le_coe.2 h

/-- Degenerate: for `n = 0` (`G⁰` a point) the valuation of a cochain is that of its value. -/
theorem cochainVal_zero {G : Type*} (f : (Fin 0 → G) → ℚ) :
    cochainVal v2 (Module.Basis.singleton (Fin 1) ℚ) f =
      (WithBot.some (v2 (f Fin.elim0)) : EReal) := by
  have e := congrArg (fun t : WithTop ℝ => (WithBot.some t : EReal))
    (basisVal_singleton (f Fin.elim0))
  refine le_antisymm (iInf_le_of_le Fin.elim0 (le_of_eq e)) (le_iInf fun g => ?_)
  obtain rfl : g = Fin.elim0 := Subsingleton.elim _ _
  exact le_of_eq e.symm

/-- For `d = 1`, `v_Λ(M)` is the valuation of the single entry. -/
theorem matrixVal_one {Λ : Type*} [Semiring Λ] (v : Λ → WithTop ℝ)
    (M : Matrix (Fin 1) (Fin 1) Λ) : matrixVal v M = v (M 0 0) := by
  refine le_antisymm (Finset.inf_le (Finset.mem_univ ((0, 0) : Fin 1 × Fin 1)))
    (Finset.le_inf fun ij _ => ?_)
  obtain ⟨i, j⟩ := ij
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact le_rfl

/-- Degenerate: the empty matrix (`d = 0`) has `v_Λ = +∞`, the valuation of `0`. -/
theorem matrixVal_zero {Λ : Type*} [Semiring Λ] (v : Λ → WithTop ℝ)
    (M : Matrix (Fin 0) (Fin 0) Λ) : matrixVal v M = ⊤ := by
  simp only [matrixVal, Finset.univ_eq_empty, Finset.inf_empty]

/-- `v₂` of the `2 × 2` matrix with `1/2` in position `(0, 1)` and `2` elsewhere is `-1`,
the minimum over all entries, off-diagonal ones included. -/
theorem matrixVal_two :
    matrixVal v2 (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 1 then (2⁻¹ : ℚ) else 2) =
      ((-1 : ℝ) : WithTop ℝ) := by
  refine le_antisymm ?_ (Finset.le_inf fun ij _ => ?_)
  · refine (Finset.inf_le (Finset.mem_univ ((0, 1) : Fin 2 × Fin 2))).trans (le_of_eq ?_)
    show v2 (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then (2⁻¹ : ℚ) else 2) = _
    rw [if_pos ⟨rfl, rfl⟩, v2_inv_two]
  · show ((-1 : ℝ) : WithTop ℝ) ≤ v2 (if ij.1 = 0 ∧ ij.2 = 1 then (2⁻¹ : ℚ) else 2)
    split_ifs
    · rw [v2_inv_two]
    · rw [v2_two, WithTop.coe_le_coe]; norm_num

/-- Degenerate: `GL_0` is trivial, so `H¹(G, GL_0(Λ̃))` is a single point. -/
theorem continuousH1GL_zero_subsingleton (G Λ : Type*) [Group G] [TopologicalSpace G]
    [Semiring Λ] [TopologicalSpace Λ] [MulSemiringAction G Λ] :
    Subsingleton (ContinuousH1GL G Λ 0) := by
  have : Subsingleton (GL (Fin 0) Λ) := ⟨fun a b => Units.ext (Matrix.ext fun i => Fin.elim0 i)⟩
  refine ⟨fun x y => Quotient.inductionOn₂ x y fun z z' => Quotient.sound ?_⟩
  exact ⟨1, fun _ => Subsingleton.elim _ _⟩

/-- The swap automorphism `(a, b) ↦ (b, a)` of `ℤ × ℤ`. -/
def swapAut : RingAut (ℤ × ℤ) :=
  { Equiv.prodComm ℤ ℤ with map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

/-- The unit `[(1, -1)]` of `GL_1(ℤ × ℤ)`, its own inverse. -/
def u0 : GL (Fin 1) (ℤ × ℤ) :=
  ⟨!![((1 : ℤ), (-1 : ℤ))], !![((1 : ℤ), (-1 : ℤ))], by decide, by decide⟩

section Swap

attribute [local instance] Matrix.GeneralLinearGroup.entrywiseMulDistribMulAction

/-- The discrete topology on `RingAut (ℤ × ℤ)`. -/
instance : TopologicalSpace (RingAut (ℤ × ℤ)) := ⊥

/-- Non-instance: for `RingAut (ℤ × ℤ)` acting entrywise on `GL_1(ℤ × ℤ)`, no `1`-cocycle takes the
value `[(1, -1)]` at the swap `σ`. Since `σ² = 1`, a cocycle has `z(σ) · σ(z(σ)) = 1`, but
`(1, -1) · (-1, 1) = (-1, -1)`. For the trivial action, `σ ↦ [(1, -1)]` is a cocycle. -/
theorem cocycle_swap_ne_u0 (z : ContinuousCocycle₁ (RingAut (ℤ × ℤ)) (GL (Fin 1) (ℤ × ℤ))) :
    z swapAut ≠ u0 := by
  intro h
  have h1 : z 1 = 1 := by
    have h11 := z.map_mul' 1 1
    rw [mul_one, one_smul] at h11
    exact mul_left_cancel (a := z 1) (by rw [mul_one]; exact h11.symm)
  have hσ : swapAut * swapAut = 1 := RingEquiv.ext fun _ => rfl
  have h2 := z.map_mul' swapAut swapAut
  rw [hσ] at h2
  change z 1 = z swapAut * swapAut • z swapAut at h2
  rw [h1, h] at h2
  have h3 : ((1 : GL (Fin 1) (ℤ × ℤ)) : Matrix (Fin 1) (Fin 1) (ℤ × ℤ)) 0 0 =
      ((u0 * swapAut • u0 : GL (Fin 1) (ℤ × ℤ)) : Matrix (Fin 1) (Fin 1) (ℤ × ℤ)) 0 0 := by
    rw [← h2]
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one] at h3
  exact absurd h3 (by decide)

/-- Non-instance: the same test on `H¹` itself. No class of
`H¹(RingAut (ℤ × ℤ), GL_1(ℤ × ℤ))` has a representative taking the value `[(1, -1)]` at the swap
`σ`. For the trivial action it would be false: `σ ↦ [(1, -1)]` is then a homomorphism, and
`GL_1(ℤ × ℤ)` is abelian, so its class is its own. -/
theorem continuousH1GL_out_swap_ne_u0 (x : ContinuousH1GL (RingAut (ℤ × ℤ)) (ℤ × ℤ) 1) :
    x.out swapAut ≠ u0 :=
  cocycle_swap_ne_u0 x.out

end Swap

section Agreement

variable (G B : Type*) [Group G] [CommRing B] [MulSemiringAction G B] (n : Type*) [Fintype n]
  [DecidableEq n]

/-- Agreement: the entrywise action on `Matrix n n B` is the global instance
`Matrix.instMulDistribMulActionEntrywise` of `Canon.RepresentationTheory.Semilinear.Basic`. -/
theorem entrywiseMulDistribMulAction_eq :
    Matrix.entrywiseMulDistribMulAction G B n = Matrix.instMulDistribMulActionEntrywise G B n :=
  rfl

/-- Agreement: the entrywise action on `GL_n(B)` is the global instance
`Matrix.instMulDistribMulActionGL` of `Canon.RepresentationTheory.Semilinear.Basic`. -/
theorem generalLinearGroup_entrywiseMulDistribMulAction_eq :
    Matrix.GeneralLinearGroup.entrywiseMulDistribMulAction G B n =
      Matrix.instMulDistribMulActionGL G B n :=
  rfl

end Agreement

end NonAbelianSanity
