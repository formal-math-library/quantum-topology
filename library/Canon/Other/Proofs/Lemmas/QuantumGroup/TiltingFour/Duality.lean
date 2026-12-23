import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dual
import Canon.Other.Proofs.Lemmas.QuantumGroup.TiltingFour.Homology
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homology of `E` on tilting modules at a fourth root of unity

When a module and its dual have Weyl filtrations, the only homology of `E` is that of weight zero
and it is spanned by invariant vectors and seen by invariant functionals.
-/

noncomputable section

open Canon.CartanDatum (typeA)

namespace Canon.LusztigSpecialisation.FourthRoot

universe u

variable {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {X : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}

variable (X) in
/-- The vectors on which the algebra acts by the counit. -/
def invariantVectors : Submodule k X where
  carrier := {v | ∀ a : LusztigSpecialisation (typeA 1) ζ,
    a • v = Coalgebra.counit (R := k) a • v}
  add_mem' hv hw a := by rw [smul_add, hv a, hw a, smul_add]
  zero_mem' a := by rw [smul_zero, smul_zero]
  smul_mem' c v hv a := by rw [smul_comm, hv a, smul_comm]

/-- A functional as an element of the dual module. -/
def toDual (φ : Module.Dual k X) : FinDimModule.dualModule X := φ

/-- An element of the dual module as a functional. -/
def ofDual (φ : FinDimModule.dualModule X) : Module.Dual k X := φ

lemma ofDual_smul (a : LusztigSpecialisation (typeA 1) ζ) (φ : FinDimModule.dualModule X) (x : X) :
    ofDual (a • φ) x = ofDual φ (HopfAlgebra.antipode k a • x) :=
  rfl

lemma ofDual_smul_scalar (c : k) (φ : FinDimModule.dualModule X) (x : X) :
    ofDual (c • φ) x = c * ofDual φ x :=
  rfl

lemma dual_ext {φ ψ : FinDimModule.dualModule X} (h : ∀ x, ofDual φ x = ofDual ψ x) : φ = ψ :=
  LinearMap.ext h

variable (hζ : (ζ : k) ^ 2 = -1)
include hζ

/-- On a cycle, `E` followed by the antipode vanishes. -/
lemma ofDual_raising_smul_cycle (ψ : FinDimModule.dualModule X) {v : X}
    (hv : raising ζ • v = 0) : ofDual (raising ζ • ψ) v = 0 := by
  rw [ofDual_smul, antipode_raising, neg_smul, ← neg_neg (raising ζ * kInv ζ),
    ← kInv_mul_raising hζ, neg_smul, mul_smul, hv, smul_zero, neg_zero, neg_zero, map_zero]

variable (hX : IsTypeOne (typeA 1) ζ X) (hW : HasWeylFiltration (typeA 1) ζ X)
  (hX' : IsTypeOne (typeA 1) ζ (FinDimModule.dualModule X))
  (hW' : HasWeylFiltration (typeA 1) ζ (FinDimModule.dualModule X))
include hX hW hX' hW'

/-- Every cycle of a weight other than zero is a boundary. -/
lemma exists_raising_eq_of_ne_zero {μ : Fin 1 → ℤ} (hμ : μ ≠ 0) {v : X}
    (hv : v ∈ weightSpace (typeA 1) ζ X μ) (hEv : raising ζ • v = 0) :
    ∃ y, raising ζ • y = v := by
  rcases lt_trichotomy (μ 0) 0 with h | h | h
  · exact (homologyAbove_of_hasWeylFiltration hζ hX hW).1 μ h v hv hEv
  · exact absurd (funext fun j => by rw [Subsingleton.elim j 0, h, Pi.zero_apply]) hμ
  by_contra hne
  obtain ⟨u, hu, hu0, hfix⟩ := hX.exists_projection μ
  obtain ⟨u', hu', hu'0, hfix'⟩ := hX.exists_projection (μ - 2)
  have hcomm : ∀ x : X, u • raising ζ • x = raising ζ • u' • x := fun x => by
    have hx : x ∈ ⨆ ρ, weightSpace (typeA 1) ζ X ρ := by
      rw [show ⨆ ρ, weightSpace (typeA 1) ζ X ρ = ⊤ from hX]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem ρ x hx =>
      rcases eq_or_ne ρ (μ - 2) with rfl | hρ
      · have := raising_smul_mem hx
        rw [sub_add_cancel] at this
        rw [hfix' _ x hx, hfix _ _ this]
      · rw [hu'0 ρ hρ x hx, smul_zero,
          hu0 (ρ + 2) (fun e => hρ (eq_sub_of_add_eq e)) _ (raising_smul_mem hx)]
    | zero => simp only [smul_zero]
    | add a b _ _ ha hb => simp only [smul_add, ha, hb]
  let E : Module.End k X := Algebra.lsmul k k X (raising ζ)
  obtain ⟨ψ, hψv, hψE⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range E) (x := v) (fun ⟨y, hy⟩ => hne ⟨y, hy⟩) inferInstance
  have hψ : ∀ x, ψ (raising ζ • x) = 0 := fun x => (Submodule.mem_bot k).1
    (hψE ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self E x))
  let φ : Module.Dual k X := (ψ v)⁻¹ • ψ ∘ₗ Algebra.lsmul k k X u
  have hφ : ∀ x, φ x = (ψ v)⁻¹ * ψ (u • x) := fun x => rfl
  have hφv : φ v = 1 := by rw [hφ, hfix _ v hv, inv_mul_cancel₀ hψv]
  have hφE : ∀ x, φ (raising ζ • x) = 0 := fun x => by
    rw [hφ, hcomm, hψ (u' • x), mul_zero]
  have hmem : toDual φ ∈ weightSpace (typeA 1) ζ (FinDimModule.dualModule X) (-μ) :=
    mem_weightSpace_rightDual hX (φ := φ) fun ρ hρ x hx => by
      rw [hφ, hu0 ρ hρ x hx, map_zero, mul_zero]
  have hcyc : raising ζ • toDual φ = 0 := dual_ext fun x => by
    rw [ofDual_smul, antipode_raising, neg_smul, map_neg, mul_smul]
    exact neg_eq_zero.2 (hφE _)
  obtain ⟨y, hy⟩ := (homologyAbove_of_hasWeylFiltration hζ hX' hW').1 (-μ)
    (by rw [Pi.neg_apply]; omega) _ hmem hcyc
  have h0 := ofDual_raising_smul_cycle hζ y hEv
  rw [hy] at h0
  exact one_ne_zero (hφv.symm.trans h0)

/-- A cycle differs by a boundary from its component of weight zero. -/
lemma exists_raising_eq_sub_weightZero {v : X} (hEv : raising ζ • v = 0) :
    ∃ w ∈ weightSpace (typeA 1) ζ X 0, raising ζ • w = 0 ∧ ∃ y, raising ζ • y = v - w := by
  classical
  have hv : v ∈ ⨆ ρ, weightSpace (typeA 1) ζ X ρ := by
    rw [show ⨆ ρ, weightSpace (typeA 1) ζ X ρ = ⊤ from hX]; trivial
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  have hcyc : ∀ ρ, raising ζ • g ρ = 0 := fun ρ => by
    by_cases hρ : ρ ∈ g.support
    · have h0 : ∑ σ ∈ g.support, raising ζ • g σ = 0 := by
        rw [← Finset.smul_sum]
        exact (congrArg (raising ζ • ·) hsum).trans hEv
      exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
        ((iSupIndep_weightSpace (D := typeA 1) (ζ := ζ) (V := X)).comp
          (f := fun σ : Fin 1 → ℤ => σ + 2) fun a b e => add_right_cancel e)
        g.support (fun σ => raising ζ • g σ) (fun σ _ => raising_smul_mem (hg σ)) h0 ρ hρ
    · rw [Finsupp.notMem_support_iff.1 hρ, smul_zero]
  refine ⟨g 0, hg 0, hcyc 0, ?_⟩
  have : ∀ ρ, ∃ y, raising ζ • y = if ρ = 0 then (0 : X) else g ρ := fun ρ => by
    split_ifs with h
    · exact ⟨0, smul_zero _⟩
    · exact exists_raising_eq_of_ne_zero hζ hX hW hX' hW' h (hg ρ) (hcyc ρ)
  choose y hy using this
  refine ⟨∑ ρ ∈ g.support, y ρ, ?_⟩
  rw [Finset.smul_sum, Finset.sum_congr rfl fun ρ _ => hy ρ, ← hsum, Finsupp.sum,
    Finset.sum_ite, Finset.sum_const_zero, zero_add]
  rcases em ((0 : Fin 1 → ℤ) ∈ g.support) with h | h
  · rw [← Finset.sum_erase_add _ _ h, add_sub_cancel_right, Finset.filter_ne']
  · rw [Finsupp.notMem_support_iff.1 h, sub_zero]
    exact Finset.sum_congr (Finset.filter_eq_self.2 fun x hx (e : x = 0) => h (e ▸ hx))
      fun _ _ => rfl

omit hX hW in
/-- An invariant functional which kills the invariant vectors kills every cycle. -/
lemma invariantFunctional_eq_zero_of_cycle {b : Module.Dual k X}
    (hb : b ∈ invariantFunctionals ζ X) (hb0 : ∀ a ∈ invariantVectors X, b a = 0) {v : X}
    (hEv : raising ζ • v = 0) : b v = 0 := by
  have hinv : ∀ a : LusztigSpecialisation (typeA 1) ζ,
      a • toDual b = Coalgebra.counit (R := k) a • toDual b := fun a =>
    dual_ext fun x => by
      rw [ofDual_smul, ofDual_smul_scalar]
      show b _ = _ * b x
      rw [hb, HopfAlgebra.counit_antipode]
  have hkill : ∀ c ∈ invariantFunctionals ζ (FinDimModule.dualModule X), c (toDual b) = 0 := by
    intro c hc
    obtain ⟨x, rfl⟩ := (Module.evalEquiv k X).surjective c
    refine hb0 x fun a => ?_
    have hg := isPivotalElement_pivotalElement (ζ := ζ) (CartanDatum.TypeA.isFiniteType (m := 1))
    obtain ⟨a, rfl⟩ : ∃ b, HopfAlgebra.antipode k b = a :=
      ⟨HopfAlgebra.antipode k (HopfAlgebra.antipode k (pivotalElement (typeA 1) ζ) * a *
        pivotalElement (typeA 1) ζ), by
          refine hg.isGroupLikeElem.isUnit.mul_right_cancel ((hg.mul_eq _).symm.trans ?_)
          rw [← mul_assoc, ← mul_assoc, hg.isGroupLikeElem.mul_antipode_cancel, one_mul]⟩
    rw [HopfAlgebra.counit_antipode, ← sub_eq_zero, ← (Module.forall_dual_apply_eq_zero_iff k _)]
    intro ψ
    rw [map_sub, sub_eq_zero, map_smul ψ (Coalgebra.counit (R := k) a), smul_eq_mul]
    exact hc a (toDual ψ)
  obtain ⟨y, hy⟩ := (homologyAbove_of_hasWeylFiltration hζ hX' hW').2 (toDual b)
    (mem_weightSpace_zero_of_counit hinv) (by rw [hinv, counit_raising, zero_smul]) hkill
  have h0 := ofDual_raising_smul_cycle hζ y hEv
  rwa [hy] at h0

/-- The homology of `E` is spanned by invariant vectors and seen by invariant functionals. -/
theorem exists_invariant_combination :
    ∃ (m : ℕ) (a : Fin m → X) (b : Fin m → Module.Dual k X), (∀ i, a i ∈ invariantVectors X) ∧
      (∀ i, b i ∈ invariantFunctionals ζ X) ∧
      ∀ v : X, raising ζ • v = 0 → ∃ y, raising ζ • y = v - ∑ i, b i v • a i := by
  have : FiniteDimensional k (Module.Dual k X) := inferInstance
  let B := invariantFunctionals ζ (X : Type u)
  have : FiniteDimensional k B := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Free k B := Module.Free.of_divisionRing k B
  let Φ : invariantVectors X →ₗ[k] Module.Dual k B :=
    (Module.Dual.eval k X ∘ₗ (invariantVectors X).subtype).compl₂ B.subtype
  let ev : X →ₗ[k] Module.Dual k B := (Module.Dual.eval k X).compl₂ B.subtype
  have hev : ∀ v : X, raising ζ • v = 0 → ev v ∈ LinearMap.range Φ := fun v hv => by
    by_contra h
    obtain ⟨χ, hχv, hχ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    obtain ⟨⟨b, hb⟩, rfl⟩ := (Module.evalEquiv k B).surjective χ
    exact hχv (invariantFunctional_eq_zero_of_cycle hζ hX' hW' hb
      (fun a ha => ((Submodule.mem_bot k).1 (hχ ▸ Submodule.mem_map_of_mem
        (LinearMap.mem_range_self Φ ⟨a, ha⟩)) :)) hv)
  have : Module.Free k (LinearMap.range Φ) :=
    Module.Free.of_divisionRing k (LinearMap.range Φ)
  obtain ⟨g, hg⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend g
  let β := Module.finBasis k B
  refine ⟨_, fun i => (σ (β.dualBasis i) : X), fun i => (β i : Module.Dual k X),
    fun i => (σ _).2, fun i => (β i).2, fun v hv => ?_⟩
  have hsum : ∑ i, (β i : Module.Dual k X) v • (σ (β.dualBasis i) : X) = (σ (ev v) : X) := by
    rw [show ev v = ∑ i, (β i : Module.Dual k X) v • β.dualBasis i from
      β.ext fun j => by
        simp [ev, LinearMap.sum_apply, Finsupp.single_apply],
      map_sum, AddSubmonoidClass.coe_finsetSum]
    simp
  rw [hsum]
  have hσv : Φ (σ (ev v)) = ev v := by
    have e := LinearMap.congr_fun hg ⟨ev v, hev v hv⟩
    rw [show σ (ev v) = g ⟨ev v, hev v hv⟩ from LinearMap.congr_fun hσ ⟨ev v, hev v hv⟩]
    exact congrArg Subtype.val e
  have hcyc : raising ζ • (v - σ (ev v)) = 0 := by
    rw [smul_sub, hv, (σ (ev v)).2 (raising ζ), counit_raising, zero_smul, sub_zero]
  obtain ⟨w, hw, hEw, y, hy⟩ := exists_raising_eq_sub_weightZero hζ hX hW hX' hW' hcyc
  obtain ⟨z, hz⟩ := (homologyAbove_of_hasWeylFiltration hζ hX hW).2 w hw hEw fun b hb => by
    have e : b (v - σ (ev v) - w) = 0 := by rw [← hy, hb, counit_raising, zero_mul]
    rw [map_sub, map_sub, sub_eq_zero] at e
    rw [← e, sub_eq_zero]
    exact (LinearMap.congr_fun hσv ⟨b, hb⟩).symm
  exact ⟨y + z, by rw [smul_add, hy, hz, sub_add_cancel]⟩

end Canon.LusztigSpecialisation.FourthRoot

end
