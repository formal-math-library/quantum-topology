/-
Tests for the irreducible part of the moduli space of flat SU(n)-connections and the pairing of
Atiyah and Bott.
-/
import Canon.Lemmas.QuantumRep.SUnBlock
import Canon.Lemmas.QuantumRep.SUnCentraliser
import Canon.Lemmas.QuantumRep.SUnDeformation
import Canon.QuantumRep.SUn.Moduli
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Tests for `QuantumRep.SUn.irreducibleModuli` and `QuantumRep.SUn.atiyahBottPairing`

For coprime rank and degree every class is irreducible; in genus two and odd degree there is an
explicit irreducible class; the trivial class in degree zero is reducible, and so is a class with
non-abelian image in `SU(3)`, while degree zero still has irreducible classes in genus two.  The
locus is preserved by the automorphisms of the extension that fix the centre, and consists of
the classes whose holonomy has the centre as centraliser.  The pairing is
bilinear, antisymmetric, zero on infinitesimal conjugations and unchanged by conjugation, and has
its known value on two diagonal deformations.
-/

noncomputable section

namespace QuantumRep.SUn.Moduli.Sanity

open FlatConnection Matrix Complex Deformation
open scoped ContDiff Real


/-- Membership of a class in the irreducible locus does not depend on the representative. -/
theorem mk_mem_irreducibleModuli_iff {g n : ℕ} {d : ZMod n}
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) ∈ irreducibleModuli g n d ↔
      IsIrreducible ρ.1 := by
  refine ⟨?_, fun h => ⟨ρ, h, rfl⟩⟩
  rintro ⟨σ, ⟨hn, hσ⟩, he⟩
  obtain ⟨k, hk⟩ := Quotient.exact' he
  refine ⟨hn, fun W hW => ?_⟩
  set a : Matrix (Fin n) (Fin n) ℂ := ((ConjAct.ofConjAct k : specialUnitaryGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ) with ha
  set b : Matrix (Fin n) (Fin n) ℂ := (((ConjAct.ofConjAct k)⁻¹ :
    specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have hba : b * a = 1 := by
    rw [ha, hb, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hσρ : ∀ x, (σ.1 x : Matrix (Fin n) (Fin n) ℂ) = a * ρ.1 x * b := by
    intro x
    rw [← hk, ha, hb, ← Submonoid.coe_mul, ← Submonoid.coe_mul]
    rfl
  rcases hσ (W.map (Matrix.toLin' a)) (by
    rintro x v ⟨w, hw, rfl⟩
    refine ⟨(ρ.1 x : Matrix (Fin n) (Fin n) ℂ) *ᵥ w, hW x w hw, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [hσρ, mul_assoc, mul_assoc, hba, mul_one]) with h | h
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    have h1 : a *ᵥ w ∈ W.map (Matrix.toLin' a) := ⟨w, hw, Matrix.toLin'_apply a w⟩
    rw [h, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot, ← Matrix.one_mulVec w, ← hba, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_zero]
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    have h1 : a *ᵥ w ∈ W.map (Matrix.toLin' a) := h ▸ Submodule.mem_top
    obtain ⟨v, hv, hvw⟩ := h1
    have : v = w := by
      have := congrArg (b *ᵥ ·) (Matrix.toLin'_apply a v ▸ hvw)
      simpa [Matrix.mulVec_mulVec, hba] using this
    exact this ▸ hv

/-- For coprime rank and degree every class is irreducible. -/
theorem irreducibleModuli_eq_univ {g n : ℕ} [NeZero n] {d : ZMod n} (hd : Nat.Coprime d.val n) :
    irreducibleModuli g n d = Set.univ := by
  refine Set.eq_univ_of_forall fun m => ?_
  induction m using Quotient.inductionOn' with
  | h ρ =>
  rw [mk_mem_irreducibleModuli_iff]
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne n), fun W hW => ?_⟩
  let E : specialUnitaryGroup (Fin n) ℂ → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    fun a => Matrix.toLin' (a : Matrix (Fin n) (Fin n) ℂ)
  let S : Subgroup (specialUnitaryGroup (Fin n) ℂ) :=
    { carrier := {a | W.map (E a) = W}
      one_mem' := by simp [E, Submodule.map_id]
      mul_mem' := fun {a b} (ha : W.map (E a) = W) (hb : W.map (E b) = W) => by
        show W.map (E (a * b)) = W
        simp only [E, Submonoid.coe_mul, Matrix.toLin'_mul, Submodule.map_comp] at ha hb ⊢
        rw [hb, ha]
      inv_mem' := fun {a} (ha : W.map (E a) = W) => by
        show W.map (E a⁻¹) = W
        conv_lhs => rw [← ha]
        simp only [E, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← Submonoid.coe_mul,
          inv_mul_cancel, Submonoid.coe_one, Matrix.toLin'_one, Submodule.map_id] }
  have hinj : ∀ a, Function.Injective (E a) := fun a v w hvw => by
    have := congrArg (E a⁻¹) hvw
    simpa [E, Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using this
  have hmem : ∀ x, ρ.1 x ∈ S := fun x => by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (hinj _) W).symm)
    rintro _ ⟨w, hw, rfl⟩
    simpa [E] using hW x w hw
  have hres : ∀ a : S, ∀ v ∈ W, E a.1 v ∈ W := fun a v hv => a.2.le ⟨v, hv, rfl⟩
  let D : S →* ℂ :=
    { toFun := fun a => LinearMap.det ((E a.1).restrict (hres a))
      map_one' := by
        rw [show (E (1 : S).1).restrict (hres 1) = LinearMap.id from
          LinearMap.ext fun v => Subtype.ext (by simp [E])]
        exact LinearMap.det_id
      map_mul' := fun a b => by
        rw [show (E (a * b).1).restrict (hres (a * b)) =
            (E a.1).restrict (hres a) * (E b.1).restrict (hres b) from
          LinearMap.ext fun v => Subtype.ext (by simp [E, Matrix.mulVec_mulVec])]
        exact map_mul _ _ _ }
  let σ : Option (Fin g × Fin 2) → S := fun x => ⟨ρ.1 x, hmem x⟩
  have hrel : FreeGroup.lift σ
      (FreeGroup.map some (FreeGroup.mk (surfaceWord g)) * (FreeGroup.of none)⁻¹) = 1 := by
    refine Subtype.ext ?_
    have hl : S.subtype.comp (FreeGroup.lift σ) = FreeGroup.lift ρ.1 :=
      FreeGroup.ext_hom _ _ fun x => by simp [σ]
    exact (DFunLike.congr_fun hl _).trans (ρ.2.1 _ (Set.mem_insert _ _))
  have hcomm : ∀ (L : List (Fin g)) (f : Fin g × Fin 2 → S),
      D.comp (FreeGroup.lift f) (FreeGroup.mk (L.flatMap fun i =>
        [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)])) = 1 := by
    intro L f
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ih, mul_one, MonoidHom.comp_apply,
        FreeGroup.lift_mk]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true,
        cond_false, map_mul, mul_one]
      rw [mul_comm (D (f (i, 0))⁻¹), ← mul_assoc (D (f (i, 1))), ← map_mul D (f (i, 1)),
        mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have hz : D (σ none) = 1 := by
    have h1 := congrArg D hrel
    rw [map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.map.mk, map_mul, map_one] at h1
    have h2 : D (FreeGroup.lift σ (FreeGroup.mk ((surfaceWord g).map fun x => (some x.1, x.2))))
        = 1 := by
      have h3 : (FreeGroup.lift σ).comp (FreeGroup.map some) = FreeGroup.lift (σ ∘ some) :=
        FreeGroup.ext_hom _ _ fun x => by simp
      rw [← FreeGroup.map.mk, ← MonoidHom.comp_apply (FreeGroup.lift σ), h3]
      exact hcomm (List.finRange g) (σ ∘ some)
    rw [h2, one_mul] at h1
    have h4 := map_mul D (σ none) (σ none)⁻¹
    rw [mul_inv_cancel, map_one, h1, mul_one] at h4
    exact h4.symm
  set r := Module.finrank ℂ W with hr
  have hscalar : (E (ρ.1 none)).restrict (hres (σ none)) =
      exp ((2 * π * d.val / n : ℝ) * I) • LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have : (ρ.1 none : Matrix (Fin n) (Fin n) ℂ) = exp ((2 * π * d.val / n : ℝ) * I) • 1 := by
      rw [ρ.2.2]
      rfl
    simp [E, this]
  have hpow : exp ((2 * π * d.val / n : ℝ) * I) ^ r = 1 := by
    have : D (σ none) = LinearMap.det ((E (ρ.1 none)).restrict (hres (σ none))) := rfl
    rw [hz, hscalar, LinearMap.det_smul, LinearMap.det_id, mul_one] at this
    exact this.symm
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow
  obtain ⟨q, hq⟩ := hpow
  have hq' : ((r * d.val : ℕ) : ℂ) = ((q * n : ℤ) : ℂ) := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hπ : (2 : ℂ) * π * I ≠ 0 := Complex.two_pi_I_ne_zero
    push_cast at hq ⊢
    field_simp at hq
    linear_combination hq
  have hdvd : n ∣ r := by
    refine (Nat.Coprime.symm hd).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 ⟨q, ?_⟩)
    have : ((r * d.val : ℕ) : ℤ) = q * n := by exact_mod_cast hq'
    rw [this, mul_comm]
  have hle : r ≤ n := (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun ℂ)
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · refine Or.inr (Submodule.eq_top_of_finrank_eq ?_)
    rw [Module.finrank_fin_fun, ← hr]
    exact le_antisymm hle (Nat.le_of_dvd h0 hdvd)

/-- The class of the trivial representation in degree zero is not irreducible. -/
theorem trivial_notMem_irreducibleModuli (g : ℕ) :
    ∃ m : SpecialUnitaryModuli g 2 0, m ∉ irreducibleModuli g 2 0 := by
  have h : (fun _ => 1 : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ) ∈
      centralHolonomyVariety g _ (specialUnitaryCentre 2 0) := by
    refine ⟨fun r _ => ?_, ?_⟩
    · have : FreeGroup.lift (fun _ => 1 : Option (Fin g × Fin 2) →
          specialUnitaryGroup (Fin 2) ℂ) = 1 := FreeGroup.ext_hom _ _ fun x => by simp
      rw [this, MonoidHom.one_apply]
    · refine Subtype.ext ?_
      simp [specialUnitaryCentre]
  refine ⟨Quotient.mk'' ⟨_, h⟩, fun hm => ?_⟩
  obtain ⟨-, hirr⟩ := (mk_mem_irreducibleModuli_iff _).1 hm
  rcases hirr (Submodule.span ℂ {![1, 0]}) (fun x v hv => by simpa using hv) with h0 | h0
  · rw [Submodule.span_singleton_eq_bot] at h0
    simpa using congrFun h0 0
  · have h1 : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} := h0 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    simpa using congrFun hc 1

/-- In genus two and degree zero the irreducible locus is neither empty nor everything. -/
theorem irreducibleModuli_degree_zero :
    (irreducibleModuli 2 2 0).Nonempty ∧ irreducibleModuli 2 2 0 ≠ Set.univ := by
  refine ⟨⟨Quotient.mk'' ⟨doubleValue, doubleValue_mem⟩,
    (mk_mem_irreducibleModuli_iff _).2 doubleValue_irreducible⟩, fun h => ?_⟩
  obtain ⟨m, hm⟩ := trivial_notMem_irreducibleModuli 2
  exact hm (h ▸ Set.mem_univ m)

/-- A class with non-abelian image in the upper left block of `SU(3)` is not irreducible. -/
theorem blockValue_notMem_irreducibleModuli :
    (Quotient.mk'' ⟨blockValue, blockValue_mem⟩ : SpecialUnitaryModuli 2 3 0) ∉
      irreducibleModuli 2 3 0 := by
  intro hm
  obtain ⟨-, hirr⟩ := (mk_mem_irreducibleModuli_iff _).1 hm
  rcases hirr (Submodule.span ℂ {![0, 0, 1]}) (by
    intro x v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    rcases x with _ | ⟨i, w⟩
    · simp [blockValue, centre_zero]
    · funext j
      fin_cases w <;> fin_cases j <;>
        simp [blockValue, blockI, blockJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) with
    h0 | h0
  · rw [Submodule.span_singleton_eq_bot] at h0
    simpa using congrFun h0 2
  · have h1 : (![1, 0, 0] : Fin 3 → ℂ) ∈ Submodule.span ℂ {![0, 0, 1]} := h0 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    simpa using congrFun hc 0

/-- A class is in the irreducible locus exactly when the elements of `SU(n)` that commute with
the holonomy of a representative are those of the centre. -/
theorem mk_mem_irreducibleModuli_iff_centraliser {g n : ℕ} (hn : 0 < n) {d : ZMod n}
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) ∈ irreducibleModuli g n d ↔
      ∀ k : specialUnitaryGroup (Fin n) ℂ,
        (∀ x, k * ρ.1 x = ρ.1 x * k) ↔ k ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ) := by
  rw [mk_mem_irreducibleModuli_iff]
  refine ⟨fun ⟨_, hirr⟩ k => ⟨fun hx => ?_, fun hk x => (Subgroup.mem_center_iff.1 hk _).symm⟩,
    fun h => ⟨hn, eq_bot_or_eq_top_of_centraliser hn ρ.1 fun k => (h k).1⟩⟩
  let f := Matrix.toLin' (k : Matrix (Fin n) (Fin n) ℂ)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  rcases hirr (Module.End.eigenspace f μ) (by
    intro x v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, hx, Submonoid.coe_mul,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]) with h0 | h0
  · exact absurd h0 hμ
  · have hk : (k : Matrix (Fin n) (Fin n) ℂ) = μ • 1 := Matrix.toLin'.injective
      (LinearMap.ext fun v => by
        have hv : v ∈ Module.End.eigenspace f μ := h0 ▸ Submodule.mem_top
        simpa [f, Module.End.mem_eigenspace_iff] using hv)
    refine Subgroup.mem_center_iff.2 fun a => Subtype.ext ?_
    simp only [Submonoid.coe_mul, hk, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

/-- The irreducible locus is preserved by the automorphisms of the extension that fix the centre,
through which the mapping class group acts. -/
theorem smul_mem_irreducibleModuli_iff {g n : ℕ} {d : ZMod n}
    (φ : SurfaceGroupExtension.centreAut g) (m : SpecialUnitaryModuli g n d) :
    φ • m ∈ irreducibleModuli g n d ↔ m ∈ irreducibleModuli g n d := by
  have key : ∀ (φ : SurfaceGroupExtension.centreAut g)
      (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)),
      IsIrreducible (φ • ρ).1 → IsIrreducible ρ.1 := by
    rintro φ ρ ⟨hn, hirr⟩
    refine ⟨hn, fun W hW => hirr W fun o v hv => ?_⟩
    have hz : ∀ z, PresentedGroup.toGroup ρ.2.1 z ∈ invariantSubgroup W := by
      intro z
      induction z using PresentedGroup.induction_on with
      | H w =>
        change FreeGroup.lift ρ.1 w ∈ invariantSubgroup W
        induction w using FreeGroup.induction_on with
        | C1 => exact one_mem _
        | of x => simpa using mem_invariantSubgroup (hW x)
        | inv_of x ih => simpa using inv_mem (mem_invariantSubgroup (hW x))
        | mul x y hx hy => simpa using mul_mem hx hy
    exact mulVec_mem_of_mem_invariantSubgroup (hz _) hv
  induction m using Quotient.inductionOn' with
  | h ρ =>
  change Quotient.mk'' (φ • ρ) ∈ _ ↔ _
  rw [mk_mem_irreducibleModuli_iff, mk_mem_irreducibleModuli_iff]
  exact ⟨key φ ρ, fun h => key φ⁻¹ (φ • ρ) ((inv_smul_smul φ ρ).symm ▸ h)⟩

/-- The pairing is antisymmetric. -/
theorem atiyahBottPairing_antisymm {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (c c' : ρ.tangentCocycles) : atiyahBottPairing c' c = -atiyahBottPairing c c' := by
  simp only [atiyahBottPairing, ← mul_neg, ← Complex.neg_re, ← Finset.sum_neg_distrib,
    ← Matrix.trace_neg, neg_sub]

/-- The pairing is additive in each variable, here the first. -/
theorem atiyahBottPairing_add {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (c₁ c₂ c' : ρ.tangentCocycles) :
    atiyahBottPairing (c₁ + c₂) c' = atiyahBottPairing c₁ c' + atiyahBottPairing c₂ c' := by
  simp only [atiyahBottPairing, Submodule.coe_add, Pi.add_apply, add_mul, mul_add,
    ← mul_add (1 / (16 * π ^ 2)), ← Complex.add_re, ← Finset.sum_add_distrib, Matrix.trace_sub,
    Matrix.trace_add]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The pairing is homogeneous over the reals. -/
theorem atiyahBottPairing_smul {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (r : ℝ) (c c' : ρ.tangentCocycles) :
    atiyahBottPairing (r • c) c' = r * atiyahBottPairing c c' := by
  simp only [atiyahBottPairing, Submodule.coe_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, Matrix.trace_smul, ← Finset.smul_sum, Complex.smul_re]
  ring

/-- A cocycle vanishes at the empty word. -/
theorem tangentCocycles_one {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (c : ρ.tangentCocycles) : c.1 1 = 0 := by
  have h := c.2.2.1 1 1
  rw [mul_one] at h
  simpa [IrreducibleRep.holonomy] using h

/-- The infinitesimal conjugation by a skew-Hermitian matrix is a cocycle. -/
theorem coboundary_mem {g n : ℕ} {d : ZMod n} (ρ : IrreducibleRep g n d)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X) :
    (fun w => X - ρ.holonomy w * X * star (ρ.holonomy w)) ∈ ρ.tangentCocycles := by
  refine ⟨fun w => ⟨?_, ?_⟩, fun v w => ?_, ?_⟩
  · simp only [star_sub, StarMul.star_mul, star_star, hX, mul_neg, neg_mul, sub_neg_eq_add,
      mul_assoc]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_mul_cycle, mul_eq_one_comm.1 (ρ.holonomy_mul_star w),
      one_mul, sub_self]
  · simp only [ρ.holonomy_mul, StarMul.star_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [IrreducibleRep.holonomy_relator]
    have hz : ((specialUnitaryCentre n d).1.1 : Matrix (Fin n) (Fin n) ℂ) *
        star (specialUnitaryCentre n d).1.1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (specialUnitaryCentre n d).1)
    have hc : (specialUnitaryCentre n d).1.1 * X = X * (specialUnitaryCentre n d).1.1 := by
      obtain ⟨s, hs⟩ : ∃ s : ℂ, (specialUnitaryCentre n d).1.1 = s • 1 := ⟨_, rfl⟩
      rw [hs, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [hc, mul_assoc, hz, mul_one, sub_self]

/-- An infinitesimal conjugation pairs to zero with every cocycle, so the pairing is one of
cohomology classes. -/
theorem atiyahBottPairing_coboundary {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (X : Matrix (Fin n) (Fin n) ℂ) (δ c : ρ.tangentCocycles)
    (hδ : ∀ w, δ.1 w = X - ρ.holonomy w * X * star (ρ.holonomy w)) :
    atiyahBottPairing δ c = 0 := by
  let L := surfaceWord g
  let P : ℕ → FreeGroup (Fin g × Fin 2) := fun l => FreeGroup.mk (L.take l)
  let H := ρ.holonomy
  let S : FreeGroup (Fin g × Fin 2) → ℂ := fun w => Matrix.trace (c.1 w * (H w * X * star (H w)))
  let Q : (Fin g × Fin 2) × Bool → ℂ := fun x =>
    Matrix.trace (X * c.1 (FreeGroup.mk [x])) + Matrix.trace (c.1 (FreeGroup.mk [x]) *
      (H (FreeGroup.mk [x]) * X * star (H (FreeGroup.mk [x]))))
  have hu : ∀ w, star (H w) * H w = 1 := fun w => mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
  have hstep : ∀ w a, Matrix.trace (δ.1 w * c.1 (w * a) - c.1 w * δ.1 (w * a)) =
      (Matrix.trace (X * c.1 (w * a)) - Matrix.trace (X * c.1 w)) + (S (w * a) - S w) -
        (Matrix.trace (X * c.1 a) + Matrix.trace (c.1 a * (H a * X * star (H a)))) := by
    intro w a
    have h1 : Matrix.trace (H w * X * star (H w) * (H w * c.1 a * star (H w))) =
        Matrix.trace (X * c.1 a) := by
      rw [show H w * X * star (H w) * (H w * c.1 a * star (H w)) =
        H w * (X * c.1 a) * star (H w) by
          simp only [mul_assoc]; rw [← mul_assoc (star (H w)) (H w), hu, one_mul],
        Matrix.trace_mul_cycle, hu, one_mul]
    have h2 : Matrix.trace (H w * c.1 a * star (H w) *
        (H (w * a) * X * star (H (w * a)))) =
        Matrix.trace (c.1 a * (H a * X * star (H a))) := by
      rw [show H w * c.1 a * star (H w) * (H (w * a) * X * star (H (w * a))) =
        H w * (c.1 a * (H a * X * star (H a))) * star (H w) by
          simp only [H, ρ.holonomy_mul, StarMul.star_mul, mul_assoc]
          rw [← mul_assoc (star (ρ.holonomy w)) (ρ.holonomy w), hu, one_mul],
        Matrix.trace_mul_cycle, hu, one_mul]
    have hc : c.1 (w * a) = c.1 w + H w * c.1 a * star (H w) := c.2.2.1 w a
    simp only [hδ, S, H] at h1 h2 hc ⊢
    simp only [sub_mul, mul_sub, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (c.1 w) X, hc, mul_add, mul_add, add_mul, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, h1, h2,
      Matrix.trace_mul_comm (ρ.holonomy w * X * star (ρ.holonomy w)) (c.1 w)]
    ring
  have hP : ∀ l (hl : l < L.length), P (l + 1) = P l * FreeGroup.mk [L[l]] := fun l hl => by
    simp only [P]
    rw [List.take_succ_eq_append_getElem hl, ← FreeGroup.mul_mk]
  have hinv : ∀ x, Q (x, false) = -Q (x, true) := by
    intro x
    have he : (FreeGroup.mk [(x, false)] : FreeGroup (Fin g × Fin 2)) = (FreeGroup.of x)⁻¹ := rfl
    have hH : H (FreeGroup.of x)⁻¹ = star (H (FreeGroup.of x)) := by
      simp only [H, IrreducibleRep.holonomy, map_inv]
      rfl
    have hc : c.1 (FreeGroup.of x)⁻¹ =
        -(star (H (FreeGroup.of x)) * c.1 (FreeGroup.of x) * H (FreeGroup.of x)) := by
      have h := c.2.2.1 (FreeGroup.of x)⁻¹ (FreeGroup.of x)
      rw [inv_mul_cancel, tangentCocycles_one] at h
      simp only [H] at hH
      rw [hH, star_star] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hua : star (H (FreeGroup.of x)) * H (FreeGroup.of x) = 1 := hu _
    have hau : H (FreeGroup.of x) * star (H (FreeGroup.of x)) = 1 := ρ.holonomy_mul_star _
    simp only [Q, he, show (FreeGroup.mk [(x, true)] : FreeGroup (Fin g × Fin 2)) =
      FreeGroup.of x from rfl, hH, hc, star_star]
    generalize H (FreeGroup.of x) = a at hua hau ⊢
    rw [mul_neg, neg_mul, Matrix.trace_neg, Matrix.trace_neg,
      show star a * c.1 (FreeGroup.of x) * a * (star a * X * a) =
        star a * (c.1 (FreeGroup.of x) * (a * star a) * X) * a by simp only [mul_assoc],
      hau, mul_one, Matrix.trace_mul_cycle (star a) (c.1 (FreeGroup.of x) * X) a, hau, one_mul,
      Matrix.trace_mul_comm (c.1 (FreeGroup.of x)) X,
      show X * (star a * c.1 (FreeGroup.of x) * a) =
        (X * star a) * (c.1 (FreeGroup.of x) * a) by simp only [mul_assoc],
      Matrix.trace_mul_comm (X * star a) (c.1 (FreeGroup.of x) * a)]
    simp only [mul_assoc]
    ring
  have hQ : (L.map Q).sum = 0 := by
    show ((List.map Q ((List.finRange g).flatMap fun i => _))).sum = 0
    induction List.finRange g with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      simp [hinv]
  have hS0 : S (P 0) = 0 := by
    simp only [S, P, List.take_zero, FreeGroup.one_eq_mk.symm, tangentCocycles_one, zero_mul,
      Matrix.trace_zero]
  have hX0 : Matrix.trace (X * c.1 (P 0)) = 0 := by
    simp only [P, List.take_zero, FreeGroup.one_eq_mk.symm, tangentCocycles_one, mul_zero,
      Matrix.trace_zero]
  have hSn : S (P L.length) = 0 := by
    simp only [S, P, L, List.take_length, c.2.2.2, zero_mul, Matrix.trace_zero]
  have hXn : Matrix.trace (X * c.1 (P L.length)) = 0 := by
    simp only [P, L, List.take_length, c.2.2.2, mul_zero, Matrix.trace_zero]
  have hsum : ∑ l ∈ Finset.range L.length,
      Matrix.trace (δ.1 (P l) * c.1 (P (l + 1)) - c.1 (P l) * δ.1 (P (l + 1))) = 0 := by
    rw [Finset.sum_congr rfl fun l hl =>
      show _ = (Matrix.trace (X * c.1 (P (l + 1))) - Matrix.trace (X * c.1 (P l))) +
          (S (P (l + 1)) - S (P l)) - (L.map Q).getD l 0 by
        rw [Finset.mem_range] at hl
        rw [hP l hl, hstep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hl),
          Option.getD_some, List.getElem_map]]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun l => Matrix.trace (X * c.1 (P l))),
      Finset.sum_range_sub (fun l => S (P l)), hS0, hX0, hSn, hXn]
    have : ∑ l ∈ Finset.range L.length, (L.map Q).getD l 0 = (L.map Q).sum := by
      rw [← Fin.sum_univ_getElem (L.map Q), Finset.sum_range]
      refine Fintype.sum_equiv (finCongr (List.length_map Q).symm) _ _ fun l => ?_
      simp
    rw [this, hQ]
    ring
  show 1 / (16 * π ^ 2) * _ = (0 : ℝ)
  rw [show (∑ l ∈ Finset.range (surfaceWord g).length, _) = (0 : ℂ) from hsum, Complex.zero_re,
    mul_zero]

/-- The pairing is unchanged by conjugation by a fixed matrix, so it depends only on the class of
the representation. -/
theorem atiyahBottPairing_conj {g n : ℕ} {d : ZMod n} (k : specialUnitaryGroup (Fin n) ℂ)
    {ρ σ : IrreducibleRep g n d} (c c' : ρ.tangentCocycles) (e e' : σ.tangentCocycles)
    (h : ∀ w, e.1 w = k.1 * c.1 w * star k.1) (h' : ∀ w, e'.1 w = k.1 * c'.1 w * star k.1) :
    atiyahBottPairing e e' = atiyahBottPairing c c' := by
  have hk : star k.1 * k.1 = (1 : Matrix (Fin n) (Fin n) ℂ) :=
    congrArg Subtype.val (inv_mul_cancel k)
  simp only [atiyahBottPairing, h, h']
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  have : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      k.1 * A * star k.1 * (k.1 * B * star k.1) = k.1 * (A * B) * star k.1 := fun A B => by
    simp only [mul_assoc]
    rw [← mul_assoc (star k.1) k.1, hk, one_mul]
  rw [this, this, ← sub_mul, ← mul_sub, Matrix.trace_mul_cycle, hk, one_mul]

/-- A curve of irreducible representations in genus two and odd degree. -/
def deformation (v : Fin 2) (t : ℝ) : IrreducibleRep 2 2 1 :=
  ⟨⟨deformationValue v t, deformationValue_mem v t⟩, deformationValue_irreducible v t⟩

/-- The irreducible locus in genus two and odd degree is not empty. -/
theorem irreducibleModuli_nonempty : (irreducibleModuli 2 2 1).Nonempty :=
  ⟨_, (deformation 0 0).toModuli.2⟩

theorem isSmoothRepCurve_deformation (v : Fin 2) : IsSmoothRepCurve (deformation v) := by
  intro x i j
  simp only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
  obtain ⟨a, b⟩ := x
  fin_cases a
  · fin_cases b <;> exact contDiff_const
  · show ContDiff ℝ ∞ fun t =>
      ((if b = v then diagonalPhase t else 1 : specialUnitaryGroup (Fin 2) ℂ) : Matrix _ _ ℂ) i j
    split_ifs
    · have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) * I :=
        Complex.ofRealCLM.contDiff.mul contDiff_const
      fin_cases i <;> fin_cases j
      · exact h.cexp
      · exact contDiff_const
      · exact contDiff_const
      · exact h.neg.cexp
    · exact contDiff_const

theorem velocity_const {g n : ℕ} {d : ZMod n} (γ : ℝ → IrreducibleRep g n d)
    (w : FreeGroup (Fin g × Fin 2)) (C : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t, (γ t).holonomy w = C) : velocity γ w = 0 := by
  ext i j
  simp [velocity, h, Matrix.mul_apply]

theorem velocity_phase (γ : ℝ → IrreducibleRep 2 2 1) (w : FreeGroup (Fin 2 × Fin 2))
    (h : ∀ t, (γ t).holonomy w = -(diagonalPhase t).1) :
    velocity γ w = !![I, 0; 0, -I] := by
  have hd : ∀ c : ℂ, deriv (fun t : ℝ => exp ((t : ℂ) * c)) 0 = c := by
    intro c
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
    simpa using h1.cexp.deriv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [velocity, h, diagonalPhase, Matrix.mul_apply, Fin.sum_univ_two, hd I,
      show (fun t : ℝ => exp (-((t : ℂ) * I))) = fun t : ℝ => exp ((t : ℂ) * -I) by
        simp only [mul_neg], hd (-I)]

/-- The velocity of a deformation is a cocycle, with value `diag(i, -i)` at the moving
generator. -/
theorem velocity_deformation_mem :
    velocity (fun t => (⟨⟨deformationValue 0 t, deformationValue_mem 0 t⟩,
      deformationValue_irreducible 0 t⟩ : IrreducibleRep 2 2 1)) ∈
      IrreducibleRep.tangentCocycles (g := 2) (n := 2) (d := 1)
        ⟨⟨deformationValue 0 0, deformationValue_mem 0 0⟩, deformationValue_irreducible 0 0⟩ :=
  (isSmoothRepCurve_deformation 0).velocity_mem

/-- A function with values of non-zero trace is not a cocycle. -/
theorem one_notMem_tangentCocycles (ρ : IrreducibleRep 2 2 1) :
    (fun _ => Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∉ ρ.tangentCocycles := by
  intro h
  have := (h.1 1).2
  simp at this

/-- The values of a tangent vector lie in `su(2)`: the exponent of `a₁` in a word, times the scalar
`i`, is a cocycle with values in `u(2)` that vanishes on the relator, and no tangent vector. -/
theorem scalar_notMem_tangentCocycles (ρ : IrreducibleRep 2 2 1) :
    (fun w => (FreeGroup.lift (fun x => Multiplicative.ofAdd (if x = (0, 0) then (1 : ℤ) else 0))
      w).toAdd • (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∉ ρ.tangentCocycles := by
  intro h
  have := (h.1 (FreeGroup.of (0, 0))).2
  simp at this

/-- The tangent vectors at a representation form a real space that is not complex: the scalar `i`
takes every tangent vector but zero out of it, as `i su(n)` meets `su(n)` in zero only. -/
theorem smul_I_mem_tangentCocycles_iff {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (c : ρ.tangentCocycles) : (fun w => Complex.I • c.1 w) ∈ ρ.tangentCocycles ↔ c = 0 := by
  refine ⟨fun h => Subtype.ext (funext fun w => ?_), fun h => ?_⟩
  · have h1 : star (Complex.I • c.1 w) = -(Complex.I • c.1 w) := (h.1 w).1
    rw [star_smul, (c.2.1 w).1, smul_neg, neg_inj, Complex.star_def, Complex.conj_I,
      neg_smul, neg_eq_iff_eq_neg, ← smul_neg] at h1
    have h2 : c.1 w = -c.1 w := smul_right_injective _ Complex.I_ne_zero h1
    exact Matrix.ext fun i j => self_eq_neg.1 (congrFun (congrFun h2 i) j)
  · rw [h]
    convert ρ.tangentCocycles.zero_mem using 1
    exact funext fun _ => smul_zero _

/-- A tangent vector keeps the relation of the surface.  Moving only `a₁`, in the direction
`diag(i, -i)`, moves the commutator `[a₁, b₁]`, so the cocycle of the free group with these values
is no tangent vector.  Its value at a word is `diag(i, -i)` times the upper right entry of the
product of integral matrices that the word spells. -/
theorem moveFirst_notMem_tangentCocycles :
    (fun w => ((FreeGroup.lift (fun x : Fin 2 × Fin 2 =>
        if x = (0, 0) then (⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩ :
          (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
        else if x = (0, 1) then ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩
        else 1) w).1 0 1 : ℂ) • !![I, 0; 0, -I]) ∉
      IrreducibleRep.tangentCocycles (g := 2) (n := 2) (d := 1)
        ⟨⟨deformationValue 0 0, deformationValue_mem 0 0⟩, deformationValue_irreducible 0 0⟩ := by
  intro h
  have h1 := congrFun (congrFun h.2.2 0) 0
  simp [FreeGroup.lift_mk, surfaceWord, List.finRange_succ] at h1

/-- A curve of representations whose phase `t|t|` has no second derivative at zero is not
smooth. -/
theorem not_isSmoothRepCurve_mul_abs :
    ¬IsSmoothRepCurve fun t => (⟨⟨deformationValue 0 (t * |t|), deformationValue_mem 0 _⟩,
      deformationValue_irreducible 0 _⟩ : IrreducibleRep 2 2 1) := by
  intro h
  have h1 : ContDiff ℝ ∞ fun t : ℝ => exp ((t * |t| : ℝ) * I) := by
    simpa [IrreducibleRep.holonomy, deformationValue, diagonalPhase] using h (1, 0) 0 0
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simpa using (Asymptotics.isBigO_refl (fun t : ℝ => t) _).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using (continuous_abs.tendsto (0 : ℝ))))
    · refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv ?_
      rw [id, mul_comm t, sign_mul_self]
      ring
  have h2 : ∀ t : ℝ, deriv (fun t : ℝ => exp ((t * |t| : ℝ) * I)) t *
      exp (-((t * |t| : ℝ) * I)) = (2 * |t| : ℝ) * I := by
    intro t
    rw [(((hd t).ofReal_comp).mul_const I).cexp.deriv, mul_comm (exp _), mul_assoc, ← exp_add,
      add_neg_cancel, exp_zero, mul_one]
  have h3 : DifferentiableAt ℝ (fun t : ℝ => (deriv (fun t : ℝ => exp ((t * |t| : ℝ) * I)) t *
      exp (-((t * |t| : ℝ) * I))).im / 2) 0 := by
    have h4 : Differentiable ℝ (deriv fun t : ℝ => exp ((t * |t| : ℝ) * I)) :=
      (contDiff_infty_iff_deriv.1 h1).2.differentiable (by simp)
    have h5 : DifferentiableAt ℝ (fun t : ℝ => exp (-((t * |t| : ℝ) * I))) 0 :=
      (((hd 0).ofReal_comp.mul_const I).neg.cexp).differentiableAt
    exact ((Complex.imCLM.differentiableAt.comp 0 ((h4 0).mul h5))).div_const 2
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t => ?_))
  simp only [h2]
  simp

/-- The pairing of the two diagonal deformations along `a₂` and `b₂` is `-1/4π²`: the value
`∫ tr(X dx ∧ X dy) / 8π²` with `X = diag(i, -i)`. -/
theorem atiyahBottPairing_deformation :
    ∃ (h₀ : IsSmoothRepCurve fun t => (⟨⟨deformationValue 0 t, deformationValue_mem 0 t⟩,
        deformationValue_irreducible 0 t⟩ : IrreducibleRep 2 2 1))
      (h₁ : IsSmoothRepCurve fun t => (⟨⟨deformationValue 1 t, deformationValue_mem 1 t⟩,
        deformationValue_irreducible 1 t⟩ : IrreducibleRep 2 2 1))
      (h : (⟨⟨deformationValue 1 0, deformationValue_mem 1 0⟩,
          deformationValue_irreducible 1 0⟩ : IrreducibleRep 2 2 1) =
        ⟨⟨deformationValue 0 0, deformationValue_mem 0 0⟩, deformationValue_irreducible 0 0⟩),
      atiyahBottPairing (h₀.velocityCocycle rfl) (h₁.velocityCocycle h) = -(1 / (4 * π ^ 2)) := by
  have h0 : (deformation 1 0) = deformation 0 0 := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    have h1 : diagonalPhase 0 = 1 := by
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonalPhase]
    rcases x with _ | ⟨a, b⟩
    · rfl
    · fin_cases a <;> fin_cases b <;> simp [deformation, deformationValue, h1]
  refine ⟨isSmoothRepCurve_deformation 0, isSmoothRepCurve_deformation 1, h0, ?_⟩
  show atiyahBottPairing ((isSmoothRepCurve_deformation 0).velocityCocycle rfl)
    ((isSmoothRepCurve_deformation 1).velocityCocycle h0) = -(1 / (4 * π ^ 2))
  have hc : ∀ v t, (deformation v t).1.1 (some (0, 0)) * (deformation v t).1.1 (some (0, 1)) *
      ((deformation v t).1.1 (some (0, 0)))⁻¹ * ((deformation v t).1.1 (some (0, 1)))⁻¹ =
        (specialUnitaryCentre 2 1).1 := by
    intro v t
    refine Subtype.ext ?_
    rw [centre_val]
    show !![I, 0; 0, -I] * !![0, 1; -1, 0] * star !![I, 0; 0, -I] *
      star !![(0 : ℂ), 1; -1, 0] = -1
    ext i j
    fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have e : ∀ v t (l : List ((Fin 2 × Fin 2) × Bool)), (deformation v t).holonomy
      (FreeGroup.mk ([((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)] ++ l)) =
        -((FreeGroup.lift (fun x => (deformation v t).1.1 (some x)) (FreeGroup.mk l)).1) := by
    intro v t l
    have h4 : FreeGroup.lift (fun x => (deformation v t).1.1 (some x))
        (FreeGroup.mk [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)]) =
          (specialUnitaryCentre 2 1).1 := by
      rw [← hc v t, FreeGroup.lift_mk]
      simp [mul_assoc]
    rw [IrreducibleRep.holonomy, ← FreeGroup.mul_mk, map_mul, h4, Submonoid.coe_mul, centre_val,
      neg_one_mul]
  have hw : surfaceWord 2 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)] ++
      [((1, 0), true), ((1, 1), true), ((1, 0), false), ((1, 1), false)] := rfl
  have z : ∀ v : Fin 2, ∀ l ≤ 4,
      velocity (deformation v) (FreeGroup.mk ((surfaceWord 2).take l)) = 0 := by
    intro v l hl
    refine velocity_const _ _ ((deformation v 0).holonomy (FreeGroup.mk ((surfaceWord 2).take l)))
      fun t => ?_
    rw [hw]
    interval_cases l <;>
      simp [IrreducibleRep.holonomy, FreeGroup.lift_mk, deformation, deformationValue]
  simp only [atiyahBottPairing, IsSmoothRepCurve.velocityCocycle,
    show (surfaceWord 2).length = 8 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, z _ _ (show 0 ≤ 4 by norm_num), z _ _ (show 1 ≤ 4 by norm_num),
    z _ _ (show 2 ≤ 4 by norm_num), z _ _ (show 3 ≤ 4 by norm_num), z _ _ (le_refl 4)]
  have a5 : velocity (deformation 0) (FreeGroup.mk ((surfaceWord 2).take 5)) = !![I, 0; 0, -I] :=
    velocity_phase _ _ fun t => by
      rw [hw]; exact (e 0 t _).trans (by simp [deformation, deformationValue])
  have a6 : velocity (deformation 0) (FreeGroup.mk ((surfaceWord 2).take 6)) = !![I, 0; 0, -I] :=
    velocity_phase _ _ fun t => by
      rw [hw]; exact (e 0 t _).trans (by simp [deformation, deformationValue])
  have a7 : velocity (deformation 0) (FreeGroup.mk ((surfaceWord 2).take 7)) = 0 :=
    velocity_const _ _ (-1) fun t => by
      rw [hw]; exact (e 0 t _).trans (by simp [deformation, deformationValue])
  have a8 : velocity (deformation 0) (FreeGroup.mk ((surfaceWord 2).take 8)) = 0 :=
    velocity_const _ _ (-1) fun t => by
      rw [hw]; exact (e 0 t _).trans (by simp [deformation, deformationValue])
  have b5 : velocity (deformation 1) (FreeGroup.mk ((surfaceWord 2).take 5)) = 0 :=
    velocity_const _ _ (-1) fun t => by
      rw [hw]; exact (e 1 t _).trans (by simp [deformation, deformationValue])
  have b6 : velocity (deformation 1) (FreeGroup.mk ((surfaceWord 2).take 6)) = !![I, 0; 0, -I] :=
    velocity_phase _ _ fun t => by
      rw [hw]; exact (e 1 t _).trans (by simp [deformation, deformationValue])
  have b7 : velocity (deformation 1) (FreeGroup.mk ((surfaceWord 2).take 7)) = !![I, 0; 0, -I] :=
    velocity_phase _ _ fun t => by
      rw [hw]; exact (e 1 t _).trans (by simp [deformation, deformationValue])
  simp [a5, a6, a7, a8, b5, b6, b7, Matrix.trace_fin_two]
  field_simp
  ring

end QuantumRep.SUn.Moduli.Sanity

end
