import Canon.RepresentationTheory.FiniteGroup.ProjectiveCount
import Canon.Lemmas.RepresentationTheory.PauliOperator
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic

/-!
# Tests for the number of irreducible projective representations

The Pauli matrices `X ^ a₁ * Z ^ a₂` are an irreducible projective representation of the
four-group for the sign `c (a, b) = (-1) ^ (a₂ * b₁)`, and the only one up to isomorphism, so that
`r((ℤ/2)²; c) = 1`; the Hadamard matrix is an isomorphism from them to the matrices
`Z ^ a₁ * X ^ a₂`; the group of order two has `r = 2` for the trivial cocycle; `r(G; c)` depends
only on the class of `c` modulo coboundaries, and it is `0` unless `c` is a 2-cocycle.
-/

namespace ProjectiveCountSanity

open Group

/-! ### The Pauli matrices -/

/-- The four-group `(ℤ/2)²`, written multiplicatively. -/
abbrev K4 : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The generator `(1, 0)` of the four-group. -/
abbrev xK : K4 := Multiplicative.ofAdd (1, 0)

/-- The generator `(0, 1)` of the four-group. -/
abbrev zK : K4 := Multiplicative.ofAdd (0, 1)

/-- The Pauli matrices `X ^ a₁ * Z ^ a₂` are a projective representation of the four-group for
the sign `(-1) ^ (a₂ * b₁)`. -/
theorem isProjectiveRep_pauli : IsProjectiveRep PauliRep.circleCocycle PauliRep.endOp :=
  ⟨PauliRep.isUnit_endOp, PauliRep.endOp_mul⟩

/-- The Pauli matrices are an irreducible projective representation of the four-group. -/
theorem isIrreducibleProjectiveRep_pauli :
    IsIrreducibleProjectiveRep PauliRep.circleCocycle PauliRep.endOp :=
  ⟨isProjectiveRep_pauli, inferInstance, PauliRep.eq_bot_or_eq_top_of_le_comap_endOp⟩

theorem circleCocycle_xK_zK : PauliRep.circleCocycle (xK, zK) = 1 := by
  simp [PauliRep.circleCocycle]

theorem circleCocycle_zK_xK : PauliRep.circleCocycle (zK, xK) = -1 := by
  simp [PauliRep.circleCocycle]

/-- In a projective representation for the Pauli sign, the operators of `(1, 0)` and `(0, 1)`
are involutions that anticommute. -/
theorem pauli_relations {V : Type*} [AddCommGroup V] [Module ℂ V] {R : K4 → Module.End ℂ V}
    (hR : IsProjectiveRep PauliRep.circleCocycle R) :
    R 1 = 1 ∧ R xK * R xK = 1 ∧ R zK * R zK = 1 ∧ R (xK * zK) = R xK * R zK ∧
      R zK * R xK = -(R xK * R zK) := by
  have h1 : R 1 = 1 := by
    have h := hR.2 1 1
    have hc : PauliRep.circleCocycle (1, 1) = 1 := by simp [PauliRep.circleCocycle]
    rw [hc, mul_one, Circle.coe_one, one_smul] at h
    exact (hR.1 1).mul_left_cancel (h.trans (mul_one _).symm)
  have hxx := hR.2 xK xK
  have hzz := hR.2 zK zK
  have hxz := hR.2 xK zK
  have hzx := hR.2 zK xK
  have cxx : PauliRep.circleCocycle (xK, xK) = 1 := by simp [PauliRep.circleCocycle]
  have czz : PauliRep.circleCocycle (zK, zK) = 1 := by simp [PauliRep.circleCocycle]
  rw [PauliRep.mul_self, cxx, Circle.coe_one, one_smul, h1] at hxx
  rw [PauliRep.mul_self, czz, Circle.coe_one, one_smul, h1] at hzz
  rw [circleCocycle_xK_zK, Circle.coe_one, one_smul] at hxz
  rw [circleCocycle_zK_xK, mul_comm zK xK, ← hxz] at hzx
  refine ⟨h1, hxx, hzz, hxz.symm, ?_⟩
  rw [hzx]
  simp

/-- Every irreducible projective representation of the four-group for the Pauli sign is
isomorphic to the one by the Pauli matrices. -/
theorem exists_linearEquiv_pauli {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Multiplicative (ZMod 2 × ZMod 2) → Module.End ℂ V}
    (hR : IsIrreducibleProjectiveRep PauliRep.circleCocycle R) :
    ∃ e : (Fin 2 → ℂ) ≃ₗ[ℂ] V, ∀ a, e.toLinearMap ∘ₗ PauliRep.endOp a = R a ∘ₗ e.toLinearMap := by
  obtain ⟨h1, hxx, hzz, hxz, hzx⟩ := pauli_relations hR.1
  have := hR.2.1
  obtain ⟨e, hcx, hcz⟩ := PauliRep.exists_linearEquiv_of_anticommute (R xK) (R zK) hxx hzz hzx
    fun W hX hZ => hR.2.2 W <| by
      rw [PauliRep.forall_iff]
      refine ⟨?_, hX, hZ, ?_⟩
      · show W ≤ W.comap (R 1)
        rw [h1]
        exact le_rfl
      · show W ≤ W.comap (R (xK * zK))
        rw [hxz]
        exact fun w hw => hX (hZ hw)
  refine ⟨e, ?_⟩
  rw [PauliRep.forall_iff]
  refine ⟨?_, hcx, hcz, ?_⟩
  · show e.toLinearMap ∘ₗ PauliRep.endOp 1 = R 1 ∘ₗ e.toLinearMap
    rw [PauliRep.endOp_one, h1]
    rfl
  · show e.toLinearMap ∘ₗ PauliRep.endOp (xK * zK) = R (xK * zK) ∘ₗ e.toLinearMap
    have hop : PauliRep.endOp (xK * zK) = PauliRep.endOp xK * PauliRep.endOp zK := by
      rw [PauliRep.endOp_mul, circleCocycle_xK_zK, Circle.coe_one, one_smul]
    rw [hop, hxz, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hcx,
      LinearMap.comp_assoc, hcz, LinearMap.comp_assoc]

/-- The source's example: `r((ℤ/2)²; c) = 1` for the sign `c (a, b) = (-1) ^ (a₂ * b₁)`, with
`a₂` and `b₁` read in `{0, 1}`. -/
theorem numIrreducibleProjectiveRep_pauli
    (c : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → Circle)
    (hc : ∀ a b, c (a, b) = (-1) ^ (a.toAdd.2.val * b.toAdd.1.val)) :
    numIrreducibleProjectiveRep c = 1 := by
  obtain rfl : c = PauliRep.circleCocycle :=
    funext fun ⟨a, b⟩ => (hc a b).trans (PauliRep.circleCocycle_apply a b).symm
  let std : IrreducibleProjectiveRep PauliRep.circleCocycle :=
    ⟨ModuleCat.of ℂ (Fin 2 → ℂ), PauliRep.endOp, isIrreducibleProjectiveRep_pauli⟩
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨Quot.mk _ std⟩⟩
  induction a using Quot.ind with
  | mk X =>
    induction b using Quot.ind with
    | mk Y =>
      obtain ⟨e, he⟩ := exists_linearEquiv_pauli X.2.2
      obtain ⟨f, hf⟩ := exists_linearEquiv_pauli Y.2.2
      exact (Quot.sound (a := std) ⟨e, he⟩).symm.trans (Quot.sound (a := std) ⟨f, hf⟩)

/-- The source's example in full: for the sign `c (a, b) = (-1) ^ (a₂ * b₁)` the Pauli matrices
`X ^ a₁ * Z ^ a₂` are an irreducible `c`-projective representation of the four-group on `ℂ²`,
every irreducible `c`-projective representation is isomorphic to them, and so theirs is the one
class that `r((ℤ/2)²; c) = 1` counts. -/
theorem numIrreducibleProjectiveRep_pauli_class
    (c : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → Circle)
    (hc : ∀ a b, c (a, b) = (-1) ^ (a.toAdd.2.val * b.toAdd.1.val))
    (R : Multiplicative (ZMod 2 × ZMod 2) → Module.End ℂ (Fin 2 → ℂ))
    (hR : ∀ a, R a = Matrix.toLin' ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ a.toAdd.1.val *
      !![1, 0; 0, -1] ^ a.toAdd.2.val)) :
    IsIrreducibleProjectiveRep c R ∧
      (∀ X : IrreducibleProjectiveRep c, ∃ e : (Fin 2 → ℂ) ≃ₗ[ℂ] X.1,
        ∀ a, e.toLinearMap ∘ₗ R a = X.2.1 a ∘ₗ e.toLinearMap) ∧
      numIrreducibleProjectiveRep c = 1 := by
  obtain rfl : c = PauliRep.circleCocycle :=
    funext fun ⟨a, b⟩ => (hc a b).trans (PauliRep.circleCocycle_apply a b).symm
  obtain rfl : R = PauliRep.endOp :=
    funext fun a => (hR a).trans (PauliRep.endOp_eq_toLin'_pow a).symm
  exact ⟨isIrreducibleProjectiveRep_pauli, fun X => exists_linearEquiv_pauli X.2.2,
    numIrreducibleProjectiveRep_pauli _ PauliRep.circleCocycle_apply⟩

/-- A family of operators carried from an irreducible `c`-projective representation by a linear
isomorphism is an irreducible `c`-projective representation. -/
theorem isIrreducibleProjectiveRep_of_linearEquiv {G : Type*} [Group G] {c : G × G → Circle}
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {R : G → Module.End ℂ V} {R' : G → Module.End ℂ V'} (hR : IsIrreducibleProjectiveRep c R)
    (e : V ≃ₗ[ℂ] V') (he : ∀ g, e.toLinearMap ∘ₗ R g = R' g ∘ₗ e.toLinearMap) :
    IsIrreducibleProjectiveRep c R' := by
  have he' : ∀ g x, e (R g x) = R' g (e x) := fun g x => LinearMap.congr_fun (he g) x
  have hR' : ∀ g, R' g = e.conjRingEquiv (R g) := fun g => by
    ext x
    have := he' g (e.symm x)
    simpa using this.symm
  have := hR.2.1
  refine ⟨⟨fun g => ?_, fun g h => ?_⟩, e.symm.toEquiv.nontrivial, fun W hW => ?_⟩
  · rw [hR']
    exact (hR.1.1 g).map e.conjRingEquiv
  · rw [hR', hR', hR', ← map_mul, hR.1.2 g h]
    ext x
    simp
  · have hinv : ∀ g, W.comap e.toLinearMap ≤ (W.comap e.toLinearMap).comap (R g) :=
      fun g x hx => by
        show e (R g x) ∈ W
        rw [he' g x]
        exact hW g hx
    rcases hR.2.2 (W.comap e.toLinearMap) hinv with h0 | h1
    · refine Or.inl (eq_bot_iff.2 fun y hy => ?_)
      have hy' : e.symm y ∈ W.comap e.toLinearMap := by simpa using hy
      rw [h0, Submodule.mem_bot] at hy'
      simpa using congrArg e hy'
    · refine Or.inr (eq_top_iff.2 fun y _ => ?_)
      have hy' : e.symm y ∈ W.comap e.toLinearMap := h1 ▸ Submodule.mem_top
      simpa using hy'

/-- The source's second example: the Hadamard matrix carries the matrices `X ^ a₁ * Z ^ a₂` to
the matrices `Z ^ a₁ * X ^ a₂`, which are therefore an irreducible projective representation for
the same sign, isomorphic to the first. -/
theorem isIrreducibleProjectiveRep_pauliZX :
    IsIrreducibleProjectiveRep PauliRep.circleCocycle PauliRep.endOpZX :=
  isIrreducibleProjectiveRep_of_linearEquiv isIrreducibleProjectiveRep_pauli
    PauliRep.hadamardEquiv PauliRep.hadamardEquiv_comp_endOp

/-- The source's second example with the count: as `r((ℤ/2)²; c) = 1`, any two irreducible
projective representations for the sign `c (a, b) = (-1) ^ (a₂ * b₁)` are isomorphic; the matrices
`Z ^ a₁ * X ^ a₂` are one, and the Hadamard matrix `T = !![1, 1; 1, -1]` is an isomorphism from
the matrices `X ^ a₁ * Z ^ a₂` to them. -/
theorem numIrreducibleProjectiveRep_pauli_hadamard
    (c : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → Circle)
    (hc : ∀ a b, c (a, b) = (-1) ^ (a.toAdd.2.val * b.toAdd.1.val))
    (R' : Multiplicative (ZMod 2 × ZMod 2) → Module.End ℂ (Fin 2 → ℂ))
    (hR' : ∀ a, R' a = Matrix.toLin' ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ^ a.toAdd.1.val *
      !![0, 1; 1, 0] ^ a.toAdd.2.val)) :
    numIrreducibleProjectiveRep c = 1 ∧ IsIrreducibleProjectiveRep c R' ∧
      ∃ e : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
        e.toLinearMap = Matrix.toLin' (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∧
          ∀ a, e.toLinearMap ∘ₗ Matrix.toLin' ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^
            a.toAdd.1.val * !![1, 0; 0, -1] ^ a.toAdd.2.val) = R' a ∘ₗ e.toLinearMap := by
  obtain rfl : c = PauliRep.circleCocycle :=
    funext fun ⟨a, b⟩ => (hc a b).trans (PauliRep.circleCocycle_apply a b).symm
  obtain rfl : R' = PauliRep.endOpZX :=
    funext fun a => (hR' a).trans (PauliRep.endOpZX_eq_toLin'_pow a).symm
  refine ⟨numIrreducibleProjectiveRep_pauli _ PauliRep.circleCocycle_apply,
    isIrreducibleProjectiveRep_pauliZX,
    PauliRep.hadamardEquiv, PauliRep.hadamardEquiv_toLinearMap, fun a => ?_⟩
  rw [← PauliRep.endOp_eq_toLin'_pow]
  exact PauliRep.hadamardEquiv_comp_endOp a

/-! ### Cocycles and coboundaries -/

/-- If there is an irreducible `c`-projective representation at all, then `c` is a 2-cocycle. -/
theorem cocycle_of_numIrreducibleProjectiveRep_ne_zero {G : Type*} [Group G] (c : G × G → Circle)
    (hc : numIrreducibleProjectiveRep c ≠ 0) (g h k : G) :
    c (g, h) * c (g * h, k) = c (h, k) * c (g, h * k) := by
  obtain ⟨⟨V, R, hR⟩⟩ := (Nat.card_ne_zero.1 hc).1
  have e1 : R g * R h * R k = ((c (g, h) : ℂ) * c (g * h, k)) • R (g * (h * k)) := by
    rw [hR.1.2 g h, smul_mul_assoc, hR.1.2 (g * h) k, smul_smul, mul_assoc]
  have e2 : R g * (R h * R k) = ((c (h, k) : ℂ) * c (g, h * k)) • R (g * (h * k)) := by
    rw [hR.1.2 h k, mul_smul_comm, hR.1.2 g (h * k), smul_smul]
  rw [mul_assoc, e2] at e1
  obtain ⟨u, hu⟩ := hR.1.1 (g * (h * k))
  rw [← hu] at e1
  have e3 := congrArg (· * ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V)) e1
  simp only [smul_mul_assoc, Units.mul_inv] at e3
  have := hR.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have e4 := smul_left_injective ℂ hv (LinearMap.congr_fun e3 v)
  apply Circle.coe_injective
  rw [Circle.coe_mul, Circle.coe_mul]
  exact e4.symm

/-- Rescaling the operators of an irreducible `c`-projective representation by `b g` gives an
irreducible `c'`-projective representation, when
`c' (g, h) * b (g * h) = c (g, h) * (b g * b h)`. -/
theorem isIrreducibleProjectiveRep_smul {G : Type*} [Group G] {c c' : G × G → Circle} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {R : G → Module.End ℂ V} (hR : IsIrreducibleProjectiveRep c R)
    (b : G → Circle) (hb : ∀ g h, c' (g, h) * b (g * h) = c (g, h) * (b g * b h)) :
    IsIrreducibleProjectiveRep c' fun g => (b g : ℂ) • R g := by
  have hb0 : ∀ g, (b g : ℂ) ≠ 0 := fun g => Circle.coe_ne_zero _
  refine ⟨⟨fun g => ?_, fun g h => ?_⟩, hR.2.1, fun W hW => hR.2.2 W fun g x hx => ?_⟩
  · show IsUnit ((b g : ℂ) • R g)
    rw [Algebra.smul_def]
    exact ((IsUnit.mk0 _ (hb0 g)).map (algebraMap ℂ (Module.End ℂ V))).mul (hR.1.1 g)
  · rw [smul_mul_smul_comm, hR.1.2 g h, smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul,
      ← Circle.coe_mul, hb g h, mul_comm]
  · have h1 : (b g : ℂ) • R g x ∈ W := hW g hx
    have h2 := W.smul_mem (b g : ℂ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (hb0 g), one_smul] at h2

/-- The number `r(G; c)` depends only on the class of `c` modulo coboundaries. -/
theorem numIrreducibleProjectiveRep_mul_coboundary {G : Type*} [Group G] (c : G × G → Circle)
    (b : G → Circle) :
    numIrreducibleProjectiveRep (fun p => c p * (b p.1 * b p.2 / b (p.1 * p.2))) =
      numIrreducibleProjectiveRep c := by
  have hb0 : ∀ g, (b g : ℂ) ≠ 0 := fun g => Circle.coe_ne_zero _
  let e : IrreducibleProjectiveRep (fun p => c p * (b p.1 * b p.2 / b (p.1 * p.2))) ≃
      IrreducibleProjectiveRep c :=
    { toFun := fun X => ⟨X.1, fun g => ((b g)⁻¹ : Circle) • X.2.1 g,
        isIrreducibleProjectiveRep_smul X.2.2 (fun g => (b g)⁻¹) fun g h => by
          rw [div_eq_mul_inv, mul_assoc (c (g, h)), mul_right_comm (b g * b h),
            mul_mul_mul_comm (b g) (b h), mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]⟩
      invFun := fun Y => ⟨Y.1, fun g => (b g : ℂ) • Y.2.1 g,
        isIrreducibleProjectiveRep_smul Y.2.2 b fun g h => by
          simp [div_eq_mul_inv, mul_assoc]⟩
      left_inv := fun X => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun g => ?_)))
        simp [smul_smul, hb0 g, Circle.smul_def]
      right_inv := fun Y => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun g => ?_)))
        simp [smul_smul, hb0 g, Circle.smul_def] }
  refine Nat.card_congr (Quot.congr e fun X Y => ?_)
  have hsm : ∀ g, (((b g)⁻¹ : Circle) : ℂ) ≠ 0 := fun g => Circle.coe_ne_zero _
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun g => ?_⟩
    show f.toLinearMap ∘ₗ (((b g)⁻¹ : Circle) • X.2.1 g) =
      (((b g)⁻¹ : Circle) • Y.2.1 g) ∘ₗ f.toLinearMap
    rw [Circle.smul_def, Circle.smul_def, LinearMap.comp_smul, LinearMap.smul_comp, hf g]
  · rintro ⟨f, hf⟩
    refine ⟨f, fun g => ?_⟩
    have h := hf g
    change f.toLinearMap ∘ₗ (((b g)⁻¹ : Circle) • X.2.1 g) =
      (((b g)⁻¹ : Circle) • Y.2.1 g) ∘ₗ f.toLinearMap at h
    rw [Circle.smul_def, Circle.smul_def, LinearMap.comp_smul, LinearMap.smul_comp] at h
    exact smul_right_injective _ (hsm g) h

/-! ### The trivial cocycle -/

/-- For the trivial cocycle the projective representations are the representations. -/
theorem isProjectiveRep_one_iff {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : G → Module.End ℂ V) :
    IsProjectiveRep (1 : G × G → Circle) R ↔ ∃ ρ : Representation ℂ G V, ∀ g, ρ g = R g := by
  constructor
  · intro hR
    have hmul : ∀ g h, R g * R h = R (g * h) := fun g h => by
      have := hR.2 g h
      rwa [Pi.one_apply, Circle.coe_one, one_smul] at this
    have h1 : R 1 = 1 :=
      (hR.1 1).mul_left_cancel ((hmul 1 1).trans ((congrArg R (mul_one 1)).trans (mul_one _).symm))
    exact ⟨{ toFun := R, map_one' := h1, map_mul' := fun g h => (hmul g h).symm }, fun g => rfl⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun g => ?_, fun g h => ?_⟩
    · rw [← hρ]
      exact (Group.isUnit g).map ρ
    · rw [← hρ, ← hρ, ← hρ, Pi.one_apply, Circle.coe_one, one_smul, map_mul]

/-- The two homomorphisms from the group `ℤˣ` of order two to the nonzero complex numbers give
irreducible representations on `ℂ`. -/
theorem isIrreducibleProjectiveRep_unitsSignOp {t : ℂ} (ht : t * t = 1) :
    IsIrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle) (Int.unitsSignOp t) := by
  refine ⟨⟨Int.isUnit_unitsSignOp ht, fun g h => ?_⟩, inferInstance, fun W _ => ?_⟩
  · rw [Pi.one_apply, Circle.coe_one, one_smul, Int.unitsSignOp_mul ht]
  · exact Ideal.eq_bot_or_top (K := ℂ) W

/-- Every irreducible representation of the group `ℤˣ` of order two is isomorphic to the
representation on `ℂ` by which `-1` acts as `1`, or to the one by which it acts as `-1`. -/
theorem exists_linearEquiv_unitsSignOp {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : ℤˣ → Module.End ℂ V} (hR : IsIrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle) R) :
    ∃ t : ℂ, (t = 1 ∨ t = -1) ∧
      ∃ e : ℂ ≃ₗ[ℂ] V, ∀ g, e.toLinearMap ∘ₗ Int.unitsSignOp t g = R g ∘ₗ e.toLinearMap := by
  have hmul : ∀ g h, R g * R h = R (g * h) := fun g h => by
    have := hR.1.2 g h
    rwa [Pi.one_apply, Circle.coe_one, one_smul] at this
  have h1 : R 1 = 1 :=
    (hR.1.1 1).mul_left_cancel ((hmul 1 1).trans ((congrArg R (mul_one 1)).trans (mul_one _).symm))
  have hss : R (-1) * R (-1) = 1 := by rw [hmul, neg_mul_neg, mul_one, h1]
  have := hR.2.1
  obtain ⟨t, ht, e, he⟩ := PauliRep.exists_linearEquiv_of_involution (R (-1)) hss
    fun W hW => hR.2.2 W fun g => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [h1]
        exact le_rfl
      · exact hW
  refine ⟨t, ht, e, fun g => LinearMap.ext fun z => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · show e (Int.unitsSignOp t 1 z) = R 1 (e z)
    rw [h1, Int.unitsSignOp_one]
    rfl
  · show e (Int.unitsSignOp t (-1) z) = R (-1) (e z)
    rw [Int.unitsSignOp_neg_one, ← he]
    rfl

/-- The group of order two has two irreducible representations: `r(ℤˣ; 1) = 2`. -/
theorem numIrreducibleProjectiveRep_units_int :
    numIrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle) = 2 := by
  let A : IrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle) :=
    ⟨ModuleCat.of ℂ ℂ, Int.unitsSignOp 1, isIrreducibleProjectiveRep_unitsSignOp (by norm_num)⟩
  let B : IrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle) :=
    ⟨ModuleCat.of ℂ ℂ, Int.unitsSignOp (-1), isIrreducibleProjectiveRep_unitsSignOp (by norm_num)⟩
  refine Nat.card_eq_two_iff.2 ⟨Quot.mk _ A, Quot.mk _ B, fun h => ?_, ?_⟩
  · -- whether `-1` acts as the identity tells the two classes apart
    have h' := congrArg (Quot.lift
      (fun X : IrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle) => X.2.1 (-1) = 1)
      (fun X Y ⟨e, he⟩ => propext ⟨fun hX => LinearMap.ext fun y => by
          have := LinearMap.congr_fun (he (-1)) (e.symm y)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hX, Module.End.one_apply,
            LinearEquiv.apply_symm_apply] at this
          exact this.symm,
        fun hY => LinearMap.ext fun x => by
          have := LinearMap.congr_fun (he (-1)) x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hY, Module.End.one_apply] at this
          exact e.injective this⟩)) h
    have hA : Int.unitsSignOp 1 (-1) = 1 := by rw [Int.unitsSignOp_neg_one, one_smul]
    have hB : Int.unitsSignOp (-1) (-1) = 1 := Eq.mp h' hA
    have := LinearMap.congr_fun hB (1 : ℂ)
    rw [Int.unitsSignOp_neg_one] at this
    norm_num at this
  · refine Set.eq_univ_of_forall fun x => ?_
    induction x using Quot.ind with
    | mk X =>
      obtain ⟨t, ht, e, he⟩ := exists_linearEquiv_unitsSignOp X.2.2
      rcases ht with rfl | rfl
      · exact Or.inl (Quot.sound (a := A) ⟨e, he⟩).symm
      · exact Or.inr (Quot.sound (a := B) ⟨e, he⟩).symm

/-- The trivial representation of `ℤˣ` on `ℂ²` is not irreducible. -/
theorem not_isIrreducibleProjectiveRep_one :
    ¬ IsIrreducibleProjectiveRep (1 : ℤˣ × ℤˣ → Circle)
      fun _ => (1 : Module.End ℂ (Fin 2 → ℂ)) := by
  intro h
  rcases h.2.2 (Submodule.span ℂ {![1, 0]}) (fun g x hx => hx) with h0 | h1
  · have : (![1, 0] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} := Submodule.mem_span_singleton_self _
    rw [h0, Submodule.mem_bot] at this
    simpa using congrFun this 0
  · have : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} := h1 ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    simpa using congrFun ha 1

/-! ### Finite groups -/

/-- An irreducible projective representation of a finite group is finite-dimensional. -/
theorem finiteDimensional_of_isIrreducibleProjectiveRep {G : Type*} [Group G] [Finite G]
    {c : G × G → Circle} {V : Type*} [AddCommGroup V] [Module ℂ V] {R : G → Module.End ℂ V}
    (hR : IsIrreducibleProjectiveRep c R) : FiniteDimensional ℂ V := by
  have := hR.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have htop : Submodule.span ℂ (Set.range fun g => R g v) = ⊤ := by
    refine (hR.2.2 _ fun h => Submodule.span_le.2 ?_).resolve_left fun hbot => ?_
    · rintro _ ⟨g, rfl⟩
      show R h (R g v) ∈ Submodule.span ℂ (Set.range fun g => R g v)
      rw [← Module.End.mul_apply, hR.1.2 h g, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h * g, rfl⟩)
    · have h1 : R 1 v ∈ Submodule.span ℂ (Set.range fun g => R g v) :=
        Submodule.subset_span ⟨1, rfl⟩
      rw [hbot, Submodule.mem_bot] at h1
      obtain ⟨u, hu⟩ := hR.1.1 1
      have : ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) (R 1 v) = v := by
        rw [← hu, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
      rw [h1, map_zero] at this
      exact hv this.symm
  exact Module.finite_def.2 (htop ▸ Submodule.fg_span (Set.finite_range _))

end ProjectiveCountSanity
