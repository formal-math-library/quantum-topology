import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorTwoLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Braids in the legs of the completed tensor powers of `U_√ℏ`

The R-matrix solves the Yang–Baxter equation, so the braid group acts through the beads: a braid
gives a unit of the power with as many legs as strands, together with its permutation. Applied to
the inverse braid it gives the product of the beads of the crossings of a word from the bottom to
the top, each on the legs of the positions from which its strands start.

## Main definitions

* `Canon.FormalQuantumGroup.legPermute`: the permutations of the legs.
* `Canon.FormalQuantumGroup.braidLegs`: the homomorphism of the braid group.
* `Canon.FormalQuantumGroup.braidValue`: the product of the beads of a braid.

## Main statements

* `Canon.FormalQuantumGroup.legBead_braid`: the Yang–Baxter equation.
* `Canon.FormalQuantumGroup.braidValue_mul`: the value of a product of braids.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Permute

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} (a : I → I → ℤ) (d : I → kˣ) {n : ℕ}

/-- Placing in the same legs does nothing. -/
theorem rootPlace_refl : rootPlace a d (Function.Embedding.refl (Fin n)) = AlgHom.id _ _ :=
  rootPower_algHom_ext fun i x ↦ by rw [rootPlace_rootLeg]; rfl

/-- A power with its legs permuted. -/
def legPermuteEquiv (τ : Equiv.Perm (Fin n)) : RootPower a d n ≃ₐ[PowerSeries k] RootPower a d n :=
  AlgEquiv.ofAlgHom (rootPlace a d τ.toEmbedding) (rootPlace a d τ.symm.toEmbedding)
    (rootPower_algHom_ext fun i x ↦ by simp [rootPlace_rootLeg])
    (rootPower_algHom_ext fun i x ↦ by simp [rootPlace_rootLeg])

/-- The permutations of the legs of the units of a power. -/
def legPermute : Equiv.Perm (Fin n) →* MulAut (RootPower a d n)ˣ where
  toFun τ := Units.mapEquiv (legPermuteEquiv a d τ).toMulEquiv
  map_one' := MulEquiv.ext fun x ↦ Units.ext <| by
    change rootPlace a d (Function.Embedding.refl (Fin n)) (x : RootPower a d n) = x
    rw [rootPlace_refl]
    rfl
  map_mul' σ τ := MulEquiv.ext fun x ↦ Units.ext <| by
    change rootPlace a d (σ * τ).toEmbedding (x : RootPower a d n) =
      rootPlace a d σ.toEmbedding (rootPlace a d τ.toEmbedding (x : RootPower a d n))
    rw [rootPlace_rootPlace]
    rfl

/-- The permutations of the legs are placings. -/
theorem coe_legPermute (τ : Equiv.Perm (Fin n)) (x : (RootPower a d n)ˣ) :
    (legPermute a d τ x : RootPower a d n) = rootPlace a d τ.toEmbedding x :=
  rfl

end Permute

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {n : ℕ}

omit [Fintype I] [DecidableEq I] [Algebra ℚ k] in
/-- The exchange of `R₁₂` with `(Δ ⊗ id) R` gives the Yang–Baxter equation. -/
private theorem yangBaxter_mem {J : ∀ m, TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin m, Free I k))}
    (hJ : ∀ {m m' : ℕ} (σ : Fin m ↪ Fin m') {u}, u ∈ J m → mapAlgHom (placeLegs σ) u ∈ J m')
    {Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    {S : Set (PowerSeries (⨂[k] _ : Fin 3, Free I k))} (hS : J 3 = HAdic.closedSpan S)
    {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (hR : HAdic.IsUniversalRMatrix J Δ R) :
    HAdic.leg23 R * HAdic.leg13 R * HAdic.leg12 R -
      HAdic.leg12 R * HAdic.leg13 R * HAdic.leg23 R ∈ J 3 := by
  set e₀₁ : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  set s : Fin 3 ↪ Fin 3 := (Equiv.swap (0 : Fin 3) 1).toEmbedding with hs
  set G := comulFirst (k := k) Δ with hG
  set F := (mapAlgHom (placeLegs (k := k) (A := Free I k) s)).comp G with hF
  set E := fun b ↦ F b * HAdic.leg12 R - HAdic.leg12 R * G b with hE
  have hmul : ∀ b c, E b ∈ J 3 → E c ∈ J 3 → E (b * c) ∈ J 3 := fun b c hb hc ↦ by
    have e : E (b * c) = F b * E c + E b * G c := by
      simp only [hE, map_mul, mul_sub, sub_mul, mul_assoc]; abel
    rw [e]
    exact add_mem (TwoSidedIdeal.mul_mem_left _ _ _ hc) (TwoSidedIdeal.mul_mem_right _ _ _ hb)
  have hleg : ∀ (i : Fin 2) (x : Free I k),
      E (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i x) ∈ J 3 := by
    intro i x
    have h₀ := DFunLike.congr_fun (comulFirst_comp_zero Δ) x
    have h₁ := DFunLike.congr_fun (comulFirst_comp_one Δ) x
    simp only [AlgHom.comp_apply] at h₀ h₁
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hflip : mapAlgHom (placeLegs s) (mapAlgHom (placeLegs e₀₁) (Δ x)) =
          mapAlgHom (placeLegs e₀₁) (HAdic.flip (Δ x)) := by
        rw [HAdic.flip, mapAlgHom_placeLegs_placeLegs, mapAlgHom_placeLegs_placeLegs]
        congr 3
        ext j
        fin_cases j <;> rfl
      have := hJ e₀₁ (hR.flip_comul_mul x)
      rw [map_sub, map_mul, map_mul] at this
      simp only [hE, hF, hG, AlgHom.comp_apply, h₀]
      rw [hflip]
      exact this
    · have hfix : mapAlgHom (placeLegs (k := k) s) (legSeries 2 (C x)) = legSeries 2 (C x) := by
        rw [HAdic.mapAlgHom_placeLegs_legSeries]
        rfl
      have hcomm : Commute (legSeries (k := k) (2 : Fin 3) (C x)) (HAdic.leg12 R) :=
        HAdic.commute_of_coeff fun p q ↦ by
          simp only [legSeries, HAdic.leg12, mapAlgHom_apply, coeff_map]
          exact (commute_placeLegs_single (by decide) _ _).symm
      simp only [hE, hF, hG, AlgHom.comp_apply, h₁,
        show constSeries k (Free I k) x = C x from rfl, hfix, hcomm.eq, sub_self]
      exact zero_mem _
  have hconst : ∀ b, E b ∈ J 3 := by
    intro b
    induction b using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [tprod_eq_prod_single]
      simp only [hE, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, List.ofFn_succ,
        List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact HAdic.smul_mem_ideal _ c (hmul _ _ (hleg _ _) (hleg _ _))
    | add x y hx hy =>
      simp only [hE, map_add, add_mul, mul_add, add_sub_add_comm] at hx hy ⊢
      exact add_mem hx hy
  have h₂ : HAdic.extend F R * HAdic.leg12 R - HAdic.leg12 R * HAdic.extend G R ∈ J 3 := by
    rw [hS] at hconst ⊢
    exact HAdic.extend_mul_sub_mul_extend_mem_closedSpan hconst R
  have h₁ := hR.comul_first
  have h₁' := hJ s h₁
  rw [map_sub, map_mul, ← HAdic.extend_map_left] at h₁'
  have e₁ : mapAlgHom (placeLegs s) (HAdic.leg13 R) = HAdic.leg23 R := by
    rw [HAdic.leg13, HAdic.leg23, mapAlgHom_placeLegs_placeLegs]
    congr 3
    ext j
    fin_cases j <;> rfl
  have e₂ : mapAlgHom (placeLegs s) (HAdic.leg23 R) = HAdic.leg13 R := by
    rw [HAdic.leg13, HAdic.leg23, mapAlgHom_placeLegs_placeLegs]
    congr 3
    ext j
    fin_cases j <;> rfl
  rw [e₁, e₂] at h₁'
  have := add_mem (sub_mem h₂ (TwoSidedIdeal.mul_mem_right _ _ (HAdic.leg12 R) h₁'))
    (TwoSidedIdeal.mul_mem_left _ (HAdic.leg12 R) _ h₁)
  convert this using 1
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- The Yang–Baxter equation for the beads of three legs. -/
theorem legBead_braid {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    legBead h p q * legBead h p r * legBead h q r =
      legBead h q r * legBead h p r * legBead h p q := by
  set R := rMatrixSeries D d w h
  set φ : PowerSeries (⨂[k] _ : Fin 3, Free I k) →+* RootPower D.a d 3 :=
    ((rootMk D.a d 3).comp (HAdic.squareParameter (k := k))).toRingHom with hφ
  have hk : ∀ u ∈ relationIdeal d D.a 3, φ u = 0 := fun u hu ↦ by
    rw [hφ, ← map_zero φ]
    exact congrArg (toRootPower D.a d 3)
      ((RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 (by rwa [sub_zero])))
  have hplace : ∀ σ : Fin 2 ↪ Fin 3, φ (mapAlgHom (placeLegs σ) R) =
      (legBead h (σ 0) (σ 1) : RootPower D.a d 3) := fun σ ↦ by
    rw [coe_legBead_of_ne h (σ.injective.ne (by decide)), coe_rootRMatrix]
    have e : pairLeg (σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) = σ := by
      ext j; fin_cases j <;> rfl
    rw [e, rootPlace_rootMk, HAdic.mapAlgHom_squareParameter]
    rfl
  have key := hk _ (yangBaxter_mem (J := relationIdeal d D.a) (S := _)
    (fun σ _ hu ↦ mapAlgHom_placeLegs_mem σ hu) rfl
    ((isStandardRMatrix_rMatrixSeries h).isUniversalRMatrix h.isFiniteType))
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, sub_eq_zero, HAdic.leg12, HAdic.leg13,
    HAdic.leg23, hplace, hplace, hplace, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul] at key
  set σ : Fin 3 ↪ Fin n :=
    ⟨![p, q, r], fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]⟩ with hσ
  have := congrArg (Units.map (rootPlace D.a d σ).toMonoidHom) (Units.ext key)
  simp only [map_mul, map_rootPlace_legBead] at this
  exact this.symm

/-- The unit and transposition of a generator. -/
def braidLetter (i : Fin (n - 1)) :
    (RootPower D.a d n)ˣ ⋊[legPermute D.a d] Equiv.Perm (Fin n) :=
  ⟨(legBead h (BraidGroup.left i) (BraidGroup.right i))⁻¹,
    Equiv.swap (BraidGroup.left i) (BraidGroup.right i)⟩

theorem legPermute_legBead (τ : Equiv.Perm (Fin n)) (p q : Fin n) :
    legPermute D.a d τ (legBead h p q) = legBead h (τ p) (τ q) :=
  map_rootPlace_legBead h τ.toEmbedding p q

/-- The braid group in the units of a power and the permutations of its legs: a generator gives
the inverse of the bead on its two positions. -/
def braidLegs : BraidGroup n →* (RootPower D.a d n)ˣ ⋊[legPermute D.a d] Equiv.Perm (Fin n) :=
  BraidGroup.lift (braidLetter h)
    (fun i j hij ↦ by
      have hne : ∀ {a b : Fin n}, (a : ℕ) ≠ b → a ≠ b := fun hab e ↦ hab (congrArg Fin.val e)
      refine SemidirectProduct.ext ?_ ?_
      · simp only [braidLetter, SemidirectProduct.mul_left, map_inv, legPermute_legBead]
        rw [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne,
          Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne]
        rotate_left
        all_goals try (refine hne ?_; simp [BraidGroup.left, BraidGroup.right]; omega)
        refine (Commute.inv_inv ?_).eq
        refine Units.ext (commute_of_mem_legSupp ?_ (legBead_mem h _ _).1 (legBead_mem h _ _).1).eq
        simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
        omega
      · have := congrArg BraidGroup.toPerm (BraidGroup.σ_comm hij)
        simpa [braidLetter] using this)
    fun i j hij ↦ by
      have e : BraidGroup.left j = BraidGroup.right i := Fin.ext hij.symm
      have hab : BraidGroup.left i ≠ BraidGroup.right i := by
        simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
      have hac : BraidGroup.left i ≠ BraidGroup.right j := by
        simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega
      have hbc : BraidGroup.right i ≠ BraidGroup.right j := by
        simp [BraidGroup.right, Fin.ext_iff]; omega
      refine SemidirectProduct.ext ?_ ?_
      · simp only [braidLetter, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_inv,
          legPermute_legBead, Equiv.Perm.mul_apply, e, Equiv.swap_apply_left,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
          Equiv.swap_apply_of_ne_of_ne hab hac, ← mul_inv_rev, ← mul_assoc]
        exact congrArg Inv.inv (legBead_braid h hab hac hbc).symm
      · have := congrArg BraidGroup.toPerm (BraidGroup.σ_braid hij)
        simpa [braidLetter] using this

theorem braidLegs_σ (i : Fin (n - 1)) : braidLegs h (BraidGroup.σ i) = braidLetter h i :=
  BraidGroup.lift_σ _ _ _ i

/-- The permutation of a braid in the legs is its permutation. -/
theorem braidLegs_right (g : BraidGroup n) : (braidLegs h g).right = BraidGroup.toPerm g := by
  have e : SemidirectProduct.rightHom.comp (braidLegs h (n := n)) = BraidGroup.toPerm (n := n) :=
    BraidGroup.hom_ext fun i ↦ by
      simp [braidLegs_σ, braidLetter]
  exact DFunLike.congr_fun e g

/-- The product of the beads of the crossings of a braid, from the bottom to the top, on the legs
of the positions from which the strands start. -/
def braidValue (g : BraidGroup n) : (RootPower D.a d n)ˣ := (braidLegs h g⁻¹).left

theorem braidValue_one : braidValue h (1 : BraidGroup n) = 1 := by simp [braidValue]

/-- The beads of the lower braid come first. -/
theorem braidValue_mul (g g' : BraidGroup n) :
    braidValue h (g * g') =
      braidValue h g' * legPermute D.a d (BraidGroup.toPerm g')⁻¹ (braidValue h g) := by
  simp only [braidValue, mul_inv_rev, map_mul, SemidirectProduct.mul_left, map_inv,
    SemidirectProduct.inv_right, braidLegs_right]

/-- The bead of a positive crossing: the first leg starts on the right. -/
theorem braidValue_σ (i : Fin (n - 1)) :
    braidValue h (BraidGroup.σ i) = legBead h (BraidGroup.right i) (BraidGroup.left i) := by
  simp [braidValue, braidLegs_σ, braidLetter, legPermute_legBead]

/-- The bead of a negative crossing: the first leg starts on the left. -/
theorem braidValue_inv_σ (i : Fin (n - 1)) :
    braidValue h (BraidGroup.σ i)⁻¹ =
      (legBead h (BraidGroup.left i) (BraidGroup.right i))⁻¹ := by
  simp [braidValue, braidLegs_σ, braidLetter]

end Canon.FormalQuantumGroup

end
