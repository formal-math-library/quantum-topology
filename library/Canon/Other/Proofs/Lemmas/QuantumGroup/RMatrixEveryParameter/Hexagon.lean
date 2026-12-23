import Canon.Other.Proofs.Lemmas.Algebra.MvPowerSeriesTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Theta
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Weights

/-!
# The comultiplication of the quasi-R-matrix

For `q` not a root of unity the series `Θ` of the quasi-R-matrix satisfies, in `U ⊗ (U ⊗ U)`,
`(1 ⊗ Δ) Θ = Θ₁₃' Θ₁₂` and `(Δ ⊗ 1) Θ = Θ₁₃'' Θ₂₃`, where the middle leg of the part of degree `β`
of `Θ₁₃'`, `Θ₁₃''` carries `K (-β)`, `K β`. Both sides of the first identity intertwine the same two
comultiplications of `F i`, so their difference kills every vector that the `F i` make out of a
highest weight vector in the first factor, and such vectors separate the subalgebra of the `E i`;
the exchange of the `E i` and the `F i` gives the second identity from the first.

## Main statements

* `Canon.QuantumGroup.map_comulTail_quasiRSeries`, `Canon.QuantumGroup.map_comulHead_quasiRSeries`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The quantum group of the root lattice, as one leg of its tensor powers. -/
abbrev Leg := QuantumGroup D.rootLattice q

/-- The tensor square of the quantum group. -/
abbrev TwoLegs := Leg D q ⊗[k] Leg D q

/-- The tensor cube of the quantum group. -/
abbrev ThreeLegs := Leg D q ⊗[k] TwoLegs D q

/-- `x ⊗ y ↦ x ⊗ Δ y`. -/
def comulTail : (TwoLegs D q) →ₐ[k] (ThreeLegs D q) :=
  Algebra.TensorProduct.map (AlgHom.id k _) (comulHom D.rootLattice q)

/-- `x ⊗ y ↦ Δ x ⊗ y`. -/
def comulHead : (TwoLegs D q) →ₐ[k] (ThreeLegs D q) :=
  (Algebra.TensorProduct.assoc k k k (Leg D q) (Leg D q) (Leg D q)).toAlgHom.comp
    (Algebra.TensorProduct.map (comulHom D.rootLattice q) (AlgHom.id k _))

/-- `x ⊗ y ↦ x ⊗ (1 ⊗ y)`. -/
def outerLegs : (TwoLegs D q) →ₐ[k] (ThreeLegs D q) :=
  Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight

/-- `x ⊗ y ↦ x ⊗ (y ⊗ 1)`. -/
def firstLegs : (TwoLegs D q) →ₐ[k] (ThreeLegs D q) :=
  Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft

/-- The exponent `n` seen in the root lattice. -/
def castDegree : (I →₀ ℕ) →+ (I →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- `castDegree` casts each coordinate. -/
lemma castDegree_apply (n : I →₀ ℕ) : castDegree n = n.mapRange Nat.cast Nat.cast_zero := by
  ext i
  simp [castDegree]

/-- `n ↦ 1 ⊗ (K (s n) ⊗ 1)`. -/
def middleK (s : (I →₀ ℕ) →+ (I →₀ ℤ)) : Multiplicative (I →₀ ℕ) →* (ThreeLegs D q) where
  toFun n := 1 ⊗ₜ (K (s n.toAdd) ⊗ₜ 1)
  map_one' := by simp [Algebra.TensorProduct.one_def]
  map_mul' m n := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, K_mul_K]

/-- `K (s n)` in the middle leg commutes with the outer legs. -/
lemma commute_outerLegs_middleK (s : (I →₀ ℕ) →+ (I →₀ ℤ)) (z : TwoLegs D q)
    (n : Multiplicative (I →₀ ℕ)) : Commute (outerLegs D q z) (middleK D q s n) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul x y =>
    simp [Commute, SemiconjBy, outerLegs, middleK, Algebra.TensorProduct.tmul_mul_tmul]

/-- The series with the middle legs twisted by `n ↦ K (s n)`. -/
def outerSeries (s : (I →₀ ℕ) →+ (I →₀ ℤ)) :
    MvPowerSeries I (TwoLegs D q) →+* MvPowerSeries I (ThreeLegs D q) :=
  characterTwist (outerLegs D q).toRingHom (middleK D q s) (commute_outerLegs_middleK D q s)

/-- The exchange of the `E i` and the `F i` on both factors followed by that of the factors. -/
def flipSwap : (TwoLegs D q) →ₐ[k] (TwoLegs D q) :=
  (Algebra.TensorProduct.comm k (Leg D q) (Leg D q)).toAlgHom.comp
    (Algebra.TensorProduct.map (flipHom D.rootLattice q) (flipHom D.rootLattice q))

/-- The exchange of the `E i` and the `F i` on all three factors with their order reversed. -/
def flipReverse : (ThreeLegs D q) →ₐ[k] (ThreeLegs D q) :=
  (Algebra.TensorProduct.assoc k k k (Leg D q) (Leg D q) (Leg D q)).toAlgHom.comp
    ((Algebra.TensorProduct.comm k (Leg D q) (TwoLegs D q)).toAlgHom.comp
      (Algebra.TensorProduct.map (flipHom D.rootLattice q) (flipSwap D q)))

variable {D q}

/-- `comulTail` on a pure tensor. -/
@[simp] lemma comulTail_tmul (x y : Leg D q) :
    comulTail D q (x ⊗ₜ y) = x ⊗ₜ comulHom D.rootLattice q y := rfl

/-- `outerLegs` on a pure tensor. -/
@[simp] lemma outerLegs_tmul (x y : Leg D q) : outerLegs D q (x ⊗ₜ y) = x ⊗ₜ (1 ⊗ₜ y) := rfl

/-- `firstLegs` on a pure tensor. -/
@[simp] lemma firstLegs_tmul (x y : Leg D q) : firstLegs D q (x ⊗ₜ y) = x ⊗ₜ (y ⊗ₜ 1) := rfl

/-- The value of `middleK`. -/
@[simp] lemma middleK_apply (s : (I →₀ ℕ) →+ (I →₀ ℤ)) (n : Multiplicative (I →₀ ℕ)) :
    middleK D q s n = 1 ⊗ₜ (K (s n.toAdd) ⊗ₜ 1) := rfl

/-- `flipSwap` on a pure tensor. -/
@[simp] lemma flipSwap_tmul (x y : Leg D q) : flipSwap D q (x ⊗ₜ y) =
    flipHom D.rootLattice q y ⊗ₜ flipHom D.rootLattice q x := rfl

/-- `flipReverse` on a pure tensor. -/
@[simp] lemma flipReverse_tmul (x y z : Leg D q) : flipReverse D q (x ⊗ₜ (y ⊗ₜ z)) =
    flipHom D.rootLattice q z ⊗ₜ (flipHom D.rootLattice q y ⊗ₜ flipHom D.rootLattice q x) := rfl

/-- The exchange reverses the comultiplication. -/
lemma flipSwap_comulHom (x : Leg D q) :
    flipSwap D q (comulHom D.rootLattice q x) =
      comulHom D.rootLattice q (flipHom D.rootLattice q x) := by
  refine AlgHom.congr_fun (φ₁ := (flipSwap D q).comp (comulHom D.rootLattice q))
    (φ₂ := (comulHom D.rootLattice q).comp (flipHom D.rootLattice q))
    (algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_) x <;>
    simp [comulHom_E, comulHom_F, comulHom_K, Ki_eq, add_comm]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)

section Degrees

variable {w : List I} (hw : D.IsReducedWord w)

include hq hD hw

/-- Moving `K γ` past a part in the first factor multiplies it by the character of its degree. -/
lemma K_tmul_one_mul_quasiRPart (γ β : I →₀ ℤ) :
    ((K γ : Leg D q) ⊗ₜ[k] (1 : Leg D q)) * quasiRPart D q w β =
      ((q ^ D.form γ β : kˣ) : k) •
        (quasiRPart D q w β * ((K γ : Leg D q) ⊗ₜ[k] (1 : Leg D q))) := by
  rw [quasiRPart_eq_sum hD hw, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : ∀ x y : Leg D q,
      Commute (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := (Leg D q)) x)
        (Algebra.TensorProduct.includeRight (R := k) (A := (Leg D q)) y) :=
    fun x y => by simp [Commute, SemiconjBy]
  have e := K_mul_lift_quasiRMonomial hc hq hD hw m γ
  rw [Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply, (Set.Finite.mem_toFinset _).1 hm] at e
  exact e

/-- Moving `K γ` past a part in the second factor multiplies it by the inverse character. -/
lemma one_tmul_K_mul_quasiRPart (γ β : I →₀ ℤ) :
    ((1 : Leg D q) ⊗ₜ[k] (K γ : Leg D q)) * quasiRPart D q w β =
      ((q ^ (-D.form γ β) : kˣ) : k) •
        (quasiRPart D q w β * ((1 : Leg D q) ⊗ₜ[k] (K γ : Leg D q))) := by
  have e := congrArg (flipSwap D q) (K_tmul_one_mul_quasiRPart hq hD hw (-γ) β)
  rw [map_mul, map_smul, map_mul, flipSwap_tmul, flipHom_K, neg_neg, map_one,
    show flipSwap D q (quasiRPart D q w β) = quasiRPart D q w β from
      comm_map_flipHom_quasiRPart hq hD hw β] at e
  simpa using e

/-- The parts commute with `K γ ⊗ K γ`. -/
lemma commute_quasiRPart_K_tmul_K (γ β : I →₀ ℤ) :
    Commute (quasiRPart D q w β) ((K γ : Leg D q) ⊗ₜ[k] (K γ : Leg D q)) := by
  have e : (K γ : Leg D q) ⊗ₜ[k] (K γ : Leg D q) =
      (K γ ⊗ₜ (1 : Leg D q)) * ((1 : Leg D q) ⊗ₜ K γ) := by simp
  rw [Commute, SemiconjBy, e, mul_assoc _ _ (quasiRPart D q w β),
    one_tmul_K_mul_quasiRPart hq hD hw, mul_smul_comm, ← mul_assoc _ (quasiRPart D q w β),
    K_tmul_one_mul_quasiRPart hq hD hw, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_assoc]

end Degrees

variable {w : List I} (hw : D.IsLongestWord w)

include hq hD hw

/-- The series `(1 ⊗ Δ) Θ` and `Θ₁₃' Θ₁₂` intertwine the same comultiplications of `F i`. -/
lemma semiconjBy_comulTail_sub (i : I) :
    SemiconjBy (MvPowerSeries.map (comulTail D q).toRingHom (quasiRSeries D q w) -
        outerSeries D q (-castDegree) (quasiRSeries D q w) *
          MvPowerSeries.map (firstLegs D q).toRingHom (quasiRSeries D q w))
      (MvPowerSeries.monomial (single i 1)
          ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k] comulHom D.rootLattice q (F i)) +
        MvPowerSeries.C ((F i : Leg D q) ⊗ₜ[k] (1 : TwoLegs D q)))
      (MvPowerSeries.monomial (single i 1) ((Ki i : Leg D q) ⊗ₜ[k] comulHom D.rootLattice q (F i)) +
        MvPowerSeries.C ((F i : Leg D q) ⊗ₜ[k] (1 : TwoLegs D q))) := by
  classical
  set Θ := quasiRSeries D q w
  have h := semiconjBy_quasiRSeries_F hq hD hw i
  have hX := h.map (MvPowerSeries.map (comulTail D q).toRingHom)
  simp only [map_add, MvPowerSeries.map_monomial, MvPowerSeries.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, comulTail_tmul, map_one] at hX
  refine hX.sub_left ?_
  have hΔ : comulHom D.rootLattice q (F i) =
      (F i : Leg D q) ⊗ₜ[k] (1 : Leg D q) + (K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k] F i :=
    comulHom_F _ _ i
  rw [hΔ, tmul_add, tmul_add, map_add, map_add]
  set a := MvPowerSeries.monomial (single i 1)
    ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k] ((F i : Leg D q) ⊗ₜ[k] (1 : Leg D q)))
  set a' := MvPowerSeries.monomial (single i 1)
    ((Ki i : Leg D q) ⊗ₜ[k] ((F i : Leg D q) ⊗ₜ[k] (1 : Leg D q)))
  set b := MvPowerSeries.monomial (single i 1)
    ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k] ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k]
      (F i : Leg D q)))
  set b' := MvPowerSeries.monomial (single i 1)
    ((Ki i : Leg D q) ⊗ₜ[k] ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k] (F i : Leg D q)))
  set c := MvPowerSeries.C (σ := I) ((F i : Leg D q) ⊗ₜ[k] (1 : TwoLegs D q))
  have hB : SemiconjBy (MvPowerSeries.map (firstLegs D q).toRingHom Θ)
      (a + c + b) (a' + c + b) := by
    refine SemiconjBy.add_right ?_ ?_
    · have := h.map (MvPowerSeries.map (firstLegs D q).toRingHom)
      simpa [map_add, MvPowerSeries.map_monomial, MvPowerSeries.map_C, a, a', c,
        ← Algebra.TensorProduct.one_def] using this
    · refine MvPowerSeries.ext fun n => ?_
      simp only [b, MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_monomial_mul,
        MvPowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      split_ifs
      · have e : ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k] ((K (-single i (1 : ℤ)) : Leg D q) ⊗ₜ[k]
            (F i : Leg D q))) = firstLegs D q ((K (-single i (1 : ℤ))) ⊗ₜ K (-single i (1 : ℤ))) *
              (1 ⊗ₜ (1 ⊗ₜ F i)) := by simp
        have hF : ∀ z : TwoLegs D q,
            Commute (firstLegs D q z) ((1 : Leg D q) ⊗ₜ[k] ((1 : Leg D q) ⊗ₜ[k] (F i : Leg D q))) :=
              fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => rw [map_add]; exact hx.add_left hy
          | tmul x y => simp [Commute, SemiconjBy]
        rw [e]
        exact (((commute_quasiRPart_K_tmul_K hq hD hw.1 _ _).map (firstLegs D q)).mul_right
          (hF _)).eq
      · rfl
  have hA : SemiconjBy (outerSeries D q (-castDegree) Θ) (a' + c + b) (a' + c + b') := by
    rw [add_assoc, add_assoc]
    refine SemiconjBy.add_right ?_ ?_
    · refine MvPowerSeries.ext fun n => ?_
      simp only [a', MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_monomial_mul,
        outerSeries, coeff_characterTwist, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      split_ifs
      · generalize n - single i 1 = p
        set β : I →₀ ℤ := p.mapRange Nat.cast Nat.cast_zero
        have hK : (-castDegree : (I →₀ ℕ) →+ (I →₀ ℤ)) p = -β := by
          rw [AddMonoidHom.neg_apply, castDegree_apply]
        have e : (Ki i : Leg D q) ⊗ₜ[k] ((F i : Leg D q) ⊗ₜ[k] (1 : Leg D q)) =
            outerLegs D q ((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q)) * (1 ⊗ₜ (F i ⊗ₜ 1)) := by simp
        have hF : ∀ z : TwoLegs D q,
            Commute (outerLegs D q z) ((1 : Leg D q) ⊗ₜ[k] ((F i : Leg D q) ⊗ₜ[k] (1 : Leg D q))) :=
              fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => rw [map_add]; exact hx.add_left hy
          | tmul x y => simp [Commute, SemiconjBy]
        change outerLegs D q (quasiRPart D q w β) * _ * _ =
          _ * (outerLegs D q (quasiRPart D q w β) * _)
        rw [middleK_apply, toAdd_ofAdd, hK, e]
        calc outerLegs D q (quasiRPart D q w β) * (1 ⊗ₜ (K (-β) ⊗ₜ 1)) *
              (outerLegs D q ((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q)) * (1 ⊗ₜ (F i ⊗ₜ 1))) =
              outerLegs D q (quasiRPart D q w β * ((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q))) *
                (1 ⊗ₜ ((K (-β) * F i) ⊗ₜ 1)) := by
              have hc : Commute (outerLegs D q ((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q)))
                  ((1 : Leg D q) ⊗ₜ[k] ((K (-β) : Leg D q) ⊗ₜ[k] (1 : Leg D q))) := by
                simp [Commute, SemiconjBy]
              rw [hc.symm.mul_mul_mul_comm, ← map_mul]
              simp
          _ = ((q ^ D.form β (single i 1) : kˣ) : k) •
              (outerLegs D q (quasiRPart D q w β * ((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q))) *
                (1 ⊗ₜ ((F i * K (-β)) ⊗ₜ 1))) := by
              rw [K_mul_F, rootLattice_exponent, map_neg, LinearMap.neg_apply, neg_neg,
                ← smul_tmul', tmul_smul, mul_smul_comm]
          _ = outerLegs D q (((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q)) * quasiRPart D q w β) *
                (1 ⊗ₜ ((F i * K (-β)) ⊗ₜ 1)) := by
              rw [Ki_eq, K_tmul_one_mul_quasiRPart hq hD hw.1, map_smul, smul_mul_assoc,
                show D.rootLattice.root i = single i 1 from rfl, D.form_comm]
          _ = outerLegs D q ((Ki i : Leg D q) ⊗ₜ[k] (1 : Leg D q)) * (1 ⊗ₜ (F i ⊗ₜ 1)) *
              (outerLegs D q (quasiRPart D q w β) * (1 ⊗ₜ (K (-β) ⊗ₜ 1))) := by
              rw [(hF _).symm.mul_mul_mul_comm, ← map_mul]
              simp
      · rfl
    · have := h.map (outerSeries D q (-castDegree))
      simpa [map_add, outerSeries, characterTwist_monomial, characterTwist_C, c, b, b', castDegree,
        ← Algebra.TensorProduct.one_def, add_comm] using this
  have h1 : a + b + c = a + c + b := by abel
  have h2 : a' + b' + c = a' + c + b' := by abel
  rw [h1, h2]
  exact hA.mul_left hB

omit hq hD hw in
/-- The coefficient at zero of a series mapped by a homomorphism sending `1` to `1`. -/
lemma coeff_zero_map_quasiRSeries {S : Type*} [Semiring S] [Algebra k S] (g : (TwoLegs D q) →ₐ[k] S)
    (hD : D.IsFiniteType) (hw : D.IsReducedWord w) :
    MvPowerSeries.coeff 0 (MvPowerSeries.map g.toRingHom (quasiRSeries D q w)) = 1 := by
  rw [MvPowerSeries.coeff_map]
  change g (quasiRPart D q w _) = 1
  rw [Finsupp.mapRange_zero, quasiRPart_zero hD hw, map_one]

omit hw in
/-- A part of non-zero degree kills a singular vector in the first factor. -/
lemma rTensor_smul_quasiRPart_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Leg D q) V] [IsScalarTower k (Leg D q) V] (hw : D.IsReducedWord w) {u : V}
    (hu : ∀ i, (E i : Leg D q) • u = 0) {β : I →₀ ℤ} (hβ : β ≠ 0) :
    ((LinearMap.toSpanSingleton (Leg D q) V u).restrictScalars k).rTensor (Leg D q)
      (quasiRPart D q w β) = 0 := by
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors hq hD hw
  have hcounit : ∀ x : Pos D q, posHom D q x • u = Pos.counit D q x • u := fun x => by
    induction x using Pos.induction with
    | algebraMap c => simp
    | theta i => simp [hu]
    | mul a b ha hb => rw [map_mul, map_mul, mul_smul, hb, smul_comm, ha, smul_smul, mul_comm]
    | add a b ha hb => simp [add_smul, ha, hb]
  have hzero : ∀ x ∈ Pos.degreePart D q β, Pos.counit D q x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      cases v with
      | nil => exact absurd hv.symm hβ
      | cons j v => simp
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  rw [quasiRPart_eq_sum hD hw, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [quasiRMonomial, map_smul, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply]
  rw [show (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ m r).prod =
      posHom D q (List.ofFn fun r => P r ^ m r).prod by
    simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.1]]
  rw [hcounit, hzero _ ((Set.Finite.mem_toFinset _).1 hm ▸
    prod_pow_mem_degreePart P _ (fun r => (h r).1) m), zero_smul, zero_tmul, smul_zero]

/-- `(1 ⊗ Δ) Θ = Θ₁₃' Θ₁₂`. -/
theorem map_comulTail_quasiRSeries :
    MvPowerSeries.map (comulTail D q).toRingHom (quasiRSeries D q w) =
      outerSeries D q (-castDegree) (quasiRSeries D q w) *
        MvPowerSeries.map (firstLegs D q).toRingHom (quasiRSeries D q w) := by
  classical
  rw [← sub_eq_zero]
  set Δ₁ := MvPowerSeries.map (comulTail D q).toRingHom (quasiRSeries D q w) -
    outerSeries D q (-castDegree) (quasiRSeries D q w) *
      MvPowerSeries.map (firstLegs D q).toRingHom (quasiRSeries D q w) with hΔ₁
  refine MvPowerSeries.ext fun n => ?_
  rw [map_zero]
  -- the coefficient lies in `U⁺ ⊗ (U ⊗ U)`
  let B := (Algebra.TensorProduct.map (borelPos D q).val (AlgHom.id k (TwoLegs D q))).range
  have hB : ∀ (g : (Leg D q) →ₐ[k] (TwoLegs D q)) z, z ∈ borelSquare D q →
      Algebra.TensorProduct.map (AlgHom.id k (Leg D q)) g z ∈ B := by
    rintro g _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | tmul x y => exact ⟨x ⊗ₜ g (y : Leg D q), rfl⟩
  have hΘ : ∀ β, quasiRPart D q w β ∈ borelSquare D q := fun β => by
    rw [quasiRPart_eq_sum hD hw.1]
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨c, x, y, e⟩ := exists_quasiRMonomial_eq hq hD hw.1 m
    rw [e]
    exact Submodule.smul_mem _ _
      (tmul_mem_borelSquare (posHom_mem_borelPos x) (negHom_mem_borelNeg y))
  have hmem : MvPowerSeries.coeff n Δ₁ ∈ B := by
    rw [hΔ₁, map_sub, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_map]
    refine sub_mem (hB _ _ (hΘ _)) (Subalgebra.sum_mem _ fun p _ => mul_mem ?_ (hB _ _ (hΘ _)))
    rw [outerSeries, coeff_characterTwist]
    exact mul_mem (hB _ _ (hΘ _)) ⟨1 ⊗ₜ (K (-castDegree p.1) ⊗ₜ 1), by simp⟩
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨a, rfl⟩ :=
    TensorProduct.eq_repr_basis_right (Module.Free.chooseBasis k (TwoLegs D q)) z
  suffices h0 : a = 0 by rw [← hz, h0]; simp
  set bas := Module.Free.chooseBasis k (TwoLegs D q)
  ext1 t
  refine Subtype.ext (eq_zero_of_mem_borelPos hq hD (SetLike.coe_mem _) fun l hl => ?_)
  -- the difference kills the first factor of a simple module
  have := finiteDimensional_dominantModule hl hq hD
  have := isSimpleModule_dominantModule hl hq hD
  have : Nontrivial (DominantModule D q l) := IsSimpleModule.nontrivial (Leg D q) _
  obtain ⟨hg, hgE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  obtain ⟨μ, u, hu0, hu, huE⟩ :=
    exists_singular hq hD (Flipped.isTypeOne (isTypeOne_of_generated hg hgE hgen))
  let ev := fun v : Flipped D q (DominantModule D q l) =>
    ((LinearMap.toSpanSingleton (Leg D q) _ v).restrictScalars k).rTensor (TwoLegs D q)
  let S : Submodule k (Flipped D q (DominantModule D q l)) :=
    { carrier := {v | ∀ γ m, ev ((K γ : Leg D q) • v) (MvPowerSeries.coeff m Δ₁) = 0}
      zero_mem' := fun γ m => by simp [ev]
      add_mem' := fun {x y} hx hy γ m => by
        have : ∀ z, ev ((K γ : Leg D q) • (x + y)) z =
            ev ((K γ : Leg D q) • x) z + ev ((K γ : Leg D q) • y) z :=
          fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul r s => simp [ev, smul_add, add_tmul]
          | add r s hr hs => simp only [map_add, hr, hs]; abel
        rw [this, hx γ m, hy γ m, add_zero]
      smul_mem' := fun c x hx γ m => by
        have : ∀ z, ev ((K γ : Leg D q) • c • x) z = c • ev ((K γ : Leg D q) • x) z := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul r s => simp [ev, smul_comm (_ : Leg D q) c, TensorProduct.smul_tmul']
          | add r s hr hs => simp only [map_add, hr, hs, smul_add]
        rw [this, hx γ m, smul_zero] }
  have hright : ∀ (v : Flipped D q (DominantModule D q l))
      (z : ThreeLegs D q) (r : Leg D q) (s : TwoLegs D q),
      ev v (z * (r ⊗ₜ s)) = (LinearMap.mulRight k s).lTensor _ (ev (r • v) z) := by
    intro v z r s
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ev, mul_smul]
    | add x y hx hy => rw [add_mul, map_add, map_add, map_add, hx, hy]
  have hleft : ∀ (v : Flipped D q (DominantModule D q l))
      (z : ThreeLegs D q) (r : Leg D q) (s : TwoLegs D q),
      ev v ((r ⊗ₜ s) * z) =
        TensorProduct.map (Algebra.lsmul k k _ r) (LinearMap.mulLeft k s) (ev v z) := by
    intro v z r s
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ev, mul_smul]
    | add x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
  have hS : ∀ i, ∀ v ∈ S, (F i : Leg D q) • v ∈ S := by
    intro i v hv γ m
    have key : ∀ γ m, ev ((F i : Leg D q) • (K γ : Leg D q) • v)
        (MvPowerSeries.coeff m Δ₁) = 0 := by
      intro γ m
      have e := congrArg (MvPowerSeries.coeff m) (semiconjBy_comulTail_sub hq hD hw i).eq
      rw [← hΔ₁] at e
      simp only [mul_add, add_mul, map_add, MvPowerSeries.coeff_mul_monomial,
        MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_mul_C,
        MvPowerSeries.coeff_C_mul] at e
      have e' := congrArg (ev ((K γ : Leg D q) • v)) e
      rw [map_add, map_add, apply_ite (ev ((K γ : Leg D q) • v)),
        apply_ite (ev ((K γ : Leg D q) • v)),
        hright, hright, hleft, hleft, hv γ m, hv γ (m - single i 1)] at e'
      rw [← mul_smul (K (-single i (1 : ℤ)) : Leg D q), K_mul_K,
        hv (-single i 1 + γ) (m - single i 1),
        LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply] at e'
      simpa using e'
    have e : (K γ : Leg D q) • (F i : Leg D q) • v =
        ((q ^ (-((D.d i : ℤ) * D.rootLattice.coroot i γ)) : kˣ) : k) •
          ((F i : Leg D q) • (K γ : Leg D q) • v) := by
      rw [← mul_smul, K_mul_F, smul_assoc, mul_smul]
    have : ∀ (c : k) x z, ev (c • x) z = c • ev x z := fun c x z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r s => simp [ev, smul_comm (_ : Leg D q) c, TensorProduct.smul_tmul']
      | add r s hr hs => simp only [map_add, hr, hs, smul_add]
    rw [e, this, key, smul_zero]
  have huS : u ∈ S := by
    intro γ m
    rw [K_smul_of_mem_weightSpace hu]
    set c := ((q ^ D.weightPairing μ γ : kˣ) : k) • u with hc
    have hcE : ∀ i, (E i : Leg D q) • c = 0 := fun i => by
      rw [hc, smul_comm, huE, smul_zero]
    have hev : ∀ (g : (Leg D q) →ₐ[k] (TwoLegs D q)) {p : I →₀ ℕ}, p ≠ 0 →
        ev c (Algebra.TensorProduct.map (AlgHom.id k (Leg D q)) g
          (MvPowerSeries.coeff p (quasiRSeries D q w))) = 0 := by
      intro g p hp
      have hnat : ∀ z : TwoLegs D q, ev c (Algebra.TensorProduct.map (AlgHom.id k (Leg D q)) g z) =
          g.toLinearMap.lTensor _
            (((LinearMap.toSpanSingleton (Leg D q) _ c).restrictScalars k).rTensor (Leg D q) z) :=
            fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [ev]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [hnat]
      refine (congrArg (g.toLinearMap.lTensor _) (rTensor_smul_quasiRPart_eq_zero hq hD hw.1 hcE
        fun h0 => hp ?_)).trans (map_zero _)
      refine Finsupp.mapRange_injective (Nat.cast : ℕ → ℤ) Nat.cast_zero Nat.cast_injective ?_
      rw [Finsupp.mapRange_zero]
      exact h0
    rw [hΔ₁, map_sub, map_sub, sub_eq_zero, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_map,
      map_sum]
    by_cases hm : m = 0
    · subst hm
      rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
        coeff_zero_map_quasiRSeries _ hD hw.1, outerSeries, coeff_characterTwist]
      simp [quasiRPart_zero hD hw.1, quasiRSeries, MvPowerSeries.coeff_apply,
        Algebra.TensorProduct.one_def]
    rw [show (comulTail D q).toRingHom (MvPowerSeries.coeff m (quasiRSeries D q w)) =
      comulTail D q (MvPowerSeries.coeff m (quasiRSeries D q w)) from rfl]
    refine (hev _ hm).trans (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [outerSeries, coeff_characterTwist, MvPowerSeries.coeff_map]
    by_cases hp2 : p.2 = 0
    · have hp1 : p.1 ≠ 0 := fun h1 => hm (by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, h1, hp2, add_zero])
      change ev c (outerLegs D q _ * middleK D q _ _ * firstLegs D q _) = 0
      rw [hp2, show MvPowerSeries.coeff 0 (quasiRSeries D q w) = 1 from by
        simp [MvPowerSeries.coeff_apply, quasiRSeries, quasiRPart_zero hD hw.1], map_one,
        mul_one, middleK_apply, hright, one_smul,
        show outerLegs D q (MvPowerSeries.coeff p.1 (quasiRSeries D q w)) =
          Algebra.TensorProduct.map (AlgHom.id k (Leg D q)) Algebra.TensorProduct.includeRight
            (MvPowerSeries.coeff p.1 (quasiRSeries D q w)) from rfl, hev _ hp1, map_zero]
    · -- the second factor moves the vector to zero
      change ev c (_ * firstLegs D q (MvPowerSeries.coeff p.2 (quasiRSeries D q w))) = 0
      generalize outerLegs D q (MvPowerSeries.coeff p.1 (quasiRSeries D q w)) * middleK D q
        (-castDegree) (Multiplicative.ofAdd p.1) = A
      induction A using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
      | tmul r z =>
        rw [hleft, show firstLegs D q (MvPowerSeries.coeff p.2 (quasiRSeries D q w)) =
          Algebra.TensorProduct.map (AlgHom.id k (Leg D q)) Algebra.TensorProduct.includeLeft
            (MvPowerSeries.coeff p.2 (quasiRSeries D q w)) from rfl, hev _ hp2, map_zero]
  have htop : S = ⊤ := eq_top_of_F_smul_mem hu huE
    (IsSimpleModule.span_singleton_eq_top (Leg D q) hu0) hS huS
  set v := Flipped.mk D q _ ((singularSubmodule D q l).mkQ (Verma.mk D q l 1))
  have hkill := (show v ∈ S from htop ▸ Submodule.mem_top) 0 n
  rw [K_zero, one_smul, ← hz] at hkill
  have e := congrArg (fun x => TensorProduct.rid k _ ((bas.coord t).lTensor _ x)) hkill
  rcases eq_or_ne (a t) 0 with ht | ht
  · simp [ht]
  · simpa [ev, Finsupp.sum, map_sum, bas, Finsupp.single_apply, ht] using e

/-- `(Δ ⊗ 1) Θ = Θ₁₃'' Θ₂₃`. -/
theorem map_comulHead_quasiRSeries :
    MvPowerSeries.map (comulHead D q).toRingHom (quasiRSeries D q w) =
      outerSeries D q castDegree (quasiRSeries D q w) *
        MvPowerSeries.map
          (Algebra.TensorProduct.includeRight (R := k) (A := (Leg D q))
            (B := (TwoLegs D q))).toRingHom
          (quasiRSeries D q w) := by
  have hfix : ∀ n, flipSwap D q (MvPowerSeries.coeff n (quasiRSeries D q w)) =
      MvPowerSeries.coeff n (quasiRSeries D q w) :=
    fun n => comm_map_flipHom_quasiRPart hq hD hw.1 _
  have hassoc : ∀ (x : Leg D q) (y : TwoLegs D q),
      (Algebra.TensorProduct.assoc k k k (Leg D q) (Leg D q) (Leg D q))
      ((Algebra.TensorProduct.comm k (Leg D q) (TwoLegs D q)) (x ⊗ₜ y)) =
        (Algebra.TensorProduct.assoc k k k (Leg D q) (Leg D q) (Leg D q)) (y ⊗ₜ x) := fun _ _ => rfl
  have hhead : ∀ z, flipReverse D q (comulTail D q z) = comulHead D q (flipSwap D q z) :=
      fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      simp only [comulTail_tmul, flipSwap_tmul, comulHead, flipReverse, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        flipSwap_comulHom, hassoc]
  have hfirst : ∀ z, flipReverse D q (firstLegs D q z) = 1 ⊗ₜ flipSwap D q z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, tmul_add]
    | tmul x y => simp
  have houter : ∀ z, flipReverse D q (outerLegs D q z) = outerLegs D q (flipSwap D q z) :=
      fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y => simp
  have h := congrArg (MvPowerSeries.map (flipReverse D q).toRingHom)
    (map_comulTail_quasiRSeries hq hD hw)
  rw [map_mul, outerSeries, map_characterTwist (flipSwap D q).toRingHom (flipReverse D q).toRingHom
    (χ' := middleK D q castDegree) (h' := commute_outerLegs_middleK D q castDegree)
    houter fun n => by simp] at h
  convert h using 1
  · refine MvPowerSeries.ext fun n => ?_
    simp [hhead, hfix]
  · congr 1
    · exact congrArg _ (MvPowerSeries.ext fun n => by simp [hfix])
    · refine MvPowerSeries.ext fun n => ?_
      simp [hfirst, hfix]

end Canon.QuantumGroup

end
