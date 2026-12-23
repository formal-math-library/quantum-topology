/-
Tests for the universal R-matrix of a quantum group.
-/
import Canon.QuantumGroup.UniversalRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.HopfRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.SourceExists
import Canon.Lemmas.QuantumGroup.KMatrix.SourceValues
import Canon.Lemmas.FurtherTheory.OIntBraiding.RankOne
import Canon.Lemmas.FurtherTheory.QuasiRValues

/-!
# Tests for the universal R-matrix

* For `R = a ⊗ b + c ⊗ d` the leg relations give the values `∑ x_j ⊗ x_i ⊗ y_i y_j` and
  `∑ x_i x_j ⊗ y_i ⊗ y_j`, which is the order of the source; the identity satisfies them and other
  scalars do not.
* An element `Θ κ⁻¹` is a universal R-matrix, and there is exactly one.  It is `q ^ (-(x, y))` on
  `v ⊗ w` when every `E_i` kills `w` or every `F_i` kills `v`, the identity on the tensors with
  the trivial representation, and after the exchange of the factors a homomorphism of
  representations.
* If `R` is the action of an invertible `r` in `U ⊗ U`, then its defining properties say that `r` is
  a universal R-matrix of the Hopf algebra `U`, in the sense of `Hopf.IsUniversalRMatrix`.
* For the empty datum the identity is the universal R-matrix, in both senses.
* For `𝔰𝔩₂`, `q = s ^ 2`, on a doublet `v = E w`, `w = F v` of weights `1`, `-1` the values on
  `v ⊗ v`, `w ⊗ v`, `v ⊗ w` are `s⁻¹ v ⊗ v`, `s w ⊗ v`,
  `s v ⊗ w + (s⁻¹ - s³) w ⊗ v`, that is `q ^ (∓1/2) (1 - (q - q⁻¹) F ⊗ E)`.
* The quasi-R-matrix `Θ` in it: there is exactly one, the family of the canonical elements of the
  form on words; `Θ_(α_i) = -(q_i - q_i⁻¹) F_i ⊗ E_i` for every datum; any universal R-matrix takes
  the values `q ^ (-(x, y)) ∑ Θ_ν` for it, so the choice of `Θ` does not matter.  For `𝔰𝔩₂`
  it is not the family `1` in degree `0` alone, and `Θ` alone, without `κ⁻¹`, is not a universal
  R-matrix.
* For `𝔰𝔩₂` a universal R-matrix has all components
  `(-1) ^ n q ^ (-n (n - 1) / 2) (q - q⁻¹) ^ n / [n]! F ^ n ⊗ E ^ n` times `q ^ (-(x, y))`; on a
  doublet the leg relations have the order `R₂₃ R₁₃`, `R₁₂ R₁₃`, and `(R^U)⁻¹` is
  `q ^ (±1/2) (1 + (q - q⁻¹) F ⊗ E)`.
* Over `ℚ(X)`, at `s = X`, a universal R-matrix exists and is unique.
* For `𝔰𝔩₂` neither the identity nor `q ^ (-(x, y))` alone is one; at `s = 2` over `ℚ` there is
  exactly one.
-/

namespace QuantumGroup.UniversalRMatrixSanity

open scoped TensorProduct

open OIntRep

universe u

section Linear

variable {k A B D : Type*} [CommRing k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module k A] [Module k B] [Module k D]

/-- The value of `Y₂₃ X₁₃` on a pure tensor. -/
theorem middle_outer_tmul (Y : Module.End k (B ⊗[k] D)) (x x' : Module.End k A)
    (w w' : Module.End k D) (m : A) (n : B) (p : D) :
    (((TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ Y.lTensor A ∘ₗ
        (TensorProduct.assoc k A B D).toLinearMap) ∘ₗ
      ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ
        (TensorProduct.map x w + TensorProduct.map x' w').rTensor B ∘ₗ
          (TensorProduct.rightComm k A B D).toLinearMap)) ((m ⊗ₜ[k] n) ⊗ₜ[k] p) =
      (TensorProduct.assoc k A B D).symm (x m ⊗ₜ[k] Y (n ⊗ₜ[k] w p)) +
        (TensorProduct.assoc k A B D).symm (x' m ⊗ₜ[k] Y (n ⊗ₜ[k] w' p)) := by
  simp

/-- The value of `Y₁₂ X₁₃` on a pure tensor. -/
theorem first_outer_tmul (Y : Module.End k (A ⊗[k] B)) (x x' : Module.End k A)
    (w w' : Module.End k D) (m : A) (n : B) (p : D) :
    (Y.rTensor D ∘ₗ
      ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ
        (TensorProduct.map x w + TensorProduct.map x' w').rTensor B ∘ₗ
          (TensorProduct.rightComm k A B D).toLinearMap)) ((m ⊗ₜ[k] n) ⊗ₜ[k] p) =
      Y (x m ⊗ₜ[k] n) ⊗ₜ[k] w p + Y (x' m ⊗ₜ[k] n) ⊗ₜ[k] w' p := by
  simp

/-- The value of `Y₂₃ X₁₃` on a pure tensor, from two terms of the value of `X`. -/
theorem middle_outer_apply {X : Module.End k (A ⊗[k] D)} (Y : Module.End k (B ⊗[k] D))
    {m m₁ m₂ : A} {p p₁ p₂ : D} {c₁ c₂ : k} (n : B)
    (hX : X (m ⊗ₜ[k] p) = c₁ • (m₁ ⊗ₜ[k] p₁) + c₂ • (m₂ ⊗ₜ[k] p₂)) :
    (((TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ Y.lTensor A ∘ₗ
        (TensorProduct.assoc k A B D).toLinearMap) ∘ₗ
      ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ X.rTensor B ∘ₗ
        (TensorProduct.rightComm k A B D).toLinearMap)) ((m ⊗ₜ[k] n) ⊗ₜ[k] p) =
      c₁ • (TensorProduct.assoc k A B D).symm (m₁ ⊗ₜ[k] Y (n ⊗ₜ[k] p₁)) +
        c₂ • (TensorProduct.assoc k A B D).symm (m₂ ⊗ₜ[k] Y (n ⊗ₜ[k] p₂)) := by
  simp [hX, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']

/-- The value of `Y₁₂ X₁₃` on a pure tensor, from one term of the value of `X`. -/
theorem first_outer_apply {X : Module.End k (A ⊗[k] D)} (Y : Module.End k (A ⊗[k] B))
    {m m₁ : A} {p p₁ : D} {c₁ : k} (n : B) (hX : X (m ⊗ₜ[k] p) = c₁ • (m₁ ⊗ₜ[k] p₁)) :
    (Y.rTensor D ∘ₗ
      ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ X.rTensor B ∘ₗ
        (TensorProduct.rightComm k A B D).toLinearMap)) ((m ⊗ₜ[k] n) ⊗ₜ[k] p) =
      c₁ • (Y (m₁ ⊗ₜ[k] n) ⊗ₜ[k] p₁) := by
  simp [hX, ← TensorProduct.smul_tmul']

end Linear

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- On `R = a ⊗ b + c ⊗ d` the leg relations read `(Δ ⊗ id) R = R₂₃ R₁₃` and
`(id ⊗ Δ) R = R₁₂ R₁₃` in this order. -/
theorem legs_values (R : completionTwo C (s ^ C.index))
    (a b c d : Uq k (s ^ C.index) (RootDatum.rootLattice C))
    (hR : ∀ M N : OIntRep C (s ^ C.index),
      R.1 M N = TensorProduct.map (M.ρ a) (N.ρ b) + TensorProduct.map (M.ρ c) (N.ρ d))
    (h : LegRelations R) (M N P : OIntRep C (s ^ C.index)) (m : M.V) (n : N.V) (p : P.V) :
    R.1 (M.tensor N) P ((m ⊗ₜ[k] n) ⊗ₜ[k] p) =
        (M.ρ a m ⊗ₜ[k] N.ρ a n) ⊗ₜ[k] P.ρ b (P.ρ b p) +
          (M.ρ a m ⊗ₜ[k] N.ρ c n) ⊗ₜ[k] P.ρ d (P.ρ b p) +
          ((M.ρ c m ⊗ₜ[k] N.ρ a n) ⊗ₜ[k] P.ρ b (P.ρ d p) +
            (M.ρ c m ⊗ₜ[k] N.ρ c n) ⊗ₜ[k] P.ρ d (P.ρ d p)) ∧
      R.1 M (N.tensor P) (m ⊗ₜ[k] (n ⊗ₜ[k] p)) =
        M.ρ a (M.ρ a m) ⊗ₜ[k] (N.ρ b n ⊗ₜ[k] P.ρ b p) +
          M.ρ c (M.ρ a m) ⊗ₜ[k] (N.ρ d n ⊗ₜ[k] P.ρ b p) +
          (M.ρ a (M.ρ c m) ⊗ₜ[k] (N.ρ b n ⊗ₜ[k] P.ρ d p) +
            M.ρ c (M.ρ c m) ⊗ₜ[k] (N.ρ d n ⊗ₜ[k] P.ρ d p)) := by
  obtain ⟨h1, h2⟩ := h M N P
  have e1 := LinearMap.congr_fun h1 ((m ⊗ₜ[k] n) ⊗ₜ[k] p)
  have e2 := congrArg (TensorProduct.assoc k M.V N.V P.V)
    (LinearMap.congr_fun h2 ((m ⊗ₜ[k] n) ⊗ₜ[k] p))
  refine ⟨e1.trans ?_, (((TensorProduct.assoc k M.V N.V P.V).apply_symm_apply _).symm.trans
    e2).trans ?_⟩
  · rw [hR M P]
    refine (middle_outer_tmul (R.1 N P) _ _ _ _ m n p).trans ?_
    simp [hR, TensorProduct.tmul_add]
  · rw [hR M P]
    refine (congrArg _ (first_outer_tmul (R.1 M N) _ _ _ _ m n p)).trans ?_
    simp [hR, TensorProduct.add_tmul]

/-- The identity satisfies the leg relations. -/
theorem legRelations_one : LegRelations (1 : completionTwo C (s ^ C.index)) := by
  intro M N P
  exact ⟨TensorProduct.ext_threefold fun m n p => rfl,
    TensorProduct.ext_threefold fun m n p => rfl⟩

/-- A scalar other than `0` and `1` does not satisfy them. -/
theorem not_legRelations_algebraMap (c : k) (hc : c * c ≠ c) :
    ¬ LegRelations (algebraMap k (completionTwo C (s ^ C.index)) c) := fun h => hc (by
  obtain ⟨h1, -⟩ := h unit unit unit
  have h2 := LinearMap.congr_fun h1 (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))
  let p : (k ⊗[k] k) ⊗[k] k →ₗ[k] k :=
    (TensorProduct.lid k k).toLinearMap ∘ₗ (TensorProduct.lid k k).toLinearMap.rTensor k
  have hlin : ∀ (A B D : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [Module k A]
      [Module k B] [Module k D] (m : A) (n : B) (d : D),
      (((TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ
          (algebraMap k (Module.End k (B ⊗[k] D)) c).lTensor A ∘ₗ
          (TensorProduct.assoc k A B D).toLinearMap) ∘ₗ
        ((TensorProduct.rightComm k A D B).toLinearMap ∘ₗ
          (algebraMap k (Module.End k (A ⊗[k] D)) c).rTensor B ∘ₗ
            (TensorProduct.rightComm k A B D).toLinearMap)) ((m ⊗ₜ[k] n) ⊗ₜ[k] d) =
        (c * c) • ((m ⊗ₜ[k] n) ⊗ₜ[k] d) := by
    intro A B D _ _ _ _ _ _ m n d
    simp [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  have h3 : p (c • (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))) =
      p ((c * c) • (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))) :=
    congrArg p (h2.trans (hlin k k k 1 1 1))
  simpa [p] using h3.symm)

/-- An element `Θ κ⁻¹` is a universal R-matrix. -/
theorem isUniversalRMatrix_iff_form [CharZero k] (R : completionTwo C (s ^ C.index)) :
    IsUniversalRMatrix R ↔ HasStandardForm R :=
  ⟨fun h => h.2.2.2, fun h => h.isUniversalRMatrix⟩

/-- There is exactly one universal R-matrix. -/
theorem existsUnique_general [CharZero k] :
    ∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R := by
  obtain ⟨R, hR⟩ := exists_quasiR_kappaInv C s
  exact ⟨R, hR.isUniversalRMatrix, fun R' h => h.2.2.2.eq hR⟩

/-- `Θ κ⁻¹` is `q ^ (-(x, y))` on `v ⊗ w` when every `E_i` kills `w`. -/
theorem apply_highest [CharZero k] (R : completionTwo C (s ^ C.index)) (hR : HasStandardForm R)
    {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (hE : ∀ i, N.ρ (Uq.E k _ _ i) w = 0) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) := by
  obtain ⟨Θ, hΘ, h⟩ := hR
  rw [(h M N x y v hv w hw).2]
  exact congrArg _ (finsum_tensorAct_highest hΘ hv hw hE)

/-- `Θ κ⁻¹` is `q ^ (-(x, y))` on `v ⊗ w` when every `F_i` kills `v`. -/
theorem apply_lowest [CharZero k] (R : completionTwo C (s ^ C.index)) (hR : HasStandardForm R)
    {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (hF : ∀ i, M.ρ (Uq.F k _ _ i) v = 0) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) := by
  obtain ⟨Θ, hΘ, h⟩ := hR
  rw [(h M N x y v hv w hw).2]
  exact congrArg _ (finsum_tensorAct_lowest hΘ hv hw hF)

/-- A universal R-matrix is the identity on the tensors with the trivial representation. -/
theorem apply_unit [CharZero k] (R : completionTwo C (s ^ C.index)) (hR : IsUniversalRMatrix R)
    (M : OIntRep C (s ^ C.index)) (v : M.V) (e : (unit : OIntRep C (s ^ C.index)).V) :
    R.1 M unit (v ⊗ₜ[k] e) = v ⊗ₜ[k] e ∧ R.1 unit M (e ⊗ₜ[k] v) = e ⊗ₜ[k] v := by
  have he : e ∈ (unit : OIntRep C (s ^ C.index)).weightPiece 0 :=
    mem_weightPiece.2 fun μ => by
      have h : C.weight 0 μ = 0 := by
        have : C.weight 0 = 0 := Finsupp.addHom_ext fun i n => by simp [CartanDatum.weight]
        rw [this]; rfl
      rw [h, zpow_zero, Units.val_one, one_smul]
      change Uq.counit k _ (RootDatum.rootLattice C) (Uq.K k _ _ μ) • e = e
      rw [Uq.counit_K, one_smul]
  have hEF : ∀ i, (unit : OIntRep C (s ^ C.index)).ρ (Uq.E k _ _ i) e = 0 ∧
      (unit : OIntRep C (s ^ C.index)).ρ (Uq.F k _ _ i) e = 0 := fun i => by
    constructor
    · change Uq.counit k _ (RootDatum.rootLattice C) (Uq.E k _ _ i) • e = 0
      rw [Uq.counit_E, zero_smul]
    · change Uq.counit k _ (RootDatum.rootLattice C) (Uq.F k _ _ i) • e = 0
      rw [Uq.counit_F, zero_smul]
  have hv : v ∈ ⨆ x, M.weightPiece x := by
    rw [show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]; exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    constructor
    · rw [TensorProduct.add_tmul, map_add, ha.1, hb.1]
    · rw [TensorProduct.tmul_add, map_add, ha.2, hb.2]
  | mem x v hv =>
    constructor
    · rw [apply_highest R hR.2.2.2 hv he fun i => (hEF i).1]
      simp [CartanDatum.scaledWeightForm]
    · rw [apply_lowest R hR.2.2.2 he hv fun i => (hEF i).2]
      simp [CartanDatum.scaledWeightForm]

/-- A universal R-matrix is `q ^ (-(x, y))` on `v ⊗ w` when every `E_i` kills `w` or every `F_i`
kills `v`. -/
theorem universal_apply_extremal [CharZero k] (R : completionTwo C (s ^ C.index))
    (hR : IsUniversalRMatrix R) {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (h : (∀ i, N.ρ (Uq.E k _ _ i) w = 0) ∨ ∀ i, M.ρ (Uq.F k _ _ i) v = 0) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) := by
  rcases h with h | h
  · exact apply_highest R hR.2.2.2 hv hw h
  · exact apply_lowest R hR.2.2.2 hv hw h

/-- A universal R-matrix after the exchange of the factors is a homomorphism of representations
`M ⊗ N → N ⊗ M`. -/
theorem swap_isRepHom (R : completionTwo C (s ^ C.index)) (hR : IsUniversalRMatrix R)
    (M N : OIntRep C (s ^ C.index)) :
    Hopf.IsRepHom (M.tensor N).ρ (N.tensor M).ρ
      (R.1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap) := by
  intro u
  refine LinearMap.ext fun t => ?_
  have h := LinearMap.congr_fun (hR.2.1 N M u) (TensorProduct.comm k M.V N.V t)
  exact ((congrArg (fun z => R.1 N M (TensorProduct.comm k M.V N.V (tensorRho M.ρ N.ρ u z)))
    ((TensorProduct.comm k M.V N.V).symm_apply_apply t)).symm.trans h.symm)

/-- For the empty datum the identity is the universal R-matrix. -/
theorem isUniversalRMatrix_one_of_isEmpty [CharZero k] [IsEmpty I] :
    IsUniversalRMatrix (1 : completionTwo C (s ^ C.index)) := by
  obtain ⟨R, hR⟩ := exists_quasiR_kappaInv C s
  suffices h : R = 1 from h ▸ hR.isUniversalRMatrix
  refine Subtype.ext (funext fun M => funext fun N => ext_tmul fun x y v hv w hw => ?_)
  rw [apply_highest R hR hv hw fun i => isEmptyElim i]
  simp [CartanDatum.scaledWeightForm, dotProduct]

/-- If `R` is the action of an invertible `r` in `U ⊗ U`, then `R` is a universal R-matrix in `𝒰⁽²⁾`
if and only if `r` is a universal R-matrix of the Hopf algebra `U` and `R` has the form `Θ κ⁻¹`. -/
theorem isUniversalRMatrix_iff_hopf [CharZero k]
    {r : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)} (hr : IsUnit r)
    {R : completionTwo C (s ^ C.index)} (hR : ∀ M N, R.1 M N = tensorAct M N r) :
    (Hopf.IsUniversalRMatrix k r ↔ Intertwines R ∧ LegRelations R) ∧
      (IsUniversalRMatrix R ↔ Hopf.IsUniversalRMatrix k r ∧ HasStandardForm R) := by
  have h := hopf_isUniversalRMatrix_iff hr hR
  exact ⟨h, fun hR => ⟨h.2 ⟨hR.2.1, hR.2.2.1⟩, hR.2.2.2⟩, fun hR => hR.2.isUniversalRMatrix⟩

/-- For the empty datum `1` is a universal R-matrix of the Hopf algebra `U`. -/
theorem hopf_isUniversalRMatrix_one_of_isEmpty [CharZero k] [IsEmpty I] :
    Hopf.IsUniversalRMatrix k (1 : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)) :=
  ((isUniversalRMatrix_iff_hopf isUnit_one (R := 1) fun _ _ => (map_one _).symm).2.1
    isUniversalRMatrix_one_of_isEmpty).1

/-- There is exactly one quasi-R-matrix of `U`. -/
theorem quasiR_existsUnique :
    ∃! θ, Uq.IsQuasiRMatrix k (s ^ C.index) C θ :=
  ⟨_, Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out, fun _ h =>
    h.eq Fact.out Fact.out (Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out)⟩

/-- The quasi-R-matrix consists of the canonical elements of the form on words, in the order
`U⁻ ⊗ U⁺`. -/
theorem quasiR_eq_quasiFamily {θ} (h : Uq.IsQuasiRMatrix k (s ^ C.index) C θ) :
    θ = Uq.quasiFamily (s ^ C.index) C :=
  h.eq Fact.out Fact.out (Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out)

/-- `Θ_(α_i) = -(q_i - q_i⁻¹) F_i ⊗ E_i`. -/
theorem quasiR_root {θ} (h : Uq.IsQuasiRMatrix k (s ^ C.index) C θ) (i : I) :
    θ ((RootDatum.rootLattice C).root i) =
      -((((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k)) •
        (Uq.F k _ _ i ⊗ₜ[k] Uq.E k _ _ i) :=
  FurtherTheory.quasiR_apply_root Fact.out Fact.out h i

omit [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)] in
/-- The quasi-R-matrix has no components outside `Q⁺`. -/
theorem quasiR_outside {θ} (h : Uq.IsQuasiRMatrix k (s ^ C.index) C θ) {ν : I →₀ ℤ}
    (hν : ¬ 0 ≤ ν) : θ ν = 0 :=
  h.eq_zero hν

/-- A universal R-matrix is `q ^ (-(x, y)) ∑ Θ_ν` on vectors of weights `x`, `y` for every
quasi-R-matrix `Θ`. -/
theorem apply_quasiR [CharZero k] (R : completionTwo C (s ^ C.index)) (hR : IsUniversalRMatrix R)
    {θ} (hθ : Uq.IsQuasiRMatrix k (s ^ C.index) C θ) {M N : OIntRep C (s ^ C.index)}
    {x y : I → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
      ∑ᶠ ν, tensorAct M N (θ ν) (v ⊗ₜ[k] w) := by
  obtain ⟨θ', hθ', h⟩ := hR.2.2.2
  rw [hθ.eq Fact.out Fact.out hθ']
  exact (h M N x y v hv w hw).2

/-- A universal R-matrix is `q ^ (-(x, y)) ∑ Θ_ν` for a quasi-R-matrix with
`Θ_(α_i) = -(q_i - q_i⁻¹) F_i ⊗ E_i`, in every rank. -/
theorem universal_values (R : completionTwo C (s ^ C.index)) (hR : IsUniversalRMatrix R) :
    ∃ θ, Uq.IsQuasiRMatrix k (s ^ C.index) C θ ∧
      (∀ i, θ ((RootDatum.rootLattice C).root i) =
        -((((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k)) •
          (Uq.F k _ _ i ⊗ₜ[k] Uq.E k _ _ i)) ∧
      ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
        ∀ w ∈ N.weightPiece y, R.1 M N (v ⊗ₜ[k] w) =
          ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
            ∑ᶠ ν, tensorAct M N (θ ν) (v ⊗ₜ[k] w) := by
  obtain ⟨θ, hθ, h⟩ := hR.2.2.2
  exact ⟨θ, hθ, quasiR_root hθ, fun M N x y v hv w hw => (h M N x y v hv w hw).2⟩

end General

section Generic

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact C.IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (Udot.indeterminate ^ C.index) ^ n ≠ 1)]

/-- Over `ℚ(X)`, at `s = X`, there is exactly one universal R-matrix. -/
theorem existsUnique_generic :
    ∃! R : completionTwo C (Udot.indeterminate ^ C.index), IsUniversalRMatrix R :=
  existsUnique_general

omit [Fintype I] [DecidableEq I] [Fact C.IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (Udot.indeterminate ^ C.index) ^ n ≠ 1)] in
/-- The hypothesis on `q = X ^ 2` holds for `𝔰𝔩₂`. -/
theorem generic_fact (n : ℕ) (hn : n ≠ 0) :
    (Udot.indeterminate ^ Sl2Braiding.datum.index) ^ n ≠ 1 :=
  Sl2Braiding.sq_pow_ne_one _ (fun m hm h => ratFunc_X_pow_ne_one hm (by
    simpa [Udot.indeterminate] using congrArg (Units.val (α := RatFunc ℚ)) h)) n hn

end Generic

section SlTwo

variable {k : Type u} [Field k] [CharZero k] {s : kˣ}
  [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)]

/-- The values forced on a doublet of `𝔰𝔩₂`, with `q = s ^ 2`. -/
theorem doublet_values
    (R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (hR : HasStandardForm R)
    (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w) :
    R.1 M M (v ⊗ₜ[k] v) = ((s ^ (-1 : ℤ) : kˣ) : k) • (v ⊗ₜ[k] v) ∧
      R.1 M M (w ⊗ₜ[k] v) = (s : k) • (w ⊗ₜ[k] v) ∧
      R.1 M M (v ⊗ₜ[k] w) = (s : k) • (v ⊗ₜ[k] w) +
        (((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k] v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_highest R hR hv hv fun _ => hEv, Sl2Braiding.scaledWeightForm_datum]
    norm_num
  · rw [apply_highest R hR hw hv fun _ => hEv, Sl2Braiding.scaledWeightForm_datum]
    norm_num
  · obtain ⟨Θ, hΘ, h⟩ := hR
    rw [(h M M _ _ v hv w hw).2]
    refine (congrArg _ (finsum_tensorAct_doublets hΘ hv hw hv hw hEv hFv hFv)).trans ?_
    rw [Sl2Braiding.scaledWeightForm_datum, smul_add, smul_smul]
    simp only [one_mul, neg_neg, zpow_one, mul_sub, ← Units.val_mul, ← zpow_one_add]
    norm_num

/-- The values of a universal R-matrix of `𝔰𝔩₂` on a doublet. -/
theorem universal_doublet_values
    (R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (hR : IsUniversalRMatrix R)
    (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w) :
    R.1 M M (v ⊗ₜ[k] v) = ((s ^ (-1 : ℤ) : kˣ) : k) • (v ⊗ₜ[k] v) ∧
      R.1 M M (w ⊗ₜ[k] v) = (s : k) • (w ⊗ₜ[k] v) ∧
      R.1 M M (v ⊗ₜ[k] w) = (s : k) • (v ⊗ₜ[k] w) +
        (((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k] v) :=
  doublet_values R hR.2.2.2 M v w hv hw hEv hFv

/-- The order in the leg relations, on the cube of a doublet, `c = s⁻¹ - s³`:
`(Δ ⊗ id) R` sends `(v ⊗ v) ⊗ w` to `s² (v v w) + s c (v w v) + s⁻¹ c (w v v)` and `(id ⊗ Δ) R`
sends `v ⊗ (w ⊗ v)` to `v w v + s⁻¹ c (w v v)`. -/
theorem universal_legs_doublet
    (R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (hR : IsUniversalRMatrix R)
    (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w) :
    R.1 (M.tensor M) M ((v ⊗ₜ[k] v) ⊗ₜ[k] w) =
        ((s : k) * s) • ((v ⊗ₜ[k] v) ⊗ₜ[k] w) +
          ((s : k) * (((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k))) •
            ((v ⊗ₜ[k] w) ⊗ₜ[k] v) +
          ((((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k)) *
            ((s ^ (-1 : ℤ) : kˣ) : k)) • ((w ⊗ₜ[k] v) ⊗ₜ[k] v) ∧
      R.1 M (M.tensor M) (v ⊗ₜ[k] (w ⊗ₜ[k] v)) =
        v ⊗ₜ[k] (w ⊗ₜ[k] v) + (((s ^ (-1 : ℤ) : kˣ) : k) *
          (((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k))) •
            (w ⊗ₜ[k] (v ⊗ₜ[k] v)) := by
  obtain ⟨a, b, c⟩ := universal_doublet_values R hR M v w hv hw hEv hFv
  obtain ⟨h1, h2⟩ := hR.2.2.1 M M M
  refine ⟨(LinearMap.congr_fun h1 ((v ⊗ₜ[k] v) ⊗ₜ[k] w)).trans ?_, ?_⟩
  · refine (middle_outer_apply (R.1 M M) v c).trans ?_
    simp [a, c, TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_smul, smul_add]
  · have h := congrArg (TensorProduct.assoc k M.V M.V M.V)
      (LinearMap.congr_fun h2 ((v ⊗ₜ[k] w) ⊗ₜ[k] v))
    refine (((TensorProduct.assoc k M.V M.V M.V).apply_symm_apply _).symm.trans h).trans ?_
    refine (congrArg _ (first_outer_apply (R.1 M M) w a)).trans ?_
    simp [c, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_smul, smul_add]

/-- For `𝔰𝔩₂`, `q = s ^ 2`, a universal R-matrix sends `v ⊗ w`, of weights `x` and `y`, to
`q ^ (-x y / 2) ∑ (-1) ^ n q ^ (-n (n - 1) / 2) (q - q⁻¹) ^ n / [n]! F ^ n v ⊗ E ^ n w`. -/
theorem universal_rankOne_values
    (R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (hR : IsUniversalRMatrix R)
    {M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)}
    {x y : Unit → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (B : ℕ) (hB : (N.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ())
      ^ B) w = 0) :
    (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index : kˣ) = s ^ 2 ∧
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-(x () * y ())) : kˣ) : k) • ∑ n ∈ Finset.range B,
      ((-1) ^ n * (((s ^ 2)⁻¹ : kˣ) : k) ^ n.choose 2 *
          (((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) ^ n / qFactorial (s ^ 2) n) •
        ((M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ n) v
          ⊗ₜ[k] (N.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ())
            ^ n) w) := by
  set Q : kˣ := s ^ (CartanDatum.rankOne 1 Nat.one_pos).index with hQ
  have hQ2 : Q = s ^ 2 := congrArg (s ^ ·) Sl2Braiding.index_datum
  have hq : ∀ n : ℕ, n ≠ 0 → Q ^ n ≠ 1 := Fact.out
  refine ⟨hQ2, ?_⟩
  rw [FurtherTheory.OIntRankOne.hasStandardForm_apply hR.2.2.2 hv hw B hB, ← hQ2]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  clear hn
  congr 1
  induction n with
  | zero => simp [FurtherTheory.OIntRankOne.coeff_zero]
  | succ n ih =>
    have hn : qInt Q ((n : ℤ) + 1) ≠ 0 := KBinomial.qInt_ne_zero hq (by omega)
    refine mul_right_cancel₀ hn ((FurtherTheory.OIntRankOne.coeff_succ hq n).trans ?_)
    rw [ih, qFactorial_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    field_simp
    ring

/-- On a doublet `(R^U)⁻¹` is `κ (1 + (q - q⁻¹) F ⊗ E)`: it has the values `s v ⊗ v`,
`s⁻¹ w ⊗ v`, `s⁻¹ v ⊗ w + (s - s⁻³) w ⊗ v`. -/
theorem universal_inverse_doublet
    (R R' : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (hR : IsUniversalRMatrix R) (h : R' * R = 1)
    (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w) :
    R'.1 M M (v ⊗ₜ[k] v) = (s : k) • (v ⊗ₜ[k] v) ∧
      R'.1 M M (w ⊗ₜ[k] v) = ((s ^ (-1 : ℤ) : kˣ) : k) • (w ⊗ₜ[k] v) ∧
      R'.1 M M (v ⊗ₜ[k] w) = ((s ^ (-1 : ℤ) : kˣ) : k) • (v ⊗ₜ[k] w) +
        ((s : k) - ((s ^ (-3 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k] v) := by
  obtain ⟨a, b, c⟩ := universal_doublet_values R hR M v w hv hw hEv hFv
  have hR' : ∀ t, R'.1 M M (R.1 M M t) = t :=
    LinearMap.congr_fun (congrFun (congrFun (congrArg Subtype.val h) M) M)
  have a' := hR' (v ⊗ₜ[k] v)
  have b' := hR' (w ⊗ₜ[k] v)
  have c' := hR' (v ⊗ₜ[k] w)
  rw [a, map_smul] at a'
  rw [b, map_smul] at b'
  rw [c, map_add, map_smul, map_smul] at c'
  have hs := s.ne_zero
  simp only [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_one, Units.val_inv_eq_inv_val] at a' b' c' ⊢
  have ea := (inv_smul_eq_iff₀ hs).1 a'
  have eb := (eq_inv_smul_iff₀ hs).2 b'
  rw [eb, smul_smul, ← eq_sub_iff_add_eq, ← eq_inv_smul_iff₀ hs] at c'
  refine ⟨ea, eb, c'.trans ?_⟩
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp
  ring

/-- For `𝔰𝔩₂` and `s ≠ 1` the identity is not a universal R-matrix. -/
theorem not_isUniversalRMatrix_one (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ¬ IsUniversalRMatrix (1 : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)) := fun h => by
  obtain ⟨M, v, w, -, hvv, -, hv, hw, hFv, -, hEv, -⟩ := exists_naturalModule hs
  have h1 := (doublet_values _ h.2.2.2 M v w hv hw hEv hFv).1
  change v ⊗ₜ[k] v = _ at h1
  rw [zpow_neg_one] at h1
  have h2 : (1 - ((s⁻¹ : kˣ) : k)) • (v ⊗ₜ[k] v) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  have h3 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hvv)
  refine hs 1 one_ne_zero ?_
  have h4 : (1 : kˣ) = s⁻¹ := Units.ext h3
  rw [pow_one, ← inv_inv s, ← h4, inv_one]

/-- For `𝔰𝔩₂` the operator `q ^ (-(x, y))` alone is not `Θ κ⁻¹`. -/
theorem not_hasStandardForm_kappa (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ¬ HasStandardForm (diagonalTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) fun x y =>
        ((s ^ (-(CartanDatum.rankOne 1 Nat.one_pos).scaledWeightForm x y) : kˣ) : k)) := fun h => by
  obtain ⟨M, v, w, -, -, hvw0, hv, hw, hFv, -, hEv, -, hspan⟩ := exists_naturalModule hs
  have hwv0 : w ⊗ₜ[k] v ≠ 0 := fun h0 => hvw0 (by
    rw [← TensorProduct.comm_tmul k M.V M.V w v, h0, map_zero])
  have h1 : diagTwo M M _ (v ⊗ₜ[k] w) = _ := (doublet_values _ h M v w hv hw hEv hFv).2.2
  rw [diagTwo_apply _ hv hw, Sl2Braiding.scaledWeightForm_datum, one_mul, neg_neg, zpow_one] at h1
  have h2 := (smul_eq_zero.1 (left_eq_add.1 h1)).resolve_right hwv0
  have h3 : s ^ (-1 : ℤ) = s ^ (3 : ℤ) := Units.ext (sub_eq_zero.1 h2)
  refine hs 4 (by norm_num) ?_
  rw [← zpow_natCast, show ((4 : ℕ) : ℤ) = 3 - -1 by norm_num, zpow_sub, ← h3, mul_inv_cancel]

/-- For `𝔰𝔩₂` over `ℚ`, at `s = 2`, there is exactly one universal R-matrix, and it is not the
identity. -/
theorem existsUnique_two
    [Fact (∀ n : ℕ, n ≠ 0 →
      (Sl2Braiding.ratTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)] :
    ∃ R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
        (Sl2Braiding.ratTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).index),
      IsUniversalRMatrix R ∧ (∀ R', IsUniversalRMatrix R' → R' = R) ∧ R ≠ 1 := by
  obtain ⟨R, hR, huniq⟩ := existsUnique_general (k := ℚ) (s := Sl2Braiding.ratTwo)
    (C := CartanDatum.rankOne 1 Nat.one_pos)
  exact ⟨R, hR, huniq,
    fun h => not_isUniversalRMatrix_one Sl2Braiding.ratTwo_pow_ne_one (h ▸ hR)⟩

omit [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType] in
/-- The hypotheses on `q = 4` of the last test hold. -/
theorem two_facts :
    (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType ∧ ∀ n : ℕ, n ≠ 0 →
      (Sl2Braiding.ratTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1 :=
  ⟨Sl2Braiding.isFiniteType_datum, Sl2Braiding.sq_pow_ne_one _ Sl2Braiding.ratTwo_pow_ne_one⟩

omit [CharZero k] in
/-- For `𝔰𝔩₂` the family `1` in degree `0` alone is not the quasi-R-matrix. -/
theorem not_quasiR_single (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ¬ Uq.IsQuasiRMatrix k (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)
      (CartanDatum.rankOne 1 Nat.one_pos) (Pi.single 0 1) := fun h => by
  obtain ⟨M, v, w, -, -, hvw0, -, -, hFv, hEw, -⟩ := exists_naturalModule hs
  have hne : (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root () ≠ 0 := by
    rw [LatticeDatum.rootLattice_root]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have h1 := congrArg (fun t => tensorAct M M t (v ⊗ₜ[k] w)) (quasiR_root h ())
  simp only [Pi.single_eq_of_ne hne, map_zero, LinearMap.zero_apply, map_smul,
    LinearMap.smul_apply, tensorAct_tmul, hFv, hEw] at h1
  refine hvw0 ?_
  have h2 := (smul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (Sl2Braiding.weyl_hv s hs))
  rw [← TensorProduct.comm_tmul k M.V M.V w v, h2, map_zero]

/-- For `𝔰𝔩₂` the operator `q ^ (-(x, y))` alone is not a universal R-matrix. -/
theorem not_isUniversalRMatrix_kappa (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ¬ IsUniversalRMatrix (diagonalTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) fun x y =>
        ((s ^ (-(CartanDatum.rankOne 1 Nat.one_pos).scaledWeightForm x y) : kˣ) : k)) :=
  fun h => not_hasStandardForm_kappa hs h.2.2.2

/-- `Θ` alone, without `κ⁻¹`, is not a universal R-matrix of `𝔰𝔩₂`. -/
theorem not_isUniversalRMatrix_theta (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)
    (R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (hΘ : ∀ θ, Uq.IsQuasiRMatrix k (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)
        (CartanDatum.rankOne 1 Nat.one_pos) θ →
      ∀ (M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
        (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)) (v : M.V) (w : N.V),
      R.1 M N (v ⊗ₜ[k] w) = ∑ᶠ ν, tensorAct M N (θ ν) (v ⊗ₜ[k] w)) :
    ¬ IsUniversalRMatrix R := fun h => by
  obtain ⟨M, v, w, -, hvv, -, hv, hw, hFv, -, hEv, -⟩ := exists_naturalModule hs
  have h1 := (doublet_values R h.2.2.2 M v w hv hw hEv hFv).1
  obtain ⟨θ, hθ, -⟩ := h.2.2.2
  rw [hΘ θ hθ M M v v, finsum_tensorAct_highest hθ hv hv (fun _ => hEv), zpow_neg_one] at h1
  have h2 : (1 - ((s⁻¹ : kˣ) : k)) • (v ⊗ₜ[k] v) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  have h3 : (1 : kˣ) = s⁻¹ := Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hvv))
  refine hs 1 one_ne_zero ?_
  rw [pow_one, ← inv_inv s, ← h3, inv_one]

end SlTwo

end QuantumGroup.UniversalRMatrixSanity
