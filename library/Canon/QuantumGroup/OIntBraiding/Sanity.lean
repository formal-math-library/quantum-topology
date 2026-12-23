/-
Tests for the braiding of `O_int`.
-/
import Canon.QuantumGroup.OIntBraiding
import Canon.QuantumGroup.UniversalRMatrix.Sanity
import Canon.Lemmas.QuantumGroup.KMatrix.BarInverse
import Canon.Lemmas.QuantumGroup.KMatrix.LegExchange
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiRBraiding
import Canon.Lemmas.FurtherTheory.OIntBraiding.RankOne

/-!
# Tests for the universal R-matrix element and the braiding

* `universalRMatrix` is the element that `IsUniversalRMatrix` describes and no other; it is
  `q ^ (-(x, y))` on `v ⊗ w` when all `E_i` kill `w` or all `F_i` kill `v`.
* It is characterised by the bar involution: `Θ = R κ` satisfies `Δ(u) Θ = Θ Δ̄(u)` for the
  conjugate comultiplication `Δ̄`, and `R⁻¹ = κ Θ̄` for the conjugate `Θ̄` of the quasi-R-matrix.
* For `𝔰𝔩₂` it is the series `κ⁻¹ ∑ c_n(q) F ^ n ⊗ E ^ n` on every pair of objects and its inverse
  is the conjugate series `κ ∑ c_n(q⁻¹) F ^ n ⊗ E ^ n`, as `R⁻¹ = R̄` predicts; neither it nor `κ`
  is a finite sum of tensors of elements of `𝒰`.
* The braiding is the exchange of the factors followed by it, a bijective homomorphism of
  representations satisfying the hexagon identities, the exchange on the tensors with the trivial
  representation and `q ^ (-(x, y))` times the exchange on `v ⊗ w` for a highest weight vector `v`.
* For `𝔰𝔩₂`, `q = s ^ 2`, on a doublet it sends `v ⊗ v`, `v ⊗ w`, `w ⊗ v` to `s⁻¹ v ⊗ v`,
  `s w ⊗ v`, `s v ⊗ w + (s⁻¹ - s³) w ⊗ v`, and its square is not the identity.
-/

namespace QuantumGroup.OIntBraidingSanity

open scoped TensorProduct

open OIntRep

universe u

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  (M N P : OIntRep C (s ^ C.index))

/-- The universal R-matrices are the one element `universalRMatrix C s`. -/
theorem isUniversalRMatrix_iff_eq (R : completionTwo C (s ^ C.index)) :
    IsUniversalRMatrix R ↔ R = universalRMatrix C s :=
  ⟨fun h => h.eq_universalRMatrix, fun h => h ▸ isUniversalRMatrix_universalRMatrix C s⟩

/-- The braiding sends `v ⊗ w` to `R (w ⊗ v)`. -/
theorem braiding_apply (v : M.V) (w : N.V) :
    braiding M N (v ⊗ₜ[k] w) = (universalRMatrix C s).1 N M (w ⊗ₜ[k] v) :=
  rfl

/-- The braiding is a homomorphism of representations `M ⊗ N → N ⊗ M`. -/
theorem braiding_isRepHom : Hopf.IsRepHom (M.tensor N).ρ (N.tensor M).ρ (braiding M N) :=
  UniversalRMatrixSanity.swap_isRepHom _ (isUniversalRMatrix_universalRMatrix C s) M N

/-- The braiding is bijective. -/
theorem braiding_bijective : Function.Bijective (braiding M N) := by
  obtain ⟨u, hu⟩ := (isUniversalRMatrix_universalRMatrix C s).1
  have hR : Function.Bijective ((universalRMatrix C s).1 N M) := by
    refine Function.bijective_iff_has_inverse.2 ⟨u⁻¹.1.1 N M, fun t => ?_, fun t => ?_⟩
    · exact (congrArg (fun R : completionTwo C (s ^ C.index) => u⁻¹.1.1 N M (R.1 N M t))
        hu.symm).trans (LinearMap.congr_fun (congrFun (congrFun
          (congrArg Subtype.val u.inv_mul) N) M) t)
    · exact (congrArg (fun R : completionTwo C (s ^ C.index) => R.1 N M (u⁻¹.1.1 N M t))
        hu.symm).trans (LinearMap.congr_fun (congrFun (congrFun
          (congrArg Subtype.val u.mul_inv) N) M) t)
  exact hR.comp (TensorProduct.comm k M.V N.V).bijective

/-- The braiding satisfies both hexagon identities. -/
theorem braiding_hexagon :
    braiding (M.tensor N) P =
        (TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ (braiding M P).rTensor N.V ∘ₗ
          (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ (braiding N P).lTensor M.V ∘ₗ
            (TensorProduct.assoc k M.V N.V P.V).toLinearMap ∧
      braiding M (N.tensor P) =
        (TensorProduct.assoc k N.V P.V M.V).symm.toLinearMap ∘ₗ (braiding M P).lTensor N.V ∘ₗ
          (TensorProduct.assoc k N.V M.V P.V).toLinearMap ∘ₗ (braiding M N).rTensor P.V ∘ₗ
            (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap :=
  by
    simp only [braiding_eq_exchange]
    exact ⟨(isKasselRMatrix_kasselRMatrix C s).2.2.1.1 M N P,
      (isKasselRMatrix_kasselRMatrix C s).2.2.1.2 M N P⟩

/-- With the trivial representation the braiding is the exchange. -/
theorem braiding_unit (v : M.V) (e : (unit : OIntRep C (s ^ C.index)).V) :
    braiding M unit (v ⊗ₜ[k] e) = e ⊗ₜ[k] v ∧ braiding unit M (e ⊗ₜ[k] v) = v ⊗ₜ[k] e := by
  obtain ⟨h1, h2⟩ :=
    UniversalRMatrixSanity.apply_unit _ (isUniversalRMatrix_universalRMatrix C s) M v e
  rw [braiding_apply, braiding_apply, h1, h2]
  exact ⟨rfl, rfl⟩

/-- The braiding is the source's `Θ κ⁻¹ flip`: `Θ` is the quasi-R-matrix of `U`, with
`Θ_0 = 1 ⊗ 1`, `Θ_ν` in `U⁻_ν ⊗ U⁺_ν` and `Δ(u) Θ = Θ Δ̄(u)`, and on vectors of weights `x`, `y`
the braiding sends `v ⊗ w` to `q ^ (-(x, y)) Θ (w ⊗ v)`. -/
theorem braiding_quasiRMatrix :
    ∃ Θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
        Uq k (s ^ C.index) (RootDatum.rootLattice C),
      Uq.IsQuasiRMatrix k (s ^ C.index) C Θ ∧
      ∀ (x y : I → ℤ), ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
        braiding M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
          ∑ᶠ ν : I →₀ ℤ, tensorAct N M (Θ ν) (w ⊗ₜ[k] v) :=
  ⟨_, Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out,
    fun _ _ _ hv _ hw => braiding_apply_eq_quasiFamily M N hv hw⟩

/-- The braiding on `v ⊗ w` for a highest weight vector `v`. -/
theorem braiding_highest {x y : I → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x)
    (hE : ∀ i, M.ρ (Uq.E k _ _ i) v = 0) (hw : w ∈ N.weightPiece y) :
    braiding M N (v ⊗ₜ[k] w) =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (w ⊗ₜ[k] v) := by
  rw [braiding_apply, UniversalRMatrixSanity.apply_highest _
    (hasStandardForm_universalRMatrix C s) hw hv hE, CartanDatum.scaledWeightForm_comm]

/-- The universal R-matrix is `q ^ (-(x, y))` on `v ⊗ w` when every `E_i` kills `w`. -/
theorem universalRMatrix_highest {x y : I → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x)
    (hw : w ∈ N.weightPiece y) (hE : ∀ i, N.ρ (Uq.E k _ _ i) w = 0) :
    (universalRMatrix C s).1 M N (v ⊗ₜ[k] w) =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) :=
  UniversalRMatrixSanity.apply_highest _ (hasStandardForm_universalRMatrix C s) hv hw hE

/-- It is `q ^ (-(x, y))` on `v ⊗ w` when every `F_i` kills `v`. -/
theorem universalRMatrix_lowest {x y : I → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x)
    (hw : w ∈ N.weightPiece y) (hF : ∀ i, M.ρ (Uq.F k _ _ i) v = 0) :
    (universalRMatrix C s).1 M N (v ⊗ₜ[k] w) =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) :=
  UniversalRMatrixSanity.apply_lowest _ (hasStandardForm_universalRMatrix C s) hv hw hF

/-- **`Θ Δ̄(u) = Δ(u) Θ`** for every `u` in `U`, where `Θ = R κ` for the universal R-matrix `R` and
`Δ̄` is the conjugate of the comultiplication `Δ` under the bar involution. -/
theorem universalRMatrix_barComul (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    let κ := diagTwo M N fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)
    (universalRMatrix C s).1 M N * κ * tensorAct M N (Published3.QuantumGroup.barComul k _ _ u) =
      tensorRho M.ρ N.ρ u * ((universalRMatrix C s).1 M N * κ) :=
  ((hasStandardForm_universalRMatrix C s).comul_mul_kappa M N u).symm

/-- **`R⁻¹ = R̄`**: the inverse of the universal R-matrix `R = Θ κ⁻¹` is `κ Θ̄`, where `Θ̄` is the
image under the bar involution of the quasi-R-matrix at the parameter `q⁻¹`. -/
theorem universalRMatrix_inv_eq_bar (u : (completionTwo C (s ^ C.index))ˣ)
    (hu : u.1 = universalRMatrix C s)
    {Θ : (I →₀ ℤ) → Uq k (s ^ C.index)⁻¹ (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index)⁻¹ (RootDatum.rootLattice C)}
    (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index)⁻¹ C Θ) :
    let κ := diagTwo M N fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)
    let bar : Uq k (s ^ C.index)⁻¹ (RootDatum.rootLattice C) →ₐ[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C) :=
        (Published3.QuantumGroup.barEquiv k (s ^ C.index) (RootDatum.rootLattice C)).symm
    u⁻¹.1.1 M N = κ * ∑ᶠ ν, tensorAct M N (Algebra.TensorProduct.map bar bar (Θ ν)) := by
  have h := (hasStandardForm_universalRMatrix C s).mul_kappa_mul_bar (inv_inv _).symm hΘ M N
  rw [← hu] at h
  have h' : u⁻¹.1.1 M N * u.1.1 M N = 1 := congrFun (congrFun (congrArg Subtype.val u.inv_mul) M) N
  exact left_inv_eq_right_inv h' h

end General

section SlTwo

variable {k : Type u} [Field k] [CharZero k] {s : kˣ}
  [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)]

/-- The braiding on a doublet of `𝔰𝔩₂`, `q = s ^ 2`. -/
theorem braiding_doublet (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w) :
    braiding M M (v ⊗ₜ[k] v) = ((s ^ (-1 : ℤ) : kˣ) : k) • (v ⊗ₜ[k] v) ∧
      braiding M M (v ⊗ₜ[k] w) = (s : k) • (w ⊗ₜ[k] v) ∧
      braiding M M (w ⊗ₜ[k] v) = (s : k) • (v ⊗ₜ[k] w) +
        (((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k] v) := by
  exact UniversalRMatrixSanity.doublet_values _
    (hasStandardForm_universalRMatrix (CartanDatum.rankOne 1 Nat.one_pos) s) M v w hv hw hEv hFv

/-- On `w ⊗ v` of a doublet the braiding is the exchange followed by `Θ κ⁻¹` with
`Θ = 1 - (q - q⁻¹) F ⊗ E`, the first two terms of Lusztig's quasi-R-matrix for `𝔰𝔩₂`;
`κ⁻¹` is `q ^ (1/2) = s` on `v ⊗ w`. -/
theorem braiding_doublet_quasiR (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w)
    (hEw : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) w = v) :
    braiding M M (w ⊗ₜ[k] v) = (s : k) • (v ⊗ₜ[k] w -
      (((s ^ (2 : ℤ) : kˣ) : k) - ((s ^ (-2 : ℤ) : kˣ) : k)) •
        (M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v ⊗ₜ[k]
          M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) w)) := by
  have h1 : (s : k) * ((s ^ (2 : ℤ) : kˣ) : k) = ((s ^ (3 : ℤ) : kˣ) : k) := by
    rw [← Units.val_mul, mul_comm, ← zpow_add_one]; norm_num
  have h2 : (s : k) * ((s ^ (-2 : ℤ) : kˣ) : k) = ((s ^ (-1 : ℤ) : kˣ) : k) := by
    rw [← Units.val_mul, mul_comm, ← zpow_add_one]; norm_num
  rw [(braiding_doublet M v w hv hw hEv hFv).2.2, hFv, hEw, smul_sub, smul_smul, mul_sub, h1, h2,
    sub_eq_add_neg ((s : k) • _), ← neg_smul, neg_sub]

/-- The braiding is not symmetric: on the natural module its square is not the identity. -/
theorem exists_braiding_sq_ne (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ∃ M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
        (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index),
      braiding M M ∘ₗ braiding M M ≠ LinearMap.id := by
  obtain ⟨M, v, w, -, hvv, -, hv, hw, hFv, -, hEv, -⟩ := exists_naturalModule hs
  refine ⟨M, fun h => hs 2 two_ne_zero ?_⟩
  have h1 := LinearMap.congr_fun h (v ⊗ₜ[k] v)
  rw [LinearMap.comp_apply, (braiding_doublet M v w hv hw hEv hFv).1, map_smul,
    (braiding_doublet M v w hv hw hEv hFv).1, smul_smul, LinearMap.id_apply] at h1
  have h2 := smul_left_injective k hvv (h1.trans (one_smul k _).symm)
  rw [← Units.val_mul, ← zpow_add, Units.val_eq_one] at h2
  rw [show ((-1 : ℤ) + -1) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, inv_eq_one, zpow_natCast] at h2
  exact h2

/-- On a doublet `v`, `w = F v` times any object the universal R-matrix is the `L`-operator
`v ⊗ u ↦ s ^ (-y) (v ⊗ u + (q⁻¹ - q) w ⊗ E u)`, `w ⊗ u ↦ s ^ y w ⊗ u`, `y` the weight of `u`. -/
theorem universalRMatrix_doublet_left (M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (v w : M.V) (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w)
    (hFw : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) w = 0)
    {y : ℤ} (u : N.V) (hu : u ∈ N.weightPiece fun _ => y) :
    (universalRMatrix (CartanDatum.rankOne 1 Nat.one_pos) s).1 M N (v ⊗ₜ[k] u) =
        ((s ^ (-y) : kˣ) : k) • (v ⊗ₜ[k] u +
          (((s ^ (-2 : ℤ) : kˣ) : k) - ((s ^ (2 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k]
            N.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) u)) ∧
      (universalRMatrix (CartanDatum.rankOne 1 Nat.one_pos) s).1 M N (w ⊗ₜ[k] u) =
        ((s ^ y : kˣ) : k) • (w ⊗ₜ[k] u) := by
  refine ⟨FurtherTheory.OIntRankOne.hasStandardForm_doublet_left
    (hasStandardForm_universalRMatrix _ s) hv hFv hFw hu, ?_⟩
  rw [universalRMatrix_lowest M N hw hu fun _ => hFw, Sl2Braiding.scaledWeightForm_datum,
    neg_one_mul, neg_neg]

/-- For `𝔰𝔩₂` the universal R-matrix is `s ^ (-x y) ∑ c_n(q) F ^ n v ⊗ E ^ n w` on every pair of
weight vectors, with `c_n(q)` the coefficients of the quasi-R-matrix. -/
theorem universalRMatrix_series (M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    {x y : Unit → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (B : ℕ) (hB : (N.ρ (Uq.E k _
      (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ B) w = 0) :
    (universalRMatrix (CartanDatum.rankOne 1 Nat.one_pos) s).1 M N (v ⊗ₜ[k] w) =
      ((s ^ (-(x () * y ())) : kˣ) : k) • ∑ n ∈ Finset.range B,
        FurtherTheory.OIntRankOne.coeff (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) n •
        ((M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ n) v
          ⊗ₜ[k]
        (N.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ n) w) :=
  FurtherTheory.OIntRankOne.hasStandardForm_apply (hasStandardForm_universalRMatrix _ s) hv hw B hB

/-- `R⁻¹ = R̄`: for `𝔰𝔩₂` the inverse of the universal R-matrix is `κ Θ̄`, with the coefficients of
the quasi-R-matrix taken at `q⁻¹`. -/
theorem universalRMatrix_inverse (M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))
    (u : (completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index))ˣ)
    (hu : u.1 = universalRMatrix (CartanDatum.rankOne 1 Nat.one_pos) s)
    {x y : Unit → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (B : ℕ) (hB : (N.ρ (Uq.E k _
      (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ B) w = 0) :
    u⁻¹.1.1 M N (v ⊗ₜ[k] w) = ∑ n ∈ Finset.range B,
      (FurtherTheory.OIntRankOne.coeff (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)⁻¹ n *
          ((s ^ ((x () - 2 * n) * (y () + 2 * n)) : kˣ) : k)) •
        ((M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ n) v
          ⊗ₜ[k]
        (N.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ^ n) w) := by
  have h := FurtherTheory.OIntRankOne.hasStandardForm_apply_bar (M := M) (N := N)
    (hasStandardForm_universalRMatrix _ s) hv hw B hB
  rw [← hu] at h
  refine (congrArg (u⁻¹.1.1 M N) h.symm).trans ?_
  exact LinearMap.congr_fun (congrFun (congrFun (congrArg Subtype.val u.inv_mul) M) N) _

omit [CharZero k] in
/-- `κ` is no finite sum of tensors of elements of `𝒰`, hence not in the image of `𝒰 ⊗ 𝒰`. -/
theorem kappa_ne_sum_map (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (n : ℕ)
    (f g : Fin n → completion (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)) :
    ¬ ∀ M N, (diagonalTwo (CartanDatum.rankOne 1 Nat.one_pos)
        (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) fun x y =>
          ((s ^ (CartanDatum.rankOne 1 Nat.one_pos).scaledWeightForm x y : kˣ) : k)).1 M N =
      ∑ i, TensorProduct.map ((f i).1 M) ((g i).1 N) :=
  FurtherTheory.OIntRankOne.ne_sum_map hs hs _ (fun M N m l v w hv hw _ => by
    refine (diagTwo_apply _ hv hw).trans ?_
    rw [Sl2Braiding.scaledWeightForm_datum, ← Nat.cast_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]) n f g

/-- The universal R-matrix is no finite sum of tensors of elements of `𝒰` either. -/
theorem universalRMatrix_ne_sum_map (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (n : ℕ)
    (f g : Fin n → completion (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)) :
    ¬ ∀ M N, (universalRMatrix (CartanDatum.rankOne 1 Nat.one_pos) s).1 M N =
      ∑ i, TensorProduct.map ((f i).1 M) ((g i).1 N) :=
  FurtherTheory.OIntRankOne.ne_sum_map (t := s⁻¹) hs
    (fun m hm h => hs m hm (by rwa [inv_pow, inv_eq_one] at h)) _ (fun M N m l v w hv hw hE => by
    rw [universalRMatrix_highest M N hv hw fun _ => hE, Sl2Braiding.scaledWeightForm_datum,
      ← Nat.cast_mul, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]) n f g

end SlTwo

end QuantumGroup.OIntBraidingSanity
