import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring
import Mathlib.Algebra.Ring.Aut
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

open MvPowerSeries

namespace LocalizedDieudonneRing

variable (p : ℕ) [Fact p.Prime] (κ : Type*) [CommRing κ] [CharP κ p] [PerfectRing κ p]

/-- `σ⁻ⁿ` as an additive endomorphism of `W(κ)`, `σ` the Frobenius automorphism (`κ` perfect).
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
def frobeniusTwist (n : ℤ) : Module.End ℤ (WittVector p κ) :=
  (WittVector.frobeniusEquiv p κ ^ (-n) : RingAut (WittVector p κ)).toAddEquiv.toAddMonoidHom
    |>.toIntLinearMap

/-- The operators `x' ∘ σ⁻ⁿ` (`x ∈ W(κ)`, `x'` = multiplication by `x`), `tⁿ`-coefficients in `D_V`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
def coeffSubgroup (n : ℤ) : AddSubgroup (Module.End ℤ (WittVector p κ)) :=
  ((AddMonoidHom.mulRight (frobeniusTwist p κ n)).comp
    (Algebra.lmul ℤ (WittVector p κ)).toRingHom.toAddMonoidHom).range

/-- `D_V(κ)` in `HahnSeries ℤ (Module.End ℤ W(κ))`: the series with `tⁿ`-coefficients `x' ∘ σ⁻ⁿ`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
def subring : Subring (HahnSeries ℤ (Module.End ℤ (WittVector p κ))) where
  carrier := {f | ∀ n, f.coeff n ∈ coeffSubgroup p κ n}
  zero_mem' _ := zero_mem _
  add_mem' hf hg n := add_mem (hf n) (hg n)
  neg_mem' hf n := by simpa using neg_mem (hf n)
  one_mem' n := by
    rcases eq_or_ne n 0 with rfl | hn
    exacts [⟨1, LinearMap.ext fun w ↦ by simp [frobeniusTwist]⟩,
      by simp [HahnSeries.coeff_one, hn]]
  mul_mem' {f g} hf hg n := by
    rw [HahnSeries.coeff_mul]
    refine AddSubgroup.sum_mem _ fun ij hij ↦ ?_
    obtain ⟨a, ha⟩ := hf ij.1
    obtain ⟨b, hb⟩ := hg ij.2
    obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.mp hij
    refine ⟨a * (WittVector.frobeniusEquiv p κ ^ (-ij.1) : RingAut (WittVector p κ)) b, ?_⟩
    rw [← ha, ← hb, ← h]
    refine LinearMap.ext fun w ↦ ?_
    simp only [frobeniusTwist, neg_add, zpow_add]
    simp [RingAut.mul_apply, mul_assoc]

/-- The localized Dieudonné ring `D_V(κ)`, `κ` perfect of characteristic `p`: the Laurent series
`Σ_{i ≥ n} V^i x_i` (`x_i ∈ W(κ)`, `n ∈ ℤ`) with `xV = Vσ(x)`; `D(κ)` with `V` inverted.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
abbrev _root_.LocalizedDieudonneRing : Type _ := ↥(subring p κ)

/-- The inclusion `W(κ) → D_V(κ)`, `x ↦ V⁰ x`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
def ι : WittVector p κ →+* LocalizedDieudonneRing p κ :=
  (HahnSeries.C.comp (Algebra.lmul ℤ (WittVector p κ)).toRingHom).codRestrict _ fun c n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    exacts [⟨c, LinearMap.ext fun w ↦ by simp [frobeniusTwist]⟩, by simp [hn]]

/-- The unit `V = t σ⁻¹` of `D_V(κ)`, with inverse `V⁻¹ = t⁻¹ σ`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
def V : (LocalizedDieudonneRing p κ)ˣ where
  val := ⟨HahnSeries.single 1 (frobeniusTwist p κ 1), fun n ↦ by
    rcases eq_or_ne n 1 with rfl | hn
    exacts [⟨1, LinearMap.ext fun w ↦ by simp⟩, by simp [hn]]⟩
  inv := ⟨HahnSeries.single (-1) (frobeniusTwist p κ (-1)), fun n ↦ by
    rcases eq_or_ne n (-1) with rfl | hn
    exacts [⟨1, LinearMap.ext fun w ↦ by simp⟩, by simp [hn]]⟩
  val_inv := Subtype.ext <| by
    change HahnSeries.single _ _ * HahnSeries.single _ _ = HahnSeries.single 0 1
    rw [HahnSeries.single_mul_single, add_neg_cancel]
    refine congrArg _ (LinearMap.ext fun w ↦ ?_)
    exact (WittVector.frobeniusEquiv p κ ^ (-1 : ℤ)).apply_symm_apply w
  inv_val := Subtype.ext <| by
    change HahnSeries.single _ _ * HahnSeries.single _ _ = HahnSeries.single 0 1
    rw [HahnSeries.single_mul_single, neg_add_cancel]
    refine congrArg _ (LinearMap.ext fun w ↦ ?_)
    exact (WittVector.frobeniusEquiv p κ ^ (-1 : ℤ)).symm_apply_apply w

/-- The ring homomorphism `D(κ) → D_V(κ)`, `x ↦ x`, `V ↦ V`, `F ↦ V⁻¹p`, making `D_V(κ)` a right
`D(κ)`-module (`D(κ)` is `W(κ)[F, V]`, `ht-def-dieudonn-ring`).
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
def ofDieudonneRing : DieudonneRing p κ →+* LocalizedDieudonneRing p κ :=
  have hinv (x : WittVector p κ) :
      (WittVector.frobeniusEquiv p κ ^ (-1 : ℤ) : RingAut _) (WittVector.frobenius x) = x := by
    rw [zpow_neg_one]; exact (WittVector.frobeniusEquiv p κ).symm_apply_apply x
  have hV (c : WittVector p κ) :
      ι p κ c * (V p κ : LocalizedDieudonneRing p κ) = V p κ * ι p κ (WittVector.frobenius c) :=
    Subtype.ext <| by
      change HahnSeries.single 0 _ * HahnSeries.single 1 _ =
        HahnSeries.single 1 _ * HahnSeries.single 0 _
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, add_zero]
      congr 1
      refine LinearMap.ext fun w ↦ ?_
      show c * (WittVector.frobeniusEquiv p κ ^ (-1 : ℤ) : RingAut _) w =
        (WittVector.frobeniusEquiv p κ ^ (-1 : ℤ) : RingAut _) (WittVector.frobenius c * w)
      rw [map_mul, hinv]
  DieudonneRing.lift (ι p κ) (↑(V p κ)⁻¹ * p) (V p κ)
    (by rw [mul_assoc, (Nat.cast_commute p _).eq, ← mul_assoc, Units.inv_mul, one_mul])
    (by rw [Units.mul_inv_cancel_left])
    (fun c ↦ by
      have key : ↑(V p κ)⁻¹ * ι p κ c = ι p κ (WittVector.frobenius c) * ↑(V p κ)⁻¹ := by
        rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
        exact hV c
      rw [mul_assoc, (Nat.cast_commute p _).eq, ← mul_assoc, key, mul_assoc])
    hV

end LocalizedDieudonneRing

namespace WittVector

variable (p : ℕ) [Fact p.Prime]

/-- The Witt addition polynomial `S_i` (`i < n`) in `X_j = X (0, j)`, `Y_j = X (1, j)`, `j < n`;
variables of index `≥ n` (not involved in `S_i`) go to `0`, as in truncated Witt vector addition.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
def truncatedWittAdd (n : ℕ) (i : Fin n) : MvPolynomial (Fin 2 × Fin n) ℤ :=
  MvPolynomial.aeval (fun x : Fin 2 × ℕ ↦
    if h : x.2 < n then MvPolynomial.X (x.1, ⟨x.2, h⟩) else 0) (wittAdd p i)

/-- The `n`-dimensional Witt vector formal group law `W_{p^n}(X; Y)` over `A`: the components are
`S_0, …, S_{n-1}` (over `ℤ`, mapped to `A`); its logarithm is `f_i = Σ_{k ≤ i} p⁻ᵏX_{i-k}^{p^k}`.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
def formalGroupLaw (n : ℕ) (A : Type*) [CommRing A] (i : Fin n) :
    MvPowerSeries (Fin 2 × Fin n) A :=
  (MvPolynomial.map (Int.castRingHom A) (truncatedWittAdd p n i) : MvPolynomial _ A)

end WittVector

namespace MvFormalGroup

/-- The shift matrix `N` (`N e_j = e_{j+1}`, ones below the diagonal), `V_1` of `G_{n,m}`.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
def maninShift (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun a b ↦ if (a : ℕ) = b + 1 then 1 else 0

/-- The `n × n` corner matrix `E` (`E e_{n-1} = e_0`), `V_{m+1}` of `G_{n,m}`; `N + E` is cyclic.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
def maninCorner (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun a b ↦ if (a : ℕ) = 0 ∧ (b : ℕ) + 1 = n then 1 else 0

/-- The coefficient `a_k` of `X^{p^k}` in the logarithm of `G_{n,m}`: `a_0 = 1` and
`a_{k+1} = p⁻¹(N a_k + E a_{k-m})`, the `E`-term present iff `m ≤ k` (never for `m = ∞`).
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
def maninLogCoeff (p n : ℕ) (m : ℕ∞) : ℕ → Matrix (Fin n) (Fin n) ℚ
  | 0 => 1
  | k + 1 => (p : ℚ)⁻¹ • (maninShift n * maninLogCoeff p n m k +
      if m ≤ k then maninCorner n * maninLogCoeff p n m (k - m.toNat) else 0)
termination_by k => k
decreasing_by all_goals omega

/-- The logarithm `f(X) = Σ_k a_k X^{p^k}` of `G_{n,m}`: `f_i` has coefficient `(a_k)_{ij}` at
`X_j^{p^k}` and `0` at every other monomial.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
def maninLog (p n : ℕ) (m : ℕ∞) (i : Fin n) : MvPowerSeries (Fin n) ℚ := fun e ↦
  ∑ j, if e = Finsupp.single j (p ^ Nat.log p (e j)) then
    maninLogCoeff p n m (Nat.log p (e j)) i j else 0

/-- `G_{n,m}(X, Y)`: an `n`-dimensional formal group law `F` over `ℤ` with `f(F) = f(X) + f(Y)`,
`f = maninLog p n m` (`f` determines `F`); for coprime `n, m ≥ 1`, `𝒟 = D(k)/D(k)(fⁿ − V^m)`.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
structure Manin (p n : ℕ) (m : ℕ∞) extends MvFormalGroup ℤ n where
  /-- `f(F(X, Y)) = f(X) + f(Y)` over `ℚ`. -/
  log_add (i : Fin n) :
    (maninLog p n m i).subst (fun j ↦ MvPowerSeries.map (Int.castRingHom ℚ) (toFun j)) =
      (maninLog p n m i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin n) ℚ)) +
        (maninLog p n m i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin n) ℚ))

/-- Manin's notation `𝒢[p] n m` for `G_{n,m}`, `1 ≤ n < ∞`, `0 ≤ m ≤ ∞`, `(n, m) = 1` (with
`(n, ∞) = 1`): `G_{1,0}` is the `p`-typical `Ĝ_m` and `G_{n,∞}` is `W_{p^n}`.
See more: hazewinkel-formal-groups, Remark (28.5.10), p. 198.
Catalogue: ht-not-manin-s-g-n-m-notation. -/
scoped notation "𝒢[" p "]" => MvFormalGroup.Manin p

end MvFormalGroup
