import Canon.RepresentationTheory.QuantumGroup.SmallQuantumGroup.Modularity
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Defs

open TensorProduct Matrix

namespace QuantumGroup

/-- The unit `2 ∈ ℚˣ`, the value of `q`. -/
private noncomputable def two : ℚˣ := Units.mk0 2 two_ne_zero

section General

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]

/-- In rank zero (no positive roots) the ribbon twist is `R̊'_a R̊''_a K_{-2ρ}`. -/
theorem ribbonTwistPBW_rank_zero (q : Fin 0 → kˣ) (l : Fin 0 → ℕ) (e f : Fin 0 → H)
    (K : Fin 0 → Hˣ) (R₀ : H ⊗[k] H) (κ : Hˣ) :
    ribbonTwistPBW q l e f K R₀ κ = LinearMap.mul' k H R₀ * ((κ⁻¹ : Hˣ) : H) := by
  simp [ribbonTwistPBW]

/-- On a pure tensor `R = a ⊗ b`, in any (noncommutative) `H`, `ν = a κ⁻¹ b`: `κ⁻¹` sits between
the two legs. -/
theorem ribbonTwistOfRMatrix_tmul (a b : H) (κ : Hˣ) :
    ribbonTwistOfRMatrix (k := k) (a ⊗ₜ[k] b) κ = a * ((κ⁻¹ : Hˣ) : H) * b := by
  simp [ribbonTwistOfRMatrix]

/-- The trivial R-matrix `R = 1 ⊗ 1` gives `ν = κ⁻¹`. -/
theorem ribbonTwistOfRMatrix_one (κ : Hˣ) :
    ribbonTwistOfRMatrix (k := k) (1 : H ⊗[k] H) κ = ((κ⁻¹ : Hˣ) : H) := by
  rw [Algebra.TensorProduct.one_def, ribbonTwistOfRMatrix_tmul, one_mul, mul_one]

variable {G : Type*} [Group G] [Fintype G] {N : ℕ}

/-- In rank zero (no positive roots) `δ₊ = Σ_{h ∈ G} K_h`. -/
theorem borelLeftIntegral_rank_zero (K : G →* Hˣ) (l : Fin 0 → ℕ) (e : Fin 0 → H) :
    borelLeftIntegral K l e = ∑ h, (K h : H) := by
  simp [borelLeftIntegral]

/-- In rank zero (no positive roots) `ω₋ = Σ_{h ∈ G} K_h`. -/
theorem borelRightIntegral_rank_zero (K : G →* Hˣ) (l : Fin 0 → ℕ) (f : Fin 0 → H) :
    borelRightIntegral K l f = ∑ h, (K h : H) := by
  simp [borelRightIntegral]

/-- The shadow of `x δ₊ = ε(x) δ₊` at `x = E` (`ε(E) = 0`): for trivial `G` and one root with
`E^l = 0`, `E δ₊ = E · E^{l-1} = 0`. -/
theorem borelLeftIntegral_e_mul (l : Fin 1 → ℕ) (e : Fin 1 → H) (hl : 1 ≤ l 0)
    (he : e 0 ^ l 0 = 0) : e 0 * borelLeftIntegral (1 : Unit →* Hˣ) l e = 0 := by
  simp only [borelLeftIntegral, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Finset.univ_unique, Finset.sum_singleton, MonoidHom.one_apply, Units.val_one, one_mul]
  rw [← pow_succ', Nat.sub_add_cancel hl, he]

/-- The shadow of `ω₋ y = ε(y) ω₋` at `y = F` (`ε(F) = 0`): for trivial `G` and one root with
`F^l = 0`, `ω₋ F = F^{l-1} · F = 0`. -/
theorem borelRightIntegral_mul_f (l : Fin 1 → ℕ) (f : Fin 1 → H) (hl : 1 ≤ l 0)
    (hf : f 0 ^ l 0 = 0) : borelRightIntegral (1 : Unit →* Hˣ) l f * f 0 = 0 := by
  simp only [borelRightIntegral, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Finset.univ_unique, Finset.sum_singleton, MonoidHom.one_apply, Units.val_one]
  rw [← pow_succ, Nat.sub_add_cancel hl, hf]

/-- For trivial `A` and `2ρ = 0`, `|2G| q^{-(2ρ|2ρ)} = 1 · q⁰ = 1`. -/
theorem renormalizationSquare_trivial {Q : Type*} [AddCommGroup Q] (q : kˣ) (B : Q →+ Q →+ ℤ) :
    renormalizationSquare Unit q B 0 = 1 := by
  simp [renormalizationSquare]

/-- The normalisation of Proposition 4.6.2 (p. 33) in scalar form. The last display of the proof
is `(∫ ⊗ ∫)(R¹²R²¹) = (∏_α (q_α - q_α⁻¹)^{l_α - 1} / (l_α - 1)_{q_α⁻²}!)² · (1/|2G|) · q^{(2ρ|2ρ)}`,
so `(∫' ⊗ ∫')(R¹²R²¹) = 1` says that the square of the prefactor of `∫'` times
`(1/|2G|) · q^{(2ρ|2ρ)}` is `1` (where `|2G| ≠ 0` in `k`). The value certified is the page's, from
that display; the equation with `R` itself is not stated here. -/
theorem renormalizationSquare_mul_normalisation (A : Type*) [CommGroup A] [Fintype A]
    [DecidableEq A] {Q : Type*} [AddCommGroup Q] (q : kˣ) (B : Q →+ Q →+ ℤ) (twoRho : Q)
    (h : ((Finset.univ.image fun g : A => g ^ 2).card : k) ≠ 0) :
    renormalizationSquare A q B twoRho *
      (((Finset.univ.image fun g : A => g ^ 2).card : k)⁻¹ *
        ((q ^ (B twoRho twoRho) : kˣ) : k)) = 1 := by
  rw [renormalizationSquare, mul_mul_mul_comm, mul_inv_cancel₀ h, one_mul, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

/-- In rank zero (no positive roots) `∫' = s · ∫`, `∫` the top coordinate functional. -/
theorem renormalizedIntegral_rank_zero (A : Type*) [CommGroup A] [Fintype A] [DecidableEq A]
    {Q : Type*} [AddCommGroup Q] (q : kˣ) (B : Q →+ Q →+ ℤ) (twoRho : Q) (s : k)
    (hs : s ^ 2 = renormalizationSquare A q B twoRho) (qα : Fin 0 → kˣ) (l : Fin 0 → ℕ)
    {ι : Type*} (b : Module.Basis ι k H) (top : ι) :
    renormalizedIntegral A q B twoRho s hs qα l b top = s • b.coord top := by
  simp [renormalizedIntegral]

/-- `δ₊` absorbs group-likes on the left: `K_g δ₊ = δ₊ = ε(K_g) δ₊`. -/
theorem borelLeftIntegral_group_mul (K : G →* Hˣ) (l : Fin N → ℕ) (e : Fin N → H) (g : G) :
    (K g : H) * borelLeftIntegral K l e = borelLeftIntegral K l e := by
  rw [borelLeftIntegral, ← mul_assoc, Finset.mul_sum]
  congr 1
  simpa [map_mul, Units.val_mul] using Equiv.sum_comp (Equiv.mulLeft g) fun h => (K h : H)

/-- `ω₋` absorbs group-likes on the right: `ω₋ K_g = ω₋ = ε(K_g) ω₋`. -/
theorem borelRightIntegral_mul_group (K : G →* Hˣ) (l : Fin N → ℕ) (f : Fin N → H) (g : G) :
    borelRightIntegral K l f * (K g : H) = borelRightIntegral K l f := by
  rw [borelRightIntegral, mul_assoc, Finset.sum_mul]
  congr 1
  simpa [map_mul, Units.val_mul] using Equiv.sum_comp (Equiv.mulRight g) fun h => (K h : H)

/-- `∫'` vanishes on every PBW basis vector other than the top monomial. -/
theorem renormalizedIntegral_basis_ne (A : Type*) [CommGroup A] [Fintype A] [DecidableEq A]
    {Q : Type*} [AddCommGroup Q] (q : kˣ) (B : Q →+ Q →+ ℤ) (twoRho : Q) (s : k)
    (hs : s ^ 2 = renormalizationSquare A q B twoRho) (qα : Fin N → kˣ) (l : Fin N → ℕ)
    {ι : Type*} (b : Module.Basis ι k H) {i top : ι} (h : i ≠ top) :
    renormalizedIntegral A q B twoRho s hs qα l b top (b i) = 0 := by
  simp [renormalizedIntegral, h]

end General

/-- `ν = a κ⁻¹ b` for `R = a ⊗ b`: with `a = 2`, `b = 3`, `κ = 2` in `ℚ`, `ν = 3`. -/
theorem ribbonTwistOfRMatrix_rat : ribbonTwistOfRMatrix ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) two = 3 := by
  simp [ribbonTwistOfRMatrix, two]

/-- `u_q(sl₂)`-shaped data in `ℚ`, `q = 2`, `l = 3`, `E = 2`, `F = 3`, `K = κ = 1`, `R̊ = 1 ⊗ 1`:
`ν = 1 + (3/2)·6 + ((3/2)²/(1 + 1/4))·36 = 374/5`. -/
theorem ribbonTwistPBW_rat :
    ribbonTwistPBW (k := ℚ) (N := 1) (fun _ => two) (fun _ => 3) (fun _ => (2 : ℚ))
      (fun _ => 3) (fun _ => 1) (1 ⊗ₜ 1) 1 = 374 / 5 := by
  rw [ribbonTwistPBW, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  simp [Fin.sum_univ_three, qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ, two]
  norm_num

/-- With `E = e₀₁`, `F = e₁₀` in `2 × 2` matrices, `l = 2`: `ν = 1 + (3/2) E F`, so `ν₁₁ = 1`. -/
theorem ribbonTwistPBW_matrix :
    (ribbonTwistPBW (k := ℚ) (N := 1) (fun _ => two) (fun _ => 2)
      (fun _ => single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) (fun _ => single 1 0 1) (fun _ => 1)
      (1 ⊗ₜ 1) 1) 1 1 = 1 := by
  rw [ribbonTwistPBW, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp [Fin.sum_univ_two, single_mul_single_same, qFactorial, two]

/-- `G = ℤ/2` with trivial `K`, `l = 2`, `E = 2`, `F = 3` in `ℚ`: `δ = |G|·2·2·3 = 24`. -/
theorem twoSidedIntegral_rat :
    twoSidedIntegral (k := ℚ) (1 : Multiplicative (ZMod 2) →* ℚˣ) (N := 1) (fun _ => 2)
      (fun _ => (2 : ℚ)) (fun _ => 3) = 24 := by
  simp [twoSidedIntegral]
  norm_num

/-- With `E = e₀₁`, `F = e₁₀`, `l = 2`, `G` trivial: `δ = E F = e₀₀`, so `δ₁₁ = 0`. -/
theorem twoSidedIntegral_matrix :
    (twoSidedIntegral (k := ℚ) (1 : Unit →* (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (N := 1) (fun _ => 2)
      (fun _ => single 0 1 1) (fun _ => single 1 0 1)) 1 1 = 0 := by
  simp [twoSidedIntegral, single_mul_single_same]

/-- For `G = ℤ/8` (`|2G| = 4`), `q = 2`, `(2ρ|2ρ) = 4`: the square of the prefactor
`√|2G| q^{-2(ρ|ρ)} = 2 · 2⁻²` is `|2G| q^{-(2ρ|2ρ)} = 4 · 2⁻⁴ = 1/4`. The value certified is the
page's, from the display of `∫'` in Proposition 4.6.2 (p. 33), the radical over `|2G|` alone (with
the radical read over both factors the value would be `4 · 2⁻² = 1`). -/
theorem renormalizationSquare_eq :
    renormalizationSquare (Multiplicative (ZMod 8)) two (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) 2 =
      1 / 4 := by
  have h : (Finset.univ.image fun g : Multiplicative (ZMod 8) => g ^ 2).card = 4 := by decide
  simp [renormalizationSquare, h, two]
  norm_num

/-- For `A = ℤ/2` every square is `1`, so `|2G| = 1` (not `|G| = 2`); with `2ρ = 0` the value
is `1`. -/
theorem renormalizationSquare_zmod_two :
    renormalizationSquare (Multiplicative (ZMod 2)) two (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) 0 = 1 := by
  have h : (Finset.univ.image fun g : Multiplicative (ZMod 2) => g ^ 2).card = 1 := by decide
  simp [renormalizationSquare, h]

/-- `l = 2`, `q_α = 2`, and `s = 1/2`, the prefactor `√|2G| q^{-2(ρ|ρ)} = 2 · 2⁻²` displayed in
Proposition 4.6.2 (p. 33) at `G = ℤ/8`, `q = 2`, `(2ρ|2ρ) = 4`:
`∫'(top) = (1/2) · (1)! / (2 - 1/2) = 1/3`, the page's value from that display. -/
theorem renormalizedIntegral_top_two :
    renormalizedIntegral (Multiplicative (ZMod 8)) two (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) 2 (1 / 2)
      (by rw [renormalizationSquare_eq]; norm_num) (N := 1) (fun _ => two) (fun _ => 2)
      (Module.Basis.singleton Unit ℚ) () 1 = 1 / 3 := by
  simp [renormalizedIntegral, qFactorial, qInt, two]
  norm_num

/-- `l = 3`, `q_α = 2`, and `s = 1/2`, the prefactor `√|2G| q^{-2(ρ|ρ)} = 2 · 2⁻²` displayed in
Proposition 4.6.2 (p. 33) at `G = ℤ/8`, `q = 2`, `(2ρ|2ρ) = 4`:
`∫'(top) = (1/2) · (2)_{1/4}! / (3/2)² = (1/2) · (5/4)/(9/4) = 5/18`, the page's value from that
display. -/
theorem renormalizedIntegral_top_three :
    renormalizedIntegral (Multiplicative (ZMod 8)) two (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) 2 (1 / 2)
      (by rw [renormalizationSquare_eq]; norm_num) (N := 1) (fun _ => two) (fun _ => 3)
      (Module.Basis.singleton Unit ℚ) () 1 = 5 / 18 := by
  simp [renormalizedIntegral, qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ, two]
  norm_num

/-- `G = ℤ/2` with trivial `K`, `l = 3`, `E = 2` in `ℚ`: `δ₊ = (1 + 1) · 2² = 8`, pinning the
value away from the fallback `0` (and from the `|G| = 1` value `4`).
Catalogue: qt-con-two-sided-integral-of-u-q-g-via-the-drinfeld-double. -/
theorem borelLeftIntegral_rat :
    borelLeftIntegral (1 : Multiplicative (ZMod 2) →* ℚˣ) (N := 1) (fun _ => 3)
      (fun _ => (2 : ℚ)) = 8 := by
  simp [borelLeftIntegral]
  norm_num

/-- `G = ℤ/2` with trivial `K`, `l = 3`, `F = 3` in `ℚ`: `ω₋ = 3² · (1 + 1) = 18`, pinning the
value away from the fallback `0` (and from the `|G| = 1` value `9`).
Catalogue: qt-con-two-sided-integral-of-u-q-g-via-the-drinfeld-double. -/
theorem borelRightIntegral_rat :
    borelRightIntegral (1 : Multiplicative (ZMod 2) →* ℚˣ) (N := 1) (fun _ => 3)
      (fun _ => (3 : ℚ)) = 18 := by
  simp [borelRightIntegral]
  norm_num

end QuantumGroup
