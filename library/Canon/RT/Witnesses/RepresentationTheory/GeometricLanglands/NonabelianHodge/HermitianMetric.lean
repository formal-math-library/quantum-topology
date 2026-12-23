import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.HermitianMetric
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.LinearCombination

open MvPolynomial Sum ComplexOrder

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.HermitianMetric

/-- `ℂ[x, y]` (`x = X 0`, `y = X 1`), polynomial functions on `ℂ = ℝ²`. -/
abbrev PolyFun := MvPolynomial (Fin 2) ℂ

/-- Complex conjugation of polynomial functions (`x`, `y` real, coefficients conjugated). -/
instance : StarRing PolyFun where
  star := map (starRingEnd ℂ)
  star_involutive f := by
    change map _ (map _ f) = f
    rw [MvPolynomial.map_map]
    convert map_id f
    exact RingHom.ext fun z => by simp
  star_mul f g := by
    change map _ (f * g) = map _ g * map _ f
    rw [map_mul, mul_comm]
  star_add f g := map_add _ f g

theorem star_eq (f : PolyFun) : star f = map (starRingEnd ℂ) f := rfl

theorem star_smul' (c : ℂ) (f : PolyFun) : star (c • f) = (starRingEnd ℂ c) • star f := by
  simp [star_eq, smul_eq_C_mul]

theorem star_pderiv (i : Fin 2) (f : PolyFun) : star (pderiv i f) = pderiv i (star f) := by
  simp [star_eq, pderiv_map]

/-- Evaluation at a real point commutes with conjugation. -/
theorem eval_star (r : Fin 2 → ℝ) (f : PolyFun) :
    eval (fun i => (r i : ℂ)) (star f) = starRingEnd ℂ (eval (fun i => (r i : ℂ)) f) := by
  rw [star_eq]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The cone of sums of Hermitian squares `Σ s̄ s`. -/
def hsq : AddSubmonoid PolyFun := AddSubmonoid.closure (Set.range fun s => star s * s)

theorem eval_nonneg_of_mem_hsq (r : Fin 2 → ℝ) {p : PolyFun} (hp : p ∈ hsq) :
    0 ≤ eval (fun i => (r i : ℂ)) p := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [eval_mul, eval_star]
    exact star_mul_self_nonneg _
  | zero => simp
  | add x y _ _ hx hy => rw [eval_add]; exact add_nonneg hx hy

/-- A polynomial function vanishing at every real point (already on `ℕ²`) is zero. -/
theorem eq_zero_of_eval_real (p : PolyFun) (h : ∀ r : Fin 2 → ℝ, eval (fun i => (r i : ℂ)) p = 0) :
    p = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset p
    (fun i => (Finset.range (p.degreeOf i + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  · intro x hx
    simp only [Finset.mem_image] at hx
    choose n _ hn using hx
    have hx' : x = fun i => ((n i : ℝ) : ℂ) := funext fun i => by simp [hn]
    rw [hx']
    exact h _

theorem eq_zero_of_mem_hsq {p : PolyFun} (hp : p ∈ hsq) (hn : -p ∈ hsq) : p = 0 :=
  eq_zero_of_eval_real p fun r => le_antisymm
    (neg_nonneg.mp (by simpa using eval_nonneg_of_mem_hsq r hn)) (eval_nonneg_of_mem_hsq r hp)

/-- `f ≤ g` iff `g - f` is a sum of Hermitian squares. -/
instance : PartialOrder PolyFun where
  le f g := g - f ∈ hsq
  le_refl f := by
    rw [sub_self]
    exact zero_mem _
  le_trans f g h hfg hgh := by
    rw [← sub_add_sub_cancel h g f]
    exact add_mem hgh hfg
  le_antisymm f g hfg hgf := by
    have := eq_zero_of_mem_hsq (p := g - f) hfg (by rw [neg_sub]; exact hgf)
    exact (sub_eq_zero.mp this).symm

instance : StarOrderedRing PolyFun where
  le_iff x y := by
    refine ⟨fun h => ⟨y - x, h, by abel⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    change x + p - x ∈ hsq
    rw [add_sub_cancel_left]
    exact hp

/-- `∂/∂z = (∂/∂x - i ∂/∂y)/2`. -/
def dz : Derivation ℂ PolyFun PolyFun := (2⁻¹ : ℂ) • (pderiv 0 - Complex.I • pderiv 1)

/-- `∂/∂z̄ = (∂/∂x + i ∂/∂y)/2`. -/
def dzbar : Derivation ℂ PolyFun PolyFun := (2⁻¹ : ℂ) • (pderiv 0 + Complex.I • pderiv 1)

/-- The coordinate `z = x + iy`. -/
def zPoly : PolyFun := X 0 + Complex.I • X 1

theorem dzbar_zPoly : dzbar zPoly = 0 := by
  simp [dzbar, zPoly, pderiv_X, smul_smul, mul_assoc, Complex.I_mul_I]

theorem star_dz (f : PolyFun) : star (dz f) = dzbar (star f) := by
  simp [dz, dzbar, star_sub, star_smul', star_pderiv, map_ofNat]

theorem star_dzbar (f : PolyFun) : star (dzbar f) = dz (star f) := by
  simp [dz, dzbar, star_smul', star_pderiv, sub_eq_add_neg, map_ofNat]

theorem lie_dz_dzbar : ⁅dz, dzbar⁆ = 0 := by
  refine derivation_ext fun i => ?_
  rw [Derivation.commutator_apply]
  fin_cases i <;> simp [dz, dzbar, pderiv_X]

/-- `∂/∂z` at `inl`, `∂/∂z̄` at `inr`. -/
def coordFun : Fin 1 ⊕ Fin 1 → Derivation ℂ PolyFun PolyFun :=
  Sum.elim (fun _ => dz) (fun _ => dzbar)

instance : StarModule ℂ PolyFun := ⟨fun c f => star_smul' c f⟩

theorem dz_coord_eq_one : dz zPoly = 1 := by
  have hd : dz zPoly = (2⁻¹ : ℂ) •
      (pderiv (0 : Fin 2) zPoly - Complex.I • pderiv (1 : Fin 2) zPoly) := by
    simp [dz]
  have h0 : pderiv (0 : Fin 2) zPoly = 1 := by simp [zPoly, pderiv_X]
  have h1 : pderiv (1 : Fin 2) zPoly = Complex.I • (1 : PolyFun) := by simp [zPoly, pderiv_X]
  rw [hd, h0, h1, smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add,
    ← two_smul ℂ (1 : PolyFun), smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

theorem star_coord_eq : star zPoly = X 0 - Complex.I • X 1 := by
  first
  | (simp [zPoly, star_eq, smul_eq_C_mul, sub_eq_add_neg]; done)
  | rw [zPoly, star_add, star_smul', Complex.conj_I, neg_smul, ← sub_eq_add_neg, star_eq, star_eq,
      MvPolynomial.map_X, MvPolynomial.map_X]

/-- A derivation that is zero on `z` and `z̄` is zero. -/
theorem derivation_eq_zero_of_coord (D : Derivation ℂ PolyFun PolyFun) (h : D zPoly = 0)
    (h' : D (star zPoly) = 0) : D = 0 := by
  rw [star_coord_eq] at h'
  have h0 : D (X 0) + Complex.I • D (X 1) = 0 := by simpa [zPoly] using h
  have h1 : D (X 0) - Complex.I • D (X 1) = 0 := by simpa using h'
  have e : D (X 0) = Complex.I • D (X 1) := sub_eq_zero.mp h1
  rw [e, ← two_smul ℂ] at h0
  have hb : Complex.I • D (X 1) = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero
  have hy : D (X 1) = 0 := (smul_eq_zero.mp hb).resolve_left Complex.I_ne_zero
  have hx : D (X 0) = 0 := e.trans hb
  exact derivation_ext (Fin.forall_fin_two.mpr ⟨by simpa using hx, by simpa using hy⟩)

/-- A point of the plane is determined by its coordinate `z`. -/
theorem starAlgHom_ext_of_coord (φ ψ : StarAlgHom ℂ PolyFun ℂ) (h : φ zPoly = ψ zPoly) :
    φ = ψ := by
  have hs : φ (star zPoly) = ψ (star zPoly) :=
    (map_star φ zPoly).trans ((congrArg star h).trans (map_star ψ zPoly).symm)
  rw [star_coord_eq] at hs
  have e1 : φ (X 0) + Complex.I * φ (X 1) = ψ (X 0) + Complex.I * ψ (X 1) := by
    simpa [zPoly] using h
  have e2 : φ (X 0) - Complex.I * φ (X 1) = ψ (X 0) - Complex.I * ψ (X 1) := by
    simpa using hs
  have hx : φ (X 0) = ψ (X 0) := by linear_combination (e1 + e2) / 2
  have hy : φ (X 1) = ψ (X 1) := by
    linear_combination (-Complex.I / 2) * (e1 - e2) + (φ (X 1) - ψ (X 1)) * Complex.I_mul_I
  have e : φ.toAlgHom = ψ.toAlgHom :=
    MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  exact StarAlgHom.ext fun p => DFunLike.congr_fun e p

/-- The holomorphic coordinate `z = x + iy` on `U = ℂ`: the fields `∂/∂z`, `∂/∂z̄` acting on the
polynomial functions `ℂ[x, y]` (Simpson §1, p. 13: coordinates on a chart of `X`). -/
def plane : HolomorphicCoordinates (Fin 1) PolyFun where
  toFun := coordFun
  coord _ := zPoly
  apply_coord_self _ := dz_coord_eq_one
  apply_coord_of_ne i j h := absurd (Subsingleton.elim i j) h
  antiholo_coord _ _ := dzbar_zPoly
  eq_zero_of_coord D h h' := derivation_eq_zero_of_coord D (h 0) (h' 0)
  ext_of_coord φ ψ h := starAlgHom_ext_of_coord φ ψ (h 0)
  star_apply a f := by
    rcases a with i | i
    · exact (star_dz f).symm
    · exact (star_dzbar f).symm
  commute a b := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [coordFun, lie_dz_dzbar]
    rw [← lie_skew, lie_dz_dzbar, neg_zero]

/-- The connection `d + z dz` on the trivial line `M = A` over `ℂ`: `D_{∂z} = ∂/∂z + z`,
`D_{∂z̄} = ∂/∂z̄` (Simpson §1, p. 13: a connection in coordinates). -/
def zConn : CoordinateOperator PolyFun plane.toFun where
  toFun a := (plane.toFun a).toLinearMap +
    LinearMap.mulLeft ℂ (Sum.elim (fun _ => zPoly) (fun _ => 0) a)
  leibniz a f m := by
    simp only [LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply,
      smul_eq_mul, Derivation.leibniz]
    ring

/-- `D'' = ∂̄ + z dz`, `θ = z` along `∂/∂z`, `∂̄` along `∂/∂z̄`. -/
def higgsOp : CoordinateOperator PolyFun plane.antiholo where
  toFun := Sum.elim (fun _ => LinearMap.mulLeft ℂ zPoly) (fun _ => dzbar.toLinearMap)
  leibniz a f m := by
    rcases a with i | i <;>
      simp [HolomorphicCoordinates.antiholo, plane, coordFun, Derivation.leibniz, smul_eq_mul] <;>
      ring

/-- The Higgs line bundle `(O, θ = z dz)` on `U = ℂ`, `D'' = ∂̄ + z dz`; `(D'')² = 0` since `z` is
holomorphic (Simpson §2, before Lemma 2.5: a Higgs bundle `(E, D'' = ∂̄ + θ)`). -/
def zHiggs : CoordinateHiggsBundle PolyFun plane where
  toCoordinateOperator := higgsOp
  isIntegrable a b := by
    have h : ∀ m, zPoly * dzbar m - dzbar (zPoly * m) = 0 := fun m => by
      rw [Derivation.leibniz, dzbar_zPoly, smul_zero, add_zero, smul_eq_mul, sub_self]
    rcases a with i | i <;> rcases b with j | j <;> obtain rfl := Subsingleton.elim i j <;>
      simp only [CoordinateOperator.curvature]
    · rw [Ring.lie_def, sub_self]
    · refine LinearMap.ext fun m => ?_
      simpa [higgsOp, Ring.lie_def] using h m
    · refine LinearMap.ext fun m => ?_
      simpa [higgsOp, Ring.lie_def, sub_eq_zero, eq_comm] using h m
    · rw [Ring.lie_def, sub_self]

/-- The flat Hermitian metric `(e, f) = e f̄` on the trivial line `M = A` over `ℂ` (Simpson §1,
p. 13: a metric `K : V ≅ V̄*`). -/
def flatK : Module.HermitianMetric PolyFun PolyFun where
  toFun := LinearMap.mk₂'ₛₗ (RingHom.id PolyFun) (starRingEnd PolyFun)
    (fun e f => e * star f) (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ => by simp [star_add, mul_add])
    (fun _ _ _ => by simp [smul_eq_mul, star_mul', starRingEnd_apply]; ring)
  star_apply e f := by simp [star_mul', mul_comm]
  nonneg e := by
    change e * star e - 0 ∈ hsq
    rw [sub_zero]
    exact AddSubmonoid.subset_closure ⟨star e, by simp⟩
  bijective_flip := by
    refine ⟨fun f f' h => ?_, fun φ => ⟨star (φ 1), LinearMap.ext_ring ?_⟩⟩
    · have h1 := LinearMap.congr_fun h 1
      simp only [LinearMap.flip_apply, LinearMap.mk₂'ₛₗ_apply, one_mul] at h1
      exact star_injective h1
    · simp

end RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.HermitianMetric
