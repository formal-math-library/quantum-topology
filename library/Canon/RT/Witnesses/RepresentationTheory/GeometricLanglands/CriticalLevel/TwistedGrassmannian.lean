import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedGrassmannian
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedGrassmannian.Sanity

noncomputable section

open MulOpposite HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedGrassmannian

/-- `(fg)(T) = f(T) g(T)` in `𝔾_m(S)`. -/
theorem gm_ofConv_mul {S : Type} [CommRing S] {_ : Algebra ℚ S}
    (f g : Points ℚ (LaurentPolynomial ℚ) S) :
    (f * g).val.ofConv (LaurentPolynomial.T 1) =
      f.val.ofConv (LaurentPolynomial.T 1) * g.val.ofConv (LaurentPolynomial.T 1) := by
  simp only [Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

/-- `1(T) = 1` in `𝔾_m(S)`. -/
theorem gm_ofConv_one {S : Type} [CommRing S] {_ : Algebra ℚ S} :
    (1 : Points ℚ (LaurentPolynomial ℚ) S).val.ofConv (LaurentPolynomial.T 1) = 1 := by
  simp only [Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

/-- The value `g(T) ∈ Sˣ` of a point `g ∈ 𝔾_m(S)`, a group homomorphism `𝔾_m(S) → Sˣ`. -/
def gmEv {S : Type} [CommRing S] {_ : Algebra ℚ S} : Points ℚ (LaurentPolynomial ℚ) S →* Sˣ where
  toFun g :=
    ⟨g.val.ofConv (LaurentPolynomial.T 1), (g⁻¹).val.ofConv (LaurentPolynomial.T 1),
      by rw [← gm_ofConv_mul, mul_inv_cancel, gm_ofConv_one],
      by rw [← gm_ofConv_mul, inv_mul_cancel, gm_ofConv_one]⟩
  map_one' := Units.ext gm_ofConv_one
  map_mul' f g := Units.ext (gm_ofConv_mul f g)

/-- The Euler derivation `θ = t d/dt` of `ℚ((t))`: `θ (∑ aₙ tⁿ) = ∑ n aₙ tⁿ`. -/
def theta (f : LaurentSeries ℚ) : LaurentSeries ℚ where
  coeff n := (n : ℚ) * f.coeff n
  isPWO_support' := f.isPWO_support.mono (Function.support_mul_subset_right _ _)

theorem theta_coeff (f : LaurentSeries ℚ) (n : ℤ) : (theta f).coeff n = n * f.coeff n := rfl

theorem theta_one : theta 1 = 0 := by
  ext n
  rw [theta_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h, Int.cast_zero, zero_mul]
  · rw [mul_zero]

/-- The Leibniz rule `θ(fg) = θf g + f θg`. -/
theorem theta_mul (f g : LaurentSeries ℚ) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  have hf : (theta f).support ⊆ f.support := Function.support_mul_subset_right _ _
  have hg : (theta g).support ⊆ g.support := Function.support_mul_subset_right _ _
  rw [theta_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' f.isPWO_support hf,
    HahnSeries.coeff_mul_right' g.isPWO_support hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨-, -, hij⟩ := Finset.mem_antidiagonal.mp hij
  rw [theta_coeff, theta_coeff, ← hij, Int.cast_add]
  ring

/-- The logarithmic derivative `θu/u` of a unit of `ℚ((t))`. -/
def dlog (u : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ := theta u * ↑u⁻¹

theorem dlog_one : dlog 1 = 0 := by
  rw [dlog, Units.val_one, theta_one, zero_mul]

theorem dlog_mul (u v : (LaurentSeries ℚ)ˣ) : dlog (u * v) = dlog u + dlog v := by
  have hu : (u : LaurentSeries ℚ) * ↑u⁻¹ = 1 := u.mul_inv
  have hv : (v : LaurentSeries ℚ) * ↑v⁻¹ = 1 := v.mul_inv
  rw [dlog, dlog, dlog, Units.val_mul, theta_mul, mul_inv_rev, Units.val_mul]
  linear_combination (theta u * ↑u⁻¹) * hv + (theta v * ↑v⁻¹) * hu

/-- The gauge action of `𝔾_m(ℚ((t)))` on the connection forms `B dt/t` of the trivial
`𝔾_m`-bundle over `D_x^×`: `g · (d + B dt/t) = g (d + B dt/t) g⁻¹ = d + (B - θg/g) dt/t`. -/
instance gmGauge : MulAction (LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) (LaurentSeries ℚ) where
  smul g B := B - dlog (gmEv g)
  one_smul B := show B - dlog (gmEv 1) = B by rw [map_one, dlog_one, sub_zero]
  mul_smul g h B := show B - dlog (gmEv (g * h)) = B - dlog (gmEv h) - dlog (gmEv g) by
    rw [map_mul, dlog_mul]; abel

theorem gmGauge_smul (g : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) (B : LaurentSeries ℚ) :
    g • B = B - dlog (gmEv g) := rfl

/-- A product `x y` with `x ∈ t ℚ[[t]]` and `y ∈ ℚ[[t]]` lies in `t ℚ[[t]]`. -/
theorem coeff_mul_eq_zero {x y : LaurentSeries ℚ} (hx : ∀ n ≤ 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) (n : ℤ) (hn : n ≤ 0) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨hi, hj, hij⟩ := Finset.mem_antidiagonal.mp hij
  have hi' : 0 < ij.1 := lt_of_not_ge fun h => hi (hx _ h)
  have hj' : 0 ≤ ij.2 := le_of_not_gt fun h => hj (hy _ h)
  omega

/-- `θ` maps `ℚ[[t]]` into `t ℚ[[t]]`. -/
theorem theta_coe_coeff (p : PowerSeries ℚ) (n : ℤ) (hn : n ≤ 0) :
    (theta (p : LaurentSeries ℚ)).coeff n = 0 := by
  rw [theta_coeff, PowerSeries.coeff_coe]
  rcases hn.lt_or_eq with h | rfl
  · rw [if_pos h, mul_zero]
  · rw [Int.cast_zero, zero_mul]

/-- The gauge data of the trivial `𝔾_m`-bundle over `D_x^×`, `x` a `ℚ`-point: connection forms
`d + B dt/t`, `B ∈ ℚ((t))`, with the gauge action `B ↦ B - θg/g` of `𝔾_m(ℚ((t)))`; the regular
forms are `B ∈ t ℚ[[t]]` (`d + A dt`, `A ∈ ℚ[[t]]`); for the torus `𝔾_m` (`p₋₁ = 0`, `𝔟 = 𝔤`)
every form is of standard oper form.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def gmGaugeData : GaugeData ℚ (LaurentPolynomial ℚ) ℚ where
  Conn := LaurentSeries ℚ
  regular := {B | ∀ n ≤ 0, B.coeff n = 0}
  arc_smul_mem_regular g B hB n hn := by
    change (B - dlog (gmEv (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ g))).coeff n = 0
    rw [HahnSeries.coeff_sub, hB n hn, zero_sub, neg_eq_zero]
    change (theta ((gmEv g : PowerSeries ℚ) : LaurentSeries ℚ) *
      ((↑(gmEv g)⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)).coeff n = 0
    refine coeff_mul_eq_zero (theta_coe_coeff _) (fun m hm => ?_) n hn
    rw [PowerSeries.coeff_coe, if_pos hm]
  operForm := Set.univ

/-- The trivial `𝔾_m`-bundle on the formal disc `D_x = Spec ℚ[[t]]`: frames `𝔾_m(ℚ[[t]])`, acted
on by right multiplication. For the torus `𝔾_m` (`ρ = 0`) this is the oper bundle `P^Op`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
abbrev gmTrivialTorsor : DiscTorsor ℚ (LaurentPolynomial ℚ) ℚ := trivialDiscTorsor

/-- The residue `λ = 1/2` of the connection `d + λ dt/t`. -/
def gmResidue : LaurentSeries ℚ := HahnSeries.single 0 (1 / 2 : ℚ)

/-- The regular-singular connection `d + (1/2) dt/t` on the trivial `𝔾_m`-bundle over `D_x^×`,
of standard oper form (for the torus every frame is a `B`-frame): its form in the frame `φ` is
`φ⁻¹ · (1/2) = 1/2 + θφ/φ`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def gmOper : OperConnection gmTrivialTorsor gmGaugeData Set.univ where
  form φ := (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ φ)⁻¹ • gmResidue
  form_smul φ g := by
    change (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ (φ * g))⁻¹ • gmResidue =
      (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ g)⁻¹ •
        (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ φ)⁻¹ • gmResidue
    rw [map_mul, mul_inv_rev, mul_smul]
  form_mem_operForm _ _ := Set.mem_univ _

/-- In the frame `1` the form of `gmOper` is `1/2`, which is not regular: the connection
`d + (1/2) dt/t` has a genuine pole. -/
theorem gmOper_form_one_not_regular :
    gmOper.form (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) ∉ gmGaugeData.regular := by
  intro h
  have h0 : (gmOper.form (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ)).coeff 0 = 0 := h 0 le_rfl
  change ((ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ 1)⁻¹ • gmResidue).coeff 0 = 0 at h0
  rw [map_one, inv_one, one_smul, gmResidue, HahnSeries.coeff_single_same] at h0
  norm_num at h0

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedGrassmannian
