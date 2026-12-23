import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineFlag

/-- The twisted product `K × A` with cocycle `(f, g) ↦ χ(f)^{ν(g)}`. -/
@[ext]
structure TwistedProd {K A : Type*} [CommGroup K] [Group A] (χ : A →* K)
    (ν : A →* Multiplicative ℤ) where
  /-- The central coordinate. -/
  fst : K
  /-- The coordinate in `A`. -/
  snd : A

namespace TwistedProd

variable {K A : Type*} [CommGroup K] [Group A] (χ : A →* K) (ν : A →* Multiplicative ℤ)

instance : Mul (TwistedProd χ ν) :=
  ⟨fun x y => ⟨x.fst * y.fst * χ x.snd ^ (ν y.snd).toAdd, x.snd * y.snd⟩⟩

instance : One (TwistedProd χ ν) := ⟨⟨1, 1⟩⟩

instance : Inv (TwistedProd χ ν) := ⟨fun x => ⟨x.fst⁻¹ * χ x.snd ^ (ν x.snd).toAdd, x.snd⁻¹⟩⟩

theorem mul_def (x y : TwistedProd χ ν) :
    x * y = ⟨x.fst * y.fst * χ x.snd ^ (ν y.snd).toAdd, x.snd * y.snd⟩ := rfl

theorem one_def : (1 : TwistedProd χ ν) = ⟨1, 1⟩ := rfl

theorem inv_def (x : TwistedProd χ ν) :
    x⁻¹ = ⟨x.fst⁻¹ * χ x.snd ^ (ν x.snd).toAdd, x.snd⁻¹⟩ := rfl

instance : Group (TwistedProd χ ν) where
  mul_assoc x y z := by
    ext
    · simp only [mul_def, map_mul, toAdd_mul, zpow_add, mul_zpow, mul_assoc, mul_comm,
        mul_left_comm]
    · simp only [mul_def, mul_assoc]
  one_mul x := by ext <;> simp [mul_def, one_def]
  mul_one x := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by ext <;> simp [mul_def, inv_def, one_def]

end TwistedProd

/-- Evaluation at the coordinate `T`: the isomorphism `𝔾_m(R) → Rˣ`, `f ↦ f(T)`. -/
def evalT (R : Type*) [CommRing R] [Algebra ℚ R] : Points ℚ (LaurentPolynomial ℚ) R →* Rˣ :=
  Units.map
    { toFun := fun f => f.ofConv (LaurentPolynomial.T 1)
      map_one' := by
        rw [AlgHom.convOne_apply, LaurentPolynomial.T, AddMonoidAlgebra.counit_single]
        simp
      map_mul' := fun f g => by
        rw [AlgHom.convMul_apply, LaurentPolynomial.T, AddMonoidAlgebra.comul_single]
        simp }

/-- The `t`-adic order `ℚ((t))ˣ → ℤ`. -/
def ord : (LaurentSeries ℚ)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : LaurentSeries ℚ).order
  map_one' := by simp [HahnSeries.order_one]
  map_mul' u v := by
    rw [Units.val_mul, HahnSeries.order_mul u.ne_zero v.ne_zero, ofAdd_add]

/-- The leading coefficient `ℚ((t))ˣ → ℚˣ`. -/
def lc : (LaurentSeries ℚ)ˣ →* ℚˣ where
  toFun u := Units.mk0 (u : LaurentSeries ℚ).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr
    u.ne_zero)
  map_one' := Units.ext (by simp [HahnSeries.leadingCoeff_one])
  map_mul' u v := Units.ext (by simp [HahnSeries.leadingCoeff_mul])

/-- The order of a loop of `𝔾_m`, `ord(f(T))`. -/
def loopOrd : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ →* Multiplicative ℤ :=
  ord.comp (evalT (LaurentSeries ℚ))

/-- The leading coefficient of a loop of `𝔾_m`, `lc(f(T))`. -/
def loopLc : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ →* ℚˣ :=
  lc.comp (evalT (LaurentSeries ℚ))

/-- A loop coming from an arc has order `≤ 0` (its constant coefficient is a unit). -/
theorem loopOrd_toLoopGroup_le (g : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    (loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g)).toAdd ≤ 0 := by
  have hc : PowerSeries.constantCoeff ((evalT (PowerSeries ℚ) g : PowerSeries ℚ)) ≠ 0 :=
    ((evalT (PowerSeries ℚ) g).isUnit.map PowerSeries.constantCoeff).ne_zero
  have hx : (evalT (LaurentSeries ℚ) (ArcGroup.toLoopGroup ℚ _ ℚ g) : LaurentSeries ℚ) =
      HahnSeries.ofPowerSeries ℤ ℚ (evalT (PowerSeries ℚ) g) := rfl
  change (evalT (LaurentSeries ℚ) (ArcGroup.toLoopGroup ℚ _ ℚ g) : LaurentSeries ℚ).order ≤ 0
  rw [hx]
  refine HahnSeries.order_le_of_coeff_ne_zero ?_
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (evalT (PowerSeries ℚ) g : PowerSeries ℚ) 0
  simp only [Nat.cast_zero] at this
  rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hc

/-- A loop coming from an arc has order `0`. -/
theorem loopOrd_toLoopGroup (g : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g) = 1 := by
  have h1 := loopOrd_toLoopGroup_le g
  have h2 := loopOrd_toLoopGroup_le g⁻¹
  have h3 : (loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g)).toAdd +
      (loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g⁻¹)).toAdd = 0 := by
    rw [← toAdd_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, toAdd_one]
  exact toAdd_eq_zero.mp (by omega)

/-- The Heisenberg-type central extension `ℚˣ × 𝔾_m(ℚ((t)))`, cocycle `lc(f)^{ord g}`. -/
abbrev TameExt := TwistedProd loopLc loopOrd

/-- The tame central extension `1 → ℚˣ → ℚˣ ×_c ℚ((t))ˣ → ℚ((t))ˣ → 1` of the loop group of
`𝔾_m` at `k = ℚ`, with cocycle `c(f, g) = lc(f)^{ord g}` (commutator pairing the tame symbol),
split over `𝔾_m(ℚ[[t]])` by `g ↦ (1, g)`. It is not split: see `tameExtension_not_comm`.
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered (the Tate extension `G(K)♮`, here for
`G = 𝔾_m`). -/
def tameExtension : LoopGroup.CentralExtension ℚ (LaurentPolynomial ℚ) TameExt where
  proj := { toFun := TwistedProd.snd, map_one' := rfl, map_mul' := fun _ _ => rfl }
  proj_surjective g := ⟨⟨1, g⟩, rfl⟩
  central :=
    { toFun := fun z => ⟨z, 1⟩
      map_one' := rfl
      map_mul' := fun z w => by ext <;> simp [TwistedProd.mul_def] }
  central_injective _ _ h := congrArg TwistedProd.fst h
  range_central := by
    ext ⟨a, f⟩
    simp only [MonoidHom.mem_range, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mem_ker]
    constructor
    · rintro ⟨_, hz⟩
      exact (congrArg TwistedProd.snd hz).symm
    · intro hf
      exact ⟨a, by subst hf; rfl⟩
  central_mem_center z := Subgroup.mem_center_iff.mpr fun g => by
    ext <;> simp [TwistedProd.mul_def, mul_comm]
  splitting :=
    { toFun := fun g => ⟨1, ArcGroup.toLoopGroup ℚ _ ℚ g⟩
      map_one' := by ext <;> simp [TwistedProd.one_def]
      map_mul' := fun g h => by
        ext <;> simp [TwistedProd.mul_def, loopOrd_toLoopGroup] }
  proj_comp_splitting := MonoidHom.ext fun _ => rfl

/-- The point of `𝔾_m(R)` given by a unit `u` (`T ↦ u`). -/
def gmPoint {R : Type*} [CommRing R] [Algebra ℚ R] (u : Rˣ) : Points ℚ (LaurentPolynomial ℚ) R :=
  Points.ofAlgHom ℚ _ (AddMonoidAlgebra.lift ℚ R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u)))

theorem evalT_gmPoint {R : Type*} [CommRing R] [Algebra ℚ R] (u : Rˣ) :
    evalT R (gmPoint u) = u := by
  ext
  change AddMonoidAlgebra.lift ℚ R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u))
    (LaurentPolynomial.T 1) = u
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

/-- The uniformiser `t ∈ ℚ((t))ˣ`. -/
def tUnit : (LaurentSeries ℚ)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

/-- The constant `2 ∈ ℚ((t))ˣ`. -/
def twoUnit : (LaurentSeries ℚ)ˣ where
  val := HahnSeries.single 0 2
  inv := HahnSeries.single 0 2⁻¹
  val_inv := by rw [HahnSeries.single_mul_single]; norm_num
  inv_val := by rw [HahnSeries.single_mul_single]; norm_num

/-- Non-degeneracy: the lifts of `t` and of the constant loop `2` do not commute in the tame
extension (their commutator is the tame symbol `2^{±1}`), so it is not the split extension. -/
theorem tameExtension_not_comm :
    (⟨1, gmPoint tUnit⟩ : TameExt) * ⟨1, gmPoint twoUnit⟩ ≠
      (⟨1, gmPoint twoUnit⟩ : TameExt) * ⟨1, gmPoint tUnit⟩ := by
  intro h
  rw [TwistedProd.mul_def, TwistedProd.mul_def] at h
  have h1 : 1 * 1 * lc (evalT _ (gmPoint tUnit)) ^ (ord (evalT _ (gmPoint twoUnit))).toAdd =
      1 * 1 * lc (evalT _ (gmPoint twoUnit)) ^ (ord (evalT _ (gmPoint tUnit))).toAdd :=
    congrArg TwistedProd.fst h
  simp only [evalT_gmPoint, one_mul] at h1
  have ho2 : (ord twoUnit).toAdd = 0 := HahnSeries.order_single (by norm_num)
  have hot : (ord tUnit).toAdd = 1 := HahnSeries.order_single one_ne_zero
  have hl : ((lc twoUnit : ℚˣ) : ℚ) = 2 := HahnSeries.leadingCoeff_of_single
  rw [ho2, hot, zpow_zero, zpow_one] at h1
  have := congrArg Units.val h1
  rw [hl] at this
  norm_num at this

end RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineFlag
