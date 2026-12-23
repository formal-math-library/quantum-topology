import Canon.RepresentationTheory.GeometricLanglands.KacMoody.ExtendedLoop
import Canon.Algebra.Lie.Loop.CentralExtension
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Artinian.Instances

noncomputable section

section PowerSeriesAlgebra

attribute [-instance] HahnSeries.instAlgebra

open HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace ExtendedLoopSanity

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The split central extension `Rˣ × LG(R)`, rotation acting on the second factor. -/
def trivialExtension : LoopGroup.RotationCentralExtension k H R (Rˣ × LoopGroup k H R) where
  central := MonoidHom.inl _ _
  proj := MonoidHom.snd _ _
  central_injective := fun _ _ h => congrArg Prod.fst h
  ker_proj := by
    ext ⟨z, γ⟩
    simp only [MonoidHom.mem_ker, MonoidHom.coe_snd, MonoidHom.mem_range, MonoidHom.inl_apply,
      Prod.mk.injEq]
    exact ⟨fun h => ⟨z, rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  range_central_le_center := by
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.2 fun g => Prod.ext (mul_comm _ _) (by simp)
  fibreClass := 1
  range_proj := by
    rw [MonoidHom.ker_one, MonoidHom.range_eq_top]
    exact fun γ => ⟨(1, γ), rfl⟩
  rotation :=
    { toFun := fun a => MulEquiv.prodCongr (MulEquiv.refl _) (LoopGroup.rotationAut k H R a)
      map_one' := MulEquiv.ext fun x => Prod.ext rfl (by rw [map_one]; rfl)
      map_mul' := fun a b => MulEquiv.ext fun x => Prod.ext rfl (by rw [map_mul]; rfl) }
  rotation_central := fun a z => Prod.ext rfl (map_one (LoopGroup.rotationAut k H R a))
  proj_rotation := fun _ _ => rfl

/-- Degenerate witness: the split extension `ℚˣ × LG(ℚ)` for the trivial group `G = Spec ℚ`
(`H = k = R = ℚ`), so `LĜ = 𝔾_m`; it shows the fields are jointly satisfiable, nothing more. -/
def trivialGroupSplitExtension :
    LoopGroup.RotationCentralExtension ℚ ℚ ℚ (ℚˣ × LoopGroup ℚ ℚ ℚ) :=
  trivialExtension ℚ ℚ ℚ

/-- The loop `t ∈ 𝔾_m(ℚ((t)))`, `G = 𝔾_m = Spec ℚ[T, T⁻¹]`, `T ↦ t`. -/
def loopT : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ :=
  Points.ofAlgHom ℚ (LaurentPolynomial ℚ) (LaurentPolynomial.toLaurentSeriesAlgHom ℚ)

/-- Rotating the loop `t ∈ 𝔾_m(ℚ((t)))` by `a = 2` gives the loop `2t` (`γ(t) ↦ γ(at)`).
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem rotationAut_loopT_coeff_one :
    WithConv.ofConv (Units.val (LoopGroup.rotationAut ℚ (LaurentPolynomial ℚ) ℚ
      (Units.mk0 (2 : ℚ) two_ne_zero) loopT)) (LaurentPolynomial.T 1) =
      HahnSeries.single 1 (2 : ℚ) := by
  change LaurentSeries.rescale (Units.mk0 (2 : ℚ) two_ne_zero)
    (LaurentPolynomial.toLaurentSeriesAlgHom ℚ (LaurentPolynomial.T 1)) = _
  rw [LaurentPolynomial.T, LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single,
    Algebra.smul_def, map_one, one_mul]
  ext n
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, LaurentSeries.coeff_rescale,
    HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

/-- Loop rotation fixes the constant loops `G(R) ⊆ G(R((t)))`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem rotationAut_constLoop (a : Rˣ) (g : HopfAlgebra.Points k H R) :
    LoopGroup.rotationAut k H R a (constLoop R k H g) = constLoop R k H g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    (LaurentSeries.rescale a).commutes _))

/-- Non-instance: if `R` has a unit `≠ 1`, the identity of `LG(R)` is not a central extension by
`𝔾_m` (the kernel must contain a copy of `Rˣ`).
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem centralExtension_not_id (u : Rˣ) (hu : u ≠ 1)
    (ext : LoopGroup.RotationCentralExtension k H R (LoopGroup k H R)) :
    ext.proj ≠ MonoidHom.id _ := by
  intro h
  have hm : ext.central u ∈ ext.proj.ker := ext.ker_proj ▸ ⟨u, rfl⟩
  rw [MonoidHom.mem_ker, h, MonoidHom.id_apply] at hm
  exact hu (ext.central_injective (hm.trans (map_one _).symm))

/-- Degenerate case: for the trivial group (`H = k`), `𝔾_m → LĜ` is bijective, `LĜ = 𝔾_m`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem centralExtension_trivialGroup_bijective {E : Type*} [Group E]
    (ext : LoopGroup.RotationCentralExtension k k R E) : Function.Bijective ext.central := by
  refine ⟨ext.central_injective, fun e => ?_⟩
  have he : e ∈ ext.proj.ker := MonoidHom.mem_ker.2 <|
    Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))
  rw [ext.ker_proj] at he
  exact he

/-- In `LG̃`, conjugation by `a ∈ 𝔾_m^rot` is the lifted rotation: `a e a⁻¹ = a · e`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem inr_mul_inl_mul_inr_inv {E : Type*} [Group E]
    (ext : LoopGroup.RotationCentralExtension k H R E)
    (a : Rˣ) (e : E) :
    (SemidirectProduct.inr a * SemidirectProduct.inl e * SemidirectProduct.inr a⁻¹ :
      ExtendedLoopGroup ext) = SemidirectProduct.inl (ext.rotation a e) :=
  (SemidirectProduct.inl_aut a e).symm

/-- `LG̃` is not the direct product: for `G = 𝔾_m` over `ℚ`, rotation by `2` does not commute
with the loop `t`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem rotation_loopT_not_commute :
    (SemidirectProduct.inr (Units.mk0 (2 : ℚ) two_ne_zero) *
        SemidirectProduct.inl ((1 : ℚˣ), loopT) :
        ExtendedLoopGroup (trivialExtension ℚ (LaurentPolynomial ℚ) ℚ)) ≠
      SemidirectProduct.inl ((1 : ℚˣ), loopT) *
        SemidirectProduct.inr (Units.mk0 (2 : ℚ) two_ne_zero) := by
  intro h
  have h2 := congrArg (fun x => (WithConv.ofConv (Units.val
    (SemidirectProduct.left x).2) (LaurentPolynomial.T 1)).coeff 1) h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.left_inl,
    SemidirectProduct.right_inr, SemidirectProduct.right_inl, map_one, one_mul,
    mul_one] at h2
  change (WithConv.ofConv (Units.val (LoopGroup.rotationAut ℚ (LaurentPolynomial ℚ) ℚ
      (Units.mk0 (2 : ℚ) two_ne_zero) loopT)) (LaurentPolynomial.T 1)).coeff 1 =
    (LaurentPolynomial.toLaurentSeriesAlgHom ℚ (LaurentPolynomial.T 1)).coeff 1 at h2
  rw [rotationAut_loopT_coeff_one, LaurentPolynomial.T, LaurentPolynomial.toLaurentSeriesAlgHom,
    AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul] at h2
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, HahnSeries.coeff_single] at h2
  norm_num at h2

/-- The central `𝔾_m` stays central in `LG̃ = LĜ ⋊ 𝔾_m^rot`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem central_commute {E : Type*} [Group E]
    (ext : LoopGroup.RotationCentralExtension k H R E) (z : Rˣ)
    (x : ExtendedLoopGroup ext) :
    SemidirectProduct.inl (ext.central z) * x = x * SemidirectProduct.inl (ext.central z) := by
  have hc := Subgroup.mem_center_iff.1 (ext.range_central_le_center ⟨z, rfl⟩)
  ext
  · simp [ext.rotation_central, hc]
  · simp

/-- Degenerate case: for the trivial group (`H = k`), `LG̃ = 𝔾_m × 𝔾_m^rot` is commutative.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem trivialGroup_comm {E : Type*} [Group E] (ext : LoopGroup.RotationCentralExtension k k R E)
    (x y : ExtendedLoopGroup ext) : x * y = y * x := by
  have hfix : ∀ (a : Rˣ) (e : E), ext.rotation a e = e := fun a e => by
    obtain ⟨z, rfl⟩ := (centralExtension_trivialGroup_bijective k R ext).2 e
    exact ext.rotation_central a z
  have hc : ∀ e f : E, e * f = f * e := fun e f => by
    obtain ⟨z, rfl⟩ := (centralExtension_trivialGroup_bijective k R ext).2 e
    exact (Subgroup.mem_center_iff.1 (ext.range_central_le_center ⟨z, rfl⟩) f).symm
  ext
  · simp only [SemidirectProduct.mul_left, hfix]; exact hc _ _
  · simp only [SemidirectProduct.mul_right]; exact mul_comm _ _

/-- At a local test ring (more generally whenever `Pic R` is trivial) `LĜ(R) → LG(R)` is
surjective.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem proj_surjective_of_isLocalRing [IsLocalRing R] {E : Type*} [Group E]
    (ext : LoopGroup.RotationCentralExtension k H R E) : Function.Surjective ext.proj := by
  rw [← MonoidHom.range_eq_top, ext.range_proj]
  exact eq_top_iff.2 fun γ _ => Subsingleton.elim _ _

/-- The loop `t ∈ 𝔾_m((ℚ × ℚ)((t)))`, `T ↦ t`. -/
def loopTProd : LoopGroup ℚ (LaurentPolynomial ℚ) (ℚ × ℚ) :=
  Points.ofAlgHom ℚ (LaurentPolynomial ℚ)
    (AddMonoidAlgebra.lift ℚ (LaurentSeries (ℚ × ℚ)) ℤ
      ((Units.coeHom (LaurentSeries (ℚ × ℚ))).comp (zpowersHom _
        ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1,
          by simp [HahnSeries.single_mul_single], by simp [HahnSeries.single_mul_single]⟩)))

/-- Non-instance at a non-local ring: for `G = 𝔾_m` over `ℚ` at `R = ℚ × ℚ` (not local, with
`Pic R` trivial) the trivial projection `LĜ(R) → LG(R)` is excluded, so `E = Rˣ`, `proj = 1` is no
central extension.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem proj_ne_one_prod {E : Type*} [Group E]
    (ext : LoopGroup.RotationCentralExtension ℚ (LaurentPolynomial ℚ) (ℚ × ℚ) E) :
    ext.proj ≠ 1 := by
  intro h
  have hγ : loopTProd ∈ ext.proj.range := by
    rw [ext.range_proj]
    exact Subsingleton.elim _ _
  obtain ⟨e, he⟩ := hγ
  rw [h, MonoidHom.one_apply] at he
  have h1 := congrArg (fun γ : LoopGroup ℚ (LaurentPolynomial ℚ) (ℚ × ℚ) =>
    (WithConv.ofConv γ.val (LaurentPolynomial.T 1)).coeff 1) he
  change (WithConv.ofConv (1 : LoopGroup ℚ (LaurentPolynomial ℚ) (ℚ × ℚ)).val
      (LaurentPolynomial.T 1)).coeff 1 =
    (AddMonoidAlgebra.lift ℚ (LaurentSeries (ℚ × ℚ)) ℤ _ (LaurentPolynomial.T 1)).coeff 1 at h1
  rw [Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.T, AddMonoidAlgebra.lift_single] at h1
  simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    Units.coeHom_apply] at h1
  rw [Algebra.smul_def, map_one, one_mul] at h1
  simp at h1

end ExtendedLoopSanity

namespace ExtendedLoopSanity

open WithConv

section Heis

variable {C A : Type*} [CommGroup C] [Group A]

/-- The group `C × A` with multiplication `(z, f)(w, g) = (z w χ(f)^{ν(g)}, f g)`. -/
@[ext]
structure Heis (χ : A →* C) (ν : A →* Multiplicative ℤ) where
  /-- The central coordinate. -/
  z : C
  /-- The image in `A`. -/
  f : A

namespace Heis

variable {χ : A →* C} {ν : A →* Multiplicative ℤ}

instance : Mul (Heis χ ν) := ⟨fun x y => ⟨x.z * y.z * χ x.f ^ (ν y.f).toAdd, x.f * y.f⟩⟩
instance : One (Heis χ ν) := ⟨⟨1, 1⟩⟩
instance : Inv (Heis χ ν) := ⟨fun x => ⟨x.z⁻¹ * χ x.f ^ (ν x.f).toAdd, x.f⁻¹⟩⟩

@[simp] theorem mul_z (x y : Heis χ ν) : (x * y).z = x.z * y.z * χ x.f ^ (ν y.f).toAdd := rfl
@[simp] theorem mul_f (x y : Heis χ ν) : (x * y).f = x.f * y.f := rfl
@[simp] theorem one_z : (1 : Heis χ ν).z = 1 := rfl
@[simp] theorem one_f : (1 : Heis χ ν).f = 1 := rfl
@[simp] theorem inv_z (x : Heis χ ν) : x⁻¹.z = x.z⁻¹ * χ x.f ^ (ν x.f).toAdd := rfl
@[simp] theorem inv_f (x : Heis χ ν) : x⁻¹.f = x.f⁻¹ := rfl

instance : Group (Heis χ ν) where
  mul_assoc x y w := Heis.ext
    (by simp only [mul_z, mul_f, map_mul, toAdd_mul, mul_zpow, zpow_add, mul_comm, mul_left_comm,
      mul_assoc])
    (mul_assoc _ _ _)
  one_mul x := Heis.ext (by simp) (one_mul _)
  mul_one x := Heis.ext (by simp) (mul_one _)
  inv_mul_cancel x := Heis.ext
    (by simp only [mul_z, inv_z, inv_f, map_inv, inv_zpow', zpow_neg, one_z]
        rw [mul_right_comm _ (χ x.f ^ _), inv_mul_cancel, one_mul, mul_inv_cancel])
    (inv_mul_cancel _)

variable (χ ν) in
/-- The central inclusion `z ↦ (z, 1)`. -/
def central : C →* Heis χ ν where
  toFun z := ⟨z, 1⟩
  map_one' := rfl
  map_mul' _ _ := Heis.ext (by simp) (one_mul _).symm

variable (χ ν) in
/-- The projection `(z, f) ↦ f`. -/
def proj : Heis χ ν →* A where
  toFun x := x.f
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `n (n - 1) / 2`. -/
def choose2 (n : ℤ) : ℤ := n * (n - 1) / 2

/-- `C(m + n, 2) = C(m, 2) + C(n, 2) + m n`. -/
theorem choose2_add (m n : ℤ) : choose2 (m + n) = choose2 m + choose2 n + m * n := by
  unfold choose2
  obtain ⟨p, hp⟩ := Int.even_mul_pred_self m
  obtain ⟨q, hq⟩ := Int.even_mul_pred_self n
  have h : (m + n) * (m + n - 1) = m * (m - 1) + n * (n - 1) + 2 * (m * n) := by ring
  rw [h, hp, hq]
  generalize m * n = r
  omega

variable {M : Type*} [Group M] (ρ : M →* MulAut A) (ψ : M →* C)
  (hν : ∀ a f, ν (ρ a f) = ν f) (hχ : ∀ a f, χ (ρ a f) = χ f * ψ a ^ (ν f).toAdd)

include hν hχ in
/-- The lift of an automorphism `ρ a` of `A`: `(z, f) ↦ (z ψ(a)^{ν(f)(ν(f) - 1)/2}, ρ a f)`. -/
def liftHom (a : M) : Heis χ ν →* Heis χ ν where
  toFun x := ⟨x.z * ψ a ^ choose2 (ν x.f).toAdd, ρ a x.f⟩
  map_one' := Heis.ext (by simp [choose2]) (map_one _)
  map_mul' x y := Heis.ext
    (by simp only [mul_z, mul_f, map_mul, toAdd_mul, choose2_add, zpow_add, hχ, hν, mul_zpow,
          ← zpow_mul, mul_comm, mul_left_comm, mul_assoc])
    (map_mul _ _ _)

/-- The lifts compose. -/
theorem liftHom_mul (a b : M) (x : Heis χ ν) :
    liftHom ρ ψ hν hχ (a * b) x = liftHom ρ ψ hν hχ a (liftHom ρ ψ hν hχ b x) :=
  Heis.ext (by simp [liftHom, hν, mul_zpow, mul_comm, mul_left_comm]) (by simp [liftHom])

/-- The lift of `1` is the identity. -/
theorem liftHom_one (x : Heis χ ν) : liftHom ρ ψ hν hχ 1 x = x :=
  Heis.ext (by simp [liftHom]) (by simp [liftHom])

/-- The lifted action `M →* MulAut (Heis χ ν)`. -/
def liftAut : M →* MulAut (Heis χ ν) where
  toFun a := MonoidHom.toMulEquiv (liftHom ρ ψ hν hχ a) (liftHom ρ ψ hν hχ a⁻¹)
    (MonoidHom.ext fun x => by
      simp [← liftHom_mul, liftHom_one])
    (MonoidHom.ext fun x => by
      simp [← liftHom_mul, liftHom_one])
  map_one' := MulEquiv.ext fun x => liftHom_one ρ ψ hν hχ x
  map_mul' a b := MulEquiv.ext fun x => liftHom_mul ρ ψ hν hχ a b x

end Heis

end Heis

section Extension

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {R : Type*} [CommRing R] [Algebra k R]
  (χ : LoopGroup k H R →* Rˣ) (ν : LoopGroup k H R →* Multiplicative ℤ)
  (hν : ∀ a γ, ν (LoopGroup.rotationAut k H R a γ) = ν γ)
  (hχ : ∀ a γ, χ (LoopGroup.rotationAut k H R a γ) = χ γ * a ^ (ν γ).toAdd)

/-- The Heisenberg central extension of `LG(R)` by `Rˣ` with cocycle `χ(f)^{ν(g)}` and the lifted
rotation. -/
def heisExtension : LoopGroup.RotationCentralExtension k H R (Heis χ ν) where
  central := Heis.central χ ν
  proj := Heis.proj χ ν
  central_injective _ _ h := congrArg Heis.z h
  ker_proj := by
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    exact ⟨fun h => ⟨x.z, Heis.ext rfl h.symm⟩, fun ⟨z, hz⟩ => hz ▸ rfl⟩
  range_central_le_center := by
    rintro _ ⟨z, rfl⟩
    refine Subgroup.mem_center_iff.2 fun g => Heis.ext ?_ ?_
    · simp [Heis.central, mul_comm]
    · simp [Heis.central]
  fibreClass := 1
  range_proj := by
    rw [MonoidHom.ker_one, MonoidHom.range_eq_top]
    exact fun γ => ⟨⟨1, γ⟩, rfl⟩
  rotation := Heis.liftAut (LoopGroup.rotationAut k H R) (MonoidHom.id _) hν hχ
  rotation_central a z := Heis.ext (by simp [Heis.liftAut, Heis.liftHom, Heis.central,
    Heis.choose2]) (map_one _)
  proj_rotation _ _ := rfl

end Extension

section Gm

open LaurentPolynomial TensorProduct

/-- The loop group `L𝔾_m(ℚ) = 𝔾_m(ℚ((t)))`, `𝔾_m = Spec ℚ[T, T⁻¹]`. -/
abbrev LGm := LoopGroup ℚ (LaurentPolynomial ℚ) ℚ

/-- `T^n` is grouplike. -/
theorem comul_T (n : ℤ) :
    Coalgebra.comul (R := ℚ) (T n : LaurentPolynomial ℚ) = T n ⊗ₜ[ℚ] T n := by
  simp

/-- Convolution of loops of `𝔾_m` is pointwise multiplication on `T^n`. -/
theorem val_mul_T (γ δ : LGm) (n : ℤ) :
    ofConv (γ * δ).val (T n) = ofConv γ.val (T n) * ofConv δ.val (T n) := by
  rw [Units.val_mul, AlgHom.convMul_apply, comul_T]
  simp

/-- The unit loop sends `T^n` to `1`. -/
theorem val_one_T (n : ℤ) : ofConv (1 : LGm).val (T n) = 1 := by
  rw [Units.val_one, AlgHom.convOne_apply]
  simp

/-- `T^n T^{-n} = 1`. -/
theorem T_mul_T_neg (n : ℤ) : (T n * T (-n) : LaurentPolynomial ℚ) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

/-- `γ ↦ γ(T)`. -/
def evT : LGm →* (LaurentSeries ℚ)ˣ where
  toFun γ := ⟨ofConv γ.val (T 1), ofConv γ.val (T (-1)),
    by rw [← map_mul, T_mul_T_neg, map_one], by rw [← map_mul, mul_comm, T_mul_T_neg, map_one]⟩
  map_one' := Units.ext (val_one_T 1)
  map_mul' γ δ := Units.ext (val_mul_T γ δ 1)

/-- The order. -/
def ordHom : (LaurentSeries ℚ)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd u.val.order
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, HahnSeries.order_mul u.ne_zero v.ne_zero, ofAdd_add]

/-- The leading coefficient. -/
def lcHom : (LaurentSeries ℚ)ˣ →* ℚˣ where
  toFun u := Units.mk0 u.val.leadingCoeff (HahnSeries.leadingCoeff_ne_zero.2 u.ne_zero)
  map_one' := Units.ext (by simp)
  map_mul' u v := Units.ext (by simp)

/-- Rotation of loops is rescaling of `γ(T)`. -/
theorem evT_rotation (a : ℚˣ) (γ : LGm) :
    (evT (LoopGroup.rotationAut ℚ (LaurentPolynomial ℚ) ℚ a γ)).val =
      LaurentSeries.rescale a (evT γ).val := rfl

/-- Rotation `t ↦ at` preserves the order. -/
theorem order_rescale (a : ℚˣ) (f : LaurentSeries ℚ) :
    (LaurentSeries.rescale a f).order = f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h0 : (LaurentSeries.rescale a f).coeff f.order ≠ 0 := by
    rw [LaurentSeries.coeff_rescale, ← HahnSeries.leadingCoeff_eq]
    exact mul_ne_zero (Units.ne_zero _) (HahnSeries.leadingCoeff_ne_zero.2 hf)
  have hne : LaurentSeries.rescale a f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h0
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
    (HahnSeries.order_le_of_coeff_ne_zero (g := (LaurentSeries.rescale a f).order) ?_)
  have h1 := HahnSeries.leadingCoeff_ne_zero.2 hne
  rw [HahnSeries.leadingCoeff_eq, LaurentSeries.coeff_rescale] at h1
  exact right_ne_zero_of_mul h1

/-- Rotation `t ↦ at` multiplies the leading coefficient by `a^{ord}`. -/
theorem leadingCoeff_rescale (a : ℚˣ) (f : LaurentSeries ℚ) :
    (LaurentSeries.rescale a f).leadingCoeff = ((a ^ f.order : ℚˣ) : ℚ) * f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, order_rescale, LaurentSeries.coeff_rescale,
    ← HahnSeries.leadingCoeff_eq]

/-- `ν = ord ∘ ev`. -/
def νm : LGm →* Multiplicative ℤ := ordHom.comp evT
/-- `χ = lc ∘ ev`. -/
def χm : LGm →* ℚˣ := lcHom.comp evT

/-- `ν` is rotation invariant. -/
theorem νm_rotation (a : ℚˣ) (γ : LGm) :
    νm (LoopGroup.rotationAut ℚ (LaurentPolynomial ℚ) ℚ a γ) = νm γ := by
  show Multiplicative.ofAdd (evT _).val.order = Multiplicative.ofAdd (evT γ).val.order
  rw [evT_rotation, order_rescale]

/-- `χ(a · γ) = χ(γ) a^{ν(γ)}`. -/
theorem χm_rotation (a : ℚˣ) (γ : LGm) :
    χm (LoopGroup.rotationAut ℚ (LaurentPolynomial ℚ) ℚ a γ) = χm γ * a ^ (νm γ).toAdd := by
  refine Units.ext ?_
  show (evT _).val.leadingCoeff = (evT γ).val.leadingCoeff * ((a ^ (evT γ).val.order : ℚˣ) : ℚ)
  rw [evT_rotation, leadingCoeff_rescale, mul_comm]

/-- `L𝔾_m(ℚ)` is commutative. -/
theorem LGm_comm (γ δ : LGm) : γ * δ = δ * γ :=
  Units.ext <| WithConv.ofConv_injective <| AddMonoidAlgebra.algHom_ext (fun n =>
    ((val_mul_T γ δ n).trans (mul_comm _ _)).trans (val_mul_T δ γ n).symm)
    (AlgHom.ext fun r => (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm)

/-- The unit `a t^n` of `ℚ((t))`. -/
def unitSingle (n : ℤ) (a : ℚˣ) : (LaurentSeries ℚ)ˣ :=
  ⟨HahnSeries.single n (a : ℚ), HahnSeries.single (-n) ((a⁻¹ : ℚˣ) : ℚ),
    by simp [HahnSeries.single_mul_single], by simp [HahnSeries.single_mul_single]⟩

/-- The loop `γ` with `γ(T) = u`. -/
def loopOfUnit (u : (LaurentSeries ℚ)ˣ) : LGm :=
  Points.ofAlgHom ℚ (LaurentPolynomial ℚ)
    (AddMonoidAlgebra.lift ℚ (LaurentSeries ℚ) ℤ
      ((Units.coeHom (LaurentSeries ℚ)).comp (zpowersHom _ u)))

/-- `loopOfUnit u` sends `T` to `u`. -/
theorem evT_loopOfUnit (u : (LaurentSeries ℚ)ˣ) : evT (loopOfUnit u) = u := by
  refine Units.ext ?_
  show AddMonoidAlgebra.lift ℚ (LaurentSeries ℚ) ℤ _ (T 1) = _
  rw [T, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    Units.coeHom_apply]
  rw [Algebra.smul_def, map_one, one_mul]

/-- The order of the loop `a t^n` is `n`. -/
theorem νm_loopOfUnit_unitSingle (n : ℤ) (a : ℚˣ) :
    νm (loopOfUnit (unitSingle n a)) = Multiplicative.ofAdd n := by
  show Multiplicative.ofAdd (evT _).val.order = _
  rw [evT_loopOfUnit]
  simp [unitSingle]

/-- The leading coefficient of the loop `a t^n` is `a`. -/
theorem χm_loopOfUnit_unitSingle (n : ℤ) (a : ℚˣ) : χm (loopOfUnit (unitSingle n a)) = a := by
  refine Units.ext ?_
  show (evT _).val.leadingCoeff = _
  rw [evT_loopOfUnit]
  simp [unitSingle]

/-- MODEL (non-degenerate): the Heisenberg central extension `1 → ℚˣ → LĜ_m → L𝔾_m(ℚ) → 1` of
the loop group of `G = 𝔾_m` over `k = R = ℚ`, cocycle `c(f, g) = lc(f)^{ord g}`, commutator the
tame pairing `lc(f)^{ord g} lc(g)^{-ord f}` (so not split: `heisenbergExtension_not_split`), with
the rotation `t ↦ at` lifted by `(z, f) ↦ (z a^{ord f (ord f - 1)/2}, a · f)`. It is the
determinant-line-bundle extension of `L𝔾_m` up to the sign of the tame symbol.
See more: zhu-intro-affine-grassmannians, §2.5, prose (p. 36).
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
def heisenbergExtension :
    LoopGroup.RotationCentralExtension ℚ (LaurentPolynomial ℚ) ℚ (Heis χm νm) :=
  heisExtension χm νm νm_rotation χm_rotation

/-- The model is not split: `L𝔾_m(ℚ) → LĜ_m` has no homomorphic section (the lifts of `t` and of
the constant loop `2` commute up to the central `2`). -/
theorem heisenbergExtension_not_split :
    ¬ ∃ s : LGm →* Heis χm νm, ∀ γ, heisenbergExtension.proj (s γ) = γ := by
  rintro ⟨s, hs⟩
  have ht : (s (loopOfUnit (unitSingle 1 1))).f = loopOfUnit (unitSingle 1 1) := hs _
  have hc : (s (loopOfUnit (unitSingle 0 (Units.mk0 2 two_ne_zero)))).f =
      loopOfUnit (unitSingle 0 (Units.mk0 2 two_ne_zero)) := hs _
  have h := congrArg Heis.z (show s (loopOfUnit (unitSingle 1 1)) *
      s (loopOfUnit (unitSingle 0 (Units.mk0 2 two_ne_zero))) =
      s (loopOfUnit (unitSingle 0 (Units.mk0 2 two_ne_zero))) * s (loopOfUnit (unitSingle 1 1)) by
    rw [← map_mul, ← map_mul, LGm_comm])
  simp only [Heis.mul_z, ht, hc, χm_loopOfUnit_unitSingle, νm_loopOfUnit_unitSingle, toAdd_ofAdd,
    zpow_zero, zpow_one, mul_one] at h
  rw [mul_comm (s _).z] at h
  have h2 := congrArg Units.val (mul_left_cancel (h.symm.trans (mul_one _).symm))
  norm_num at h2

end Gm

end ExtendedLoopSanity

end PowerSeriesAlgebra

namespace ExtendedLoopSanity

open HopfAlgebra AlgebraicGeometry WithConv

/-- The identity of `A` as an isomorphism `G(A) ≃* G(A)` across two equal `k`-algebra
structures `i₁ = i₂` on `A`. -/
def pointsCongr (k H A : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A]
    (i₁ i₂ : Algebra k A) (h : i₁ = i₂) :
    @Points k _ H _ _ A _ i₁ ≃* @Points k _ H _ _ A _ i₂ := by
  subst h
  exact MulEquiv.refl _

/-- `pointsCongr` does not change the underlying map `H → A`. -/
theorem pointsCongr_apply (k H A : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] (i₁ i₂ : Algebra k A) (h : i₁ = i₂) (γ : @Points k _ H _ _ A _ i₁) (x : H) :
    ofConv (pointsCongr k H A i₁ i₂ h γ).val x = ofConv γ.val x := by
  subst h
  rfl

/-- The two `Algebra K K((t))` instances, through `K[[t]]` (the one `LoopGroup` is elaborated
with) and coefficientwise (the one `Canon.Algebra.Lie.Loop.Basic` prefers), are equal.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem powerSeriesAlgebra_eq_instAlgebra (K : Type*) [CommRing K] :
    (HahnSeries.powerSeriesAlgebra (Γ := ℤ) (R := K) (S := K) : Algebra K (LaurentSeries K)) =
      HahnSeries.instAlgebra :=
  Algebra.algebra_ext _ _ fun r => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self]

/-- The loop group `LoopGroup K H K = G(K((t)))` of this module is isomorphic, by the identity of
`K((t))`, to the loop group `(WithConv (H →ₐ[K] LaurentSeries K))ˣ` of
`HopfAlgebra.LoopGroupCentralExtension` (coefficientwise `Algebra K K((t))`). -/
def loopGroupEquiv (K H : Type*) [CommRing K] [CommRing H] [HopfAlgebra K H] :
    LoopGroup K H K ≃* @Points K _ H _ _ (LaurentSeries K) _ HahnSeries.instAlgebra :=
  pointsCongr K H (LaurentSeries K) _ _ (powerSeriesAlgebra_eq_instAlgebra K)

/-- `loopGroupEquiv` is the identity on the underlying maps `H → K((t))`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem loopGroupEquiv_apply (K H : Type*) [CommRing K] [CommRing H] [HopfAlgebra K H]
    (γ : LoopGroup K H K) (x : H) :
    ofConv (loopGroupEquiv K H γ).val x = ofConv γ.val x :=
  pointsCongr_apply K H (LaurentSeries K) _ _ _ γ x

/-- Over a field `K`, a central extension with lifted rotation `RotationCentralExtension K H K E`
is a `HopfAlgebra.LoopGroupCentralExtension K H E` (Frenkel's `Ĝ`): same central map, projection
`proj` followed by `loopGroupEquiv`, onto because `Pic K` is trivial. -/
def toLoopGroupCentralExtension {K H E : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
    [Group E] (ext : LoopGroup.RotationCentralExtension K H K E) :
    HopfAlgebra.LoopGroupCentralExtension K H E where
  toGroupExtension :=
    { inl := ext.central
      rightHom := (loopGroupEquiv K H).toMonoidHom.comp ext.proj
      inl_injective := ext.central_injective
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.ker_comp_of_injective _ _ (loopGroupEquiv K H).injective, ext.ker_proj]
      rightHom_surjective := (loopGroupEquiv K H).surjective.comp <| by
        rw [← MonoidHom.range_eq_top, ext.range_proj]
        exact eq_top_iff.2 fun γ _ => Subsingleton.elim _ _ }
  isCentral := ext.range_central_le_center

/-- The comparison keeps the central map `𝔾_m → LĜ`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem toLoopGroupCentralExtension_inl {K H E : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
    [Group E] (ext : LoopGroup.RotationCentralExtension K H K E) :
    (toLoopGroupCentralExtension ext).toGroupExtension.inl = ext.central :=
  rfl

/-- The comparison's projection is `proj` followed by `loopGroupEquiv`.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem toLoopGroupCentralExtension_rightHom {K H E : Type*} [Field K] [CommRing H]
    [HopfAlgebra K H] [Group E] (ext : LoopGroup.RotationCentralExtension K H K E) (e : E) :
    (toLoopGroupCentralExtension ext).toGroupExtension.rightHom e =
      loopGroupEquiv K H (ext.proj e) :=
  rfl

/-- Agreement with `HopfAlgebra.LoopGroupCentralExtension`: over a field `K`, every
`RotationCentralExtension K H K E` underlies a `LoopGroupCentralExtension K H E` whose projection
is `proj` up to the isomorphism of the two loop groups.
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
theorem exists_loopGroupCentralExtension {K H E : Type*} [Field K] [CommRing H]
    [HopfAlgebra K H] [Group E] (ext : LoopGroup.RotationCentralExtension K H K E) :
    ∃ (φ : LoopGroup K H K ≃* @Points K _ H _ _ (LaurentSeries K) _ HahnSeries.instAlgebra)
      (S : HopfAlgebra.LoopGroupCentralExtension K H E),
      S.toGroupExtension.inl = ext.central ∧ ∀ e, S.toGroupExtension.rightHom e = φ (ext.proj e) :=
  ⟨loopGroupEquiv K H, toLoopGroupCentralExtension ext, rfl, fun _ => rfl⟩

end ExtendedLoopSanity
