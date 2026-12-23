import Canon.Algebra.Lie.Loop.CentralExtension
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace RT.Witnesses.Algebra.Lie.Loop.CentralExtension

open HahnSeries LaurentPolynomial

/-- The Heisenberg group of a bimultiplicative pairing `β : Γ × Γ → A`: pairs `(a, g)` with
`(a, g)(b, h) = (a b β(g, h), g h)`. -/
@[ext]
structure Heis {A Γ : Type*} [CommGroup A] [CommGroup Γ] (β : Γ →* Γ →* A) where
  /-- The central coordinate. -/
  fst : A
  /-- The coordinate in `Γ`. -/
  snd : Γ

namespace Heis

variable {A Γ : Type*} [CommGroup A] [CommGroup Γ] {β : Γ →* Γ →* A}

instance : One (Heis β) := ⟨⟨1, 1⟩⟩

instance : Mul (Heis β) := ⟨fun x y => ⟨x.fst * y.fst * β x.snd y.snd, x.snd * y.snd⟩⟩

instance : Inv (Heis β) := ⟨fun x => ⟨x.fst⁻¹ * β x.snd x.snd, x.snd⁻¹⟩⟩

@[simp] theorem one_fst : (1 : Heis β).fst = 1 := rfl

@[simp] theorem one_snd : (1 : Heis β).snd = 1 := rfl

@[simp] theorem mul_fst (x y : Heis β) : (x * y).fst = x.fst * y.fst * β x.snd y.snd := rfl

@[simp] theorem mul_snd (x y : Heis β) : (x * y).snd = x.snd * y.snd := rfl

@[simp] theorem inv_fst (x : Heis β) : x⁻¹.fst = x.fst⁻¹ * β x.snd x.snd := rfl

@[simp] theorem inv_snd (x : Heis β) : x⁻¹.snd = x.snd⁻¹ := rfl

instance : Group (Heis β) where
  mul_assoc x y z := by
    ext <;> simp only [mul_fst, mul_snd, map_mul, MonoidHom.mul_apply] <;> ac_rfl
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp [mul_comm]

/-- `a ↦ (a, 1)`. -/
def inl : A →* Heis β where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

/-- `(a, g) ↦ g`. -/
def proj : Heis β →* Γ where
  toFun x := x.snd
  map_one' := rfl
  map_mul' _ _ := rfl

variable (β) in
/-- The extension `1 → A → Heis β → Γ → 1`. -/
def extension : GroupExtension A (Heis β) Γ where
  inl := inl
  rightHom := proj
  inl_injective _ _ h := congrArg fst h
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro h
      exact ⟨x.fst, Heis.ext rfl (MonoidHom.mem_ker.mp h).symm⟩
  rightHom_surjective g := ⟨⟨1, g⟩, rfl⟩

/-- `A` is central in `Heis β`. -/
theorem extension_isCentral : (extension β).IsCentral := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  ext <;> simp [extension, inl, mul_comm]

/-- If `β(g, h) ≠ β(h, g)` the extension does not split. -/
theorem isEmpty_splitting {g h : Γ} (hne : β g h ≠ β h g) : IsEmpty (extension β).Splitting := by
  refine ⟨fun s => hne ?_⟩
  have hs : ∀ x, (s.toMonoidHom x).snd = x := fun x => s.rightInverse_rightHom x
  have h1 := congrArg fst (map_mul s.toMonoidHom g h)
  have h2 := congrArg fst (map_mul s.toMonoidHom h g)
  rw [mul_comm h g, h1, mul_fst, mul_fst, hs, hs, mul_comm (s.toMonoidHom h).fst] at h2
  exact mul_left_cancel h2

end Heis

variable (k : Type*) [Field k]

/-- The loop group `𝔾_m((t)) = 𝔾_m(k((t)))`, `𝔾_m = Spec k[T, T⁻¹]`, as in the module. -/
abbrev LoopGm : Type _ := (WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k))ˣ

/-- Convolution is pointwise on the grouplikes `Tⁿ`. -/
theorem convMul_T (f g : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k)) (n : ℤ) :
    (f * g).ofConv (T n) = f.ofConv (T n) * g.ofConv (T n) := by
  rw [AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_T,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]

theorem convOne_T (n : ℤ) :
    (1 : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k)).ofConv (T n) = 1 := by
  rw [AlgHom.convOne_def]
  simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_T, map_one]

/-- `φ ↦ φ(T)`: a point of `𝔾_m` is the image of the grouplike `T`. -/
def evalT : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k) →* LaurentSeries k where
  toFun f := f.ofConv (T 1)
  map_one' := convOne_T k 1
  map_mul' f g := convMul_T k f g 1

theorem algHom_ext_T {f g : k[T;T⁻¹] →ₐ[k] LaurentSeries k} (h : ∀ n, f (T n) = g (T n)) :
    f = g :=
  (AddMonoidAlgebra.lift k (LaurentSeries k) ℤ).symm.injective
    (MonoidHom.ext fun x => h (Multiplicative.toAdd x))

/-- The point `T ↦ u` of `𝔾_m(k((t)))`. -/
def pointHom (u : (LaurentSeries k)ˣ) : k[T;T⁻¹] →ₐ[k] LaurentSeries k :=
  AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
    ((Units.coeHom (LaurentSeries k)).comp (zpowersHom _ u))

theorem pointHom_T (u : (LaurentSeries k)ˣ) (n : ℤ) :
    pointHom k u (T n) = ((u ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) := by
  rw [pointHom, T, AddMonoidAlgebra.lift_single]
  simp [Algebra.smul_def]

theorem pointHom_mul (u v : (LaurentSeries k)ˣ) :
    WithConv.toConv (pointHom k u) * WithConv.toConv (pointHom k v) =
      WithConv.toConv (pointHom k (u * v)) := by
  apply WithConv.ofConv_injective
  refine algHom_ext_T k fun n => ?_
  rw [convMul_T]
  simp [pointHom_T, mul_zpow]

theorem pointHom_one : WithConv.toConv (pointHom k 1) = 1 := by
  apply WithConv.ofConv_injective
  refine algHom_ext_T k fun n => ?_
  rw [convOne_T]
  simp [pointHom_T]

/-- The point `T ↦ u` as a unit of the convolution monoid, i.e. an element of `𝔾_m((t))`. -/
def point (u : (LaurentSeries k)ˣ) : LoopGm k where
  val := WithConv.toConv (pointHom k u)
  inv := WithConv.toConv (pointHom k u⁻¹)
  val_inv := by rw [pointHom_mul, mul_inv_cancel, pointHom_one]
  inv_val := by rw [pointHom_mul, inv_mul_cancel, pointHom_one]

theorem evalT_point (u : (LaurentSeries k)ˣ) : Units.map (evalT k) (point k u) = u := by
  ext
  simp [point, evalT, pointHom_T]

/-- The order `v(f)` of a unit of `k((t))`. -/
def ord : (LaurentSeries k)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : LaurentSeries k).order
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr u.ne_zero)
      (leadingCoeff_ne_zero.mpr v.ne_zero))]
    rfl

/-- The leading coefficient of a unit of `k((t))`. -/
def lead : (LaurentSeries k)ˣ →* kˣ where
  toFun u := Units.mk0 (u : LaurentSeries k).leadingCoeff (leadingCoeff_ne_zero.mpr u.ne_zero)
  map_one' := Units.ext leadingCoeff_one
  map_mul' _ _ := Units.ext (leadingCoeff_mul _ _)

/-- `β(f, g) = lead(g)^{v(f)}` on `k((t))ˣ`; `β(f, g) / β(g, f) = b^m / a^n`. -/
def tamePairing : (LaurentSeries k)ˣ →* (LaurentSeries k)ˣ →* kˣ where
  toFun f := (zpowGroupHom (Multiplicative.toAdd (ord k f))).comp (lead k)
  map_one' := by ext; simp
  map_mul' f g := by ext; simp [zpow_add]

/-- The cocycle `β` on `𝔾_m((t))`, pulled back along `φ ↦ φ(T)`. -/
def tameCocycle : LoopGm k →* LoopGm k →* kˣ :=
  ((tamePairing k).comp (Units.map (evalT k))).compl₂ (Units.map (evalT k))

/-- The group `Ĝ`: the Heisenberg group of `tameCocycle`. -/
abbrev LoopGmHat : Type _ := Heis (A := kˣ) (Γ := LoopGm k) (tameCocycle k)

/-- The central extension `Ĝ` of `𝔾_m((t))` by `kˣ` with commutator the tame symbol up to sign:
the Heisenberg extension of `tameCocycle`. -/
def loopGmCentralExtension :
    HopfAlgebra.LoopGroupCentralExtension k k[T;T⁻¹] (LoopGmHat k) :=
  ⟨Heis.extension _, Heis.extension_isCentral⟩

/-- The central extension `Ĝ` of the loop group `ℂ((t))ˣ = 𝔾_m(ℂ((t)))` of `𝔾_m` over `ℂ`: the
Heisenberg extension by `ℂˣ` whose commutator `⟨f, g⟩ = b^m / a^n` (`f = a tᵐ + …`,
`g = b tⁿ + …`) is the tame symbol up to the sign `(-1)^{mn}`; it does not split
(`not_split_loopGmCentralExtensionComplex`).
See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.1, unnumbered, p. 20. -/
def loopGmCentralExtensionComplex :
    HopfAlgebra.LoopGroupCentralExtension ℂ ℂ[T;T⁻¹] (LoopGmHat ℂ) :=
  loopGmCentralExtension ℂ

/-- The unit `t ∈ ℂ((t))ˣ`. -/
def tUnit : (LaurentSeries ℂ)ˣ :=
  Units.mk0 (single 1 1) (single_ne_zero one_ne_zero)

/-- The constant unit `2 ∈ ℂ((t))ˣ`. -/
def twoUnit : (LaurentSeries ℂ)ˣ :=
  Units.mk0 (single 0 2) (single_ne_zero two_ne_zero)

/-- `β(t, 2) = 2 ≠ 1 = β(2, t)`. -/
theorem tameCocycle_ne :
    tameCocycle ℂ (point ℂ tUnit) (point ℂ twoUnit) ≠
      tameCocycle ℂ (point ℂ twoUnit) (point ℂ tUnit) := by
  simp only [tameCocycle, MonoidHom.compl₂_apply, MonoidHom.comp_apply, evalT_point]
  intro h
  have h' := congrArg Units.val h
  simp [tamePairing, ord, lead, tUnit, twoUnit, order_single, leadingCoeff_of_single] at h'

/-- `Ĝ` over `ℂ` is not the split extension `ℂˣ × ℂ((t))ˣ`. -/
theorem not_split_loopGmCentralExtensionComplex :
    IsEmpty (GroupExtension.Splitting loopGmCentralExtensionComplex.toGroupExtension) :=
  Heis.isEmpty_splitting tameCocycle_ne

end RT.Witnesses.Algebra.Lie.Loop.CentralExtension
