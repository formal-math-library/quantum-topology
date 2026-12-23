import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe
import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.Spaces

noncomputable section

open CategoryTheory Opposite Simplicial ChangeOfRings MonoidalCategory

namespace RT.Witnesses.AlgebraicGeometry.DModule.Twisted.Gerbe

/-- The coordinate ring `ℚ[x, y]` of the affine plane. -/
abbrev Plane : Type := MvPolynomial (Fin 2) ℚ

/-- The 1-form `θ = x dy` on the plane, as an `O`-linear map on vector fields `ξ ↦ x · ξ(y)`. -/
def planeForm : Derivation ℚ Plane Plane →ₗ[Plane] Plane where
  toFun ξ := MvPolynomial.X 0 * ξ (MvPolynomial.X 1)
  map_add' ξ η := by simp only [Derivation.add_apply]; ring
  map_smul' a ξ := by simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The rank-one connection `∇_ξ = ξ + θ(ξ)` on `O_{Spec A}` for an `O`-linear 1-form `θ`; its
curvature is `dθ`. -/
def rankOneConnection {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (θ : Derivation k A A →ₗ[A] A) : Algebra.ProjectivelyFlatConnection k A A where
  conn ξ :=
    { toFun := fun m => ξ m + θ ξ * m
      map_add' := fun m m' => by simp only [map_add]; ring
      map_smul' := fun c m => by
        rw [Derivation.map_smul, RingHom.id_apply, smul_add, Algebra.smul_def c m,
          Algebra.smul_def c (ξ m), Algebra.smul_def c (θ ξ * m)]
        ring }
  conn_add ξ η := LinearMap.ext fun m => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Derivation.add_apply]; ring
  conn_smul a ξ m := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Derivation.smul_apply,
      smul_eq_mul]; ring
  leibniz ξ a m := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Derivation.leibniz]; ring
  twist ξ η := ξ (θ η) - η (θ ξ) - θ ⁅ξ, η⁆
  curvature ξ η m := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_add, Derivation.leibniz,
      Derivation.commutator_apply]; ring

/-- The twisted D-module `(O, d + x dy)` on the affine plane over `ℚ`: a projectively flat, not
flat, connection on the structure sheaf (curvature `dx ∧ dy`).
Catalogue: rt-def-twisted-d-module-3. -/
def planeTwistedConnection : Algebra.ProjectivelyFlatConnection ℚ Plane Plane :=
  rankOneConnection planeForm

/-- The vector field `∂_x` on the plane. -/
abbrev dx : Derivation ℚ Plane Plane := MvPolynomial.pderiv (σ := Fin 2) (R := ℚ) 0

/-- The vector field `∂_y` on the plane. -/
abbrev dy : Derivation ℚ Plane Plane := MvPolynomial.pderiv (σ := Fin 2) (R := ℚ) 1

/-- The curvature of `planeTwistedConnection` on `(∂_x, ∂_y)` is `1`: the connection is twisted. -/
theorem planeTwistedConnection_twist : planeTwistedConnection.twist dx dy = 1 := by
  have hc : ⁅dx, dy⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  simp only [planeTwistedConnection, rankOneConnection, hc, map_zero, sub_zero]
  simp [planeForm, MvPolynomial.pderiv_X]

section Linearization

variable (A : CosimplicialObject CommRingCat.{0})

/-- The structure sheaf `O` of `Spec A_n`, as an `A_n`-module. -/
abbrev unitMod (n : SimplexCategory) : ModuleCat.{0} (A.obj n) := ModuleCat.of (A.obj n) (A.obj n)

/-- The pullback of `O` is `O`. -/
def pullUnit {m n : SimplexCategory} (f : m ⟶ n) :
    (A.baseChange f).obj (unitMod A m) ≅ unitMod A n :=
  letI := (A.map f).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid (A.obj m) (A.obj n) (A.obj n)).toModuleIso

theorem pullUnit_hom_one_tmul {m n : SimplexCategory} (f : m ⟶ n) :
    (pullUnit A f).hom ((1 : A.obj n) ⊗ₜ[A.obj m, (A.map f).hom] (1 : A.obj m)) = 1 := by
  let := (A.map f).hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid_tmul (R := A.obj m) (A := A.obj n) (M := A.obj n)
    (1 : A.obj m) (1 : A.obj n)).trans (one_smul _ _)

variable {A} in
/-- The element `s ⊗ x` of the pullback `f^* M = A_n ⊗_{A_m} M`. -/
abbrev tm {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{0} (A.obj m)} (s : A.obj n)
    (x : M) : (A.baseChange f).obj M :=
  s ⊗ₜ[A.obj m, (A.map f).hom] x

variable {A} in
theorem tm_smul {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{0} (A.obj m)} (s : A.obj n)
    (a : A.obj m) (x : M) : tm f s (a • x) = (A.map f).hom a • tm f s x := by
  let m1 : Module (A.obj m) (A.obj n) := Module.compHom _ (A.map f).hom
  have h1 : tm f s (a • x) = tm f ((A.map f).hom a * s) x := by
    exact (TensorProduct.smul_tmul (R := A.obj m) a s x).symm
  rw [h1]
  exact (ModuleCat.ExtendScalars.smul_tmul (A.map f).hom _ _ _).symm

variable {A} in
theorem ext_one {m n : SimplexCategory} {f : m ⟶ n} {N : ModuleCat.{0} (A.obj n)}
    {α β : (A.baseChange f).obj (unitMod A m) ⟶ N}
    (h : α (tm f 1 (1 : A.obj m)) = β (tm f 1 (1 : A.obj m))) : α = β := by
  ext x
  have hx : tm f 1 x = (A.map f).hom x • tm f 1 (1 : A.obj m) := by
    rw [← tm_smul, smul_eq_mul, mul_one]
  change α (tm f 1 x) = β (tm f 1 x)
  rw [hx, map_smul, map_smul, h]

theorem eqToHom_tmul {R S : Type} [CommRing R] [CommRing S] {φ₁ φ₂ : R →+* S} (e : φ₁ = φ₂)
    (M : ModuleCat.{0} R)
    (h : (ModuleCat.extendScalars φ₁).obj M = (ModuleCat.extendScalars φ₂).obj M)
    (s : S) (x : M) : (eqToHom h).hom (s ⊗ₜ[R, φ₁] x) = s ⊗ₜ[R, φ₂] x := by
  subst e
  rfl

theorem extendScalarsComp_inv_one_tmul {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (M : ModuleCat.{0} R₁) (x : M) :
    (ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app M
        ((1 : R₃) ⊗ₜ[R₂, f₂₃] ((1 : R₂) ⊗ₜ[R₁, f₁₂] x)) =
      (1 : R₃) ⊗ₜ[R₁, f₂₃.comp f₁₂] x := by
  have h := ((ModuleCat.extendScalarsComp f₁₂ f₂₃).app M).hom_inv_id_apply
    ((1 : R₃) ⊗ₜ[R₁, f₂₃.comp f₁₂] x)
  exact (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M x).symm).trans h

variable {A} in
theorem baseChangeComp_hom_tm {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (w : f ≫ g = h) (M : ModuleCat.{0} (A.obj l)) (x : M) :
    (A.baseChangeComp w M).hom (tm g 1 (tm f 1 x)) = tm h 1 x := by
  have e : (A.map g).hom.comp (A.map f).hom = (A.map h).hom := by
    subst w
    exact (congrArg CommRingCat.Hom.hom ((A : SimplexCategory ⥤ CommRingCat).map_comp f g)).symm
  have h0 : (ModuleCat.extendScalars ((A.map g).hom.comp (A.map f).hom)).obj M =
      (ModuleCat.extendScalars (A.map h).hom).obj M :=
    congrArg (fun φ => (ModuleCat.extendScalars φ).obj M) e
  exact (congrArg (eqToHom h0).hom
    (extendScalarsComp_inv_one_tmul (A.map f).hom (A.map g).hom M x)).trans
    (eqToHom_tmul e M h0 1 x)

variable {A} in
theorem baseChangeComp_inv_tm {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (w : f ≫ g = h) (M : ModuleCat.{0} (A.obj l)) (x : M) :
    (A.baseChangeComp w M).inv (tm h 1 x) = tm g 1 (tm f 1 x) := by
  rw [← baseChangeComp_hom_tm w M x]
  exact (A.baseChangeComp w M).hom_inv_id_apply _

variable {A} in
theorem pullUnit_inv_one {m n : SimplexCategory} (f : m ⟶ n) :
    (pullUnit A f).inv (1 : A.obj n) = tm f 1 (1 : A.obj m) := by
  have h := (pullUnit A f).hom_inv_id_apply (tm f 1 (1 : A.obj m))
  rw [pullUnit_hom_one_tmul] at h
  exact h

/-- The cosimplicial ring of functions on the nerve of `BG`: `A_n = O(G^n)`, the coordinate rings
of the action nerve `G^n × Z` of a group `G` acting on the point `Z = Spec ℚ`. -/
def actionNerve (G : Type) [Group G] : CosimplicialObject CommRingCat.{0} :=
  (nerve (SingleObj G)).rightOp ⋙ CommRingCat.coyoneda.flip.obj (CommRingCat.of ℚ)

variable {G : Type} [Group G]

/-- A character `χ : G → ℚˣ` as a unit of `O(G) = A_1`. -/
def characterUnit (χ : G →* ℚˣ) : ((actionNerve G).obj ⦋1⦌)ˣ where
  val := fun x : ComposableArrows (SingleObj G) 1 => ((χ (x.map' 0 1) : ℚˣ) : ℚ)
  inv := fun x : ComposableArrows (SingleObj G) 1 => (((χ (x.map' 0 1))⁻¹ : ℚˣ) : ℚ)
  val_inv := funext fun x : ComposableArrows (SingleObj G) 1 => Units.mul_inv (χ (x.map' 0 1))
  inv_val := funext fun x : ComposableArrows (SingleObj G) 1 => Units.inv_mul (χ (x.map' 0 1))

theorem characterUnit_cocycle (χ : G →* ℚˣ) :
    ((actionNerve G).map (SimplexCategory.δ (n := 1) 1)).hom
        ((characterUnit χ : (actionNerve G).obj ⦋1⦌)) =
      ((actionNerve G).map (SimplexCategory.δ (n := 1) 2)).hom (characterUnit χ) *
        ((actionNerve G).map (SimplexCategory.δ (n := 1) 0)).hom (characterUnit χ) := by
  funext (x : ComposableArrows (SingleObj G) 2)
  change ((χ (x.map' 0 2) : ℚˣ) : ℚ) = (χ (x.map' 0 1) : ℚ) * (χ (x.map' 1 2) : ℚ)
  rw [x.map'_comp 0 1 2, SingleObj.comp_as_mul, map_mul, Units.val_mul, mul_comm]

/-- The sign character of `{±1} = ℤˣ`. -/
def signCharacter : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- Every element of `e^* O` is a multiple of the generator `1 ⊗ 1`. -/
theorem exists_eq_smul_tm {m n : SimplexCategory} (e : m ⟶ n)
    (x : (A.baseChange e).obj (unitMod A m)) : ∃ r : A.obj n, x = r • tm e 1 (1 : A.obj m) := by
  refine ⟨(pullUnit A e).hom x, ?_⟩
  rw [← pullUnit_inv_one, ← map_smul, smul_eq_mul, mul_one]
  exact ((pullUnit A e).hom_inv_id_apply x).symm

/-- The isomorphism `p_{12}^* O ⊗ p_{23}^* O ≅ O ≅ p_{13}^* O` on `Spec A_2` twisted by
multiplication by `c`. -/
def unitMul (c : (A.obj ⦋2⦌)ˣ) :
    (A.baseChange (SimplexCategory.δ 2)).obj (unitMod A ⦋1⦌) ⊗
        (A.baseChange (SimplexCategory.δ 0)).obj (unitMod A ⦋1⦌) ≅
      (A.baseChange (SimplexCategory.δ 1)).obj (unitMod A ⦋1⦌) :=
  (pullUnit A _ ⊗ᵢ pullUnit A _) ≪≫ λ_ (unitMod A ⦋2⦌) ≪≫ (LinearEquiv.smulOfUnit c).toModuleIso ≪≫
    (pullUnit A _).symm

variable {A} in
theorem unitMul_hom_tm (c : (A.obj ⦋2⦌)ˣ) :
    (unitMul A c).hom (tm (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
        tm (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)) =
      (c : A.obj ⦋2⦌) • tm (SimplexCategory.δ 1) 1 (1 : A.obj ⦋1⦌) := by
  change (pullUnit A _).inv ((LinearEquiv.smulOfUnit c) ((λ_ (unitMod A ⦋2⦌)).hom
    ((pullUnit A _ ⊗ᵢ pullUnit A _).hom (tm _ 1 _ ⊗ₜ tm _ 1 _)))) = _
  rw [tensorIso_hom, ModuleCat.MonoidalCategory.tensorHom_tmul, pullUnit_hom_one_tmul,
    pullUnit_hom_one_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (pullUnit A _).inv ((c : A.obj ⦋2⦌) • ((1 : A.obj ⦋2⦌) • (1 : A.obj ⦋2⦌))) = _
  rw [one_smul, map_smul, pullUnit_inv_one]

theorem smul_tmul_moduleCat {R : Type} [CommRing R] {X Y : ModuleCat.{0} R} (r : R) (x : X)
    (y : Y) : ((r • x) ⊗ₜ y : ((X ⊗ Y : ModuleCat.{0} R) : Type)) = r • (x ⊗ₜ y) :=
  (TensorProduct.smul_tmul' r x y).symm

theorem tmul_smul_moduleCat {R : Type} [CommRing R] {X Y : ModuleCat.{0} R} (r : R) (x : X)
    (y : Y) : (x ⊗ₜ (r • y) : ((X ⊗ Y : ModuleCat.{0} R) : Type)) = r • (x ⊗ₜ y) :=
  TensorProduct.tmul_smul r x y

variable {A} in
theorem μIso_hom_tm {m n : SimplexCategory} (f : m ⟶ n) {X Y : ModuleCat.{0} (A.obj m)} (x : X)
    (y : Y) : (Functor.Monoidal.μIso (A.baseChange f) X Y).hom (tm f 1 x ⊗ₜ tm f 1 y) =
      tm f 1 (x ⊗ₜ y) := by
  have hδ : (Functor.Monoidal.μIso (A.baseChange f) X Y).inv (tm f 1 (x ⊗ₜ y)) =
      tm f 1 x ⊗ₜ tm f 1 y :=
    ModuleCat.extendScalars_δ_tmul (A.map f).hom X Y x y
  rw [← hδ]
  exact (Functor.Monoidal.μIso (A.baseChange f) X Y).inv_hom_id_apply _

variable {A} in
theorem mulAt_hom_tm
    (β : (A.baseChange (SimplexCategory.δ 2)).obj (unitMod A ⦋1⦌) ⊗
        (A.baseChange (SimplexCategory.δ 0)).obj (unitMod A ⦋1⦌) ≅
      (A.baseChange (SimplexCategory.δ 1)).obj (unitMod A ⦋1⦌)) (v : A.obj ⦋2⦌)
    (hβ : β.hom (tm (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
        tm (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)) =
      v • tm (SimplexCategory.δ 1) 1 (1 : A.obj ⦋1⦌))
    {n : SimplexCategory} (f : ⦋2⦌ ⟶ n) {a b c : ⦋1⦌ ⟶ n} (ha : SimplexCategory.δ 2 ≫ f = a)
    (hb : SimplexCategory.δ 0 ≫ f = b) (hc : SimplexCategory.δ 1 ≫ f = c) :
    (A.mulAt β f ha hb hc).hom (tm a 1 (1 : A.obj ⦋1⦌) ⊗ₜ tm b 1 (1 : A.obj ⦋1⦌)) =
      (A.map f).hom v • tm c 1 (1 : A.obj ⦋1⦌) := by
  change (A.baseChangeComp hc _).hom ((A.baseChange f).map β.hom
    ((Functor.Monoidal.μIso (A.baseChange f) _ _).hom
      (((A.baseChangeComp ha _).inv ⊗ₘ (A.baseChangeComp hb _).inv)
        (tm a 1 (1 : A.obj ⦋1⦌) ⊗ₜ tm b 1 (1 : A.obj ⦋1⦌))))) = _
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, baseChangeComp_inv_tm, baseChangeComp_inv_tm,
    μIso_hom_tm]
  change (A.baseChangeComp hc _).hom (tm f 1 (β.hom (tm _ 1 _ ⊗ₜ tm _ 1 _))) = _
  rw [hβ, tm_smul, map_smul, baseChangeComp_hom_tm]

variable {A} in
theorem ext_tm₃ {m n : SimplexCategory} {e₁ e₂ e₃ : m ⟶ n} {N : ModuleCat.{0} (A.obj n)}
    {F G : ((A.baseChange e₁).obj (unitMod A m) ⊗ (A.baseChange e₂).obj (unitMod A m)) ⊗
      (A.baseChange e₃).obj (unitMod A m) ⟶ N}
    (h : F (tm e₁ 1 (1 : A.obj m) ⊗ₜ tm e₂ 1 (1 : A.obj m) ⊗ₜ tm e₃ 1 (1 : A.obj m)) =
      G (tm e₁ 1 (1 : A.obj m) ⊗ₜ tm e₂ 1 (1 : A.obj m) ⊗ₜ tm e₃ 1 (1 : A.obj m))) : F = G := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  obtain ⟨r, rfl⟩ := exists_eq_smul_tm A e₁ x
  obtain ⟨s, rfl⟩ := exists_eq_smul_tm A e₂ y
  obtain ⟨t, rfl⟩ := exists_eq_smul_tm A e₃ z
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

/-- The object of `G(V)` given by `O` with multiplication twisted by a unit `c ∈ A_2ˣ`
satisfying the multiplicative `2`-cocycle condition. -/
def unitMultiplicativeLineBundle (c : (A.obj ⦋2⦌)ˣ)
    (hc : (A.map (SimplexCategory.δ (n := 2) 3)).hom (c : A.obj ⦋2⦌) *
        (A.map (SimplexCategory.δ (n := 2) 1)).hom c =
      (A.map (SimplexCategory.δ (n := 2) 0)).hom c *
        (A.map (SimplexCategory.δ (n := 2) 2)).hom c) :
    A.MultiplicativeLineBundle where
  R := unitMod A ⦋1⦌
  invertible := inferInstanceAs (Module.Invertible (A.obj ⦋1⦌) (A.obj ⦋1⦌))
  β := unitMul A c
  assoc := by
    apply ext_tm₃
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, mulAt_hom_tm _ _ (unitMul_hom_tm c),
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, mulAt_hom_tm _ _ (unitMul_hom_tm c),
      smul_tmul_moduleCat, tmul_smul_moduleCat, map_smul, map_smul,
      mulAt_hom_tm _ _ (unitMul_hom_tm c), mulAt_hom_tm _ _ (unitMul_hom_tm c), smul_smul,
      smul_smul, hc]

variable {G : Type} [Group G]

/-- A function `σ : G × G → ℚˣ` as a unit of `O(G²) = A_2`. -/
def cocycleUnit (σ : G → G → ℚˣ) : ((actionNerve G).obj ⦋2⦌)ˣ where
  val := fun x : ComposableArrows (SingleObj G) 2 => ((σ (x.map' 0 1) (x.map' 1 2) : ℚˣ) : ℚ)
  inv := fun x : ComposableArrows (SingleObj G) 2 => (((σ (x.map' 0 1) (x.map' 1 2))⁻¹ : ℚˣ) : ℚ)
  val_inv := funext fun x : ComposableArrows (SingleObj G) 2 =>
    Units.mul_inv (σ (x.map' 0 1) (x.map' 1 2))
  inv_val := funext fun x : ComposableArrows (SingleObj G) 2 =>
    Units.inv_mul (σ (x.map' 0 1) (x.map' 1 2))

theorem cocycleUnit_cocycle (σ : G → G → ℚˣ)
    (hσ : ∀ g h k : G, σ g h * σ (h * g) k = σ h k * σ g (k * h)) :
    ((actionNerve G).map (SimplexCategory.δ (n := 2) 3)).hom
        ((cocycleUnit σ : (actionNerve G).obj ⦋2⦌)) *
        ((actionNerve G).map (SimplexCategory.δ (n := 2) 1)).hom (cocycleUnit σ) =
      ((actionNerve G).map (SimplexCategory.δ (n := 2) 0)).hom (cocycleUnit σ) *
        ((actionNerve G).map (SimplexCategory.δ (n := 2) 2)).hom (cocycleUnit σ) := by
  funext (x : ComposableArrows (SingleObj G) 3)
  change ((σ (x.map' 0 1) (x.map' 1 2) : ℚˣ) : ℚ) * (σ (x.map' 0 2) (x.map' 2 3) : ℚ) =
    (σ (x.map' 1 2) (x.map' 2 3) : ℚ) * (σ (x.map' 0 1) (x.map' 1 3) : ℚ)
  rw [x.map'_comp 0 1 2, x.map'_comp 1 2 3, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
    ← Units.val_mul, ← Units.val_mul, hσ]

/-- The `2`-cocycle `(-1)^{ab}` of `{±1} = ℤˣ` with values in `ℚˣ` (a nonzero class:
`-1` is not a square in `ℚ`). -/
def signCocycle (g h : ℤˣ) : ℚˣ := if g = -1 ∧ h = -1 then -1 else 1

theorem signCocycle_cocycle (g h k : ℤˣ) :
    signCocycle g h * signCocycle (h * g) k = signCocycle h k * signCocycle g (k * h) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    rcases Int.units_eq_one_or k with rfl | rfl <;> simp [signCocycle, Units.ext_iff]

/-- The object of `G(V)` for `V⟨•⟩` the action nerve of `{±1}` on the point: `O` with
multiplication twisted by the `2`-cocycle `(-1)^{ab}`.
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
def signMultiplicativeLineBundle : (actionNerve ℤˣ).MultiplicativeLineBundle :=
  unitMultiplicativeLineBundle _ (cocycleUnit signCocycle)
    (cocycleUnit_cocycle signCocycle signCocycle_cocycle)

variable {A} in
theorem baseChange_smulOfUnit_tm {m n : SimplexCategory} (f : m ⟶ n) (u : (A.obj m)ˣ) :
    (A.baseChange f).map (LinearEquiv.smulOfUnit u).toModuleIso.hom
        (tm f 1 (1 : A.obj m)) =
      (A.map f).hom (u : A.obj m) • tm f 1 (1 : A.obj m) := by
  change tm f 1 (M := unitMod A m) ((u : A.obj m) • (1 : A.obj m)) = _
  rw [tm_smul]

variable {A} in
theorem ext_tm₂ {m n : SimplexCategory} {e₁ e₂ : m ⟶ n} {N : ModuleCat.{0} (A.obj n)}
    {F G : (A.baseChange e₁).obj (unitMod A m) ⊗ (A.baseChange e₂).obj (unitMod A m) ⟶ N}
    (h : F (tm e₁ 1 (1 : A.obj m) ⊗ₜ tm e₂ 1 (1 : A.obj m)) =
      G (tm e₁ 1 (1 : A.obj m) ⊗ₜ tm e₂ 1 (1 : A.obj m))) : F = G := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  obtain ⟨r, rfl⟩ := exists_eq_smul_tm A e₁ x
  obtain ⟨s, rfl⟩ := exists_eq_smul_tm A e₂ y
  rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

/-- The morphism `(O, c) ⟶ (O, c')` of `G(V)` given by multiplication by a unit `u ∈ A_1ˣ` with
`d_2 u · d_0 u · c' = c · d_1 u`. -/
def unitMulHom (c c' : (A.obj ⦋2⦌)ˣ) (hc hc') (u : (A.obj ⦋1⦌)ˣ)
    (hu : (A.map (SimplexCategory.δ (n := 1) 2)).hom (u : A.obj ⦋1⦌) *
        ((A.map (SimplexCategory.δ (n := 1) 0)).hom (u : A.obj ⦋1⦌) * (c' : A.obj ⦋2⦌)) =
      (c : A.obj ⦋2⦌) * (A.map (SimplexCategory.δ (n := 1) 1)).hom (u : A.obj ⦋1⦌)) :
    CosimplicialObject.MultiplicativeLineBundle.Hom A (unitMultiplicativeLineBundle A c hc)
      (unitMultiplicativeLineBundle A c' hc') where
  iso := (LinearEquiv.smulOfUnit u).toModuleIso
  comm := by
    dsimp only [unitMultiplicativeLineBundle]
    apply ext_tm₂
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, baseChange_smulOfUnit_tm,
      baseChange_smulOfUnit_tm, smul_tmul_moduleCat, tmul_smul_moduleCat, map_smul, map_smul,
      unitMul_hom_tm, unitMul_hom_tm, map_smul, baseChange_smulOfUnit_tm, smul_smul, smul_smul,
      smul_smul, mul_assoc, hu]

/-- The automorphism of `signMultiplicativeLineBundle` (the object `(O, (-1)^{ab})` of `G(V)` on
the action nerve of `{±1}`) given by multiplication by the sign character `χ ∈ O(G)ˣ`, a
`1`-cocycle; it is not the identity.
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
def signMultiplicativeLineBundleAut :
    CosimplicialObject.MultiplicativeLineBundle.Hom (actionNerve ℤˣ)
      signMultiplicativeLineBundle signMultiplicativeLineBundle :=
  unitMulHom _ _ _ _ _ (characterUnit signCharacter) (by
    rw [characterUnit_cocycle]
    ring)

/-- `signMultiplicativeLineBundleAut` is not the identity of `signMultiplicativeLineBundle`. -/
theorem signMultiplicativeLineBundleAut_ne_id :
    signMultiplicativeLineBundleAut.iso ≠ Iso.refl _ := by
  intro h
  have h1 := congrArg (fun e : signMultiplicativeLineBundle.R ≅ signMultiplicativeLineBundle.R =>
    ModuleCat.Hom.hom e.hom (1 : (actionNerve ℤˣ).obj ⦋1⦌)) h
  have h2 := congrFun h1 (ComposableArrows.mk₁ (C := SingleObj ℤˣ) (X₀ := SingleObj.star _)
    (X₁ := SingleObj.star _) (-1 : ℤˣ))
  change ((signCharacter (-1) : ℚˣ) : ℚ) * 1 = 1 at h2
  norm_num [signCharacter] at h2

end Linearization

section Gerbe

universe v' u' v u

open Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})

/-- The pullback along `𝟙 S` is the identity, up to `mapId`. -/
def pullIdIso (S : C) : (F.map (𝟙 S).op.toLoc).toFunctor ≅ 𝟭 _ :=
  Cat.Hom.toNatIso (F.mapId' (𝟙 S).op.toLoc (by simp))

omit [Category.{v} C] in
theorem conj_idIso {X : Type*} [Category X] {G : X ⥤ X} (e : G ≅ 𝟭 X) {M N : X}
    (g : G.obj M ⟶ G.obj N) :
    e.hom.app M ≫ (𝟭 X).map (e.inv.app M ≫ g ≫ e.hom.app N) ≫ e.inv.app N = g := by
  simp

/-- Descent along the single arrow `𝟙 S` is effective. -/
theorem isEquivalence_toDescentData_id (S : C) :
    (F.toDescentData (fun _ : Unit => 𝟙 S)).IsEquivalence := by
  let e := pullIdIso F S
  have ff : (F.toDescentData (fun _ : Unit => 𝟙 S)).FullyFaithful :=
    { preimage := fun {M N} ψ => e.inv.app M ≫ ψ.hom () ≫ e.hom.app N
      map_preimage := fun {M N} ψ => by
        ext ⟨⟩
        refine (NatIso.naturality_2 e _).symm.trans ?_
        exact conj_idIso e (ψ.hom ())
      preimage_map := fun {M N} φ => by
        change e.inv.app M ≫ (F.map (𝟙 S).op.toLoc).toFunctor.map φ ≫ e.hom.app N = φ
        rw [e.hom.naturality]
        exact e.inv_hom_id_app_assoc M φ }
  have : (F.toDescentData (fun _ : Unit => 𝟙 S)).EssSurj :=
    ⟨fun D => ⟨D.obj (), ⟨DescentData.isoMk (fun _ => e.app (D.obj ())) (by
      rintro Y q ⟨⟩ ⟨⟩ f₁ f₂ hf₁ hf₂
      rw [Category.comp_id] at hf₁ hf₂
      subst hf₁ hf₂
      have h := ((F.toDescentData fun _ : Unit => 𝟙 S).obj (D.obj ())).hom_self f₂ (i := ())
        f₂ (Category.comp_id _)
      rw [D.hom_self f₂ f₂ (Category.comp_id _)]
      simp only [h, Category.id_comp, Category.comp_id])⟩⟩⟩
  have := ff.full
  have := ff.faithful
  exact { }

/-- Every pseudofunctor is a stack for the trivial topology. -/
theorem isStack_bot : F.IsStack (⊥ : GrothendieckTopology C) :=
  IsStack.of_isStackFor fun S R hR => by
    rw [GrothendieckTopology.bot_covering] at hR
    subst hR
    rw [F.isStackFor_iff_of_sieve_eq (R' := Presieve.ofArrows _ (fun _ : Unit => 𝟙 S)) (by
      rw [Sieve.generate_sieve, eq_comm, ← Sieve.id_mem_iff_eq_top]
      exact ⟨S, 𝟙 S, 𝟙 S, Presieve.ofArrows.mk (), Category.comp_id _⟩),
      isStackFor_ofArrows_iff]
    exact isEquivalence_toDescentData_id F S

attribute [local instance] uliftCategory

/-- The one-object groupoid `BG` of a group, in `Cat.{0, 1}`. -/
abbrev classifyingCat (G : Type) [Group G] : Cat.{0, 1} := Cat.of (ULift.{1} (SingleObj G))

/-- A morphism of `BG` as an element of `G`. -/
def toG {G : Type} [Group G] {X Y : classifyingCat G} (f : X ⟶ Y) : G := f

/-- An element of `G` as a morphism of `BG`. -/
def ofG {G : Type} [Group G] (X Y : classifyingCat G) (g : G) : X ⟶ Y := g

/-- `Aut(⋆) ≃ G` in `BG` (for `G` commutative, so that the two orders of composition agree). -/
def classifyingAut (G : Type) [CommGroup G] (E : classifyingCat G) : G ≃* Aut E :=
  (toUnits.trans (Units.toAut G)).trans
    { toFun := fun i => ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
      invFun := fun i => ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

theorem classifyingCat_eq (G : Type) [Group G] (E E' : classifyingCat G) : E = E' := by
  cases E
  cases E'
  rfl

variable (C) in
/-- The classifying gerbe `BG` of a commutative group `G` for the trivial topology on `C`: the
constant stack with fibre `BG`, banded by the constant sheaf `G`. -/
def classifyingGerbe (G : Type) [CommGroup G] :
    BandedGerbe.{u, v, 0, 0} (⊥ : GrothendieckTopology C)
      ((Functor.const Cᵒᵖ).obj (CommGrpCat.of G)) where
  F := ((Functor.const Cᵒᵖ).obj (classifyingCat G)).toPseudofunctor'
  isStack := isStack_bot _
  isGroupoid _ := ⟨fun {X Y} f => ⟨⟨ofG Y X (toG f)⁻¹, by
    change (toG f)⁻¹ * toG f = 1
    exact inv_mul_cancel _, by
    change toG f * (toG f)⁻¹ = 1
    exact mul_inv_cancel _⟩⟩⟩
  band _ E := classifyingAut G E
  band_natural _ E E' e a := by
    apply Iso.ext
    change (show G from a) = toG e.hom * (show G from a) * toG e.inv
    have h : toG e.hom * toG e.inv = 1 := e.inv_hom_id
    rw [mul_comm (toG e.hom), mul_assoc, h, mul_one]
  band_map _ _ _ := rfl
  locally_nonempty _ := ⟨⊤, GrothendieckTopology.top_mem _ _,
    fun _ _ _ => ⟨(ULift.up (SingleObj.star G) : classifyingCat G)⟩⟩
  locally_connected _ E E' := ⟨⊤, GrothendieckTopology.top_mem _ _,
    fun _ _ _ => ⟨eqToIso (by rw [classifyingCat_eq G E E'])⟩⟩

end Gerbe

/-- The classifying gerbe `B{±1}` on the two-point poset `Fin 2` with the trivial topology,
banded by the constant sheaf `{±1} = ℤˣ`. -/
def signGerbe : BandedGerbe.{0, 0, 0, 0} (⊥ : GrothendieckTopology (Fin 2))
    ((Functor.const (Fin 2)ᵒᵖ).obj (CommGrpCat.of ℤˣ)) :=
  classifyingGerbe (Fin 2) ℤˣ

section TorsorGerbe

open TopologicalSpace

/-- For the pseudofunctor of a strict functor to `Cat`, the components of `mapComp'` are
`eqToHom`s. -/
theorem exists_mapComp'_hom_app {I : Type*} [Category I] (F : I ⥤ Cat)
    {a b c : LocallyDiscrete I} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) E :
    ∃ p, (F.toPseudofunctor'.mapComp' f g fg h).hom.toNatTrans.app E = eqToHom p := by
  subst h
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  simp only [Functor.toPseudofunctor'_mapComp, eqToIso.hom]
  erw [Cat.eqToHom_app]
  exact ⟨congrArg (fun φ : F.obj a.as ⟶ F.obj c.as => φ.toFunctor.obj E) (F.map_comp f g), rfl⟩

/-- The inverse form of `exists_mapComp'_hom_app`. -/
theorem exists_mapComp'_inv_app {I : Type*} [Category I] (F : I ⥤ Cat)
    {a b c : LocallyDiscrete I} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) E :
    ∃ p, (F.toPseudofunctor'.mapComp' f g fg h).inv.toNatTrans.app E = eqToHom p := by
  subst h
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  simp only [Functor.toPseudofunctor'_mapComp, eqToIso.inv]
  erw [Cat.eqToHom_app]
  exact ⟨(congrArg (fun φ : F.obj a.as ⟶ F.obj c.as => φ.toFunctor.obj E)
    (F.map_comp f g)).symm, rfl⟩

attribute [local instance] uliftCategory

variable (X : Type) [TopologicalSpace X] (G : Type) [CommGroup G]

/-- Restriction `G^V → G^U` of `G`-valued functions along `U ≤ V`. -/
def restrictHom {U V : Opens X} (h : U ≤ V) : (V → G) →* (U → G) where
  toFun a x := a ⟨x.1, h x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The sheaf `U ↦ G^U` of `G`-valued functions on `X` (for `X` discrete: the constant sheaf
`G`), as a presheaf of commutative groups on `Opens X`. -/
def functionsPresheaf : (Opens X)ᵒᵖ ⥤ CommGrpCat.{0} where
  obj U := CommGrpCat.of (U.unop → G)
  map f := CommGrpCat.ofHom (restrictHom X G f.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X G} in
/-- The functor `BM ⥤ BN` induced by a group homomorphism `M →* N`. -/
def classifyingMap {M N : Type} [Group M] [Group N] (φ : M →* N) :
    classifyingCat M ⥤ classifyingCat N where
  obj _ := ULift.up (SingleObj.star N)
  map f := ofG _ _ (φ (toG f))
  map_id _ := φ.map_one
  map_comp f g := φ.map_mul (toG g) (toG f)

/-- `U ↦ B(G^U)`, the one-object groupoid of the trivial `G`-torsor on `U`, with restriction. -/
def torsorFunctor : (Opens X)ᵒᵖ ⥤ Cat.{0, 1} where
  obj U := classifyingCat (U.unop → G)
  map f := (classifyingMap (restrictHom X G f.unop.le)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `U ↦ B(G^U)` as a pseudofunctor on `LocallyDiscrete (Opens X)ᵒᵖ`. -/
abbrev torsorPseudofunctor := (torsorFunctor X G).toPseudofunctor'

variable {X G}

/-- A morphism of `B(G^Y)` as a function `Y → G`. -/
def ev {Y : Opens X} {E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩} (φ : E ⟶ E') : Y → G := φ

/-- A function `Y → G` as a morphism of `B(G^Y)`. -/
def ofEv {Y : Opens X} (E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩) (a : Y → G) : E ⟶ E' := a

theorem ev_injective {Y : Opens X} {E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩}
    {φ ψ : E ⟶ E'} (h : ev φ = ev ψ) : φ = ψ := h

theorem ev_comp {Y : Opens X} {E E' E'' : (torsorPseudofunctor X G).obj ⟨op Y⟩} (φ : E ⟶ E')
    (ψ : E' ⟶ E'') : ev (φ ≫ ψ) = ev ψ * ev φ := rfl

theorem ev_eqToHom {Y : Opens X} {E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩} (p : E = E') :
    ev (eqToHom p) = 1 := by
  subst p; rfl

theorem ev_map {Y Y' : Opens X} (f : Y' ⟶ Y) {E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩}
    (φ : E ⟶ E') (y : Y') :
    ev (((torsorPseudofunctor X G).map f.op.toLoc).toFunctor.map φ) y = ev φ ⟨y.1, f.le y.2⟩ :=
  rfl

theorem ev_mapComp'_hom {a b c : LocallyDiscrete (Opens X)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (fg : a ⟶ c) (h : f ≫ g = fg) E :
    ev (((torsorPseudofunctor X G).mapComp' f g fg h).hom.toNatTrans.app E) = 1 := by
  obtain ⟨p, hp⟩ := exists_mapComp'_hom_app (torsorFunctor X G) f g fg h E
  rw [hp]
  exact ev_eqToHom p

theorem ev_mapComp'_inv {a b c : LocallyDiscrete (Opens X)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (fg : a ⟶ c) (h : f ≫ g = fg) E :
    ev (((torsorPseudofunctor X G).mapComp' f g fg h).inv.toNatTrans.app E) = 1 := by
  obtain ⟨p, hp⟩ := exists_mapComp'_inv_app (torsorFunctor X G) f g fg h E
  rw [hp]
  exact ev_eqToHom p

theorem ev_ofEv {Y : Opens X} (E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩) (a : Y → G) :
    ev (ofEv E E' a) = a := rfl

theorem ev_id {Y : Opens X} (E : (torsorPseudofunctor X G).obj ⟨op Y⟩) : ev (𝟙 E) = 1 := rfl

/-- A function `Y → G` as an isomorphism of `B(G^Y)`. -/
def isoOfEv {Y : Opens X} (E E' : (torsorPseudofunctor X G).obj ⟨op Y⟩) (a : Y → G) : E ≅ E' where
  hom := ofEv E E' a
  inv := ofEv E' E a⁻¹
  hom_inv_id := ev_injective (by rw [ev_comp, ev_ofEv, ev_ofEv, inv_mul_cancel, ev_id])
  inv_hom_id := ev_injective (by rw [ev_comp, ev_ofEv, ev_ofEv, mul_inv_cancel, ev_id])

theorem ev_pullHom {X₁ X₂ Y Y' : Opens X} {M₁ : (torsorPseudofunctor X G).obj ⟨op X₁⟩}
    {M₂ : (torsorPseudofunctor X G).obj ⟨op X₂⟩} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((torsorPseudofunctor X G).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((torsorPseudofunctor X G).map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (y : Y') :
    ev (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ g gf₁ gf₂ h₁ h₂) y =
      ev φ ⟨y.1, g.le y.2⟩ := by
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, ev_comp, ev_mapComp'_hom,
    ev_mapComp'_inv, Pi.mul_apply, Pi.one_apply, one_mul, mul_one]
  rfl

section Descent

variable {U : Opens X} {ι : Type*} {V : ι → Opens X} (f : ∀ i, V i ⟶ U)

theorem ev_ofObj_hom (E : (torsorPseudofunctor X G).obj ⟨op U⟩) {Y : Opens X} (q : Y ⟶ U)
    {i₁ i₂ : ι} (f₁ : Y ⟶ V i₁) (f₂ : Y ⟶ V i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ev (((torsorPseudofunctor X G).toDescentData f).obj E |>.hom q f₁ f₂ hf₁ hf₂) = 1 := by
  change ev (_ ≫ _) = 1
  exact (ev_comp _ _).trans ((congrArg₂ (· * ·) (ev_mapComp'_hom _ _ _ _ _)
    (ev_mapComp'_inv _ _ _ _ _)).trans (one_mul 1))

variable {f}

/-- The value of a descent datum's gluing function at a point does not depend on the open
on which it is read. -/
theorem ev_hom_eq (D : (torsorPseudofunctor X G).DescentData f) {Y Y' : Opens X} (q : Y ⟶ U)
    (q' : Y' ⟶ U) {i₁ i₂ : ι} (f₁ : Y ⟶ V i₁) (f₂ : Y ⟶ V i₂) (f₁' : Y' ⟶ V i₁)
    (f₂' : Y' ⟶ V i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hf₁' : f₁' ≫ f i₁ = q')
    (hf₂' : f₂' ≫ f i₂ = q') (y : Y) (y' : Y') (hy : y.1 = y'.1) :
    ev (D.hom q f₁ f₂ hf₁ hf₂) y = ev (D.hom q' f₁' f₂' hf₁' hf₂') y' := by
  have key : ∀ {Y Y' : Opens X} (g : Y' ⟶ Y) (q : Y ⟶ U) (q' : Y' ⟶ U) (f₁ : Y ⟶ V i₁)
      (f₂ : Y ⟶ V i₂) (f₁' : Y' ⟶ V i₁) (f₂' : Y' ⟶ V i₂) (hf₁ : f₁ ≫ f i₁ = q)
      (hf₂ : f₂ ≫ f i₂ = q) (hf₁' : f₁' ≫ f i₁ = q') (hf₂' : f₂' ≫ f i₂ = q') (y : Y'),
      ev (D.hom q' f₁' f₂' hf₁' hf₂') y = ev (D.hom q f₁ f₂ hf₁ hf₂) ⟨y.1, g.le y.2⟩ := by
    intro Y Y' g q q' f₁ f₂ f₁' f₂' hf₁ hf₂ hf₁' hf₂' y
    rw [← D.pullHom_hom g q q' (Subsingleton.elim _ _) f₁ f₂ hf₁ hf₂ f₁' f₂'
      (Subsingleton.elim _ _) (Subsingleton.elim _ _), ev_pullHom]
  have hm : y.1 ∈ Y ⊓ Y' := ⟨y.2, hy ▸ y'.2⟩
  rw [key (homOfLE inf_le_left) q (homOfLE inf_le_left ≫ q) f₁ f₂ (homOfLE inf_le_left ≫ f₁)
      (homOfLE inf_le_left ≫ f₂) hf₁ hf₂ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      ⟨y.1, hm⟩ |>.symm,
    key (homOfLE inf_le_right) q' (homOfLE inf_le_left ≫ q) f₁' f₂'
      (homOfLE inf_le_left ≫ f₁) (homOfLE inf_le_left ≫ f₂) hf₁' hf₂'
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) ⟨y.1, hm⟩]
  exact congrArg _ (Subtype.ext hy)

theorem isEquivalence_toDescentData (f : ∀ i, V i ⟶ U) (hcov : ∀ x ∈ U, ∃ i, x ∈ V i) :
    ((torsorPseudofunctor X G).toDescentData f).IsEquivalence := by
  choose c hc using fun x : U => hcov x.1 x.2
  have faithful : ((torsorPseudofunctor X G).toDescentData f).Faithful := ⟨fun {E E'} a b h => by
    apply ev_injective
    funext x
    exact congrArg (fun φ => ev (Pseudofunctor.DescentData.Hom.hom φ (c x)) ⟨x.1, hc x⟩) h⟩
  have full : ((torsorPseudofunctor X G).toDescentData f).Full := ⟨fun {E E'} ψ => by
    refine ⟨ofEv E E' fun x => ev (ψ.hom (c x)) ⟨x.1, hc x⟩, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    apply ev_injective
    funext y
    have hm : y.1 ∈ V (c ⟨y.1, (f i).le y.2⟩) ⊓ V i := ⟨hc _, y.2⟩
    have h := congrArg (fun φ => ev φ ⟨y.1, hm⟩)
      (ψ.comm (homOfLE (inf_le_right.trans (f i).le)) (homOfLE inf_le_left) (homOfLE inf_le_right)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    change ev (_ ≫ _) _ = ev (_ ≫ _) _ at h
    rw [ev_comp, ev_comp, ev_ofObj_hom, ev_ofObj_hom, Pi.mul_apply, Pi.mul_apply, Pi.one_apply,
      one_mul, mul_one, ev_map, ev_map] at h
    exact h⟩
  have essSurj : ((torsorPseudofunctor X G).toDescentData f).EssSurj := ⟨fun D => by
    let h : ∀ i, V i → G := fun i y => ev (D.hom (homOfLE (inf_le_right.trans (f i).le))
      (homOfLE (inf_le_left : V (c ⟨y.1, (f i).le y.2⟩) ⊓ V i ≤ _)) (homOfLE inf_le_right)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)) ⟨y.1, hc _, y.2⟩
    refine ⟨ULift.up (SingleObj.star _),
      ⟨Pseudofunctor.DescentData.isoMk (fun i => isoOfEv _ _ (h i)) ?_⟩⟩
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    apply ev_injective
    funext y
    rw [ev_comp, ev_comp, Pi.mul_apply, Pi.mul_apply]
    erw [ev_ofObj_hom]
    rw [Pi.one_apply, mul_one, ev_map, ev_map]
    let k := c ⟨y.1, q.le y.2⟩
    have hy : y.1 ∈ Y ⊓ V k := ⟨y.2, hc _⟩
    have h3 := congrArg (fun φ => ev φ ⟨y.1, hy⟩)
      (D.hom_comp (homOfLE (inf_le_left.trans q.le) : Y ⊓ V k ⟶ U) (i₁ := k) (i₂ := i₁)
        (i₃ := i₂) (homOfLE inf_le_right) (homOfLE inf_le_left ≫ f₁) (homOfLE inf_le_left ≫ f₂)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    change ev (_ ≫ _) _ = _ at h3
    rw [ev_comp, Pi.mul_apply] at h3
    have eA := ev_hom_eq D q (homOfLE (inf_le_left.trans q.le) : Y ⊓ V k ⟶ U) f₁ f₂
      (homOfLE inf_le_left ≫ f₁) (homOfLE inf_le_left ≫ f₂) hf₁ hf₂ (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) y ⟨y.1, hy⟩ rfl
    have eB := ev_hom_eq D (homOfLE (inf_le_right.trans (f i₁).le) : V k ⊓ V i₁ ⟶ U)
      (homOfLE (inf_le_left.trans q.le) : Y ⊓ V k ⟶ U) (homOfLE inf_le_left)
      (homOfLE inf_le_right) (homOfLE inf_le_right) (homOfLE inf_le_left ≫ f₁)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) ⟨y.1, hc _, f₁.le y.2⟩ ⟨y.1, hy⟩ rfl
    have eC := ev_hom_eq D (homOfLE (inf_le_right.trans (f i₂).le) : V k ⊓ V i₂ ⟶ U)
      (homOfLE (inf_le_left.trans q.le) : Y ⊓ V k ⟶ U) (homOfLE inf_le_left)
      (homOfLE inf_le_right) (homOfLE inf_le_right) (homOfLE inf_le_left ≫ f₂)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) ⟨y.1, hc _, f₂.le y.2⟩ ⟨y.1, hy⟩ rfl
    exact (congrArg₂ (· * ·) eA eB).trans (h3.trans eC.symm)⟩
  exact { }

end Descent

variable (X G)

/-- `U ↦ B(G^U)` is a stack for the topology of open covers: descent data glue pointwise. -/
theorem torsorPseudofunctor_isStack :
    (torsorPseudofunctor X G).IsStack (Opens.grothendieckTopology X) :=
  Pseudofunctor.IsStack.of_isStackFor fun U R hR => by
    rw [Pseudofunctor.isStackFor_iff]
    exact isEquivalence_toDescentData _ fun x hx => by
      obtain ⟨V, f, hf, hxV⟩ := hR x hx
      exact ⟨Presieve.categoryMk _ f hf, hxV⟩

/-- The gerbe of `G`-torsors `U ↦ B(G^U)` on the open-cover site of `X`, banded by `G^U`
(Giraud's trivial gerbe `BA` for `A = G^U`). -/
def torsorGerbe : BandedGerbe.{0, 0, 0, 0} (Opens.grothendieckTopology X)
    (functionsPresheaf X G) where
  F := torsorPseudofunctor X G
  isStack := torsorPseudofunctor_isStack X G
  isGroupoid _ := ⟨fun f => (isoOfEv _ _ (ev f)).isIso_hom⟩
  band U E := classifyingAut (U → G) E
  band_natural U E E' e a := by
    apply Iso.ext
    change (show U → G from a) = ev e.hom * (show U → G from a) * ev e.inv
    have h : ev e.hom * ev e.inv = 1 := congrArg ev e.inv_hom_id
    rw [mul_comm (ev e.hom), mul_assoc, h, mul_one]
  band_map _ _ _ := rfl
  locally_nonempty _ := ⟨⊤, GrothendieckTopology.top_mem _ _,
    fun _ _ _ => ⟨ULift.up (SingleObj.star _)⟩⟩
  locally_connected _ E E' := ⟨⊤, GrothendieckTopology.top_mem _ _,
    fun _ _ _ => ⟨eqToIso (classifyingCat_eq _ _ _)⟩⟩

/-- The gerbe of `{±1}`-torsors on the discrete two-point space `Bool`, for the topology of open
covers (`{true}`, `{false}` cover `Bool`), banded by the constant sheaf `{±1} = ℤˣ`.
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
def boolSignTorsorGerbe : BandedGerbe.{0, 0, 0, 0} (Opens.grothendieckTopology Bool)
    (functionsPresheaf Bool ℤˣ) :=
  torsorGerbe Bool ℤˣ

/-- The site of `boolSignTorsorGerbe` has a covering sieve other than `⊤`: the sieve of proper
opens of `Bool` covers. -/
theorem grothendieckTopology_bool_ne_bot : Opens.grothendieckTopology Bool ≠ ⊥ := by
  intro h
  let S : Sieve (⊤ : Opens Bool) :=
    { arrows := fun V _ => V ≠ ⊤
      downward_closed := fun {V W} _ hV g hW => hV (top_le_iff.1 (hW ▸ g.le)) }
  have hS : S ∈ Opens.grothendieckTopology Bool ⊤ := fun x _ =>
    ⟨⟨{x}, isOpen_discrete _⟩, homOfLE le_top, fun h' => by
      have : (!x) ∈ ((⊤ : Opens Bool) : Set Bool) := trivial
      rw [← h'] at this
      simp at this, Set.mem_singleton x⟩
  rw [h, GrothendieckTopology.bot_covering] at hS
  exact (hS ▸ (trivial : (⊤ : Sieve (⊤ : Opens Bool)).arrows (𝟙 _)) : S.arrows (𝟙 _)) rfl

end TorsorGerbe

section LinearizedSheaf

open Limits CartesianMonoidalCategory MonObj _root_.AlgebraicGeometry
  _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules
  (unitTwist pullbackIsoComp_unitTwist pullbackCongr_unit unitTwist_inj unitTwist_trans)
open scoped TensorProduct

theorem pullU_comp {X Y W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ W) (u : Γ(W, ⊤)ˣ) :
    Modules.pullUnit (f ≫ g) u = Modules.pullUnit f (Modules.pullUnit g u) := rfl

theorem pullU_one {X Y : Scheme.{0}} (f : X ⟶ Y) : Modules.pullUnit f 1 = 1 := map_one _

theorem pullU_mul {X Y : Scheme.{0}} (f : X ⟶ Y) (u v : Γ(Y, ⊤)ˣ) :
    Modules.pullUnit f (u * v) = Modules.pullUnit f u * Modules.pullUnit f v := map_mul _ _ _

theorem pullU_over {S : Scheme.{0}} {X Y W : Over S} {f : X ⟶ Y} {g : Y ⟶ W} {h : X ⟶ W}
    (w : f ≫ g = h) (u : Γ(W.left, ⊤)ˣ) :
    Modules.pullUnit f.left (Modules.pullUnit g.left u) = Modules.pullUnit h.left u := by
  rw [← pullU_comp, ← Over.comp_left, w]

variable {S : Scheme.{0}} (G Z : Over S) [GrpObj G] [ModObj G Z]

/-- `𝒪_Z` linearized by a character `χ` of `G` (a unit of `Γ(G, ⊤)` with `e^* χ = 1` and
`m^* χ = pr₁^* χ · pr₂^* χ`): `φ : σ^* 𝒪 ≅ 𝒪 ≅ pr₂^* 𝒪` is multiplication by `pr₁^* χ` on
`G ×_S Z`. -/
def characterLinearization (χ : Γ(G.left, ⊤)ˣ) (h1 : Modules.pullUnit η[G].left χ = 1)
    (hm : Modules.pullUnit μ[G].left χ =
      Modules.pullUnit (fst G G).left χ * Modules.pullUnit (snd G G).left χ) :
    LinearizedInvertibleSheaf G Z where
  L := SheafOfModules.unit Z.left.ringCatSheaf
  locallyTrivial _ := ⟨⊤, trivial, ⟨Modules.restrictUnitIso _⟩⟩
  iso := unitTwist (γ[G, Z] : G ⊗ Z ⟶ Z).left (snd G Z).left
    (Modules.pullUnit (fst G Z).left χ)
  iso_unit := by
    rw [pullbackIsoComp_unitTwist, pullbackCongr_unit]
    refine (unitTwist_inj _ _).2 ?_
    rw [pullU_over (h := toUnit Z ≫ η[G]) (by simp), Over.comp_left, pullU_comp, h1, pullU_one]
  iso_cocycle := by
    rw [pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist,
      pullbackCongr_unit, pullbackCongr_unit, pullbackCongr_unit, unitTwist_trans,
      unitTwist_trans, unitTwist_trans, unitTwist_trans, _root_.one_mul, _root_.one_mul,
      _root_.mul_one]
    refine (unitTwist_inj _ _).2 ?_
    have ha : (α_ G G Z).inv ≫ fst (G ⊗ G) Z = G ◁ fst G Z := by ext <;> simp
    rw [pullU_over (h := G ◁ fst G Z ≫ μ[G]) (by simp [reassoc_of% ha]), Over.comp_left,
      pullU_comp, hm, pullU_mul, pullU_over (h := fst G (G ⊗ Z)) (by simp),
      pullU_over (h := snd G (G ⊗ Z) ≫ fst G Z) (by simp),
      pullU_over (h := fst G (G ⊗ Z)) (by simp)]
    rfl

/-- The unit of `Γ(Spec R, ⊤)` given by a unit of `R`. -/
def specUnit (R : CommRingCat.{0}) (v : Rˣ) : Γ(Spec R, ⊤)ˣ :=
  Units.map (ΓSpecIso R).inv.hom v

theorem pullU_spec {R R' : CommRingCat.{0}} (f : R ⟶ R') (v : Rˣ) :
    Modules.pullUnit (Spec.map f) (specUnit R v) = specUnit R' (Units.map f.hom v) :=
  Units.ext (by
    change (Spec.map f).appTop.hom ((ΓSpecIso R).inv.hom v) = (ΓSpecIso R').inv.hom (f.hom v)
    rw [← CommRingCat.comp_apply, ← ΓSpecIso_inv_naturality, CommRingCat.comp_apply])

/-- The Hopf algebra `ℚ[T, T⁻¹]` of `𝔾_m`. -/
abbrev LQ : Type := LaurentPolynomial ℚ

open LaurentPolynomial in
/-- The coordinate `t` of `𝔾_m`, a unit of `ℚ[T, T⁻¹]`. -/
def tUnit : LQˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `Spec ℚ`. -/
abbrev Gm : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of LQ)).asOver (Spec (CommRingCat.of ℚ))

/-- The weight-one character `t : 𝔾_m → 𝔾_m`, as a unit of `Γ(𝔾_m, ⊤)`. -/
def tCharacter : Γ(Gm.left, ⊤)ˣ := specUnit _ tUnit

theorem tCharacter_one : Modules.pullUnit η[Gm].left tCharacter = 1 :=
  (pullU_spec (CommRingCat.ofHom (Bialgebra.counitAlgHom ℚ LQ).toRingHom) tUnit).trans
    (Units.ext (by
      change (ΓSpecIso (CommRingCat.of ℚ)).inv.hom
        (Bialgebra.counitAlgHom ℚ LQ (LaurentPolynomial.T 1)) = 1
      rw [Bialgebra.counitAlgHom_apply, LaurentPolynomial.counit_T, map_one]))

theorem tCharacter_mul : Modules.pullUnit μ[Gm].left tCharacter =
    Modules.pullUnit (fst Gm Gm).left tCharacter *
      Modules.pullUnit (snd Gm Gm).left tCharacter := by
  have key : Modules.pullUnit ((pullbackSpecIso ℚ LQ LQ).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℚ LQ).toRingHom)) (specUnit _ tUnit) =
      Modules.pullUnit ((pullbackSpecIso ℚ LQ LQ).hom ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
        (specUnit _ tUnit) *
      Modules.pullUnit ((pullbackSpecIso ℚ LQ LQ).hom ≫
        Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)))
        (specUnit _ tUnit) := by
    rw [pullU_comp, pullU_comp, pullU_comp, ← pullU_mul, pullU_spec, pullU_spec, pullU_spec,
      specUnit, specUnit, specUnit, ← map_mul]
    congr 1
    refine Units.ext ?_
    change (ΓSpecIso (CommRingCat.of (LQ ⊗[ℚ] LQ))).inv.hom
        (Bialgebra.comulAlgHom ℚ _ (LaurentPolynomial.T 1)) =
      (ΓSpecIso (CommRingCat.of (LQ ⊗[ℚ] LQ))).inv.hom
        ((LaurentPolynomial.T 1 ⊗ₜ[ℚ] (1 : LQ)) * ((1 : LQ) ⊗ₜ[ℚ] LaurentPolynomial.T 1))
    rw [Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T,
      Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  rw [pullbackSpecIso_hom_fst, pullbackSpecIso_hom_snd] at key
  exact key

attribute [local instance] ModObj.regular in
/-- `𝒪` on `𝔾_m`, acted on by translation, linearized by the weight-one character `t`: the
linearization `σ^* 𝒪 ≅ pr₂^* 𝒪` on `𝔾_m × 𝔾_m` is multiplication by `pr₁^* t`.
Catalogue: rt-def-g-linearized-invertible-sheaf. -/
def gmWeightOneLinearization : LinearizedInvertibleSheaf Gm Gm :=
  characterLinearization Gm Gm tCharacter tCharacter_one tCharacter_mul

theorem tCharacter_ne_one : tCharacter ≠ 1 := by
  intro h
  have h' := congrArg (fun v : Γ(Gm.left, ⊤)ˣ =>
    (ΓSpecIso (CommRingCat.of LQ)).hom.hom (v : Γ(Gm.left, ⊤))) h
  change (ΓSpecIso (CommRingCat.of LQ)).hom.hom
      ((ΓSpecIso (CommRingCat.of LQ)).inv.hom (LaurentPolynomial.T 1)) =
    (ΓSpecIso (CommRingCat.of LQ)).hom.hom 1 at h'
  rw [map_one, Iso.inv_hom_id_apply, ← LaurentPolynomial.T_zero] at h'
  have h0 := congrArg (fun p : LQ => p.coeff 1) h'
  simp only [LaurentPolynomial.T_apply] at h0
  exact one_ne_zero h0

attribute [local instance] ModObj.regular in
/-- Non-degeneracy: the linearization of `gmWeightOneLinearization` is not the trivial one
(multiplication by `1`), since `t` restricted along the section `g ↦ (g, 1)` is `t ≠ 1`. -/
theorem gmWeightOneLinearization_iso_ne :
    gmWeightOneLinearization.iso ≠
      unitTwist (γ[Gm, Gm] : Gm ⊗ Gm ⟶ Gm).left (snd Gm Gm).left 1 := by
  intro h
  have h1 := congrArg (Modules.pullUnit (lift (𝟙 Gm) (toUnit Gm ≫ η[Gm])).left)
    ((unitTwist_inj _ _).1 h)
  rw [pullU_over (h := 𝟙 Gm) (by simp), pullU_one] at h1
  exact tCharacter_ne_one h1

end LinearizedSheaf

end RT.Witnesses.AlgebraicGeometry.DModule.Twisted.Gerbe
