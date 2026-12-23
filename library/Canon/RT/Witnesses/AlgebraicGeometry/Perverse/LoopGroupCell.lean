import Canon.AlgebraicGeometry.Perverse.LoopGroupCell
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicNumbers

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.LoopGroupCell

section Generic
variable {C : Type*} [Category C] (P : MorphismProperty C)

/-- The pullback of `f` along an identity is the source of `f`. -/
noncomputable def pullbackIdIsoLeft {A X : C} (f : A ⟶ X) [HasPullback f (𝟙 X)] :
    pullback f (𝟙 X) ≅ A where
  hom := pullback.fst f (𝟙 X)
  inv := pullback.lift (𝟙 A) f ((Category.id_comp _).trans (Category.comp_id _).symm)
  hom_inv_id := pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (pullback.fst f (𝟙 X) ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg (pullback.fst f (𝟙 X) ≫ ·)
      (pullback.lift_snd _ _ _)).trans (pullback.condition.trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))))
  inv_hom_id := pullback.lift_fst _ _ _

/-- Base change along an identity is the identity functor. -/
noncomputable def overPullbackIdIso (X : C) [P.HasPullbacksAlong (𝟙 X)]
    [P.IsStableUnderBaseChangeAlong (𝟙 X)] :
    MorphismProperty.Over.pullback P ⊤ (𝟙 X) ≅ 𝟭 (P.Over ⊤ X) :=
  NatIso.ofComponents
    (fun A => MorphismProperty.Over.isoMk
      (@pullbackIdIsoLeft _ _ A.left X A.hom
        (MorphismProperty.HasPullbacksAlong.hasPullback (f := 𝟙 X) A.hom A.prop))
      ((pullback.condition).trans (Category.comp_id _)))
    (fun {A B} g => by
      ext
      exact pullback.lift_fst _ _ _)

/-- Precomposition with a functor isomorphic to the identity is bijective on morphisms of any
full subcategory of presheaves. -/
theorem bijective_whiskerLeft_of_iso {D A : Type*} [Category D] [Category A] {Φ : D ⥤ D}
    (i : Φ ≅ 𝟭 D) (S : ObjectProperty (Dᵒᵖ ⥤ A)) (F H : S.FullSubcategory) :
    Function.Bijective fun g : F ⟶ H =>
      (Functor.isoWhiskerRight (NatIso.op i) F.obj).hom ≫ Φ.op.whiskerLeft g.hom := by
  let e := Functor.isoWhiskerRight (NatIso.op i) H.obj
  have key : ∀ g : F ⟶ H,
      (Functor.isoWhiskerRight (NatIso.op i) F.obj).hom ≫ Φ.op.whiskerLeft g.hom =
        g.hom ≫ e.hom := by
    intro g
    ext U
    simp [e]
  simp only [key]
  constructor
  · intro g₁ g₂ h
    exact ObjectProperty.hom_ext _ ((cancel_mono e.hom).1 h)
  · intro φ
    exact ⟨ObjectProperty.homMk (φ ≫ e.inv), by simp⟩

end Generic

/-- Étale morphisms have base changes along every morphism (stated so that it is found without
unfolding `MorphismProperty`). -/
instance hasPullbacksAlongEtale {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale) f :=
  @MorphismProperty.instHasPullbacksAlongOfHasPullbacks _ _ _
    (@MorphismProperty.instHasPullbacksOfHasPullbacks _ _ _ Scheme.Pullback.instHasPullbacks) _ _ f

/-- The category structure of `X.Etale`, on its unfolded type. -/
instance categoryOverEtale (X : Scheme.{u}) :
    Category.{u, u + 1} (MorphismProperty.Over (@Etale) ⊤ X) :=
  MorphismProperty.Comma.instCategory _ _ _ _ _

/-- Étale morphisms are stable under base change along every morphism. -/
instance isStableUnderBaseChangeAlongEtale {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) f :=
  @MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange _ _ _
    Etale.etale_isStableUnderBaseChange _ _ f

/-- Along `𝟙 X`, `F` is its own étale inverse image, through `F(U) ≅ F(U ×_X X)`. -/
theorem isEtaleInverseImage_id {R : Type u} [CommRing R] {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    Scheme.IsEtaleInverseImage (𝟙 X) F F
      (Functor.isoWhiskerRight (NatIso.op (overPullbackIdIso (@Etale) X)) F.obj).hom :=
  fun H => bijective_whiskerLeft_of_iso (overPullbackIdIso (@Etale) X) _ F H

section Weil

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- The scheme `Spec Ω`. -/
abbrev pt : Scheme.{u} := Spec (.of Ω)

/-- `Spec Ω` as an object of its own small étale site. -/
abbrev top : (pt Ω).Etale := Scheme.Etale.mk (𝟙 (pt Ω))

/-- `Spec Ω` is terminal in its small étale site. -/
def isTerminalTop : IsTerminal (top Ω) :=
  IsTerminal.ofUniqueHom
    (fun X => (Scheme.Etale.forget _).preimage (Over.homMk X.hom))
    (fun X g => (Scheme.Etale.forget _).map_injective (by
      ext
      rw [Functor.map_preimage]
      exact (Category.comp_id _).symm.trans (Over.w ((Scheme.Etale.forget _).map g))))

/-- The geometric point `id : Spec Ω ⟶ Spec Ω` of the small étale site. -/
abbrev point : (pt Ω).smallEtaleTopology.Point := Scheme.pointSmallEtale (𝟙 (pt Ω))

/-- The fiber functor of the point is corepresented by `Spec Ω`. -/
def corep : (point Ω).fiber.CorepresentableBy (top Ω) where
  homEquiv := (Scheme.Etale.forgetFullyFaithful _).homEquiv
  homEquiv_comp _ _ := (Scheme.Etale.forget _).map_comp _ _

/-- `(Spec Ω, id)` is initial among the pointed étale neighbourhoods. -/
def isInitialElem : IsInitial (Functor.Elements.initialOfCorepresentableBy (corep Ω)) :=
  Functor.Elements.isInitialOfCorepresentableBy _

/-- The tautological element of the fiber at `Spec Ω`. -/
abbrev x₀ : (point Ω).fiber.obj (top Ω) := (corep Ω).homEquiv (𝟙 _)

variable {Ω} in
/-- The stalk of a presheaf at the point is its value on `Spec Ω`. -/
instance isIso_toPresheafFiber {A : Type*} [Category A] [HasColimitsOfSize.{u, u} A]
    (P : (pt Ω).Etaleᵒᵖ ⥤ A) : IsIso ((point Ω).toPresheafFiber (top Ω) (x₀ Ω) P) :=
  IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit _) _ (isInitialElem Ω).op

variable {Ω} (R : Type u) [CommRing R]

/-- Global sections: evaluation at the terminal object `Spec Ω`. -/
abbrev Γ : Sheaf (pt Ω).smallEtaleTopology (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  (sheafSections _ _).obj (op (top Ω))

variable {R}

/-- The global sections of the constant sheaf `M` on `(Spec Ω)_et` are `M`. -/
def ΓConstantSheafIso (M : ModuleCat.{u} R) :
    (Γ R).obj ((constantSheaf (pt Ω).smallEtaleTopology (ModuleCat.{u} R)).obj M) ≅ M :=
  asIso ((point Ω).toPresheafFiber (top Ω) (x₀ Ω) _) ≪≫
    ((point Ω).presheafToSheafCompSheafFiberIso (ModuleCat.{u} R)).app
      ((Functor.const _).obj M) ≪≫
    (asIso ((point Ω).toPresheafFiber (top Ω) (x₀ Ω) ((Functor.const _).obj M))).symm

/-- `2` is prime. -/
instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `𝔽̄₂`, the algebraic closure of `𝔽₂`. -/
abbrev F2bar : Type := AlgebraicClosure (ZMod 2)

/-- `ℓ = 3` is prime. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The constant sheaf `ℚ₃` on `(Spec 𝔽̄₂)_et`. -/
abbrev constQ3 : Sheaf (pt F2bar).smallEtaleTopology (ModuleCat.{0} ℚ_[3]) :=
  (constantSheaf _ _).obj (ModuleCat.of ℚ_[3] ℚ_[3])

/-- The constant Weil sheaf `ℚ₃` on `X₀ = Spec 𝔽₂`: on `X = Spec 𝔽̄₂` the Frobenius
`F_{X₀} × id` is `𝟙 X`, and `η : ℚ₃ ⟶ Fr_*ℚ₃` is the canonical isomorphism (Frobenius acts
trivially).
See more: Deligne, La conjecture de Weil II, (1.1.1), (1.3.2). -/
def constantWeilSheaf : Scheme.WeilSheaf (𝟙 (pt F2bar)) ℚ_[3] where
  sheaf := constQ3
  frob := (Functor.isoWhiskerRight
    (NatIso.op (overPullbackIdIso (@Etale) (pt F2bar))) constQ3.obj).hom
  isInverseImage := isEtaleInverseImage_id constQ3

/-- The constant Weil sheaf `ℚ₃` is not zero: its global sections are `ℚ₃`. -/
theorem not_isZero_constantWeilSheaf : ¬ IsZero constantWeilSheaf.sheaf := by
  intro h
  have h1 : IsZero constantWeilSheaf.sheaf.obj := by
    rw [IsZero.iff_id_eq_zero]
    exact congrArg (·.hom) ((IsZero.iff_id_eq_zero _).1 h)
  have h2 : IsZero ((Γ ℚ_[3]).obj constQ3) := h1.obj (op (top F2bar))
  have h3 : IsZero (ModuleCat.of ℚ_[3] ℚ_[3]) := h2.of_iso (ΓConstantSheafIso _).symm
  have := (ModuleCat.isZero_iff_subsingleton.1 h3)
  exact zero_ne_one (Subsingleton.elim (0 : ℚ_[3]) 1)

end Weil

end RT.Witnesses.AlgebraicGeometry.Perverse.LoopGroupCell

namespace RT.Witnesses.AlgebraicGeometry.Perverse.LoopGroupCell.GL2

open HopfAlgebra TensorProduct

variable (k : Type) [CommRing k]

/-- `det = x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def det : MvPolynomial (Fin 2 × Fin 2) k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- `k[GL₂] = k[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]`. A `def`, so that `Module k` comes from the algebra
only (the localization's own module instance is not reducibly equal to `Algebra.toModule`). -/
def GL2 := Localization.Away (det k)

instance : CommRing (GL2 k) := inferInstanceAs (CommRing (Localization.Away (det k)))
instance : Algebra (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  inferInstanceAs (Algebra _ (Localization.Away (det k)))
instance : IsLocalization.Away (det k) (GL2 k) :=
  inferInstanceAs (IsLocalization.Away (det k) (Localization.Away (det k)))
instance : Algebra k (GL2 k) :=
  ((algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)).comp (algebraMap k _)).toAlgebra
instance : IsScalarTower k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The matrix coefficient `x_{ij}`. -/
def x (i j : Fin 2) : GL2 k :=
  algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) (MvPolynomial.X (i, j))

/-- `det⁻¹`. -/
def dinv : GL2 k := IsLocalization.Away.invSelf (det k)

lemma algebraMap_det : algebraMap _ (GL2 k) (det k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [det, map_sub, map_mul, x]

lemma det_mul_dinv : (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GL2 k) = 1 := by
  rw [← algebraMap_det]; exact IsLocalization.Away.mul_invSelf (det k)

lemma algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : GL2 k →ₐ[k] A}
    (h : ∀ i j, f (x i j) = g (x i j)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (GL2 k)) =
      g.comp (IsScalarTower.toAlgHom k _ (GL2 k)) :=
    MvPolynomial.algHom_ext fun (ij : Fin 2 × Fin 2) => h ij.1 ij.2
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (det k))
    (congrArg AlgHom.toRingHom this))

/-- The `k`-algebra map `k[GL₂] → A` sending `x_{ij} ↦ v i j`, for `det v` a unit. -/
def liftGL2 {A : Type*} [CommRing A] [Algebra k A] (v : Fin 2 → Fin 2 → A)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) : GL2 k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (det k) (f := MvPolynomial.aeval fun ij => v ij.1 ij.2)
    (by simpa only [det, map_sub, map_mul, MvPolynomial.aeval_X] using hv)

@[simp] lemma liftGL2_x {A : Type*} [CommRing A] [Algebra k A] (v : Fin 2 → Fin 2 → A)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    liftGL2 v hv (x i j : GL2 k) = v i j := by
  simp [liftGL2, x]

variable (k) in
/-- `a ↦ a ⊗ 1`. -/
abbrev iL : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k := Algebra.TensorProduct.includeLeft
variable (k) in
/-- `b ↦ 1 ⊗ b`. -/
abbrev iR : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k := Algebra.TensorProduct.includeRight

lemma tmul_eq (a b : GL2 k) : a ⊗ₜ[k] b = iL k a * iR k b := by
  simp

lemma isUnit_comul :
    IsUnit ((∑ l, x 0 l ⊗ₜ[k] x l 0) * (∑ l, x 1 l ⊗ₜ[k] x l 1) -
      (∑ l, x 0 l ⊗ₜ[k] x l 1) * (∑ l, x 1 l ⊗ₜ[k] x l 0) : GL2 k ⊗[k] GL2 k) := by
  refine IsUnit.of_mul_eq_one (iL k dinv * iR k dinv) ?_
  have hL := congrArg (iL k) (det_mul_dinv (k := k))
  have hR := congrArg (iR k) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one] at hL hR
  simp only [Fin.sum_univ_two, tmul_eq]
  linear_combination
    ((iR k (x 0 0) * iR k (x 1 1) - iR k (x 0 1) * iR k (x 1 0)) * iR k dinv) * hL + hR

/-- The comultiplication `x_{ij} ↦ ∑_l x_{il} ⊗ x_{lj}`. -/
def comulGL2 : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  liftGL2 (fun i j => ∑ l, x i l ⊗ₜ x l j) isUnit_comul

/-- The counit `x_{ij} ↦ δ_{ij}`. -/
def counitGL2 : GL2 k →ₐ[k] k :=
  liftGL2 (fun i j => if i = j then 1 else 0) (by simp)

instance : Bialgebra k (GL2 k) := Bialgebra.ofAlgHom comulGL2 counitGL2
  (algHom_ext fun i j => by
    simp [comulGL2, Fin.sum_univ_two, tmul_add, add_tmul]
    abel)
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulGL2, counitGL2, Fin.sum_univ_two])
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulGL2, counitGL2, Fin.sum_univ_two])

lemma comulAlgHom_eq : Bialgebra.comulAlgHom k (GL2 k) = comulGL2 := AlgHom.ext fun _ => rfl

lemma counitAlgHom_eq : Bialgebra.counitAlgHom k (GL2 k) = counitGL2 := AlgHom.ext fun _ => rfl

lemma comul_x (i j : Fin 2) :
    Bialgebra.comulAlgHom k (GL2 k) (x i j) = ∑ l, x i l ⊗ₜ x l j := by
  rw [comulAlgHom_eq, comulGL2, liftGL2_x]

lemma counit_x (i j : Fin 2) :
    Bialgebra.counitAlgHom k (GL2 k) (x i j) = if i = j then 1 else 0 := by
  rw [counitAlgHom_eq, counitGL2, liftGL2_x]

/-- The antipode: the adjugate times `det⁻¹`. -/
def antipodeGL2 : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 1 1 * dinv, -x 0 1 * dinv], ![-x 1 0 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

instance : HopfAlgebra k (GL2 k) := HopfAlgebra.ofAlgHom antipodeGL2
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, counit_x]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, antipodeGL2] <;>
      first | ring1 | linear_combination det_mul_dinv (k := k))
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, counit_x]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, antipodeGL2] <;>
      first | ring1 | linear_combination det_mul_dinv (k := k))

lemma point_ext {R : Type*} [CommRing R] [Algebra k R] {p q : Points k (GL2 k) R}
    (h : ∀ i j, p.val.ofConv (x i j) = q.val.ofConv (x i j)) : p = q :=
  Units.ext (WithConv.ofConv_injective (algHom_ext h))

lemma mul_val {R : Type*} [CommRing R] [Algebra k R] (p q : Points k (GL2 k) R) (i j : Fin 2) :
    (p * q).val.ofConv (x i j) = ∑ l, p.val.ofConv (x i l) * q.val.ofConv (x l j) := by
  rw [Units.val_mul, AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

lemma ofAlgHom_val {R : Type*} [CommRing R] [Algebra k R] (f : GL2 k →ₐ[k] R) (h : GL2 k) :
    (Points.ofAlgHom k (GL2 k) f).val.ofConv h = f h := rfl

/-- The character `e₁ - e₂`. -/
abbrev αGL : Module.Dual ℤ (ℤ × ℤ) := LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ

/-- The root datum of `GL₂`: `X = Hom(ℤ², ℤ)`, `Y = ℤ²`, roots `±(e₁ - e₂)`, coroots
`±(1, -1)`. -/
def gl2Datum : RootPairing Bool ℤ (Module.Dual ℤ (ℤ × ℤ)) (ℤ × ℤ) where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then αGL else -αGL, by
    intro a b h
    cases a <;> cases b <;>
      first | rfl | (have := LinearMap.congr_fun h (1, 0); simp at this)⟩
  coroot := ⟨fun b => if b then (1, -1) else (-1, 1), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> simp <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> simp <;> rfl

/-- The base `{e₁ - e₂}`. -/
def gl2Base : gl2Datum.Base where
  support := {true}
  linearIndepOn_root := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.root) (i := true)
      (gl2Datum.ne_zero true)
  linearIndepOn_coroot := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.coroot) (i := true)
      (gl2Datum.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · right; simpa [gl2Datum] using AddSubmonoid.subset_closure (Set.mem_image_of_mem
        gl2Datum.root (by simp : true ∈ (({true} : Finset Bool) : Set Bool)))
    · left; exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp))
  coroot_mem_or_neg_mem i := by
    cases i
    · have h : -gl2Datum.coroot false = gl2Datum.coroot true := by
        show -((-1 : ℤ), (1 : ℤ)) = ((1 : ℤ), (-1 : ℤ)); simp
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)

lemma gl2Base_isPos_iff (i : Bool) : gl2Base.IsPos i ↔ i = true := by
  have h1 : gl2Base.IsPos true :=
    RootPairing.Base.isPos_of_mem_support (by simp only [gl2Base, Finset.mem_singleton])
  cases i
  · refine ⟨fun hn => ((RootPairing.Base.IsPos.neg_iff_not gl2Base true).mp ?_ h1).elim,
      fun h => absurd h (by decide)⟩
    exact hn
  · simpa only [iff_true] using h1

/-- `e₁ ∈ X`. -/
abbrev e₁ : Module.Dual ℤ (ℤ × ℤ) := LinearMap.fst ℤ ℤ ℤ
/-- `e₂ ∈ X`. -/
abbrev e₂ : Module.Dual ℤ (ℤ × ℤ) := LinearMap.snd ℤ ℤ ℤ

/-- The character lattice of `GL₂`. -/
abbrev XG := Module.Dual ℤ (ℤ × ℤ)

lemma single_mul_neg (χ : XG) :
    (AddMonoidAlgebra.single χ 1 : AddMonoidAlgebra k XG) * AddMonoidAlgebra.single (-χ) 1 =
      1 := by
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]

variable (k) in
/-- The diagonal torus `k[GL₂] → k[X]`, `x₀₀ ↦ e₁`, `x₁₁ ↦ e₂`. -/
def torusAlgHom : GL2 k →ₐ[k] AddMonoidAlgebra k XG :=
  liftGL2 ![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]]
    (IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-e₂) 1 * AddMonoidAlgebra.single (-e₁) 1) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      linear_combination (AddMonoidAlgebra.single e₁ 1 * AddMonoidAlgebra.single (-e₁) 1 :
        AddMonoidAlgebra k XG) * single_mul_neg (k := k) e₂ + single_mul_neg (k := k) e₁))

lemma torusAlgHom_x (i j : Fin 2) : torusAlgHom k (x i j) =
    ![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]] i j :=
  liftGL2_x _ _ i j

variable (k) in
/-- The diagonal torus as a bialgebra map. -/
def torusGL2 : GL2 k →ₐc[k] AddMonoidAlgebra k XG :=
  BialgHom.ofAlgHom (torusAlgHom k)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, torusAlgHom_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, torusAlgHom_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, torusAlgHom_x, Bialgebra.comulAlgHom_apply])

variable (k) in
/-- The root homomorphisms: `u_true(y)` upper, `u_false(y)` lower unitriangular. -/
def rootHomGL2 : Bool → (GL2 k →ₐ[k] Polynomial k)
  | true => liftGL2 ![![1, Polynomial.X], ![0, 1]] (by simp)
  | false => liftGL2 ![![1, 0], ![Polynomial.X, 1]] (by simp)

lemma rootPoint_val {R : Type*} [CommRing R] [Algebra k R] (u : GL2 k →ₐ[k] Polynomial k)
    (y : R) (h : GL2 k) : (rootPoint u y).val.ofConv h = Polynomial.aeval y (u h) := rfl

lemma torusPoint_val {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative XG →* R)
    (h : GL2 k) : (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv h =
      AddMonoidAlgebra.lift k R XG t (torusAlgHom k h) := rfl

lemma rootHomGL2_true_x (i j : Fin 2) :
    rootHomGL2 k true (x i j) = ![![1, Polynomial.X], ![0, 1]] i j := by
  rw [rootHomGL2, liftGL2_x]

lemma rootHomGL2_false_x (i j : Fin 2) :
    rootHomGL2 k false (x i j) = ![![1, 0], ![Polynomial.X, 1]] i j := by
  rw [rootHomGL2, liftGL2_x]

lemma gl2Datum_root (b : Bool) : gl2Datum.root b = if b then αGL else -αGL := rfl

@[simp] lemma gl2Datum_coroot (b : Bool) :
    gl2Datum.coroot b = if b then ((1 : ℤ), (-1 : ℤ)) else (-1, 1) := rfl

@[simp] lemma gl2Datum_toLinearMap : gl2Datum.toLinearMap = LinearMap.id := rfl

lemma gl2Datum_coroot' (b : Bool) (χ : XG) :
    gl2Datum.coroot' b χ = χ (if b then (1, -1) else (-1, 1)) := rfl

lemma isRootHom_gl2 (b : Bool) :
    IsRootHom (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (gl2Datum.root b)
      (rootHomGL2 k b) := by
  refine ⟨fun p => ⟨Polynomial.aeval (if b then x 0 1 else x 1 0) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply]
    cases b
    · rw [if_neg (by decide), rootHomGL2_false_x]; exact Polynomial.aeval_X_left_apply p
    · rw [if_pos rfl, rootHomGL2_true_x]; exact Polynomial.aeval_X_left_apply p
  · refine point_ext fun i j => ?_
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x] <;> ring1
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun i j => ?_
    have hα : universalTorusPoint k XG (Multiplicative.ofAdd (gl2Datum.root b)) *
        universalTorusPoint k XG (Multiplicative.ofAdd (if b then e₂ else e₁)) =
        universalTorusPoint k XG (Multiplicative.ofAdd (if b then e₁ else e₂)) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      cases b <;> simp [gl2Datum_root]
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single] at hα ⊢ <;>
      first | ring1 | linear_combination Polynomial.X * hα | linear_combination -Polynomial.X * hα

lemma coroot_gl2 (b : Bool) :
    (rootPoint (rootHomGL2 k b) (universalUnit k : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!b)) (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (rootHomGL2 k b) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (rootHomGL2 k b) (1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!b)) (-1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k b) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torusGL2 k : GL2 k →ₐ[k] _)
        (cocharacterPoint (gl2Datum.coroot' b) (universalUnit k)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  have hX : (universalUnit k : LaurentPolynomial k) * ↑(universalUnit k)⁻¹ = 1 :=
    Units.mul_inv _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
      gl2Datum_coroot'] <;>
    first | ring1 | linear_combination hX | linear_combination -hX |
      linear_combination (universalUnit k : LaurentPolynomial k) * hX |
      linear_combination -(universalUnit k : LaurentPolynomial k) * hX |
      linear_combination (↑(universalUnit k)⁻¹ : LaurentPolynomial k) * hX |
      linear_combination -(↑(universalUnit k)⁻¹ : LaurentPolynomial k) * hX

lemma torus_surjective : Function.Surjective (torusGL2 k) := by
  have hd := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one, torusAlgHom_x, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero] at hd
  let G : AddSubgroup XG :=
    { carrier := {χ | AddMonoidAlgebra.single χ (1 : k) ∈ (torusAlgHom k).range ∧
        AddMonoidAlgebra.single (-χ) (1 : k) ∈ (torusAlgHom k).range}
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · have := Subalgebra.mul_mem _ ha.1 hb.1
          rwa [AddMonoidAlgebra.single_mul_single, mul_one] at this
        · have := Subalgebra.mul_mem _ ha.2 hb.2
          rwa [AddMonoidAlgebra.single_mul_single, mul_one, ← neg_add] at this
      zero_mem' := by
        simp only [Set.mem_setOf_eq, neg_zero, and_self, ← AddMonoidAlgebra.one_def]
        exact Subalgebra.one_mem _
      neg_mem' := fun {a} ha => by simpa only [Set.mem_setOf_eq, neg_neg, and_comm] using ha }
  have h1 : e₁ ∈ G := ⟨⟨x 0 0, by simp [torusAlgHom_x]⟩, ⟨x 1 1 * dinv, by
    show torusAlgHom k (x 1 1 * dinv) = _
    rw [map_mul, torusAlgHom_x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-(AddMonoidAlgebra.single e₂ (1 : k) * torusAlgHom k dinv)) *
      single_mul_neg (k := k) e₁ + AddMonoidAlgebra.single (-e₁) (1 : k) * hd⟩⟩
  have h2 : e₂ ∈ G := ⟨⟨x 1 1, by simp [torusAlgHom_x]⟩, ⟨x 0 0 * dinv, by
    show torusAlgHom k (x 0 0 * dinv) = _
    rw [map_mul, torusAlgHom_x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-(AddMonoidAlgebra.single e₁ (1 : k) * torusAlgHom k dinv)) *
      single_mul_neg (k := k) e₂ + AddMonoidAlgebra.single (-e₂) (1 : k) * hd⟩⟩
  have key : ∀ χ : XG, AddMonoidAlgebra.single χ (1 : k) ∈ (torusAlgHom k).range := by
    intro χ
    have : χ = χ (1, 0) • e₁ + χ (0, 1) • e₂ := by
      ext <;> simp
    rw [this]
    exact (G.add_mem (G.zsmul_mem h1 _) (G.zsmul_mem h2 _)).1
  intro y
  have : y ∈ (torusAlgHom k).range := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact Subalgebra.zero_mem _
    | add f g hf hg => exact Subalgebra.add_mem _ hf hg
    | single χ c =>
      have := Subalgebra.smul_mem _ (key χ) c
      rwa [AddMonoidAlgebra.smul_single', mul_one] at this
  exact this

variable (k) in
/-- The coordinate ring `k[X][x_α, x_{-α}]` of the big cell `U⁻ × T × U⁺`. -/
abbrev LG := MvPolynomial Bool (AddMonoidAlgebra k XG)

variable (k) in
/-- The big-cell comorphism of `GL₂`. -/
abbrev bigCell : GL2 k →ₐ[k] LG k :=
  bigCellMap (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (rootHomGL2 k) [false] [true]

variable (k) in
/-- `e_χ ∈ k[X] ⊆ k[X][x_α, x_{-α}]`. -/
abbrev cs (χ : XG) : LG k := MvPolynomial.C (AddMonoidAlgebra.single χ 1)

lemma cs_mul_neg (χ : XG) : cs k χ * cs k (-χ) = 1 := by
  rw [← map_mul, single_mul_neg, map_one]

lemma bigCell_x (i j : Fin 2) : bigCell k (x i j) =
    ![![cs k e₁, cs k e₁ * MvPolynomial.X true],
      ![MvPolynomial.X false * cs k e₁,
        MvPolynomial.X false * cs k e₁ * MvPolynomial.X true + cs k e₂]] i j := by
  simp only [bigCell, bigCellMap, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  change ((_ * _ * _ : Points k (GL2 k) (LG k)).val.ofConv) (x i j) = _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.of_apply] <;> ring1

variable (k) in
/-- `k[x_{ij}]`. -/
abbrev P2 := MvPolynomial (Fin 2 × Fin 2) k

variable (k) in
/-- `x₀₀ · det`. -/
abbrev fP : P2 k := MvPolynomial.X (0, 0) * det k

variable (k) in
/-- `k[x_{ij}][(x₀₀ det)⁻¹] ≅ k[X][x_α, x_{-α}]` (the inverse of the big cell). -/
abbrev QG := Localization.Away (fP k)

/-- `x_{ij} ∈ QG`. -/
abbrev q (i j : Fin 2) : QG k := algebraMap (P2 k) (QG k) (MvPolynomial.X (i, j))

/-- `det ∈ QG`. -/
abbrev qD : QG k := q 0 0 * q 1 1 - q 0 1 * q 1 0

/-- `(x₀₀ det)⁻¹ ∈ QG`. -/
abbrev qv : QG k := IsLocalization.Away.invSelf (fP k)

lemma hqv : q 0 0 * qD * (qv : QG k) = 1 := by
  have := IsLocalization.Away.mul_invSelf (S := QG k) (fP k)
  simp only [fP, det, map_mul, map_sub] at this
  exact this

/-- `x₀₀` as a unit of `QG`. -/
def us : (QG k)ˣ :=
  ⟨q 0 0, qD * qv, by linear_combination hqv (k := k), by linear_combination hqv (k := k)⟩

/-- `det / x₀₀` as a unit of `QG`. -/
def ut : (QG k)ˣ := ⟨qD * qD * qv, q 0 0 * q 0 0 * qv,
  by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k),
  by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k)⟩

/-- `χ ↦ s^{χ(1,0)} t^{χ(0,1)}`. -/
def ψ : Multiplicative XG →* (QG k)ˣ where
  toFun χ := us ^ (Multiplicative.toAdd χ (1, 0)) * ut ^ (Multiplicative.toAdd χ (0, 1))
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, LinearMap.add_apply, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

variable (k) in
/-- `k[X] → QG`. -/
def ρA : AddMonoidAlgebra k XG →ₐ[k] QG k :=
  AddMonoidAlgebra.lift k (QG k) XG ((Units.coeHom (QG k)).comp ψ)

variable (k) in
/-- `k[X][x_α, x_{-α}] → QG`: `x_α ↦ x₀₁/x₀₀`, `x_{-α} ↦ x₁₀/x₀₀`. -/
def ρ : LG k →ₐ[k] QG k :=
  { MvPolynomial.eval₂Hom (ρA k).toRingHom
      (fun b => if b then q 0 1 * qD * qv else q 1 0 * qD * qv) with
    commutes' := fun c => by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap k _ c)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact (ρA k).commutes c }

lemma ρ_X (b : Bool) :
    ρ k (MvPolynomial.X b) = if b then q 0 1 * qD * qv else q 1 0 * qD * qv := by
  simp [ρ]

lemma ρ_cs (χ : XG) :
    ρ k (cs k χ) = ((ψ (Multiplicative.ofAdd χ) : (QG k)ˣ) : QG k) := by
  simp [ρ, ρA, AddMonoidAlgebra.lift_single]

lemma ρ_cs_e₁ : ρ k (cs k e₁) = q 0 0 := by
  rw [ρ_cs]; simp [ψ, us]

lemma ρ_cs_e₂ : ρ k (cs k e₂) = qD * qD * qv := by
  rw [ρ_cs]; simp [ψ, ut]

lemma ρ_bigCell (p : P2 k) :
    ρ k (bigCell k (algebraMap (P2 k) (GL2 k) p)) = algebraMap (P2 k) (QG k) p := by
  have : (ρ k).comp ((bigCell k).comp (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) =
      IsScalarTower.toAlgHom k (P2 k) (QG k) := by
    refine MvPolynomial.algHom_ext fun ij => ?_
    obtain ⟨i, j⟩ := ij
    simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    rw [show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (i, j)) = x i j from rfl, bigCell_x]
    fin_cases i <;> fin_cases j <;>
      simp [ρ_X, ρ_cs_e₁, ρ_cs_e₂] <;>
      first | ring1 | linear_combination (q 0 1 : QG k) * hqv (k := k) |
        linear_combination (q 1 0 : QG k) * hqv (k := k) |
        linear_combination (q 1 0 * q 0 1 * qD * qv + q 1 1 : QG k) * hqv (k := k)
  exact congrArg (fun f => f p) this

lemma bigCell_fP : bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) =
    cs k e₁ * (cs k e₁ * cs k e₂) := by
  simp only [fP, det, map_mul, map_sub]
  rw [show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (0, 0)) = x 0 0 from rfl,
    show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (0, 1)) = x 0 1 from rfl,
    show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (1, 0)) = x 1 0 from rfl,
    show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (1, 1)) = x 1 1 from rfl]
  simp only [bigCell_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma isUnit_bigCell_fP : IsUnit (bigCell k (algebraMap (P2 k) (GL2 k) (fP k))) := by
  rw [bigCell_fP]
  refine IsUnit.of_mul_eq_one (cs k (-e₁) * (cs k (-e₁) * cs k (-e₂))) ?_
  linear_combination
    (cs k e₁ * cs k (-e₁) + 1) * (cs k e₂ * cs k (-e₂)) * cs_mul_neg (k := k) e₁ +
      cs_mul_neg (k := k) e₂

variable (k) in
/-- The inverse `QG → k[X][x_α, x_{-α}]` of `ρ`. -/
def ρinv : QG k →ₐ[k] LG k :=
  IsLocalization.Away.liftAlgHom (fP k)
    (f := (bigCell k).comp (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) isUnit_bigCell_fP

lemma ρinv_algebraMap (p : P2 k) :
    ρinv k (algebraMap (P2 k) (QG k) p) = bigCell k (algebraMap (P2 k) (GL2 k) p) :=
  IsLocalization.Away.lift_eq (S := QG k) (fP k) isUnit_bigCell_fP p

lemma ρinv_q (i j : Fin 2) : ρinv k (q i j) = bigCell k (x i j) :=
  ρinv_algebraMap _

lemma ρinv_qv : bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) * ρinv k qv = 1 := by
  have := congrArg (ρinv k) (IsLocalization.Away.mul_invSelf (S := QG k) (fP k))
  rwa [map_mul, map_one, ρinv_algebraMap] at this

/-- `χ ↦ e_χ ∈ k[X][x_α, x_{-α}]ˣ`. -/
def φ : Multiplicative XG →* (LG k)ˣ :=
  (Units.map (MvPolynomial.C : AddMonoidAlgebra k XG →+* LG k).toMonoidHom).comp
    (MonoidHom.toHomUnits (AddMonoidAlgebra.of k XG))

lemma ρinv_ρ : (ρinv k).comp (ρ k) = AlgHom.id k (LG k) := by
  have hv := ρinv_qv (k := k)
  rw [bigCell_fP] at hv
  have hs : Units.map (ρinv k).toMonoidHom us = φ (Multiplicative.ofAdd e₁) := Units.ext (by
    simp only [Units.coe_map, us]
    change ρinv k (q 0 0) = _
    rw [ρinv_q, bigCell_x]; rfl)
  have ht : Units.map (ρinv k).toMonoidHom ut = φ (Multiplicative.ofAdd e₂) := Units.ext (by
    simp only [Units.coe_map, ut]
    change ρinv k (qD * qD * qv) = _
    simp only [map_mul, map_sub, ρinv_q, bigCell_x, Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ = cs k e₂
    linear_combination (cs k e₂) * hv)
  refine MvPolynomial.algHom_ext'
    (AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)) fun b => ?_
  · simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
    rw [show algebraMap (AddMonoidAlgebra k XG) (LG k) (AddMonoidAlgebra.single χ 1) = cs k χ
      from rfl, ρ_cs]
    change ((Units.map (ρinv k).toMonoidHom (ψ (Multiplicative.ofAdd χ)) : (LG k)ˣ) : LG k) = _
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [map_mul, map_zpow, map_zpow, hs, ht, ← map_zpow φ, ← map_zpow φ, ← map_mul φ,
      ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    have : χ (1, 0) • e₁ + χ (0, 1) • e₂ = χ := by ext <;> simp
    rw [this]; rfl
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ρ_X]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, map_mul, map_sub, ρinv_q,
      bigCell_x, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination (MvPolynomial.X false : LG k) * hv
    · linear_combination (MvPolynomial.X true : LG k) * hv

variable [IsDomain k]

lemma det_ne_zero : det k ≠ 0 := by
  intro h
  have := congrArg
    (MvPolynomial.eval fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then (1 : k) else 0) h
  simp [det] at this

lemma algebraMap_QG_injective : Function.Injective (algebraMap (P2 k) (QG k)) :=
  IsLocalization.injective (QG k) (M := Submonoid.powers (fP k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (mul_ne_zero (MvPolynomial.X_ne_zero ((0, 0) : Fin 2 × Fin 2)) det_ne_zero))

lemma bigCell_injective : Function.Injective (bigCell k) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (det k)) z
  have hp : algebraMap (P2 k) (QG k) p = 0 := by
    rw [← ρ_bigCell, ← hps, map_mul, hz, zero_mul, map_zero]
  have : p = 0 := algebraMap_QG_injective (hp.trans (map_zero _).symm)
  rw [this, map_zero] at hps
  exact (IsLocalization.map_units (GL2 k) s).mul_left_eq_zero.mp hps

lemma bigCell_isDense : IsDenseBasicOpenImmersion (bigCell k) := by
  refine ⟨bigCell_injective, algebraMap (P2 k) (GL2 k) (fP k), isUnit_bigCell_fP, fun ℓ => ?_⟩
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (fP k)) (ρ k ℓ)
  obtain ⟨n, hn⟩ := s.prop
  refine ⟨algebraMap (P2 k) (GL2 k) p, n, ?_⟩
  have := congrArg (ρinv k) hps
  rw [map_mul, ← AlgHom.comp_apply, ρinv_ρ, AlgHom.id_apply] at this
  rw [ρinv_algebraMap, ρinv_algebraMap, ← hn, map_pow, map_pow] at this
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, map_pow] using this

/-- `GL₂` over a domain is split reductive, with the root datum of `GL₂`. -/
def gl2Split : SplitReductiveGroup k (GL2 k) Bool XG (ℤ × ℤ) where
  rootDatum := gl2Datum
  torus := torusGL2 k
  torus_surjective := torus_surjective
  exists_rootHom := ⟨rootHomGL2 k, isRootHom_gl2, fun b => by cases b <;> exact coroot_gl2 _,
    gl2Base, [false], [true], by simp, by simp,
    fun i => by cases i <;> simp [gl2Base_isPos_iff],
    fun i => by cases i <;> simp [gl2Base_isPos_iff], bigCell_isDense⟩

/-- The pinning of `GL₂`: the upper triangular Borel and `u_α(y) = [[1, y], [0, 1]]`. -/
def gl2Pinning : (gl2Split (k := k)).Pinning where
  base := gl2Base
  rootHom i := rootHomGL2 k i
  isRootHom i := isRootHom_gl2 i

end RT.Witnesses.AlgebraicGeometry.Perverse.LoopGroupCell.GL2

namespace RT.Witnesses.AlgebraicGeometry.Perverse.LoopGroupCell

open HopfAlgebra AlgebraicGeometry.AffineGrassmannian GL2

section Transverse

/-- `t^c · ℚ[[t]] ⊆ ℚ((t))`. -/
def PS (c : ℤ) : Set (LaurentSeries ℚ) :=
  {f | ∃ q : PowerSeries ℚ, f = HahnSeries.single c 1 * HahnSeries.ofPowerSeries ℤ ℚ q}

lemma PS_add {c : ℤ} {f g : LaurentSeries ℚ} (hf : f ∈ PS c) (hg : g ∈ PS c) : f + g ∈ PS c := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg
  exact ⟨p + q, by rw [map_add, mul_add]⟩

lemma PS_mul {a c : ℤ} {f g : LaurentSeries ℚ} (hf : f ∈ PS a) (hg : g ∈ PS c) :
    f * g ∈ PS (a + c) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg
  refine ⟨p * q, ?_⟩
  have : HahnSeries.single (a + c) (1 : ℚ) = HahnSeries.single a 1 * HahnSeries.single c 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  rw [map_mul, this]; ring

lemma ofPS_mem (q : PowerSeries ℚ) : HahnSeries.ofPowerSeries ℤ ℚ q ∈ PS 0 :=
  ⟨q, by rw [HahnSeries.single_zero_one, one_mul]⟩

lemma zero_mem_PS (c : ℤ) : (0 : LaurentSeries ℚ) ∈ PS c := ⟨0, by simp⟩

lemma single_mem_PS {c n : ℤ} (h : c ≤ n) : HahnSeries.single n (1 : ℚ) ∈ PS c := by
  refine ⟨PowerSeries.X ^ (n - c).toNat, ?_⟩
  rw [HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single, one_mul]
  rw [show c + ((n - c).toNat : ℤ) = n by omega]

lemma ofPS_coeff_neg (q : PowerSeries ℚ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℚ q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range (by
    rintro ⟨m, hm⟩
    have : (0 : ℤ) ≤ n := hm ▸ Int.natCast_nonneg m
    omega)

lemma le_of_single_mem_PS {c n : ℤ} (h : HahnSeries.single n (1 : ℚ) ∈ PS c) : c ≤ n := by
  obtain ⟨q, hq⟩ := h
  by_contra hlt
  have h1 := congrArg (fun f : LaurentSeries ℚ => f.coeff n) hq
  simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_single_mul, one_mul] at h1
  rw [ofPS_coeff_neg q (by omega)] at h1
  exact one_ne_zero h1

/-- `GL₂` over `ℚ`, split reductive. -/
abbrev Gq : SplitReductiveGroup ℚ (GL2 ℚ) Bool XG (ℤ × ℤ) := gl2Split

/-- The loop group `GL₂(ℚ((t)))`. -/
abbrev Lq := LoopGroup ℚ (GL2 ℚ) ℚ

/-- The arc group `GL₂(ℚ[[t]])`. -/
abbrev Aq := ArcGroup ℚ (GL2 ℚ) ℚ

/-- The inclusion `GL₂(ℚ[[t]]) → GL₂(ℚ((t)))`. -/
abbrev incl : Aq →* Lq := ArcGroup.toLoopGroup ℚ (GL2 ℚ) ℚ

/-- The matrix entry `p_{ij}` of a loop. -/
def ent (p : Lq) (i j : Fin 2) : LaurentSeries ℚ := p.val.ofConv (x i j)

lemma ent_mul (p q : Lq) (i j : Fin 2) : ent (p * q) i j = ∑ l, ent p i l * ent q l j :=
  mul_val p q i j

lemma ent_incl (g : Aq) (i j : Fin 2) :
    ent (incl g) i j = HahnSeries.ofPowerSeries ℤ ℚ (g.val.ofConv (x i j)) := rfl

/-- All entries of `p` lie in `t^c ℚ[[t]]`. -/
def Integral (c : ℤ) (p : Lq) : Prop := ∀ i j, ent p i j ∈ PS c

lemma integral_incl_mul {c : ℤ} (g : Aq) {p : Lq} (hp : Integral c p) :
    Integral c (incl g * p) := by
  intro i j
  rw [ent_mul, Fin.sum_univ_two, ent_incl, ent_incl]
  have h := fun l => (zero_add c) ▸ PS_mul (ofPS_mem (g.val.ofConv (x i l))) (hp l j)
  exact PS_add (h 0) (h 1)

lemma integral_mul_incl {c : ℤ} (g : Aq) {p : Lq} (hp : Integral c p) :
    Integral c (p * incl g) := by
  intro i j
  rw [ent_mul, Fin.sum_univ_two, ent_incl, ent_incl]
  have h := fun l => (add_zero c) ▸ PS_mul (hp i l) (ofPS_mem (g.val.ofConv (x l j)))
  exact PS_add (h 0) (h 1)

/-- The determinant of a loop. -/
def dt (p : Lq) : LaurentSeries ℚ := ent p 0 0 * ent p 1 1 - ent p 0 1 * ent p 1 0

lemma dt_mul (p q : Lq) : dt (p * q) = dt p * dt q := by
  simp only [dt, ent_mul, Fin.sum_univ_two]; ring

lemma dt_incl (g : Aq) :
    dt (incl g) = HahnSeries.ofPowerSeries ℤ ℚ (g.val.ofConv (x 0 0 * x 1 1 - x 0 1 * x 1 0)) := by
  simp only [dt, ent_incl, map_mul, map_sub]

lemma dt_incl_mul_inv (g : Aq) :
    dt (incl g) * HahnSeries.ofPowerSeries ℤ ℚ (g.val.ofConv dinv) = 1 := by
  rw [dt_incl, ← map_mul, ← map_mul, det_mul_dinv, map_one, map_one]

/-- `t^ν` for `ν ∈ ℤ²`. -/
abbrev tp (ν : ℤ × ℤ) : Lq := tPow ℚ (GL2 ℚ) ((Gq.cocharacter ν).comp Gq.torus)

lemma ent_tp (ν : ℤ × ℤ) (i j : Fin 2) :
    ent (tp ν) i j = if i = j then HahnSeries.single (if i = 0 then ν.1 else ν.2) 1 else 0 := by
  have h : ent (tp ν) i j = LaurentPolynomial.toLaurentSeriesAlgHom ℚ
      (Gq.cocharacter ν (torusAlgHom ℚ (x i j))) := rfl
  rw [h, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp [SplitReductiveGroup.cocharacter, AddMonoidAlgebra.mapDomainBialgHom_single,
      LaurentPolynomial.toLaurentSeriesAlgHom, Gq, gl2Split,
      gl2Datum]
  all_goals
    rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
    rw [Algebra.smul_def, map_one, one_mul]
    rfl

lemma dt_tp (ν : ℤ × ℤ) : dt (tp ν) = HahnSeries.single (ν.1 + ν.2) 1 := by
  simp only [dt, ent_tp]
  simp [HahnSeries.single_mul_single]

lemma integral_tp {ν : ℤ × ℤ} (h1 : 0 ≤ ν.1) (h2 : 0 ≤ ν.2) : Integral 0 (tp ν) := by
  intro i j
  rw [ent_tp]
  split_ifs <;> first | exact zero_mem_PS 0 | exact single_mem_PS h1 | exact single_mem_PS h2

/-- The invariants of a `GL₂(ℚ[[t]])`-double coset: if `t^ν ∈ G(O) t^μ G(O)` with `μ ≥ 0`
entrywise, then `ν ≥ 0` entrywise and `ν₁ + ν₂ = μ₁ + μ₂` (valuation of the determinant). -/
theorem invariants {ν μ : ℤ × ℤ} (g g' : Aq) (h : tp ν = incl g * tp μ * incl g')
    (h1 : 0 ≤ μ.1) (h2 : 0 ≤ μ.2) : 0 ≤ ν.1 ∧ 0 ≤ ν.2 ∧ ν.1 + ν.2 = μ.1 + μ.2 := by
  have hI : Integral 0 (tp ν) := h ▸ integral_mul_incl g' (integral_incl_mul g (integral_tp h1 h2))
  have e00 := hI 0 0
  have e11 := hI 1 1
  rw [ent_tp] at e00 e11
  simp only [if_true] at e00 e11
  have hd : dt (tp ν) = dt (incl g) * dt (tp μ) * dt (incl g') := by rw [h, dt_mul, dt_mul]
  have hle : μ.1 + μ.2 ≤ ν.1 + ν.2 := by
    have hm : dt (tp ν) ∈ PS (0 + (μ.1 + μ.2) + 0) := by
      rw [hd, dt_incl, dt_incl, dt_tp]
      exact PS_mul (PS_mul (ofPS_mem _) (single_mem_PS le_rfl)) (ofPS_mem _)
    rw [dt_tp, zero_add, add_zero] at hm
    exact le_of_single_mem_PS hm
  have hge : ν.1 + ν.2 ≤ μ.1 + μ.2 := by
    have hm : dt (tp μ) ∈ PS (0 + (ν.1 + ν.2) + 0) := by
      have : dt (tp μ) = HahnSeries.ofPowerSeries ℤ ℚ (g.val.ofConv dinv) * dt (tp ν) *
          HahnSeries.ofPowerSeries ℤ ℚ (g'.val.ofConv dinv) := by
        rw [hd]
        linear_combination (-(dt (tp μ) * (dt (incl g') *
          HahnSeries.ofPowerSeries ℤ ℚ (g'.val.ofConv dinv)))) * dt_incl_mul_inv g -
          dt (tp μ) * dt_incl_mul_inv g'
      rw [this, dt_tp]
      exact PS_mul (PS_mul (ofPS_mem _) (single_mem_PS le_rfl)) (ofPS_mem _)
    rw [dt_tp, zero_add, add_zero] at hm
    exact le_of_single_mem_PS hm
  exact ⟨le_of_single_mem_PS e00, le_of_single_mem_PS e11, le_antisymm hge hle⟩

/-- The base `{e₁ - e₂}` of `GL₂`. -/
abbrev bq : Gq.rootDatum.Base := gl2Base

lemma mem_dom_iff (ν : ℤ × ℤ) : ν ∈ bq.dominantCoweights ↔ ν.2 ≤ ν.1 := by
  change (∀ i ∈ (gl2Base.support : Set Bool), ∃ n : ℕ,
    gl2Datum.toLinearMap (gl2Datum.root i) ν = n) ↔ _
  simp only [gl2Base, Finset.coe_singleton, Set.mem_singleton_iff, forall_eq]
  change (∃ n : ℕ, ν.1 - ν.2 = n) ↔ _
  constructor
  · rintro ⟨n, hn⟩; omega
  · intro h; exact ⟨(ν.1 - ν.2).toNat, by omega⟩

lemma positiveCoroots_eq : Gq.positiveCoroots bq = {((1 : ℤ), (-1 : ℤ))} := by
  ext d
  simp only [SplitReductiveGroup.positiveCoroots, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i = true := (gl2Base_isPos_iff i).1 hi
    subst hi'; rfl
  · rintro rfl; exact ⟨true, (gl2Base_isPos_iff true).2 rfl, rfl⟩

lemma mem_closure_iff (d : ℤ × ℤ) :
    d ∈ AddSubmonoid.closure (Gq.positiveCoroots bq) ↔ ∃ n : ℕ, d = ((n : ℤ), -(n : ℤ)) := by
  rw [positiveCoroots_eq, AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, by ext <;> simp⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by ext <;> simp⟩

lemma twoRho_apply (ν : ℤ × ℤ) : Gq.rootDatum.toLinearMap bq.twoRho ν = ν.1 - ν.2 := by
  show gl2Datum.toLinearMap gl2Base.twoRho ν = _
  rw [RootPairing.Base.twoRho, Finset.sum_filter, Fintype.sum_bool]
  simp only [gl2Base_isPos_iff, if_true, Bool.false_eq_true, if_false, add_zero]
  rfl

/-- The point `t^ν G(O)` of `Gr_{GL₂}`. -/
abbrev grPt (ν : ℤ × ℤ) : AffineGrassmannian ℚ (GL2 ℚ) ℚ := QuotientGroup.mk (tp ν)

lemma grPt_mem_cartanOrbit (ν : ℤ × ℤ) :
    grPt ν ∈ cartanOrbit ℚ (GL2 ℚ) ((Gq.cocharacter ν).comp Gq.torus) :=
  ⟨1, by simp only [map_one, one_mul]⟩

lemma grPt_mem_orbitClosure {ν μ : ℤ × ℤ} (hμ : μ.2 ≤ μ.1)
    (h : ∃ n : ℕ, ν - μ = ((n : ℤ), -(n : ℤ))) :
    grPt μ ∈ orbitClosure Gq bq ν :=
  Set.mem_iUnion₂.2 ⟨μ, ⟨(mem_dom_iff μ).2 hμ, (mem_closure_iff _).2 h⟩, grPt_mem_cartanOrbit μ⟩

lemma orbitClosure_mono {ν lam : ℤ × ℤ} (h : ∃ n : ℕ, lam - ν = ((n : ℤ), -(n : ℤ))) :
    orbitClosure Gq bq ν ⊆ orbitClosure Gq bq lam := by
  intro y hy
  obtain ⟨μ, ⟨hd, hc⟩, hy⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := (mem_closure_iff _).1 hc
  refine Set.mem_iUnion₂.2 ⟨μ, ⟨hd, (mem_closure_iff _).2 ⟨n + m, ?_⟩⟩, hy⟩
  have : lam - μ = (lam - ν) + (ν - μ) := by abel
  rw [this, hn, hm]; ext <;> simp; ring

lemma eq_mul_of_mem_cartanOrbit {ν μ : ℤ × ℤ}
    (h : grPt ν ∈ cartanOrbit ℚ (GL2 ℚ) ((Gq.cocharacter μ).comp Gq.torus)) :
    ∃ g g' : Aq, tp ν = incl g * tp μ * incl g' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := QuotientGroup.eq.1 hg
  exact ⟨g, g', by rw [hg', mul_inv_cancel_left]⟩

/-- `μ = (1, 1)`. -/
abbrev μ₀ : ℤ × ℤ := (1, 1)

/-- `λ = (2, 0)`. -/
abbrev lam₀ : ℤ × ℤ := (2, 0)

/-- The orbits `O_ν` with `t^μ ∈ \overline{O_ν} ⊆ \overline{O_λ}` are `O_{(1,1)}` and
`O_{(2,0)}`. -/
theorem transverseOrbits_eq :
    transverseOrbits Gq bq μ₀ lam₀ = {((1 : ℤ), (1 : ℤ)), ((2 : ℤ), (0 : ℤ))} := by
  ext ν
  simp only [transverseOrbits, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd, -, hsub⟩
    have hν := (mem_dom_iff ν).1 hd
    obtain ⟨μ, ⟨hdμ, hc⟩, hy⟩ :=
      Set.mem_iUnion₂.1 (hsub (grPt_mem_orbitClosure hν ⟨0, by simp; rfl⟩))
    have hμ := (mem_dom_iff μ).1 hdμ
    obtain ⟨n, hn⟩ := (mem_closure_iff _).1 hc
    have h1 : μ.1 = 2 - n := by have := congrArg Prod.fst hn; simp at this; omega
    have h2 : μ.2 = n := by have := congrArg Prod.snd hn; simp at this; omega
    obtain ⟨g, g', he⟩ := eq_mul_of_mem_cartanOrbit hy
    obtain ⟨a1, a2, a3⟩ := invariants g g' he (by omega) (by omega)
    obtain ⟨a, b⟩ := ν
    simp only [Prod.mk.injEq] at *
    omega
  · rintro (rfl | rfl)
    · exact ⟨(mem_dom_iff _).2 (by decide), grPt_mem_orbitClosure (by decide) ⟨0, by decide⟩,
        orbitClosure_mono ⟨1, by decide⟩⟩
    · exact ⟨(mem_dom_iff _).2 (by decide), grPt_mem_orbitClosure (by decide) ⟨1, by decide⟩,
        subset_rfl⟩

/-- The enumeration `ν₁ = (1, 1)`, `ν₂ = (2, 0)`. -/
def orbitEnum : Fin 2 ≃ transverseOrbits Gq bq μ₀ lam₀ :=
  Equiv.ofBijective
    (fun i => ⟨if i = 0 then ((1 : ℤ), (1 : ℤ)) else ((2 : ℤ), (0 : ℤ)), by
      rw [transverseOrbits_eq]; split_ifs <;> simp⟩)
    ⟨fun i j h => by
      have := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp_all,
    fun ⟨ν, hν⟩ => by
      rw [transverseOrbits_eq] at hν
      rcases hν with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩⟩

/-- Ginzburg's transverse cell decomposition of `\overline{O_λ}` at `μ` for `GL₂` over `ℚ`,
`μ = (1, 1)`, `λ = (2, 0)`: `O₁ = O_{(1,1)}` (dimension `0`), `O₂ = O_{(2,0)}` (dimension `2`);
the slice is the `A₁` singularity (nilpotent cone of `𝔰𝔩₂`) with its two cells.
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60). -/
def gl2TransverseCellDecomposition : TransverseCellDecomposition Gq bq μ₀ lam₀ where
  n := 2
  orbit := orbitEnum
  dim_monotone := by
    intro i j hij
    simp only
    rw [twoRho_apply, twoRho_apply]
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact absurd hij (by decide) | exact (by decide : (1 : ℤ) - 1 ≤ 2 - 0)
  lam_mem := (mem_dom_iff _).2 (by decide)

end Transverse

end RT.Witnesses.AlgebraicGeometry.Perverse.LoopGroupCell
