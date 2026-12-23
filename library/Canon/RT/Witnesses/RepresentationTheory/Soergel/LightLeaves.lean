import Canon.RepresentationTheory.Soergel.LightLeaves
import Canon.RepresentationTheory.Soergel.LightLeaves.Sanity
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

open Module TensorProduct CategoryTheory MonoidalCategory

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.LightLeaves

universe u

section Std

open CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {W : Type u} [Group W] (cs : CoxeterSystem M W)
  {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  (P : M.Realization k h)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

theorem polyAction_mul (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
    P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
  simp only [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

theorem polyAction_one : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  simp [Realization.polyAction, Module.End.one_eq_id, LinearMap.dualMap_id]

end Std

section A1

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)

theorem polyAction_simple_root (s : Fin 1) :
    realA1.polyAction cs₁ (cs₁.simple s) (SymmetricAlgebra.ι ℚ _ (realA1.root s)) =
      -SymmetricAlgebra.ι ℚ _ (realA1.root s) := by
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple]
  rw [← map_neg]
  congr 1
  ext
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, realA1.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

end A1

section Localized

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)
local notation "Q₁" => FractionRing (SymmetricAlgebra ℚ (Dual ℚ ℚ))

/-- The simple reflection acting on `R`. -/
def ps : R₁ →ₐ[ℚ] R₁ := realA1.polyAction cs₁ (cs₁.simple 0)

theorem ps_ps (f : R₁) : ps (ps f) = f := by
  rw [ps, ← AlgHom.comp_apply, ← polyAction_mul, cs₁.simple_mul_simple_self,
    polyAction_one, AlgHom.id_apply]

theorem ps_injective : Function.Injective ps := fun a b hab ↦ by
  rw [← ps_ps a, hab, ps_ps]

/-- The simple reflection acting on `Q = Frac(R)`. -/
def σ : Q₁ →+* Q₁ := IsLocalization.map Q₁ ps.toRingHom
  (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ ps_injective)

theorem σ_alg (f : R₁) : σ (algebraMap R₁ Q₁ f) = algebraMap R₁ Q₁ (ps f) :=
  IsLocalization.map_eq _ _

theorem σ_σ (q : Q₁) : σ (σ q) = q := by
  have : σ.comp σ = RingHom.id Q₁ := IsLocalization.ringHom_ext (nonZeroDivisors R₁)
    (RingHom.ext fun f ↦ by simp [σ_alg, ps_ps])
  exact congrArg (fun φ : Q₁ →+* Q₁ ↦ φ q) this

theorem σ_rat (c : ℚ) : σ (algebraMap ℚ Q₁ c) = algebraMap ℚ Q₁ c := by
  rw [IsScalarTower.algebraMap_apply ℚ R₁ Q₁, σ_alg, AlgHom.commutes]

/-- The root `α_s ∈ Q`. -/
def αQ : Q₁ := algebraMap R₁ Q₁ (SymmetricAlgebra.ι ℚ _ (realA1.root 0))

theorem σ_αQ : σ αQ = -αQ := by
  rw [αQ, σ_alg, ps, polyAction_simple_root 0, map_neg]

theorem αQ_ne_zero : αQ ≠ 0 := by
  intro h
  have h1 : SymmetricAlgebra.ι ℚ _ (realA1.root 0) = 0 :=
    IsFractionRing.injective R₁ Q₁ (h.trans (map_zero _).symm)
  have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) h1
  simp [realA1] at h2

/-- `M ↦ M^s`: `M` with `Q` acting through `s`. -/
abbrev Tw : ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁ := ModuleCat.restrictScalars σ

/-- `B_s = - ⊗_Q (Q ⊕ Q_s)`: `M ↦ M ⊕ M^s`. -/
def Bf : ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁ where
  obj M := ModuleCat.of Q₁ (M × Tw.obj M)
  map f := ModuleCat.ofHom (f.hom.prodMap (Tw.map f).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M N : ModuleCat.{0} Q₁}

/-- `M^s → M`, the identity of the underlying group. -/
def un (m : Tw.obj M) : M := m

/-- `M → M^s`, the identity of the underlying group. -/
def tw (m : M) : Tw.obj M := m

@[simp] theorem un_tw (m : M) : un (tw m) = m := rfl
@[simp] theorem tw_un (m : Tw.obj M) : tw (un m) = m := rfl
@[simp] theorem un_add (m m' : Tw.obj M) : un (m + m') = un m + un m' := rfl
@[simp] theorem un_sub (m m' : Tw.obj M) : un (m - m') = un m - un m' := rfl
@[simp] theorem un_neg (m : Tw.obj M) : un (-m) = -un m := rfl
@[simp] theorem un_zero : un (0 : Tw.obj M) = 0 := rfl
@[simp] theorem un_smul (q : Q₁) (m : Tw.obj M) : un (q • m) = σ q • un m := rfl
theorem ext_tw (m m' : Tw.obj M) (h : un m = un m') : m = m' := h

@[simp] theorem Bf_map_apply (f : M ⟶ N) (x : Bf.obj M) :
    (Bf.map f).hom x = (f.hom x.1, tw (f.hom (un x.2))) := rfl

instance : Bf.Additive where
  map_add := rfl

instance : Bf.Linear ℚ where
  map_smul f c := by
    ext x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change (c • f).hom (un x.2) = σ (algebraMap ℚ Q₁ c) • f.hom (un x.2)
    rw [σ_rat]
    rfl

variable (M)

/-- The start dot `m ↦ (α_s m, 0)`. -/
def dotS : M →ₗ[Q₁] Bf.obj M where
  toFun m := (αQ • m, 0)
  map_add' m m' := Prod.ext (smul_add _ _ _) (add_zero _).symm
  map_smul' q m := Prod.ext (smul_comm αQ q m) (smul_zero _).symm

/-- The end dot `(a, b) ↦ a`. -/
def dotE : Bf.obj M →ₗ[Q₁] M := LinearMap.fst Q₁ M (Tw.obj M)

/-- The merge `((a, b), (c, d)) ↦ (α_s⁻¹ (a - d), α_s⁻¹ (c - b))`. -/
def mergeL : Bf.obj (Bf.obj M) →ₗ[Q₁] Bf.obj M where
  toFun x := (αQ⁻¹ • (x.1.1 - un (un x.2).2), tw (αQ⁻¹ • ((un x.2).1 - un x.1.2)))
  map_add' x y := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • ((x.1.1 + y.1.1) - (un (un x.2).2 + un (un y.2).2)) =
        αQ⁻¹ • (x.1.1 - un (un x.2).2) + αQ⁻¹ • (y.1.1 - un (un y.2).2)
      rw [← smul_add]; congr 1; abel
    · change αQ⁻¹ • (((un x.2).1 + (un y.2).1) - (un x.1.2 + un y.1.2)) =
        αQ⁻¹ • ((un x.2).1 - un x.1.2) + αQ⁻¹ • ((un y.2).1 - un y.1.2)
      rw [← smul_add]; congr 1; abel
  map_smul' q x := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (q • x.1.1 - σ (σ q) • un (un x.2).2) = q • (αQ⁻¹ • (x.1.1 - un (un x.2).2))
      rw [σ_σ, ← smul_sub, smul_comm]
    · change αQ⁻¹ • (σ q • (un x.2).1 - σ q • un x.1.2) =
        σ q • (αQ⁻¹ • ((un x.2).1 - un x.1.2))
      rw [← smul_sub, smul_comm]

/-- The split `(u, v) ↦ ((u, v), (v, u))`. -/
def splitL : Bf.obj M →ₗ[Q₁] Bf.obj (Bf.obj M) where
  toFun x := ((x.1, x.2), tw (un x.2, tw x.1))
  map_add' x y := rfl
  map_smul' q x := by
    refine Prod.ext rfl (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    change q • x.1 = σ (σ q) • x.1
    rw [σ_σ]

variable {M}

@[simp] theorem dotS_apply (m : M) : dotS M m = (αQ • m, 0) := rfl
@[simp] theorem dotE_apply (x : Bf.obj M) : dotE M x = x.1 := rfl
@[simp] theorem mergeL_apply (x : Bf.obj (Bf.obj M)) : mergeL M x =
    (αQ⁻¹ • (x.1.1 - un (un x.2).2), tw (αQ⁻¹ • ((un x.2).1 - un x.1.2))) := rfl
@[simp] theorem splitL_apply (x : Bf.obj M) :
    splitL M x = ((x.1, x.2), tw (un x.2, tw x.1)) := rfl

/-- Bott–Samelson functors `B_x = B_{x₁} ⋙ ⋯ ⋙ B_{xₙ}`. -/
def word : List (Fin 1) → (ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁)
  | [] => 𝟭 _
  | _ :: x => Bf ⋙ word x

instance word_additive : ∀ x, (word x).Additive
  | [] => inferInstanceAs (𝟭 _).Additive
  | _ :: x => have := word_additive x; inferInstanceAs (Bf ⋙ word x).Additive

instance word_linear : ∀ x, (word x).Linear ℚ
  | [] => inferInstanceAs ((𝟭 _).Linear ℚ)
  | _ :: x => have := word_linear x; inferInstanceAs ((Bf ⋙ word x).Linear ℚ)

/-- Being a Bott–Samelson functor. -/
def Pw : ObjectProperty (ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁) := fun F ↦ ∃ x, F = word x

theorem word_append (x y : List (Fin 1)) : word x ⋙ word y = word (x ++ y) := by
  induction x with
  | nil => rfl
  | cons s x ih => exact congrArg (Bf ⋙ ·) ih

instance : Pw.IsMonoidal where
  prop_unit := ⟨[], rfl⟩
  prop_tensor := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x ++ y, word_append x y⟩

/-- `D_Q` for `A₁`: the Bott–Samelson functors on `Q`-modules and all natural transformations. -/
abbrev CQ : Type 1 := Pw.FullSubcategory

instance (Z : CQ) : Z.obj.Additive := by
  obtain ⟨F, x, rfl⟩ := Z
  exact word_additive x

instance (Z : CQ) : Z.obj.Linear ℚ := by
  obtain ⟨F, x, rfl⟩ := Z
  exact word_linear x

instance : MonoidalPreadditive CQ where
  whiskerLeft_zero := by intros; ext; rfl
  zero_whiskerRight {X Y Z} := by
    ext M : 3
    exact X.obj.map_zero _ _
  whiskerLeft_add _ _ := by ext; rfl
  add_whiskerRight {X Y Z} f g := by
    ext M : 3
    exact X.obj.map_add

instance : MonoidalLinear ℚ CQ where
  whiskerLeft_smul _ _ _ _ _ := by ext; rfl
  smul_whiskerRight c {Y Z} f X := by
    ext M : 3
    exact X.obj.map_smul _ _

/-- The start dot `𝟙 → B_s`. -/
def startDotT : 𝟭 (ModuleCat.{0} Q₁) ⟶ Bf where
  app M := ModuleCat.ofHom (dotS M)
  naturality _ _ f := by
    ext x
    exact Prod.ext (map_smul f.hom αQ x).symm (map_zero f.hom).symm

/-- The end dot `B_s → 𝟙`. -/
def endDotT : Bf ⟶ 𝟭 (ModuleCat.{0} Q₁) where
  app M := ModuleCat.ofHom (dotE M)

/-- The merge `B_s B_s → B_s`. -/
def mergeT : Bf ⋙ Bf ⟶ Bf where
  app M := ModuleCat.ofHom (mergeL M)
  naturality _ _ f := by
    ext x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (f.hom x.1.1 - f.hom (un (un x.2).2)) = f.hom (αQ⁻¹ • (x.1.1 - un (un x.2).2))
      rw [map_smul, map_sub]
    · change αQ⁻¹ • (f.hom (un x.2).1 - f.hom (un x.1.2)) =
        f.hom (αQ⁻¹ • ((un x.2).1 - un x.1.2))
      rw [map_smul, map_sub]

/-- The split `B_s → B_s B_s`. -/
def splitT : Bf ⟶ Bf ⋙ Bf where
  app M := ModuleCat.ofHom (splitL M)

/-- Multiplication by `q` on every `Q`-module. -/
def boxNat (q : Q₁) : 𝟭 (ModuleCat.{0} Q₁) ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (q • LinearMap.id)
  naturality _ _ f := by
    ext x
    exact (map_smul f.hom q x).symm

theorem end_ext {φ ψ : End (𝟙_ CQ)}
    (h : ∀ M x, ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app M).hom x = ((ψ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app M).hom x) :
    φ = ψ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun M ↦ ModuleCat.hom_ext (LinearMap.ext (h M))))

/-- `Q`-boxes: `q ↦ (q · -)`. -/
def boxQ1 : Q₁ →ₐ[ℚ] End (𝟙_ CQ) where
  toFun q := ObjectProperty.homMk (boxNat q)
  map_one' := end_ext fun _ _ ↦ one_smul _ _
  map_mul' q q' := end_ext fun _ x ↦ mul_smul q q' x
  map_zero' := end_ext fun _ _ ↦ zero_smul _ _
  map_add' q q' := end_ext fun _ x ↦ add_smul q q' x
  commutes' _ := end_ext fun _ _ ↦ rfl

/-- `B_s` in `D_Q`. -/
def objB : CQ := ⟨Bf, [0], (Functor.comp_id Bf).symm⟩

/-- The Elias–Williamson generators of `D_Q` for `A₁`. -/
def gensQ : realA1.SoergelGenerators CQ where
  obj _ := objB
  box := boxQ1.comp (IsScalarTower.toAlgHom ℚ R₁ Q₁)
  startDot _ := ObjectProperty.homMk startDotT
  endDot _ := ObjectProperty.homMk endDotT
  merge _ := ObjectProperty.homMk mergeT
  split _ := ObjectProperty.homMk splitT
  vertex s t h := (h (Subsingleton.elim s t)).elim

theorem foldr_obj (x : List (Fin 1)) :
    ((x.map gensQ.obj).foldr (· ⊗ ·) (𝟙_ CQ)).obj = word x := by
  induction x with
  | nil => rfl
  | cons s x ih =>
    change Bf ⋙ _ = Bf ⋙ word x
    rw [ih]

theorem σ_αQ_inv : σ αQ⁻¹ = -αQ⁻¹ := by
  rw [map_inv₀, σ_αQ, inv_neg]

theorem assoc_aux (a d g f : M) :
    αQ⁻¹ • (αQ⁻¹ • (a - d) - αQ⁻¹ • (g - f)) = αQ⁻¹ • (αQ⁻¹ • (a - g) - σ αQ⁻¹ • (f - d)) := by
  rw [σ_αQ_inv, neg_smul, sub_neg_eq_add, ← smul_sub, ← smul_add]
  congr 2
  abel

theorem frob_aux (a b : M) : αQ⁻¹ • (a - b) = σ αQ⁻¹ • (b - a) := by
  rw [σ_αQ_inv, neg_smul, ← smul_neg, neg_sub]

theorem forcing_aux (f g : R₁)
    (hfg : SymmetricAlgebra.ι ℚ _ (realA1.root 0) * g = f - realA1.polyAction cs₁ (cs₁.simple 0) f)
    (m : M) : algebraMap R₁ Q₁ f • m = algebraMap R₁ Q₁ (realA1.polyAction cs₁ (cs₁.simple 0) f) •
      m + αQ • (algebraMap R₁ Q₁ g • m) := by
  rw [smul_smul, ← add_smul]
  congr 1
  rw [αQ, ← map_mul, hfg, ← map_add]
  congr 1
  ring

theorem forcing_aux' (f : R₁) (m : M) :
    algebraMap R₁ Q₁ f • m = σ (algebraMap R₁ Q₁ (ps f)) • m + 0 := by
  rw [add_zero, σ_alg, ps_ps]

set_option maxHeartbeats 1000000 in
/-- `D_Q` for `A₁` as a diagrammatic Hecke category (one-colour relations). -/
abbrev heckeQ : realA1.DiagrammaticHeckeModel cs₁ where
  C := CQ
  gens := gensQ
  root_surjective _ y := ⟨y / 2, by simp [realA1]; ring⟩
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso X := by
    obtain ⟨F, x, rfl⟩ := X
    exact ⟨x, ⟨Pw.isoMk (eqToIso (foldr_obj x).symm)⟩⟩
  box_injective f g hfg := by
    have := congrArg (fun φ : End (𝟙_ CQ) ↦
      ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app (ModuleCat.of Q₁ Q₁)).hom (1 : Q₁)) hfg
    exact IsFractionRing.injective R₁ Q₁ (by simpa [gensQ, boxQ1, boxNat] using this)
  unit _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (αQ • x.1 - 0) = x.1
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
    · change αQ⁻¹ • (αQ • un x.2 - 0) = un x.2
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
  unit' _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (αQ • x.1 - 0) = x.1
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
    · change αQ⁻¹ • (0 - σ αQ • un x.2) = un x.2
      rw [σ_αQ, zero_sub, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
  counit _ := by
    ext M x
    rfl
  counit' _ := by
    ext M x
    rfl
  assoc _ := by
    ext M y
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact assoc_aux y.1.1.1 (un (un y.1.2).2) (un (un y.2).2).1 (un (un y.2).1.2)
    · exact assoc_aux (un y.2).1.1 (un (un (un y.2).2).2) (un y.1.2).1 (un y.1.1.2)
  coassoc _ := by
    ext M x
    rfl
  frobenius _ := by
    ext M x
    refine Prod.ext (Prod.ext rfl (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    · exact frob_aux (un x.2).1 (un x.1.2)
    · exact frob_aux x.1.1 (un (un x.2).2)
  needle _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (x.1 - x.1) = 0
      rw [sub_self, smul_zero]
    · change αQ⁻¹ • (un x.2 - un x.2) = 0
      rw [sub_self, smul_zero]
  barbell _ := by
    ext M x
    rfl
  forcing s f g hfg := by
    obtain rfl : s = 0 := Subsingleton.elim _ _
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact forcing_aux f g hfg x.1
    · exact forcing_aux' f (un x.2)

end Localized

section Choice

open CoxeterMatrix.Realization.DiagrammaticHeckeModel

/-- `W(A₁) = {1, s}`. -/
theorem eq_one_or_eq_simple (w : (CoxeterMatrix.A 1).Group) : w = 1 ∨ w = cs₁.simple 0 := by
  obtain ⟨l, rfl⟩ := cs₁.wordProd_surjective w
  induction l with
  | nil => exact Or.inl cs₁.wordProd_nil
  | cons a l ih =>
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [cs₁.wordProd_cons]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs₁.simple_mul_simple_self 0)

theorem simple_ne_one : cs₁.simple 0 ≠ 1 := fun h ↦ by
  have := congrArg cs₁.length h
  rw [cs₁.length_simple, cs₁.length_one] at this
  exact one_ne_zero this

open scoped Classical in
/-- The chosen rex of `w ∈ W(A₁)`: `∅` for `w = 1`, `s` for `w = s`. -/
def rexA1 (w : (CoxeterMatrix.A 1).Group) : cs₁.RexGraph w :=
  if hw : w = 1 then
    ⟨[], show cs₁.length (cs₁.wordProd []) = 0 by rw [cs₁.wordProd_nil, cs₁.length_one],
      by rw [hw, cs₁.wordProd_nil]⟩
  else
    ⟨[0], show cs₁.length (cs₁.wordProd [0]) = 1 by rw [cs₁.wordProd_singleton, cs₁.length_simple],
      by rw [cs₁.wordProd_singleton]; exact ((eq_one_or_eq_simple w).resolve_left hw).symm⟩

open scoped Classical in
theorem rexA1_word (w : (CoxeterMatrix.A 1).Group) :
    (rexA1 w).word = if w = 1 then [] else [0] := by
  unfold rexA1
  split_ifs <;> rfl

/-- The subexpression `e` of `x` expresses the product of the letters it keeps. -/
theorem subexpressionEndpoint_eq (x : List (Fin 1)) (e : Fin x.length → Bool) :
    cs₁.subexpressionEndpoint x e =
      ((x.zip (List.ofFn e)).map fun p ↦ if p.2 then cs₁.simple p.1 else 1).prod := by
  unfold CoxeterSystem.subexpressionEndpoint CoxeterSystem.bruhatStroll
  rw [Fin.val_last, List.take_of_length_le (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zip, List.getElem_ofFn]

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : (CoxeterMatrix.A 1).Realization k h}
  (D : P.DiagrammaticHeckeModel cs₁)

theorem exists_isLightLeaf_replicate (e : List Bool) : ∃ w : List (Fin 1), (w = [] ∨ w = [0]) ∧
    ∃ φ ψ, D.IsLightLeaf (List.replicate e.length 0) e w φ ψ := by
  induction e using List.reverseRecOn with
  | nil => exact ⟨[], Or.inl rfl, _, _, IsLightLeaf.nil⟩
  | append_singleton e b ih =>
    obtain ⟨w, hw, φ, ψ, hl⟩ := ih
    have hs : ¬cs₁.IsRightDescent (cs₁.wordProd []) 0 := by
      simpa only [CoxeterSystem.wordProd_nil] using cs₁.not_isRightDescent_one 0
    rw [List.length_append, List.length_singleton, List.replicate_succ']
    rcases hw with rfl | rfl <;> cases b
    · exact ⟨[], Or.inl rfl, _, _, hl.upZero 0 hs⟩
    · exact ⟨[0], Or.inr rfl, _, _, hl.upOne 0 hs⟩
    · exact ⟨[0], Or.inr rfl, _, _, IsLightLeaf.downZero (w := []) 0 hl⟩
    · exact ⟨[], Or.inl rfl, _, _, IsLightLeaf.downOne (w := []) 0 hl⟩

theorem exists_isLightLeaf (e : List Bool) (x : List (Fin 1)) (hx : x.length = e.length) :
    ∃ w : List (Fin 1), (w = [] ∨ w = [0]) ∧ ∃ φ ψ, D.IsLightLeaf x e w φ ψ := by
  obtain rfl : x = List.replicate e.length 0 :=
    List.eq_replicate_iff.mpr ⟨hx, fun _ _ ↦ Subsingleton.elim _ _⟩
  exact exists_isLightLeaf_replicate D e

/-- The light leaf of `(x, e)` lands in the chosen rex of `x^e`. -/
theorem exists_isLightLeaf_rex (x : List (Fin 1)) (e : Fin x.length → Bool) :
    ∃ φ ψ, D.IsLightLeaf x (List.ofFn e) (rexA1 (cs₁.subexpressionEndpoint x e)).word φ ψ := by
  obtain ⟨w, hw, φ, ψ, hl⟩ := exists_isLightLeaf D (List.ofFn e) x (List.length_ofFn).symm
  have hprod := (D.isLightLeaf_target hl).2.2
  rw [← subexpressionEndpoint_eq] at hprod
  have hw' : (rexA1 (cs₁.subexpressionEndpoint x e)).word = w := by
    rw [rexA1_word, ← hprod]
    rcases hw with rfl | rfl
    · rw [cs₁.wordProd_nil, if_pos rfl]
    · rw [cs₁.wordProd_singleton, if_neg simple_ne_one]
  rw [hw']
  exact ⟨φ, ψ, hl⟩

/-- The choice of light leaves of `A₁` in any `D`: rexes `∅` and `s`, and for each `(x, e)` its
light leaf (unique, as `A₁` has no braid moves). -/
def lightLeavesChoiceOf : D.LightLeavesChoice where
  rex := rexA1
  leaf x e := (exists_isLightLeaf_rex D x e).choose
  flip x e := (exists_isLightLeaf_rex D x e).choose_spec.choose
  isLightLeaf x e := (exists_isLightLeaf_rex D x e).choose_spec.choose_spec

end Choice

/-- A choice of light leaves (Elias–Williamson, *Soergel calculus*, §1.5) for `A₁` over `ℚ` in
`D_Q` (`B_s : M ↦ M ⊕ M^s` on `Q`-modules, `Q = Frac(R)`): the rex `∅` of `1` and `s` of `s`,
and for each subexpression `e` of `x = s⋯s` the light leaf `LL_{x,e}` built by U0/U1/D0/D1. -/
def lightLeavesChoiceA1 : heckeQ.LightLeavesChoice := lightLeavesChoiceOf heckeQ

end RT.Witnesses.RepresentationTheory.Soergel.LightLeaves

end
