import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon AlgebraicGeometry.Drinfeld
  TensorProduct

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.QTower

/-- In `R ⊗_R R`, `r ⊗ s = s ⊗ r`. -/
theorem tmul_comm_self {R : Type*} [CommRing R] (r s : R) : r ⊗ₜ[R] s = s ⊗ₜ[R] r :=
  (TensorProduct.lid R R).injective (by simp only [TensorProduct.lid_tmul, smul_eq_mul, mul_comm])

/-- Any map `Fin 1 → Fin 1` is onto, so extending along it is `g`. -/
theorem extend_fin_one {γ : Type*} (f : Fin 1 → Fin 1) (g e' : Fin 1 → γ) :
    Function.extend f g e' = g := by
  funext i
  have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
  rw [show i = f 0 from Subsingleton.elim _ _, hf.extend_apply, Subsingleton.elim (f 0) 0]

/-- Precomposing with a map `Fin 1 → Fin 1` changes nothing. -/
theorem comp_fin_one {γ : Type*} (g : Fin 1 → γ) (h : Fin 1 → Fin 1) : g ∘ h = g :=
  funext fun _ ↦ congrArg g (Subsingleton.elim _ _)

/-- The `1`-form `x_1 = id : Λ^1 M → M`. -/
def idForm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : M [⋀^Fin 1]→ₗ[R] M :=
  AlternatingMap.ofSubsingleton R M M (0 : Fin 1) LinearMap.id

/-- `O_Y` as an `O_Y`-module. -/
abbrev unitM (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- `O ≅ O^1`. -/
def unitIsoFree (Y : Scheme.{u}) : unitM Y ≅ SheafOfModules.free (ULift.{u} (Fin 1)) where
  hom := (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf).inv
  inv := (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf).hom
  hom_inv_id := (coproductUniqueIso _).inv_hom_id
  inv_hom_id := (coproductUniqueIso _).hom_inv_id

/-- `O_Y` is a line bundle. -/
theorem unitM_rank (Y : Scheme.{u}) : IsLocallyFreeWithRank (fun _ ↦ 1) (unitM Y) :=
  fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨Scheme.Modules.restrictUnitIso _ ≪≫ unitIsoFree _⟩⟩

/-- The forms `x_1 = c f_1`, `x_2 = c (f_1 ∧ f_2)` of a flag, valued in `R`. -/
def flagForms {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) : ∀ i, 0 < i → i ≤ 2 → E [⋀^Fin i]→ₗ[R] R
  | 1, _, _ => c • AlternatingMap.ofSubsingleton R E R 0 f₁
  | 2, _, _ => c • Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![f₁, f₂])
  | 0, h, _ => absurd h (lt_irrefl 0)
  | _ + 3, _, h => absurd h (by omega)

/-- `Finset.univ.powersetCard 1` of `Fin 2`. -/
theorem powersetCard_one_fin_two :
    (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide

/-- `Finset.univ.powersetCard 2` of `Fin 2`. -/
theorem powersetCard_two_fin_two :
    (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide

/-- `Finset.univ.powersetCard 1` of `Fin 1`. -/
theorem powersetCard_one_fin_one :
    (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by decide

/-- A `2 × 2` determinant of rows. -/
theorem detRowAlternating_fin_two {R : Type*} [CommRing R] (u : Fin 2 → Fin 2 → R) :
    Matrix.detRowAlternating u = u 0 0 * u 1 1 - u 0 1 * u 1 0 :=
  Matrix.det_fin_two u

/-- The forms of a flag satisfy the Plücker relations of degree `≤ 2`, incidence included. -/
theorem isPlucker_flagForms {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) : AlternatingMap.IsPlucker (N := fun _ ↦ R) 2 (flagForms c f₁ f₂) := by
  intro a b hb hba ha m hm hm0 v w
  apply (TensorProduct.lid R R).injective
  rw [map_sum]
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
      (a = 1 ∧ b = 1 ∧ m = 1) ∨ (a = 2 ∧ b = 1 ∧ m = 1) ∨ (a = 2 ∧ b = 2 ∧ m = 1) ∨
        (a = 2 ∧ b = 2 ∧ m = 2) := by omega
  · rw [powersetCard_one_fin_one, Finset.sum_singleton, dif_pos (by decide)]
    simp only [flagForms, TensorProduct.lid_tmul, extend_fin_one, comp_fin_one,
      AlternatingMap.smul_apply, AlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]
    ring
  · rw [powersetCard_one_fin_two, Finset.sum_pair (by decide), dif_pos (by decide),
      dif_pos (by decide)]
    simp only [flagForms, TensorProduct.lid_tmul, extend_fin_one, AlternatingMap.smul_apply,
      AlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul,
      AlternatingMap.compLinearMap_apply, detRowAlternating_fin_two]
    simp [Function.extend_def, Finset.orderEmbOfFin_singleton,
      Fin.fin_one_eq_zero]
    ring
  · rw [powersetCard_one_fin_two, Finset.sum_pair (by decide), dif_pos (by decide),
      dif_pos (by decide)]
    simp only [flagForms, TensorProduct.lid_tmul, AlternatingMap.smul_apply, smul_eq_mul,
      AlternatingMap.compLinearMap_apply, detRowAlternating_fin_two]
    simp [Function.extend_def, Finset.orderEmbOfFin_singleton,
      Fin.fin_one_eq_zero, Fin.castLE]
    ring
  · rw [powersetCard_two_fin_two, Finset.sum_singleton, dif_pos (by decide)]
    have hσ : ⇑((Finset.univ : Finset (Fin 2)).orderEmbOfFin (by decide)) = id :=
      (Finset.orderEmbOfFin_unique _ (fun x ↦ Finset.mem_univ x) strictMono_id).symm
    have hc : Fin.castLE (le_refl 2) = id := funext fun _ ↦ rfl
    have he : ∀ (g e : Fin 2 → E), Function.extend id g e = g := fun g e ↦
      funext fun i ↦ Function.injective_id.extend_apply g e i
    simp only [hσ, hc, Function.comp_id, he, TensorProduct.lid_tmul, smul_eq_mul]
    exact mul_comm _ _

/-- `x_1(v) = c f_1(v)`. -/
theorem flagForms_one_apply {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) (hi : 0 < 1) (hk : 1 ≤ 2) (v : Fin 1 → E) :
    flagForms c f₁ f₂ 1 hi hk v = c * f₁ (v 0) := rfl

/-- `x_2(v, w) = c (f_1(v) f_2(w) - f_2(v) f_1(w))`. -/
theorem flagForms_two_apply {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) (hi : 0 < 2) (hk : 2 ≤ 2) (v : Fin 2 → E) :
    flagForms c f₁ f₂ 2 hi hk v = c * (f₁ (v 0) * f₂ (v 1) - f₂ (v 0) * f₁ (v 1)) := by
  simp only [flagForms, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply,
    detRowAlternating_fin_two, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]

/-- The `O_Y`-linear map of sections of a morphism of `O_Y`-modules. -/
def appLinear {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens) :
    Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U) where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ

/-- `e (e⁻¹ x) = x` on sections. -/
theorem iso_app_inv_hom {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (U : Y.Opens)
    (x : Γ(N, U)) : e.hom.app U (e.inv.app U x) = x := by
  have := congrArg (fun f ↦ Scheme.Modules.Hom.app f U x) e.inv_hom_id
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at this
  exact this

/-- `O_{X_T} ≅ O_X ⊠ O_T` when `T → S` is an open immersion (so `X_T → X` is one). -/
def constUnitIso {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S) [IsOpenImmersion T.hom] :
    unitM (family p T) ≅ family.const p T (unitM X) :=
  (Scheme.Modules.restrictUnitIso _).symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (pullback.fst p T.hom)).app _

/-- The base `S = Spec ℚ`. -/
abbrev S0 : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The curve `X = 𝔸¹_ℚ = Spec ℚ[t]`. -/
abbrev A1 : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℚ))

/-- The structure map `𝔸¹_ℚ → Spec ℚ`. -/
def a1Proj : A1 ⟶ S0 := Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The test scheme `T = S`. -/
abbrev T0 : Over S0 := Over.mk (𝟙 S0)

instance : IsOpenImmersion T0.hom := inferInstanceAs (IsOpenImmersion (𝟙 S0))

instance : Surjective a1Proj :=
  ⟨fun _ ↦ ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ)), Subsingleton.elim _ _⟩⟩

instance : IsIso (pullback.fst a1Proj T0.hom) :=
  inferInstanceAs (IsIso (pullback.fst a1Proj (𝟙 S0)))

instance : Unique T0.left := inferInstanceAs (Unique (Spec (CommRingCat.of ℚ)))

/-- The coordinate `t ∈ Γ(𝔸¹, O)`. -/
def coordT : Γ(A1, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X

/-- Restriction of a global section to `V`. -/
abbrev resTop {Y : Scheme.{u}} (s : Γ(Y, ⊤)) (V : Y.Opens) : Γ(Y, V) :=
  Y.presheaf.map (homOfLE le_top).op s

/-- `X_T = 𝔸¹ ×_S S`. -/
abbrev XT : Scheme.{0} := family a1Proj T0

/-- `t` pulled back to `X_T = 𝔸¹ ×_S S`. -/
def coordTT : Γ(family a1Proj T0, ⊤) := (pullback.fst a1Proj T0.hom).appTop coordT

/-- The generic point `(0)` of `𝔸¹`. -/
def genericPt : A1 := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ))

/-- `t` is nonzero at the generic point. -/
theorem genericPt_mem : genericPt ∈ (A1.basicOpen (U := ⊤) coordT : Set A1) := by
  rw [coordT, basicOpen_eq_of_affine]
  exact Polynomial.X_ne_zero

/-- `D(t) ⊆ X_T` is nonempty. -/
theorem exists_mem_basicOpen_coordTT :
    ∃ y : family a1Proj T0, y ∈ (family a1Proj T0).basicOpen coordTT := by
  obtain ⟨y, hy⟩ := (pullback.fst a1Proj T0.hom).surjective genericPt
  refine ⟨y, ?_⟩
  rw [coordTT, ← Scheme.preimage_basicOpen_top]
  show (pullback.fst a1Proj T0.hom) y ∈ A1.basicOpen coordT
  rw [hy]; exact genericPt_mem

/-- A global section is a unit on every open inside its basic open. -/
theorem isUnit_resTop_of_le {Y : Scheme.{u}} (s : Γ(Y, ⊤)) {V : Y.Opens}
    (hV : V ≤ Y.basicOpen s) : IsUnit (resTop s V) := by
  have h := (Y.toRingedSpace.isUnit_res_basicOpen s).map (Y.presheaf.map (homOfLE hV).op).hom
  rw [resTop, show (homOfLE le_top).op = (homOfLE (Y.basicOpen_le s)).op ≫ (homOfLE hV).op
    from rfl, Functor.map_comp, CommRingCat.comp_apply]
  exact h

/-- `O ⊗ O ≅ O`: the left unitor, sheafified. -/
def tensorUnitIso (Y : Scheme.{u}) : Scheme.Modules.tensorObj (unitM Y) (unitM Y) ≅ unitM Y :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor
        (C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ _ _)) (unitM Y).val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit).app
      (unitM Y)

/-- The trivial torsor: `L^χ = O` for every character. -/
def trivialLines (Y : Scheme.{u}) (Λ : Type*) [AddCommGroup Λ] : Y.CharacterLineBundles Λ where
  line _ := unitM Y
  line_rank _ := unitM_rank Y
  zero := Iso.refl _
  add _ _ := (tensorUnitIso Y).symm

/-- `Ω^a` on `𝔸¹`: `Ω_{𝔸¹} = O dt ≅ O`, so every power is `O`. -/
abbrev omegaA1 : A1.CharacterLineBundles ℤ := trivialLines A1 ℤ

/-- `O_{X_T} ≅ O_{𝔸¹} ⊠ O_T`. -/
def eConst : unitM (family a1Proj T0) ≅ family.const a1Proj T0 (unitM A1) := constUnitIso _ _

/-- Evaluation at `t = 0`. -/
def ev0 : CommRingCat.of (Polynomial ℚ) ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The `S`-point `x = 0` of `𝔸¹`. -/
def origin : T0 ⟶ Over.mk a1Proj := Over.homMk (Spec.map ev0) (by
  show Spec.map ev0 ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp [ev0])

/-- `X_T = 𝔸¹ ×_S S` is affine. -/
instance : IsAffine (family a1Proj T0) := by dsimp [family]; infer_instance

/-- A linear map carries `I • ⊤` into `I • ⊤`. -/
theorem map_mem_smul_top {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (g : M →ₗ[A] N) (I : Ideal A) {x : M}
    (hx : x ∈ I • (⊤ : Submodule A M)) : g x ∈ I • (⊤ : Submodule A N) := by
  have := Submodule.mem_map_of_mem (f := g) hx
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

/-- Sections of `O` are the ring of sections, as `Γ(Y, U)`-modules. -/
def unitSecEquiv (Y : Scheme.{u}) (U : Y.Opens) : Γ(unitM Y, U) ≃ₗ[Γ(Y, U)] Γ(Y, U) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `IsPlucker` is carried along linear maps of the targets. -/
theorem isPlucker_map {A E : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] {k : ℕ}
    {y : ∀ i, 0 < i → i ≤ k → E [⋀^Fin i]→ₗ[A] A}
    (hy : AlternatingMap.IsPlucker (N := fun _ ↦ A) k y) (g : ∀ i, A →ₗ[A] N i) :
    AlternatingMap.IsPlucker k fun i hi hk ↦ (g i).compAlternatingMap (y i hi hk) := by
  intro a b hb hba ha m hm hm0 v w
  simp only [LinearMap.compAlternatingMap_apply]
  rw [← TensorProduct.map_tmul, hy a b hb hba ha m hm hm0 v w, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs
  · exact TensorProduct.map_tmul _ _ _ _
  · exact map_zero _

/-- `O²`. -/
abbrev freeTwo (Y : Scheme.{u}) : Y.Modules := SheafOfModules.free (ULift.{u} (Fin 2))

/-- `O²` has rank `2`. -/
theorem freeTwo_rank (Y : Scheme.{u}) : IsLocallyFreeWithRank (fun _ ↦ 2) (freeTwo Y) :=
  fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨Scheme.Modules.restrictFunctorId.app _⟩⟩

/-- The coordinate `e_j^* : O² → O`. -/
def coordProj (Y : Scheme.{u}) (j : Fin 2) : freeTwo Y ⟶ unitM Y :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _)
    fun i : ULift.{u} (Fin 2) ↦ (if i.down = j then 𝟙 (unitM Y) else 0 : unitM Y ⟶ unitM Y)

/-- The basis vector `e_j : O → O²`. -/
def basisVec (Y : Scheme.{u}) (j : Fin 2) : unitM Y ⟶ freeTwo Y := SheafOfModules.ιFree ⟨j⟩

/-- `e_l^* e_j = δ_{jl}`. -/
theorem basisVec_coordProj (Y : Scheme.{u}) (j l : Fin 2) :
    basisVec Y j ≫ coordProj Y l = if j = l then 𝟙 _ else 0 := by
  rw [basisVec, coordProj, ← SheafOfModules.freeCofan_inj]
  exact Cofan.IsColimit.fac _ _ _

/-- `e_l^*(e_j r) = δ_{jl} r` on sections. -/
theorem coordProj_basisVec_app (Y : Scheme.{u}) (j l : Fin 2) (U : Y.Opens)
    (r : Γ(unitM Y, U)) :
    (coordProj Y l).app U ((basisVec Y j).app U r) = if j = l then r else 0 := by
  have h := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U r) (basisVec_coordProj Y j l)
  simp only [Scheme.Modules.Hom.comp_app] at h
  rw [ConcreteCategory.comp_apply] at h
  rw [h]
  split_ifs <;> rfl

/-- The coordinate `e_j^*` on sections, valued in the ring `Γ(Y, U)`. -/
def coordLin (Y : Scheme.{u}) (j : Fin 2) (U : Y.Opens) : Γ(freeTwo Y, U) →ₗ[Γ(Y, U)] Γ(Y, U) :=
  (unitSecEquiv Y U).toLinearMap ∘ₗ appLinear (coordProj Y j) U

/-- Restriction on `O` is restriction on `O_Y`. -/
theorem unit_map_symm {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U)) :
    (unitM Y).presheaf.map (homOfLE h).op ((unitSecEquiv Y U).symm r) =
      (unitSecEquiv Y V).symm (Y.presheaf.map (homOfLE h).op r) := rfl

/-- `e_j^*` commutes with restriction. -/
theorem coordLin_map {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) (j : Fin 2)
    (x : Γ(freeTwo Y, U)) : Y.presheaf.map (homOfLE h).op (coordLin Y j U x) =
      coordLin Y j V ((freeTwo Y).presheaf.map (homOfLE h).op x) :=
  (congrArg (fun g ↦ g x) ((coordProj Y j).mapPresheaf.naturality (homOfLE h).op)).symm

/-- `κ_1^* = e(s e_1^*)`, `κ_2^* = e(s (e_1^* ∧ e_2^*))` on `O²`, through `e : O ≅ L`. -/
def flagKappa {Y : Scheme.{u}} {L : Y.Modules} (s : Γ(Y, ⊤)) (e : unitM Y ≅ L) (i : ℕ)
    (hi : 0 < i) (hk : i ≤ 2) : (freeTwo Y).AlternatingHom L i where
  app U := (appLinear e.hom U ∘ₗ (unitSecEquiv Y U).symm.toLinearMap).compAlternatingMap
    (flagForms (resTop s U) (coordLin Y 0 U) (coordLin Y 1 U) i hi hk)
  naturality {U V} h v := by
    have hn : ∀ x, L.presheaf.map (homOfLE h).op (e.hom.app U x) =
        e.hom.app V ((unitM Y).presheaf.map (homOfLE h).op x) := fun x ↦
      (congrArg (fun g ↦ g x) (e.hom.mapPresheaf.naturality (homOfLE h).op)).symm
    have hs : Y.presheaf.map (homOfLE h).op (resTop s U) = resTop s V := by
      simp only [resTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
      exact congrArg (fun i ↦ ConcreteCategory.hom (Y.presheaf.map i) s) (Subsingleton.elim _ _)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, appLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hn, unit_map_symm]
    congr 2
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · simp only [flagForms, AlternatingMap.smul_apply, AlternatingMap.ofSubsingleton_apply_apply,
        smul_eq_mul, map_mul, hs, coordLin_map]
    · simp only [flagForms, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply,
        detRowAlternating_fin_two, LinearMap.pi_apply, smul_eq_mul, map_mul, map_sub, hs,
        Matrix.cons_val_zero, Matrix.cons_val_one, coordLin_map]

/-- The targets `Ω^{-d_i} ⊠ O_T = O` of `Q` for `GL_2` over `𝔸¹_ℚ`. -/
abbrev gl2Target : ℕ → (family a1Proj T0).Modules :=
  fun i ↦ family.const a1Proj T0 (omegaA1.line (-(pluckerDegree 2 i : ℤ)))

/-- Sections of `O²` with prescribed coordinates `(a, b)`. -/
def pairSection {Y : Scheme.{u}} (U : Y.Opens) (a b : Γ(unitM Y, U)) : Γ(freeTwo Y, U) :=
  (basisVec Y 0).app U a + (basisVec Y 1).app U b

/-- `e_1^*(a, b) = a`. -/
theorem coordProj_zero_pairSection {Y : Scheme.{u}} (U : Y.Opens) (a b : Γ(unitM Y, U)) :
    (coordProj Y 0).app U (pairSection U a b) = a := by
  simp [pairSection, coordProj_basisVec_app]

/-- `e_2^*(a, b) = b`. -/
theorem coordProj_one_pairSection {Y : Scheme.{u}} (U : Y.Opens) (a b : Γ(unitM Y, U)) :
    (coordProj Y 1).app U (pairSection U a b) = b := by
  simp [pairSection, coordProj_basisVec_app]

/-- The point `(O², κ_1^* = t e_1^*, κ_2^* = t (e_1^* ∧ e_2^*))` of `Q` for `GL_2` over `𝔸¹_ℚ`
(`T = S = Spec ℚ`): the complete flag `O² ↠ O` degenerating at `0`; -/
def gl2Point : PluckerData a1Proj T0 gl2Target 2 2 where
  dual := freeTwo _
  dual_rank := freeTwo_rank _
  kappa i hi hk := flagKappa coordTT eConst i hi hk
  nonzero i hi hk := by
    intro t
    obtain ⟨y, hy⟩ := exists_mem_basicOpen_coordTT
    refine ⟨y, Subsingleton.elim _ _, _, hy, fun V hV _ ↦
      eq_top_iff.2 fun x _ ↦ Submodule.subset_span ?_⟩
    obtain ⟨c, hc⟩ := isUnit_resTop_of_le coordTT hV
    set a : Γ(family a1Proj T0, V) := ↑c⁻¹ * unitSecEquiv _ V (eConst.inv.app V x) with ha
    have key : appLinear eConst.hom V ((unitSecEquiv _ V).symm (resTop coordTT V * a)) = x := by
      rw [ha, ← hc, ← mul_assoc, Units.mul_inv, one_mul, LinearEquiv.symm_apply_apply]
      exact iso_app_inv_hom eConst V x
    have h0 : coordLin XT 0 V (pairSection V ((unitSecEquiv _ V).symm a) 0) = a := by
      simp [coordLin, appLinear, coordProj_zero_pairSection]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · refine ⟨fun _ ↦ pairSection V ((unitSecEquiv _ V).symm a) 0, ?_⟩
      show appLinear eConst.hom V ((unitSecEquiv _ V).symm (flagForms (resTop coordTT V)
        (coordLin XT 0 V) (coordLin XT 1 V) 1 hi hk _)) = x
      rw [flagForms_one_apply, h0]
      exact key
    · refine ⟨![pairSection V ((unitSecEquiv _ V).symm a) 0,
        pairSection V 0 ((unitSecEquiv _ V).symm 1)], ?_⟩
      have h1 : coordLin XT 1 V (pairSection V ((unitSecEquiv _ V).symm a) 0) = 0 := by
        simp [coordLin, appLinear, coordProj_one_pairSection]
      have h2 : coordLin XT 0 V (pairSection V 0 ((unitSecEquiv _ V).symm 1)) = 0 := by
        simp [coordLin, appLinear, coordProj_zero_pairSection]
      have h3 : coordLin XT 1 V (pairSection V 0 ((unitSecEquiv _ V).symm 1)) = 1 := by
        simp [coordLin, appLinear, coordProj_one_pairSection]
      show appLinear eConst.hom V ((unitSecEquiv _ V).symm (flagForms (resTop coordTT V)
        (coordLin XT 0 V) (coordLin XT 1 V) 2 hi hk _)) = x
      rw [flagForms_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, h3, mul_one, mul_zero,
        sub_zero]
      exact key
  plucker V _ := isPlucker_map (isPlucker_flagForms _ _ _) fun _ ↦
    appLinear eConst.hom V ∘ₗ (unitSecEquiv _ V).symm.toLinearMap

/-- `e_1^* e_2 = 0`. -/
theorem basisVec_one_coordProj_zero (Y : Scheme.{u}) : basisVec Y 1 ≫ coordProj Y 0 = 0 := by
  rw [basisVec_coordProj]; rfl

/-- `e_2^* e_2 = 1`. -/
theorem basisVec_one_coordProj_one (Y : Scheme.{u}) : basisVec Y 1 ≫ coordProj Y 1 = 𝟙 _ := by
  rw [basisVec_coordProj]; rfl

/-- The unipotent automorphism `v ↦ v + e_1^*(v) e_2` of `O²`. -/
def unipotentIso (Y : Scheme.{u}) : freeTwo Y ≅ freeTwo Y where
  hom := 𝟙 _ + coordProj Y 0 ≫ basisVec Y 1
  inv := 𝟙 _ - coordProj Y 0 ≫ basisVec Y 1
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% (basisVec_one_coordProj_zero Y), zero_comp, comp_zero]
    abel
  inv_hom_id := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% (basisVec_one_coordProj_zero Y), zero_comp, comp_zero]
    abel

/-- `e_1^*(φ v) = e_1^*(v)`. -/
theorem coordProj_zero_unipotent (Y : Scheme.{u}) (U : Y.Opens) (v : Γ(freeTwo Y, U)) :
    (coordProj Y 0).app U ((unipotentIso Y).hom.app U v) = (coordProj Y 0).app U v := by
  have h : (unipotentIso Y).hom ≫ coordProj Y 0 = coordProj Y 0 := by
    simp [unipotentIso, Preadditive.add_comp, basisVec_one_coordProj_zero]
  exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U v) h

/-- `e_2^*(φ v) = e_2^*(v) + e_1^*(v)`. -/
theorem coordProj_one_unipotent (Y : Scheme.{u}) (U : Y.Opens) (v : Γ(freeTwo Y, U)) :
    (coordProj Y 1).app U ((unipotentIso Y).hom.app U v) =
      (coordProj Y 1).app U v + (coordProj Y 0).app U v := by
  have h : (unipotentIso Y).hom ≫ coordProj Y 1 = coordProj Y 1 + coordProj Y 0 := by
    simp [unipotentIso, Preadditive.add_comp, basisVec_one_coordProj_one]
  exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U v) h

/-- `κ_i^* = flagKappa` is invariant under the unipotent automorphism. -/
theorem flagKappa_unipotent {Y : Scheme.{u}} {L : Y.Modules} (s : Γ(Y, ⊤)) (e : unitM Y ≅ L)
    (i : ℕ) (hi : 0 < i) (hk : i ≤ 2) (U : Y.Opens) (v : Fin i → Γ(freeTwo Y, U)) :
    (flagKappa s e i hi hk).app U (fun j ↦ (unipotentIso Y).hom.app U (v j)) =
      (flagKappa s e i hi hk).app U v := by
  have hz : ∀ x, coordLin Y 0 U ((unipotentIso Y).hom.app U x) = coordLin Y 0 U x := fun x ↦
    congrArg (unitSecEquiv Y U) (coordProj_zero_unipotent Y U x)
  have ho : ∀ x, coordLin Y 1 U ((unipotentIso Y).hom.app U x) =
      coordLin Y 1 U x + coordLin Y 0 U x := fun x ↦
    congrArg (unitSecEquiv Y U) (coordProj_one_unipotent Y U x)
  show appLinear e.hom U ((unitSecEquiv Y U).symm (flagForms (resTop s U) (coordLin Y 0 U)
      (coordLin Y 1 U) i hi hk fun j ↦ (unipotentIso Y).hom.app U (v j))) =
    appLinear e.hom U ((unitSecEquiv Y U).symm (flagForms (resTop s U) (coordLin Y 0 U)
      (coordLin Y 1 U) i hi hk v))
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · rw [flagForms_one_apply, flagForms_one_apply, hz]
  · rw [flagForms_two_apply, flagForms_two_apply, hz, hz, ho, ho]
    congr 3
    ring

/-- The graph of `x = 0` is a section of `X_T → T`. -/
theorem graph_snd : graph a1Proj T0 origin ≫ pullback.snd a1Proj T0.hom = 𝟙 T0.left :=
  pullback.lift_snd _ _ _

instance : IsClosedImmersion (graph a1Proj T0 origin) :=
  isClosedImmersion_of_comp_eq_id (pullback.snd a1Proj T0.hom) _ graph_snd

/-- The divisor `[0] ⊂ X_T = 𝔸¹_ℚ`: the image of the graph of `x = 0`. -/
abbrev divZero : (family a1Proj T0).IdealSheafData := (graph a1Proj T0 origin).ker

/-- `[0] → T` is an isomorphism (inverse to the graph onto its image). -/
instance : IsIso (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom) := by
  have h : (graph a1Proj T0 origin).toImage ≫ (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom)
      = 𝟙 _ := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact graph_snd
  have : IsIso ((graph a1Proj T0 origin).toImage ≫
      (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (graph a1Proj T0 origin).toImage _

/-- `O_T → pr_* O_{[0]}`, an isomorphism. -/
abbrev divZeroUnit := SheafOfModules.unitToPushforwardObjUnit
  (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom).toRingCatSheafHom

instance : IsIso divZeroUnit := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ConcreteCategory.bijective_of_isIso
    ((divZero.subschemeι ≫ pullback.snd a1Proj T0.hom).app U)

/-- `[0]` has degree `1` over `T`: `[0] → T` is finite and `pr_* O_{[0]} ≅ O_T`.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
theorem divZero_mem : divZero ∈ effectiveDivisors a1Proj T0 1 :=
  ⟨inferInstance, fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨Scheme.Modules.restrictFunctorId.app _ ≪≫ (asIso divZeroUnit).symm ≪≫ unitIsoFree _⟩⟩⟩

/-- `t` vanishes at `x = 0`. -/
theorem graph_appTop_coordTT : (graph a1Proj T0 origin).appTop coordTT = 0 := by
  rw [coordTT, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graph, pullback.lift_fst]
  show (Spec.map ev0).appTop coordT = 0
  rw [coordT, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp [ev0]

/-- The ideal of `x = 0` in `Γ(X_T, O) = ℚ[t]` is `(t)`. -/
theorem ker_graph_appTop :
    RingHom.ker (graph a1Proj T0 origin).appTop.hom = Ideal.span {coordTT} := by
  apply le_antisymm
  · intro x hx
    have : IsIso (pullback.fst a1Proj T0.hom).appTop :=
      inferInstanceAs (IsIso ((pullback.fst a1Proj T0.hom).app ⊤))
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (pullback.fst a1Proj T0.hom).appTop).2 x
    obtain ⟨f, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv).2 y
    have h0 : Polynomial.eval 0 f = 0 := by
      rw [RingHom.mem_ker, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graph,
        pullback.lift_fst] at hx
      change (Spec.map ev0).appTop ((Scheme.ΓSpecIso _).inv f) = 0 at hx
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
        CommRingCat.comp_apply] at hx
      have := (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).1 (hx.trans (map_zero _).symm)
      simpa [ev0] using this
    obtain ⟨g, rfl⟩ : Polynomial.X ∣ f := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
    rw [map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact graph_appTop_coordTT

/-- On every affine `V`, the ideal of `[0]` is generated by `t`. -/
theorem divZero_ideal (V : (family a1Proj T0).affineOpens) :
    divZero.ideal V = Ideal.span {resTop coordTT V} := by
  rw [divZero, Scheme.ker_of_isAffine, ker_graph_appTop,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

/-- If `g` and `c` are onto, the values `g(s c(v))` span `(s) · N`. -/
theorem span_range_eq_smul_top {A N ι : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    (s : A) (g : A →ₗ[A] N) (hg : Function.Surjective g) (c : ι → A)
    (hc : Function.Surjective c) :
    Submodule.span A (Set.range fun v ↦ g (s * c v)) = Ideal.span {s} • (⊤ : Submodule A N) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    show g (s * c v) ∈ _
    rw [← smul_eq_mul, map_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) Submodule.mem_top
  · refine Submodule.smul_le.2 fun r hr n _ ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    obtain ⟨x, rfl⟩ := hg n
    obtain ⟨v, rfl⟩ := hc x
    have : (a * s) • g (c v) = a • g (s * c v) := by
      rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- `O ≅ O ⊠ O_T` on sections over `V`, as a map out of the ring `Γ(X_T, V)`. -/
def eLin (V : (family a1Proj T0).Opens) :
    Γ(family a1Proj T0, V) →ₗ[Γ(family a1Proj T0, V)] Γ(family.const a1Proj T0 (unitM A1), V) :=
  appLinear eConst.hom V ∘ₗ (unitSecEquiv _ V).symm.toLinearMap

theorem eLin_surjective (V : (family a1Proj T0).Opens) : Function.Surjective (eLin V) :=
  fun x ↦ ⟨unitSecEquiv _ V (eConst.inv.app V x), by
    simp only [eLin, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact iso_app_inv_hom eConst V x⟩

/-- `κ_i^* = t e_1^*`, `t (e_1^* ∧ e_2^*)` are cut out by `[0]`: their values span `t · O`. -/
theorem flagKappa_cutOut (i : ℕ) (hi : 0 < i) (hk : i ≤ 2) :
    IsCutOut (fun V ↦ Set.range ((flagKappa coordTT eConst i hi hk).app V)) divZero := by
  rintro ⟨V, hV⟩
  dsimp only
  rw [divZero_ideal ⟨V, hV⟩]
  have h0 : ∀ a : Γ(family a1Proj T0, V),
      coordLin XT 0 V (pairSection V ((unitSecEquiv _ V).symm a) 0) = a := fun a ↦ by
    simp [coordLin, appLinear, coordProj_zero_pairSection]
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · have : ⇑((flagKappa coordTT eConst 1 hi hk).app V) =
        fun v ↦ eLin V (resTop coordTT V * coordLin XT 0 V (v 0)) := rfl
    rw [this]
    exact span_range_eq_smul_top _ _ (eLin_surjective V) _
      fun a ↦ ⟨fun _ ↦ pairSection V ((unitSecEquiv _ V).symm a) 0, h0 a⟩
  · have : ⇑((flagKappa coordTT eConst 2 hi hk).app V) = fun v ↦ eLin V (resTop coordTT V *
        (coordLin XT 0 V (v 0) * coordLin XT 1 V (v 1) -
          coordLin XT 1 V (v 0) * coordLin XT 0 V (v 1))) := by
      funext v
      exact congrArg (eLin V) (flagForms_two_apply _ _ _ hi hk v)
    rw [this]
    refine span_range_eq_smul_top _ _ (eLin_surjective V) _ fun a ↦
      ⟨![pairSection V ((unitSecEquiv _ V).symm a) 0,
        pairSection V 0 ((unitSecEquiv _ V).symm 1)], ?_⟩
    have h1 : coordLin XT 1 V (pairSection V ((unitSecEquiv _ V).symm a) 0) = 0 := by
      simp [coordLin, appLinear, coordProj_one_pairSection]
    have h2 : coordLin XT 0 V (pairSection V 0 ((unitSecEquiv _ V).symm 1)) = 0 := by
      simp [coordLin, appLinear, coordProj_zero_pairSection]
    have h3 : coordLin XT 1 V (pairSection V 0 ((unitSecEquiv _ V).symm 1)) = 1 := by
      simp [coordLin, appLinear, coordProj_one_pairSection]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, h3, mul_one, mul_zero,
      sub_zero]

/-- `t : Ω^b = O ⊠ O_T → O`, the inclusion `Ω^b ⊂ Ω^b([0])`. -/
def tSec : family.const a1Proj T0 (unitM A1) ⟶ unitM (family a1Proj T0) :=
  eConst.inv ≫ smulTop coordTT _

/-- `t : Ω^b → O` is cut out by `[0]`. -/
theorem tSec_cutOut : IsCutOut (fun V ↦ Set.range (tSec.app V)) divZero := by
  rintro ⟨V, hV⟩
  dsimp only
  rw [divZero_ideal ⟨V, hV⟩]
  have : ⇑(tSec.app V) = fun y ↦ (unitSecEquiv _ V).symm.toLinearMap
      (resTop coordTT V * unitSecEquiv _ V (eConst.inv.app V y)) := rfl
  rw [this]
  exact span_range_eq_smul_top _ _ (unitSecEquiv _ V).symm.surjective _
    ((unitSecEquiv _ V).surjective.comp
      ((ConcreteCategory.bijective_of_isIso (eConst.inv.app V)).2))

/-- The `GL_2` point `(O², κ_1^* = t e_1^*, κ_2^* = t (e_1^* ∧ e_2^*))` of `Q_{2,ex}` over `𝔸¹_ℚ`
(`T = S = Spec ℚ`): `κ_1^*` is fibrewise nonzero (onto on `D(t)`); the last map `κ_2^*`, which
`Q_{2,ex}` allows to vanish, vanishes at `0`.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
def gl2ExPoint : PluckerDataEx a1Proj T0 gl2Target 2 2 :=
  PluckerData.toEx.obj gl2Point

/-- The unipotent automorphism `v ↦ v + e_1^*(v) e_2` of the `Q_{2,ex}` point: it fixes
`κ_1^* = t e_1^*` and `κ_2^* = t det` (an element of `N`, not the identity).
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
def gl2ExShear : PluckerDataEx.Hom gl2ExPoint gl2ExPoint where
  iso := unipotentIso _
  comm i hi hk U v := flagKappa_unipotent coordTT eConst i hi hk U v

/-- The point of `^{(1,1)}Q_2` for `GL_2` over `𝔸¹_ℚ`: `(O², t e_1^*, t (e_1^* ∧ e_2^*))` with
`D_1 = D_2 = [0]`, the divisor cutting out both `κ_i^*` (`κ_i : Ω^⋯([0]) ↪ Λ^i M` injective).
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
def gl2Stratum : PluckerStratum a1Proj T0 omegaA1 2 ![1, 1] where
  toPluckerData := gl2Point
  divisor _ := divZero
  divisor_mem j := by fin_cases j <;> exact divZero_mem
  cutOut _ := flagKappa_cutOut _ _ _

/-- Divisor data of length one: `D_1 = D'_1 = [0] ∈ X^(1)(T)` on `𝔸¹_ℚ`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def chainZero : DivisorChain a1Proj T0 ![1] where
  div _ := divZero
  div_mem j := by fin_cases j; exact divZero_mem
  diff _ := divZero
  div_zero _ := rfl
  div_succ _ h := absurd h (by omega)
  diff_mono _ h := absurd h (by omega)

/-- `D'_1 = [0]`. -/
theorem chainZero_last : chainZero.last = divZero := by
  rw [DivisorChain.last, dif_pos Nat.zero_lt_one]
  rfl

/-- The shear `v ↦ v + e_j^*(v) e_l` of `O²`. -/
def shear (Y : Scheme.{u}) (j l : Fin 2) : freeTwo Y ⟶ freeTwo Y :=
  𝟙 _ + coordProj Y j ≫ basisVec Y l

/-- `e_2^* e_1 = 0`. -/
theorem basisVec_zero_coordProj_one (Y : Scheme.{u}) : basisVec Y 0 ≫ coordProj Y 1 = 0 := by
  rw [basisVec_coordProj]; rfl

/-- `e_1^* e_1 = 1`. -/
theorem basisVec_zero_coordProj_zero (Y : Scheme.{u}) : basisVec Y 0 ≫ coordProj Y 0 = 𝟙 _ := by
  rw [basisVec_coordProj]; rfl

/-- `e_1 e_1^* + e_2 e_2^* = 1` on `O²`. -/
theorem coordProj_basisVec_sum (Y : Scheme.{u}) :
    coordProj Y 0 ≫ basisVec Y 0 + coordProj Y 1 ≫ basisVec Y 1 = 𝟙 _ := by
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ fun ⟨j⟩ ↦ ?_
  rw [SheafOfModules.freeCofan_inj]
  change basisVec Y j ≫ _ = basisVec Y j ≫ _
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, basisVec_coordProj,
    basisVec_coordProj, Category.comp_id]
  fin_cases j <;> simp

/-- The point of `^{(1)}P_1` for `n = 3` over `𝔸¹_ℚ`: `D_1 = [0]`, `M' = O²` of rank `n - k = 2`,
`N = O ≅ Ω^1([0])` with `t : Ω^1 = O ↪ O` cut out by `[0]`, and `e_2 : N → M'`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def twistedPoint : TwistedMap a1Proj T0 omegaA1 2 1 ![1] where
  chain := chainZero
  bundle := freeTwo _
  bundle_rank := freeTwo_rank _
  line := unitM _
  line_rank := unitM_rank _
  sec := tSec
  sec_cut := by
    show IsCutOut _ chainZero.last
    rw [chainZero_last]
    exact tSec_cutOut
  map := basisVec _ 1

/-- The automorphism of the `^{(1)}P_1` point given by the shear `v ↦ v + e_1^*(v) e_2` of `M'`
(it fixes `e_2`, the image of `N`) and the identity of `N`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def twistedShear : TwistedMap.Hom twistedPoint twistedPoint where
  chain := rfl
  bundle := shear _ 0 1
  line := 𝟙 _
  sec := Category.comp_id _
  map := by
    show basisVec _ 1 ≫ shear _ 0 1 = 𝟙 _ ≫ basisVec _ 1
    rw [shear, Preadditive.comp_add, Category.comp_id, ← Category.assoc,
      basisVec_one_coordProj_zero, zero_comp, add_zero, Category.id_comp]

/-- `M/M_0 = O²`, `M/M_1 = O`. -/
def flagQuot : Fin 2 → (family a1Proj T0).Modules := ![freeTwo _, unitM _]

/-- `M_1/M_0 = O ↪ O²`, `e_1`. -/
def flagι : ∀ j : Fin 1, unitM (family a1Proj T0) ⟶ flagQuot j.castSucc
  | ⟨0, _⟩ => basisVec _ 0
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `O² ↠ O = M/M_1`, `e_2^*`. -/
def flagπ : ∀ j : Fin 1, flagQuot j.castSucc ⟶ flagQuot j.succ
  | ⟨0, _⟩ => coordProj _ 1
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `M/M_i` has rank `2 - i`. -/
theorem flagQuot_rank : ∀ i : Fin 2, IsLocallyFreeWithRank (fun _ ↦ 2 - (i : ℕ)) (flagQuot i)
  | ⟨0, _⟩ => freeTwo_rank _
  | ⟨1, _⟩ => unitM_rank _
  | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- `e_2^* e_1 = 0`. -/
theorem flag_zero : ∀ j : Fin 1, flagι j ≫ flagπ j = 0
  | ⟨0, _⟩ => basisVec_zero_coordProj_one _
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `0 → O e_1 → O² → O → 0` is split: retraction `e_1^*`, section `e_2`. -/
def flagSplitting (Y : Scheme.{u}) :
    (ShortComplex.mk (basisVec Y 0) (coordProj Y 1) (basisVec_zero_coordProj_one Y)).Splitting where
  r := coordProj Y 0
  s := basisVec Y 1
  f_r := basisVec_zero_coordProj_zero Y
  s_g := basisVec_one_coordProj_one Y
  id := coordProj_basisVec_sum Y

/-- `0 → M_1 → M → M/M_1 → 0` is short exact. -/
theorem flag_exact : ∀ j : Fin 1, (ShortComplex.mk (flagι j) (flagπ j) (flag_zero j)).ShortExact
  | ⟨0, _⟩ => (flagSplitting _).shortExact
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The point of `^{(1)}Q'_{2,ex}` (flag form) for `n = 2` over `𝔸¹_ℚ`: `M = O²`, `M_1 = O e_1`
with `t : Ω^1 = O ↪ M_1 = Ω^1([0])` cut out by `D'_1 = [0]`, `M/M_1 = O`, and
`κ̃'_2 = 1 : Ω^0([0]) = N → M/M_1`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def flagPoint : FlagTower a1Proj T0 omegaA1 2 ![1] 1 le_rfl ((2 : ℤ) - 1 - 1) where
  chain := chainZero
  quot := flagQuot
  quot_rank := flagQuot_rank
  gr _ := unitM _
  gr_rank _ := unitM_rank _
  grSec _ := tSec
  grSec_cut _ := tSec_cutOut
  ι := flagι
  π := flagπ
  zero := flag_zero
  exact := flag_exact
  line := unitM _
  line_rank := unitM_rank _
  sec := tSec
  sec_cut := by
    show IsCutOut _ chainZero.last
    rw [chainZero_last]
    exact tSec_cutOut
  map := 𝟙 (unitM _)

/-- The shear `v ↦ v + e_2^*(v) e_1` on `M = O²`, the identity on `M/M_1`. -/
def flagQuotShear : ∀ i : Fin 2, flagQuot i ⟶ flagQuot i
  | ⟨0, _⟩ => shear _ 1 0
  | ⟨1, _⟩ => 𝟙 (unitM _)
  | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- The automorphism of the flag point given by the shear `v ↦ v + e_2^*(v) e_1` of `M = O²`:
it preserves `M_1 = O e_1` (acting trivially on it) and induces the identity on `M/M_1`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def flagShear : FlagTower.Hom flagPoint flagPoint where
  chain := rfl
  quot := flagQuotShear
  gr _ := 𝟙 _
  line := 𝟙 _
  grSec _ := Category.comp_id _
  ι
    | ⟨0, _⟩ => by
      show basisVec _ 0 ≫ shear _ 1 0 = 𝟙 _ ≫ basisVec _ 0
      rw [shear, Preadditive.comp_add, Category.comp_id, ← Category.assoc,
        basisVec_zero_coordProj_one, zero_comp, add_zero, Category.id_comp]
    | ⟨_ + 1, h⟩ => absurd h (by omega)
  π
    | ⟨0, _⟩ => by
      show coordProj _ 1 ≫ 𝟙 _ = shear _ 1 0 ≫ coordProj _ 1
      rw [shear, Preadditive.add_comp, Category.id_comp, Category.comp_id, Category.assoc,
        basisVec_zero_coordProj_one, comp_zero, add_zero]
    | ⟨_ + 1, h⟩ => absurd h (by omega)
  sec := Category.comp_id _
  map := rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.QTower
