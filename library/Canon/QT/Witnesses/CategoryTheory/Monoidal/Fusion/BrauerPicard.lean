import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.GradedObject.Single

universe u

open CategoryTheory

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.BrauerPicard

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

section Fusion

open MonoidalCategory Limits Module

variable (k : Type u) [Field k]

/-- The unit `k` of `Vec_k` is simple. -/
theorem simple_unit : Simple (𝟙_ (FGModuleCat.{u} k)) := by
  have : Simple
      ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj (𝟙_ (FGModuleCat.{u} k))) :=
    simple_of_finrank_eq_one (k := k) (Module.finrank_self k)
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) _

end Fusion

section VecG

open MonoidalCategory Limits Module GradedObject Classical

variable (k : Type u) [Field k] {G : Type}

/-- The line `k_a` of `Vec_G`: `k` in degree `a`, zero elsewhere. -/
abbrev line (a : Additive G) : GrFGModuleCat k G :=
  (GradedObject.single a).obj (𝟙_ (FGModuleCat.{u} k))

/-- A monomorphism of `Vec_G` is a monomorphism in every degree. -/
theorem mono_apply {X Y : GrFGModuleCat k G} (f : X ⟶ Y) [Mono f] (a : Additive G) :
    Mono (f a) := by
  have : Mono ((piEquivalenceFunctorDiscrete (Additive G) (FGModuleCat.{u} k)).functor.map f) :=
    inferInstance
  exact (NatTrans.mono_iff_mono_app _).1 this ⟨a⟩

/-- `k_a` vanishes outside degree `a`. -/
theorem isZero_line_apply {a c : Additive G} (h : c ≠ a) : IsZero (line k a c) :=
  (isInitialSingleObjApply a _ c h).isZero

/-- The degree-`a` component of `k_a`, the line `k`, is simple. -/
theorem simple_line_apply (a : Additive G) : Simple (line k a a) :=
  @Simple.of_iso _ _ _ _ _ (simple_unit k) (singleObjApplyIso a _)

/-- `k_a` is simple. -/
theorem simple_line (a : Additive G) : Simple (line k a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    have := simple_line_apply k a
    constructor
    · intro hf h0
      subst h0
      have h1 : 𝟙 (line k a) = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ line k a), comp_zero]
      exact id_nonzero (line k a a) (congrFun h1 a)
    · intro hne
      have : ∀ c, IsIso (f c) := by
        intro c
        by_cases hc : c = a
        · subst hc
          have := mono_apply k f c
          refine (Simple.mono_isIso_iff_nonzero (f c)).2 fun h0 => hne ?_
          refine GradedObject.hom_ext _ _ fun d => ?_
          by_cases hd : d = c
          · subst hd; exact h0
          · exact (isZero_line_apply k hd).eq_of_tgt _ _
        · have hT := isZero_line_apply k hc
          have := mono_apply k f c
          have hY := IsZero.of_mono (f c) hT
          exact ⟨⟨hT.to_ _, hY.eq_of_src _ _, hT.eq_of_src _ _⟩⟩
      exact GradedObject.isIso_of_isIso_apply f

/-- The map `k_a ⟶ X` picking `v ∈ X_a`. -/
def lineMap (X : GrFGModuleCat k G) (a : Additive G) (v : X a) : line k a ⟶ X :=
  fun c => if h : c = a then (singleObjApplyIsoOfEq a _ c h).hom ≫
    FGModuleCat.ofHom (V := k) (W := X a) (LinearMap.toSpanSingleton k (X a) v) ≫
      eqToHom (congrArg X h.symm)
    else (isInitialSingleObjApply a _ c h).to _

/-- The map `X ⟶ k_a` given by a functional `φ` on `X_a`. -/
def lineProj (X : GrFGModuleCat k G) (a : Additive G) (φ : Module.Dual k (X a)) :
    X ⟶ line k a :=
  fun c => if h : c = a then eqToHom (congrArg X h) ≫
    FGModuleCat.ofHom (V := X a) (W := k) φ ≫ (singleObjApplyIsoOfEq a _ c h).inv
    else 0

/-- `lineMap` in degree `a`. -/
theorem lineMap_self (X : GrFGModuleCat k G) (a : Additive G) (v : X a) :
    lineMap k X a v a = (singleObjApplyIso a _).hom ≫
      FGModuleCat.ofHom (V := k) (W := X a) (LinearMap.toSpanSingleton k (X a) v) := by
  simp only [lineMap, ↓reduceDIte, eqToHom_refl, Category.comp_id]
  rfl

/-- `lineProj` in degree `a`. -/
theorem lineProj_self (X : GrFGModuleCat k G) (a : Additive G) (φ : Module.Dual k (X a)) :
    lineProj k X a φ a = FGModuleCat.ofHom (V := X a) (W := k) φ ≫
      (singleObjApplyIso a _).inv := by
  simp only [lineProj, ↓reduceDIte, eqToHom_refl, Category.id_comp]

/-- `lineProj` vanishes outside degree `a`. -/
theorem lineProj_ne (X : GrFGModuleCat k G) {a c : Additive G} (h : c ≠ a)
    (φ : Module.Dual k (X a)) : lineProj k X a φ c = 0 := by
  rw [lineProj, dif_neg h]

/-- `k_a ⟶ X ⟶ k_a` through `v` and `φ` is the scalar `φ v`. -/
theorem lineMap_lineProj (X : GrFGModuleCat k G) (a : Additive G) (v : X a)
    (φ : Module.Dual k (X a)) :
    lineMap k X a v ≫ lineProj k X a φ = φ v • 𝟙 (line k a) := by
  refine GradedObject.hom_ext _ _ fun c => ?_
  by_cases hc : c = a
  · subst hc
    change (lineMap k X c v c ≫ lineProj k X c φ c) = φ v • 𝟙 (line k c c)
    rw [lineMap_self, lineProj_self, Category.assoc, ← Category.assoc (FGModuleCat.ofHom _),
      ← Iso.eq_inv_comp]
    have h : FGModuleCat.ofHom (V := k) (W := X c) (LinearMap.toSpanSingleton k (X c) v) ≫
        FGModuleCat.ofHom (V := X c) (W := k) φ = φ v • 𝟙 _ := by
      ext
      change φ (LinearMap.toSpanSingleton k (X c) v 1) = φ v • (1 : k)
      simp
    rw [h, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  · exact (isZero_line_apply k hc).eq_of_src _ _

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Sums of maps of `Vec_G` are computed degreewise. -/
theorem sum_apply {X Y : GrFGModuleCat k G} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y))
    (c : Additive G) : (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c :=
  Finset.sum_apply c s f

/-- Every object of `Vec_G` is the direct sum of lines `k_a`, `dim X_a` of them in degree `a`. -/
def isoLines [Finite G] (X : GrFGModuleCat k G) :
    X ≅ ⨁ fun p : Σ a : Additive G, Fin (finrank k (X a)) => line k p.1 :=
  letI := Fintype.ofFinite (Additive G)
  { hom := biproduct.lift fun p => lineProj k X p.1 ((Module.finBasis k (X p.1)).coord p.2)
    inv := biproduct.desc fun p => lineMap k X p.1 (Module.finBasis k (X p.1) p.2)
    hom_inv_id := by
      rw [biproduct.lift_desc]
      refine GradedObject.hom_ext _ _ fun c => ?_
      rw [sum_apply, Fintype.sum_sigma, Finset.sum_eq_single c]
      · change ∑ q, lineProj k X c _ c ≫ lineMap k X c _ c = 𝟙 (X c)
        simp only [lineProj_self, lineMap_self, Category.assoc, Iso.inv_hom_id_assoc]
        ext x
        change ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map (∑ q, _)).hom x = x
        rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
        change ∑ q, LinearMap.toSpanSingleton k (X c) (Module.finBasis k (X c) q)
          ((Module.finBasis k (X c)).coord q x) = x
        simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => ?_
        change lineProj k X b _ c ≫ lineMap k X b _ c = 0
        rw [lineProj_ne k X (Ne.symm hb), zero_comp]
      · simp
    inv_hom_id := by
      refine biproduct.hom_ext' _ _ fun p => biproduct.hom_ext _ _ fun p' => ?_
      simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp,
        biproduct.ι_π]
      obtain ⟨a, q⟩ := p
      obtain ⟨a', q'⟩ := p'
      split_ifs with h
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl := eq_of_heq h
        rw [lineMap_lineProj, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, one_smul, eqToHom_refl]
      · refine GradedObject.hom_ext _ _ fun c => ?_
        change lineMap k X a _ c ≫ lineProj k X a' _ c = 0
        by_cases hc' : c = a'
        · by_cases hc : c = a
          · subst hc hc'
            have hq : q ≠ q' := fun hq => h (by rw [hq])
            have := lineMap_lineProj k X c (Module.finBasis k (X c) q)
              ((Module.finBasis k (X c)).coord q')
            rw [Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne hq.symm, zero_smul] at this
            exact congrArg (fun φ : line k c ⟶ line k c => φ c) this
          · exact (isZero_line_apply k hc).eq_of_src _ _
        · rw [lineProj_ne k X hc', comp_zero] }

/-- A nonzero vector gives a nonzero map `k_a ⟶ X`. -/
theorem lineMap_ne_zero (X : GrFGModuleCat k G) (a : Additive G) {v : X a} (hv : v ≠ 0) :
    lineMap k X a v ≠ 0 := fun h0 =>
    hv <| (Module.forall_dual_apply_eq_zero_iff k v).1 fun φ => by
  have h := lineMap_lineProj k X a v φ
  rw [h0, zero_comp] at h
  have := simple_line k a
  by_contra hφ
  exact id_nonzero (line k a) (by rw [← one_smul k (𝟙 _), ← inv_mul_cancel₀ hφ, mul_smul,
    ← h, smul_zero])

/-- Every simple object of `Vec_G` is a line `k_a`. -/
theorem exists_iso_line (X : GrFGModuleCat k G) [Simple X] : ∃ a, Nonempty (line k a ≅ X) := by
  obtain ⟨a, ha⟩ : ∃ a, ¬ IsZero (X a) := by
    by_contra! h
    exact Simple.not_isZero X
      ((IsZero.iff_id_eq_zero _).2 (GradedObject.hom_ext _ _ fun a => (h a).eq_of_src _ _))
  obtain ⟨v, hv⟩ : ∃ v : X a, v ≠ 0 := by
    by_contra! h
    exact ha ((IsZero.iff_id_eq_zero _).2
      (FGModuleCat.hom_ext (LinearMap.ext fun x => by simp [h x])))
  have := simple_line k a
  have := isIso_of_hom_simple (lineMap_ne_zero k X a hv)
  exact ⟨a, ⟨asIso (lineMap k X a v)⟩⟩

/-- `End(k_a) = k`. -/
theorem finrank_end_line (a : Additive G) : finrank k (line k a ⟶ line k a) = 1 := by
  have := simple_line k a
  let e := singleObjApplyIso a (𝟙_ (FGModuleCat.{u} k))
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 _) (id_nonzero _)).2 fun w =>
    ⟨(e.inv ≫ w a ≫ e.hom).hom.hom 1, ?_⟩
  refine GradedObject.hom_ext _ _ fun c => ?_
  by_cases hc : c = a
  · subst hc
    have hw : e.inv ≫ w c ≫ e.hom = (e.inv ≫ w c ≫ e.hom).hom.hom 1 • 𝟙 _ := by
      ext
      change _ = (e.inv ≫ w c ≫ e.hom).hom.hom 1 • (1 : k)
      rw [smul_eq_mul, mul_one]
    change (e.inv ≫ w c ≫ e.hom).hom.hom 1 • 𝟙 (line k c c) = w c
    have h2 : w c = e.hom ≫ (e.inv ≫ w c ≫ e.hom) ≫ e.inv := by simp
    conv_rhs => rw [h2, hw]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  · exact (isZero_line_apply k hc).eq_of_src _ _

variable [Group G] [Finite G]

omit [Group G] [Finite G] in
/-- `X ⊗ Y` is zero when `X` or `Y` is. -/
theorem isZero_tensor {X Y : FGModuleCat.{u} k} (h : IsZero X ∨ IsZero Y) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero]
  rcases h with h | h
  · rw [← id_whiskerRight, h.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
  · rw [← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 Y) 0,
      MonoidalPreadditive.whiskerLeft_zero]

open GradedObject.Monoidal in
/-- `(k_a ⊗ k_b)_c ≅ (k_{a+b})_c` in degree `c = a + b`. -/
def lineTensorIsoApply (a b c : Additive G) (h : a + b = c) :
    (line k a ⊗ line k b) c ≅ line k (a + b) c where
  hom := tensorObjDesc (X₁ := line k a) (X₂ := line k b) fun x y _ =>
    if hx : x = a ∧ y = b then
      ((singleObjApplyIsoOfEq a _ x hx.1).hom ⊗ₘ (singleObjApplyIsoOfEq b _ y hx.2).hom) ≫
        (λ_ _).hom ≫ (singleObjApplyIsoOfEq (a + b) _ c h.symm).inv
    else 0
  inv := (singleObjApplyIsoOfEq (a + b) _ c h.symm).hom ≫ (λ_ _).inv ≫
    ((singleObjApplyIso a _).inv ⊗ₘ (singleObjApplyIso b _).inv) ≫
      ιTensorObj (line k a) (line k b) a b c h
  hom_inv_id := by
    refine tensorObj_ext _ _ fun x y hxy => ?_
    rw [ι_tensorObjDesc_assoc]
    erw [Category.comp_id]
    split_ifs with hx
    · obtain ⟨rfl, rfl⟩ := hx
      simp only [Category.assoc]
      erw [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      erw [Iso.hom_inv_id, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    · refine (isZero_tensor k ?_).eq_of_src _ _
      rw [not_and_or] at hx
      exact hx.imp (isZero_line_apply k) (isZero_line_apply k)
  inv_hom_id := by
    simp only [Category.assoc, ι_tensorObjDesc, and_self, ↓reduceDIte]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    erw [Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id]

open GradedObject.Monoidal in
/-- `k_a ⊗ k_b` vanishes outside degree `a + b`. -/
theorem isZero_tensor_line_apply {a b c : Additive G} (h : a + b ≠ c) :
    IsZero ((line k a ⊗ line k b) c) := by
  rw [IsZero.iff_id_eq_zero]
  refine tensorObj_ext (X₁ := line k a) (X₂ := line k b) _ _ fun x y hxy =>
    (isZero_tensor k ?_).eq_of_src _ _
  by_cases hx : x = a
  · subst hx
    exact .inr (isZero_line_apply k fun hy => h (hy ▸ hxy))
  · exact .inl (isZero_line_apply k hx)

/-- `k_a ⊗ k_b ≅ k_{a+b}`. -/
def lineTensorIso (a b : Additive G) : line k a ⊗ line k b ≅ line k (a + b) :=
  GradedObject.isoMk _ _ fun c => if h : a + b = c then lineTensorIsoApply k a b c h
    else (isZero_tensor_line_apply k h).iso (isZero_line_apply k (Ne.symm h))

/-- `Vec_G` is a fusion category. -/
theorem isFusionCategory_groupGradedVec : IsFusionCategory k (GrFGModuleCat k G) where
  finiteDimensional_hom X Y := inferInstanceAs (FiniteDimensional k (∀ b, X b ⟶ Y b))
  exists_iso_biproduct_simple X := by
    let := Fintype.ofFinite (Additive G)
    let e := Fintype.equivFin (Σ a : Additive G, Fin (finrank k (X a)))
    exact ⟨_, fun i => line k (e.symm i).1, fun i => simple_line k _,
      ⟨isoLines k X ≪≫ biproduct.whiskerEquiv e fun p =>
        eqToIso (by rw [Equiv.symm_apply_apply])⟩⟩
  exists_simple_representatives := by
    let := Fintype.ofFinite (Additive G)
    let e := Fintype.equivFin (Additive G)
    refine ⟨_, fun i => line k (e.symm i), fun X _ => ?_⟩
    obtain ⟨a, ⟨f⟩⟩ := exists_iso_line k X
    exact ⟨e a, ⟨f.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩⟩
  finrank_end_tensorUnit := finrank_end_line k 0

/-- In `Vec_{ℤ/2}` the lines `ℚ_0` and `ℚ_1` are not isomorphic: the two simple objects are
distinct, so `Vec_{ℤ/2}` has rank two. -/
theorem not_nonempty_iso_line_zero_one :
    ¬ Nonempty (line ℚ (0 : Additive (Multiplicative (ZMod 2))) ≅
      line ℚ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) := by
  rintro ⟨e⟩
  have h01 : (0 : Additive (Multiplicative (ZMod 2))) ≠
      Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) := by decide
  have hz := isZero_line_apply ℚ (G := Multiplicative (ZMod 2)) h01
  have := simple_line_apply ℚ (G := Multiplicative (ZMod 2)) 0
  exact Simple.not_isZero (line ℚ (0 : Additive (Multiplicative (ZMod 2))) 0)
    (hz.of_iso ((GradedObject.eval 0).mapIso e))

end VecG

/-- `Vec_{ℤ/2}`, the fusion category of `ℤ/2`-graded finite-dimensional `ℚ`-vector spaces, as an
object of the Brauer–Picard groupoid. It has rank two, with simple objects `ℚ_0` and `ℚ_1`. -/
def vecZ2FusionCat : FusionCat.{0, 0, 1} ℚ where
  carrier := GrFGModuleCat ℚ (Multiplicative (ZMod 2))
  isFusion := isFusionCategory_groupGradedVec ℚ

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.BrauerPicard
