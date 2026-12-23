import Canon.CategoryTheory.Bicategory.TwoGroupoid.Action
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Data.ZMod.Defs

universe u

open CategoryTheory

noncomputable section

namespace QT.Witnesses.CategoryTheory.Bicategory.TwoGroupoid.Action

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

variable {k} in
/-- Every simple object of `Vec_k` is isomorphic to the unit `k`. -/
theorem nonempty_iso_unit_of_simple (V : FGModuleCat.{u} k) [Simple V] :
    Nonempty (𝟙_ (FGModuleCat.{u} k) ≅ V) := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! h
    exact id_nonzero V (FGModuleCat.hom_ext (LinearMap.ext fun x => by simp [h x]))
  let f : 𝟙_ (FGModuleCat.{u} k) ⟶ V :=
    FGModuleCat.ofHom (V := k) (W := V) (LinearMap.toSpanSingleton k V v)
  have : Mono f := ConcreteCategory.mono_of_injective f fun a b hab => by
    by_contra hne
    exact hv (smul_right_injective V (sub_ne_zero.2 hne) (by
      change (a - b) • v = (a - b) • (0 : V)
      rw [sub_smul, smul_zero, sub_eq_zero]; exact hab))
  have hf : f ≠ 0 := fun h => hv (by
    have := congrArg (fun g : 𝟙_ (FGModuleCat.{u} k) ⟶ V => g.hom.hom (1 : k)) h
    change LinearMap.toSpanSingleton k V v 1 = 0 at this
    simpa using this)
  have := isIso_of_mono_of_nonzero hf
  exact ⟨asIso f⟩

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k} in
/-- Every object of `Vec_k` is a finite direct sum of copies of the unit: a basis
`b : Fin n → V` splits `V ≅ kⁿ`. -/
def isoBiproductUnit (V : FGModuleCat.{u} k) :
    V ≅ ⨁ fun _ : Fin (finrank k V) => 𝟙_ (FGModuleCat.{u} k) :=
  let b := Module.finBasis k V
  { hom := biproduct.lift fun i => FGModuleCat.ofHom (V := V) (W := k) (b.coord i)
    inv := biproduct.desc fun i =>
      FGModuleCat.ofHom (V := k) (W := V) (LinearMap.toSpanSingleton k V (b i))
    hom_inv_id := by
      rw [biproduct.lift_desc]
      ext x
      change ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map (∑ i, _)).hom x = x
      rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
      change ∑ i, LinearMap.toSpanSingleton k V (b i) (b.coord i x) = x
      simp
    inv_hom_id := by
      refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => ?_
      simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
        biproduct.ι_π]
      ext
      split_ifs with h
      · subst h
        change b.coord j (LinearMap.toSpanSingleton k V (b j) 1) = 1
        simp
      · change b.coord i (LinearMap.toSpanSingleton k V (b j) 1) = 0
        simp [h] }

/-- `End(𝟙) = k` in `Vec_k`: every endomorphism of the unit `k` is a scalar. -/
theorem finrank_end_unit :
    finrank k (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) = 1 := by
  have := simple_unit k
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 _) (id_nonzero _)).2 fun w => ⟨w.hom.hom 1, ?_⟩
  ext
  change w.hom.hom 1 • (1 : k) = w.hom.hom 1
  exact smul_eq_mul _ _ |>.trans (mul_one _)

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- `Vec_k` is a fusion category: finite-dimensional Hom spaces, every object a sum of copies of
the unit, the unit the only simple object up to isomorphism, and `End(𝟙) = k`. -/
theorem isFusionCategory : IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple V :=
    ⟨_, fun _ => 𝟙_ _, fun _ => simple_unit k, ⟨isoBiproductUnit V⟩⟩
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun V _ => ⟨0, ⟨(nonempty_iso_unit_of_simple V).some.symm⟩⟩⟩
  finrank_end_tensorUnit := finrank_end_unit k

/-- `Vec_k` is pointed: every simple object, a line, is invertible with inverse the unit. -/
theorem isPointed : IsPointed (FGModuleCat.{u} k) := fun V _ =>
  let e := (nonempty_iso_unit_of_simple V).some
  ⟨𝟙_ _, ⟨ρ_ V ≪≫ e.symm⟩, ⟨λ_ V ≪≫ e.symm⟩⟩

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

/-- `Vec_G` is pointed: `k_a ⊗ k_{-a} ≅ 𝟙 ≅ k_{-a} ⊗ k_a`. -/
theorem isPointed_groupGradedVec : IsPointed (GrFGModuleCat k G) := fun X _ => by
  obtain ⟨a, ⟨e⟩⟩ := exists_iso_line k X
  exact ⟨line k (-a),
    ⟨whiskerRightIso e.symm _ ≪≫ lineTensorIso k a (-a) ≪≫
      eqToIso (congrArg (line k) (add_neg_cancel a))⟩,
    ⟨whiskerLeftIso _ e.symm ≪≫ lineTensorIso k (-a) a ≪≫
      eqToIso (congrArg (line k) (neg_add_cancel a))⟩⟩

/-- The automorphism of the identity functor of `Vec_G` scaling degree `a` by `ψ(a)`, for a
character `ψ : G →* kˣ`. -/
def charAut (ψ : G →* kˣ) : 𝟭 (GrFGModuleCat k G) ⟶ 𝟭 (GrFGModuleCat k G) where
  app X := fun a => ((ψ (Additive.toMul a) : kˣ) : k) • 𝟙 (X a)
  naturality X Y f := GradedObject.hom_ext _ _ fun a => by
    change f a ≫ (_ • 𝟙 _) = (_ • 𝟙 _) ≫ f a
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

open GradedObject.Monoidal in
/-- The scaling by a character is a monoidal natural transformation: `ψ(ab) = ψ(a) ψ(b)`. -/
instance charAut_isMonoidal (ψ : G →* kˣ) : NatTrans.IsMonoidal (charAut k ψ) where
  unit := by
    refine GradedObject.hom_ext _ _ fun c => ?_
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp]
    change ((ψ (Additive.toMul c) : kˣ) : k) • 𝟙 (line k 0 c) = 𝟙 (line k 0 c)
    by_cases hc : c = 0
    · subst hc
      simp
    · exact (isZero_line_apply k hc).eq_of_src _ _
  tensor X Y := by
    simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id]
    refine GradedObject.hom_ext _ _ fun c => ?_
    refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ fun x y hxy => ?_
    change _ ≫ (((ψ (Additive.toMul c) : kˣ) : k) • 𝟙 _) = _ ≫ tensorHom _ _ c
    rw [ι_tensorHom, Linear.comp_smul]
    erw [Category.comp_id]
    change _ = ((_ • 𝟙 (X x)) ⊗ₘ (_ • 𝟙 (Y y))) ≫ _
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Linear.smul_comp,
      Category.id_comp]
    congr 1
    rw [← hxy, toMul_add, map_mul, Units.val_mul, mul_comm]

end VecG

section Model

variable (k : Type u) [Field k]

/-- The sign character `ℤ/2 → kˣ`, `1 ↦ -1`. -/
def sign : Multiplicative (ZMod 2) →* kˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' x y := by
    have h : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [h1, h2]

end Model

section Relabel

open MonoidalCategory Limits GradedObject GradedObject.Monoidal Classical

variable (k : Type u) [Field k] {G : Type} [Group G] [Finite G]

/-- The relabelling functor of `Vec_G` along `τ : G ≃* G` (written additively):
`(F X)_a = X_{τ a}`, so `F(k_a) ≅ k_{τ⁻¹ a}`. -/
abbrev relabel (τ : Additive G ≃+ Additive G) : GrFGModuleCat k G ⥤ GrFGModuleCat k G :=
  GradedObject.comap (FGModuleCat.{u} k) (τ : Additive G → Additive G)

variable {k}

/-- The summand inclusions of `X ⊗ Y` at equal degrees agree up to `eqToHom`. -/
theorem ιTensorObj_congr (X Y : GrFGModuleCat k G) {a₁ a₂ b₁ b₂ j : Additive G}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ + b₁ = j) (h₂ : a₂ + b₂ = j) :
    ιTensorObj X Y a₁ b₁ j h₁ =
      (eqToHom (congrArg X ha) ⊗ₘ eqToHom (congrArg Y hb)) ≫ ιTensorObj X Y a₂ b₂ j h₂ := by
  subst ha hb
  simp

variable (k) in
/-- The tensorator `F X ⊗ F Y ⟶ F(X ⊗ Y)`: the summand `X_{τ a} ⊗ Y_{τ b}` of degree `c` goes
to the summand of the same name of degree `τ c`. -/
def relabelμ (τ : Additive G ≃+ Additive G) (X Y : GrFGModuleCat k G) :
    (relabel k τ).obj X ⊗ (relabel k τ).obj Y ⟶ (relabel k τ).obj (X ⊗ Y) :=
  fun c => tensorObjDesc fun a b h => ιTensorObj X Y (τ a) (τ b) (τ c) (by rw [← map_add, h])

variable (k) in
/-- The inverse of the tensorator: the summand `X_{a'} ⊗ Y_{b'}` of degree `τ c` goes to the
summand `X_{τ τ⁻¹ a'} ⊗ Y_{τ τ⁻¹ b'}` of degree `c`. -/
def relabelδ (τ : Additive G ≃+ Additive G) (X Y : GrFGModuleCat k G) :
    (relabel k τ).obj (X ⊗ Y) ⟶ (relabel k τ).obj X ⊗ (relabel k τ).obj Y :=
  fun c => tensorObjDesc fun a b h =>
    (eqToHom (congrArg X (τ.apply_symm_apply a).symm) ⊗ₘ
      eqToHom (congrArg Y (τ.apply_symm_apply b).symm)) ≫
    ιTensorObj ((relabel k τ).obj X) ((relabel k τ).obj Y) (τ.symm a) (τ.symm b) c
      (τ.injective (by rw [map_add, τ.apply_symm_apply, τ.apply_symm_apply, h]))

/-- `relabelμ` on a summand. -/
@[reassoc]
theorem ι_relabelμ (τ : Additive G ≃+ Additive G) (X Y : GrFGModuleCat k G) (a b c : Additive G)
    (h : a + b = c) :
    ιTensorObj ((relabel k τ).obj X) ((relabel k τ).obj Y) a b c h ≫ relabelμ k τ X Y c =
      ιTensorObj X Y (τ a) (τ b) (τ c) (by rw [← map_add, h]) :=
  ι_tensorObjDesc _ _ _ _

/-- `relabelδ` on a summand. -/
@[reassoc]
theorem ι_relabelδ (τ : Additive G ≃+ Additive G) (X Y : GrFGModuleCat k G) (a b c : Additive G)
    (h : a + b = τ c) :
    ιTensorObj X Y a b (τ c) h ≫ relabelδ k τ X Y c =
    (eqToHom (congrArg X (τ.apply_symm_apply a).symm) ⊗ₘ
      eqToHom (congrArg Y (τ.apply_symm_apply b).symm)) ≫
    ιTensorObj ((relabel k τ).obj X) ((relabel k τ).obj Y) (τ.symm a) (τ.symm b) c
      (τ.injective (by rw [map_add, τ.apply_symm_apply, τ.apply_symm_apply, h])) :=
  ι_tensorObjDesc _ _ _ _

variable (k) in
/-- The tensorator of the relabelling functor is an isomorphism. -/
def relabelμIso (τ : Additive G ≃+ Additive G) (X Y : GrFGModuleCat k G) :
    (relabel k τ).obj X ⊗ (relabel k τ).obj Y ≅ (relabel k τ).obj (X ⊗ Y) where
  hom := relabelμ k τ X Y
  inv := relabelδ k τ X Y
  hom_inv_id := GradedObject.hom_ext _ _ fun c => tensorObj_ext _ _ fun a b h => by
    change ιTensorObj _ _ a b c h ≫ relabelμ k τ X Y c ≫ relabelδ k τ X Y c =
      ιTensorObj _ _ a b c h ≫ 𝟙 _
    rw [reassoc_of% ι_relabelμ, ι_relabelδ, Category.comp_id,
      ιTensorObj_congr _ _ (τ.symm_apply_apply a).symm (τ.symm_apply_apply b).symm h]
  inv_hom_id := GradedObject.hom_ext _ _ fun c => tensorObj_ext _ _ fun a b h => by
    change ιTensorObj _ _ a b (τ c) h ≫ relabelδ k τ X Y c ≫ relabelμ k τ X Y c =
      ιTensorObj _ _ a b (τ c) h ≫ 𝟙 _
    rw [reassoc_of% ι_relabelδ, ι_relabelμ, Category.comp_id,
      ιTensorObj_congr X Y (τ.apply_symm_apply a) (τ.apply_symm_apply b), ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_trans, eqToHom_refl,
      eqToHom_refl, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Relabelling fixes the unit `k_1`, since `τ` fixes `1`. -/
theorem relabel_obj_tensorUnit (τ : Additive G ≃+ Additive G) :
    𝟙_ (GrFGModuleCat k G) = (relabel k τ).obj (𝟙_ (GrFGModuleCat k G)) := by
  funext c
  change (if c = 0 then _ else _) = (if τ c = 0 then _ else _)
  simp only [EmbeddingLike.map_eq_zero_iff]

/-- `ι_{0,i} ≫ λ_X = (u ▷ X_i) ≫ λ_{X_i}`. -/
theorem ι_leftUnitor_hom (X : GrFGModuleCat k G) (i : Additive G) :
    ιTensorObj (𝟙_ (GrFGModuleCat k G)) X 0 i i (zero_add i) ≫ (λ_ X).hom i =
      (tensorUnit₀.hom ▷ X i) ≫ (λ_ (X i)).hom := by
  have h : (λ_ X).inv i ≫ (λ_ X).hom i = 𝟙 _ := congrFun (λ_ X).inv_hom_id i
  rw [← cancel_epi ((λ_ (X i)).inv ≫ tensorUnit₀.inv ▷ X i), Category.assoc, Category.assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]
  exact h

/-- `ι_{i,0} ≫ ρ_X = (X_i ◁ u) ≫ ρ_{X_i}`. -/
theorem ι_rightUnitor_hom (X : GrFGModuleCat k G) (i : Additive G) :
    ιTensorObj X (𝟙_ (GrFGModuleCat k G)) i 0 i (add_zero i) ≫ (ρ_ X).hom i =
      (X i ◁ tensorUnit₀.hom) ≫ (ρ_ (X i)).hom := by
  have h : (ρ_ X).inv i ≫ (ρ_ X).hom i = 𝟙 _ := congrFun (ρ_ X).inv_hom_id i
  rw [← cancel_epi ((ρ_ (X i)).inv ≫ X i ◁ tensorUnit₀.inv), Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id]
  exact h

variable (k) in
/-- The relabelling functor is strong monoidal: the tensorator `relabelμIso`, the unit
isomorphism `k_1 = F(k_1)`, and their associativity and unitality. -/
def relabelCoreMonoidal (τ : Additive G ≃+ Additive G) : (relabel k τ).CoreMonoidal where
  εIso := eqToIso (relabel_obj_tensorUnit τ)
  μIso := relabelμIso k τ
  μIso_hom_natural_left {X Y} f X' := GradedObject.hom_ext _ _ fun c => tensorObj_ext _ _
    fun a b h => by
      change ιTensorObj ((relabel k τ).obj X) ((relabel k τ).obj X') a b c h ≫
          GradedObject.Monoidal.tensorHom ((relabel k τ).map f) (𝟙 _) c ≫
          relabelμ k τ Y X' c =
        ιTensorObj ((relabel k τ).obj X) ((relabel k τ).obj X') a b c h ≫
          relabelμ k τ X X' c ≫ GradedObject.Monoidal.tensorHom f (𝟙 X') (τ c)
      rw [ι_tensorHom_assoc, ι_relabelμ, reassoc_of% ι_relabelμ, ι_tensorHom]
      rfl
  μIso_hom_natural_right {X Y} X' f := GradedObject.hom_ext _ _ fun c => tensorObj_ext _ _
    fun a b h => by
      change ιTensorObj ((relabel k τ).obj X') ((relabel k τ).obj X) a b c h ≫
          GradedObject.Monoidal.tensorHom (𝟙 _) ((relabel k τ).map f) c ≫
          relabelμ k τ X' Y c =
        ιTensorObj ((relabel k τ).obj X') ((relabel k τ).obj X) a b c h ≫
          relabelμ k τ X' X c ≫ GradedObject.Monoidal.tensorHom (𝟙 X') f (τ c)
      rw [ι_tensorHom_assoc, ι_relabelμ, reassoc_of% ι_relabelμ, ι_tensorHom]
      rfl
  associativity X Y Z := GradedObject.hom_ext _ _ fun c => tensorObj₃'_ext _ _
    fun a b d h => by
      change ιTensorObj₃' ((relabel k τ).obj X) ((relabel k τ).obj Y) ((relabel k τ).obj Z)
            a b d c h ≫
          GradedObject.Monoidal.tensorHom (relabelμ k τ X Y) (𝟙 ((relabel k τ).obj Z)) c ≫
          relabelμ k τ (X ⊗ Y) Z c ≫ (GradedObject.Monoidal.associator X Y Z).hom (τ c) =
        ιTensorObj₃' ((relabel k τ).obj X) ((relabel k τ).obj Y) ((relabel k τ).obj Z)
            a b d c h ≫
          (GradedObject.Monoidal.associator ((relabel k τ).obj X) ((relabel k τ).obj Y)
            ((relabel k τ).obj Z)).hom c ≫
          GradedObject.Monoidal.tensorHom (𝟙 ((relabel k τ).obj X)) (relabelμ k τ Y Z) c ≫
          relabelμ k τ X (Y ⊗ Z) c
      rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq _ _ _ a b d c h (b + d) rfl,
        ιTensorObj₃'_eq _ _ _ a b d c h (a + b) rfl]
      simp only [Category.assoc]
      rw [ι_tensorHom_assoc, ι_relabelμ_assoc, ι_tensorHom_assoc, ι_relabelμ]
      simp only [GradedObject.categoryOfGradedObjects_id]
      rw [tensorHom_id, ← comp_whiskerRight_assoc, ι_relabelμ, id_tensorHom,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ι_relabelμ]
      have h₁ : τ a + τ b + τ d = τ c := by rw [← map_add, ← map_add, h]
      have e := ιTensorObj₃'_associator_hom X Y Z (τ a) (τ b) (τ d) (τ c) h₁
      rw [ιTensorObj₃'_eq X Y Z (τ a) (τ b) (τ d) (τ c) h₁ (τ (a + b)) (map_add τ a b).symm,
        ιTensorObj₃_eq X Y Z (τ a) (τ b) (τ d) (τ c) h₁ (τ (b + d)) (map_add τ b d).symm,
        Category.assoc] at e
      exact e
  left_unitality X := by
    rw [← cancel_epi (λ_ ((relabel k τ).obj X)).inv, Iso.inv_hom_id]
    refine GradedObject.hom_ext _ _ fun c => ?_
    change 𝟙 (X (τ c)) = (λ_ (X (τ c))).inv ≫ tensorUnit₀.inv ▷ X (τ c) ≫
      ιTensorObj (𝟙_ (GrFGModuleCat k G)) ((relabel k τ).obj X) 0 c c (zero_add c) ≫
      GradedObject.Monoidal.tensorHom (eqToHom (relabel_obj_tensorUnit τ))
        (𝟙 ((relabel k τ).obj X)) c ≫
      relabelμ k τ (𝟙_ _) X c ≫ (λ_ X).hom (τ c)
    rw [ι_tensorHom_assoc, ι_relabelμ_assoc,
      ιTensorObj_congr _ X (map_zero τ) rfl _ (zero_add (τ c)), Category.assoc,
      ι_leftUnitor_hom]
    simp only [eqToHom_proj, GradedObject.categoryOfGradedObjects_id, Pi.comap_obj,
      eqToHom_trans_assoc, eqToHom_refl,
      MonoidalCategory.tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  right_unitality X := by
    rw [← cancel_epi (ρ_ ((relabel k τ).obj X)).inv, Iso.inv_hom_id]
    refine GradedObject.hom_ext _ _ fun c => ?_
    change 𝟙 (X (τ c)) = (ρ_ (X (τ c))).inv ≫ X (τ c) ◁ tensorUnit₀.inv ≫
      ιTensorObj ((relabel k τ).obj X) (𝟙_ (GrFGModuleCat k G)) c 0 c (add_zero c) ≫
      GradedObject.Monoidal.tensorHom (𝟙 ((relabel k τ).obj X))
        (eqToHom (relabel_obj_tensorUnit τ)) c ≫
      relabelμ k τ X (𝟙_ _) c ≫ (ρ_ X).hom (τ c)
    rw [ι_tensorHom_assoc, ι_relabelμ_assoc,
      ιTensorObj_congr X _ rfl (map_zero τ) _ (add_zero (τ c)), Category.assoc,
      ι_rightUnitor_hom]
    simp only [eqToHom_proj, GradedObject.categoryOfGradedObjects_id, Pi.comap_obj,
      eqToHom_trans_assoc, eqToHom_refl,
      MonoidalCategory.id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

end Relabel

section RelabelInstances

open MonoidalCategory

variable (k : Type u) [Field k] {G : Type} [Group G] [Finite G]

/-- The relabelling functor as a monoidal functor. -/
instance relabel_monoidal (τ : Additive G ≃+ Additive G) : (relabel k τ).Monoidal :=
  (relabelCoreMonoidal k τ).toMonoidal

/-- Relabelling is additive (maps are added degreewise). -/
instance relabel_additive (f : Additive G → Additive G) :
    (GradedObject.comap (FGModuleCat.{u} k) f).Additive where
  map_add := rfl

/-- Relabelling is `k`-linear (scalars act degreewise). -/
instance relabel_linear (f : Additive G → Additive G) :
    (GradedObject.comap (FGModuleCat.{u} k) f).Linear k where
  map_smul _ _ := rfl

end RelabelInstances

section InvZ3

open MonoidalCategory Limits

/-- Inversion `a ↦ a⁻¹` of the abelian group `ℤ/3` (negation in additive notation), an
automorphism of the grading group of `Vec_{ℤ/3}`. -/
def z3Inv : Additive (Multiplicative (ZMod 3)) ≃+ Additive (Multiplicative (ZMod 3)) :=
  AddEquiv.neg _

/-- The inversion relabelling of `Vec_{ℤ/3}` as an autoequivalence of graded finite-dimensional
`ℂ`-vector spaces, given by the relabelling along `τ⁻¹` (Mathlib's `GradedObject.comapEquiv`). -/
def vecZ3InvEquiv : GrFGModuleCat ℂ (Multiplicative (ZMod 3)) ≌
    GrFGModuleCat ℂ (Multiplicative (ZMod 3)) :=
  (GradedObject.comapEquiv (FGModuleCat.{0} ℂ) z3Inv.symm.toEquiv).changeFunctor
    (G := relabel ℂ z3Inv) (Iso.refl _)

/-- The inversion relabelling, as the functor of `vecZ3InvEquiv`, is monoidal. -/
instance : vecZ3InvEquiv.functor.Monoidal := inferInstanceAs (relabel ℂ z3Inv).Monoidal

/-- The quasi-inverse of the inversion relabelling, with its induced monoidal structure. -/
instance vecZ3InvEquiv_inverse_monoidal : vecZ3InvEquiv.inverse.Monoidal :=
  vecZ3InvEquiv.inverseMonoidal

/-- The inversion relabelling equivalence is a monoidal equivalence: the monoidal structure of
its quasi-inverse is the one induced through the adjunction, so the compatibilities hold by
definition. -/
instance vecZ3InvEquiv_isMonoidal : vecZ3InvEquiv.IsMonoidal where
  leftAdjoint_ε := rfl
  leftAdjoint_μ _ _ := rfl

/-- The unit of the inversion relabelling equivalence is a monoidal natural transformation
(Mathlib's instance for the unit of a monoidal equivalence). -/
instance vecZ3InvEquiv_unitIso_isMonoidal : NatTrans.IsMonoidal vecZ3InvEquiv.unitIso.hom :=
  inferInstanceAs (NatTrans.IsMonoidal vecZ3InvEquiv.unit)

/-- The counit of the inversion relabelling equivalence is a monoidal natural transformation. -/
instance vecZ3InvEquiv_counitIso_isMonoidal : NatTrans.IsMonoidal vecZ3InvEquiv.counitIso.hom :=
  inferInstanceAs (NatTrans.IsMonoidal vecZ3InvEquiv.counit)

end InvZ3

open _root_.CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

/-- The discrete 2-groupoid on two objects: objects `Bool`, only identity 1- and 2-cells. -/
abbrev TwoPt : Type := LocallyDiscrete (Discrete Bool)

/-- The cyclic group `ℤ/2` of order two, written multiplicatively, with the discrete topology. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

instance : TopologicalSpace Z2 := ⊥

instance : DiscreteTopology Z2 := ⟨rfl⟩

instance : IsTopologicalGroup Z2 := {}

/-- Paths in the discrete group `ℤ/2` are constant. -/
instance (a b : Z2) : Subsingleton (Path a b) :=
  ⟨fun γ δ => Path.ext (funext fun t =>
    ((PreconnectedSpace.constant inferInstance γ.continuous : γ t = γ 0)).trans
      (by simp [PreconnectedSpace.constant inferInstance δ.continuous (x := t) (y := 0)]))⟩

instance {a b : Z2} (p q : Path a b) : Subsingleton (Path p q) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- 2-tracks of `ℤ/2` are unique. -/
theorem z2_track_subsingleton {x y : FundamentalTwoGroupoid Z2} (γ δ : x ⟶ y) :
    Subsingleton (γ ⟶ δ) :=
  inferInstanceAs (Subsingleton (Quot _))

/-- The coherence laws of `Π₂(ℤ/2)`. -/
instance coherent_z2 : FundamentalTwoGroupoid.Coherent Z2 where
  id_whiskerLeft := by intros; exact (z2_track_subsingleton _ _).elim _ _
  comp_whiskerLeft := by intros; exact (z2_track_subsingleton _ _).elim _ _
  whiskerRight_id := by intros; exact (z2_track_subsingleton _ _).elim _ _
  whiskerRight_comp := by intros; exact (z2_track_subsingleton _ _).elim _ _
  whisker_assoc := by intros; exact (z2_track_subsingleton _ _).elim _ _
  whisker_exchange := by intros; exact (z2_track_subsingleton _ _).elim _ _
  pentagon := by intros; exact (z2_track_subsingleton _ _).elim _ _
  triangle := by intros; exact (z2_track_subsingleton _ _).elim _ _

/-- Any two parallel 1-cells of `TwoPt` are (uniquely) 2-isomorphic. -/
def twoPtIso {a b : TwoPt} (f g : a ⟶ b) : f ≅ g :=
  eqToIso (by cases f; cases g; congr 1; exact Subsingleton.elim _ _)

/-- The identity of `TwoPt` is an auto-equivalence. -/
theorem id_isEquivalence : (Pseudofunctor.id TwoPt).IsEquivalence := by
  have h : (Pseudofunctor.id TwoPt).comp (Pseudofunctor.id TwoPt) = Pseudofunctor.id TwoPt :=
    Category.id_comp (obj := Bicat.{0, 0, 0}) (X := Bicat.of TwoPt) (Y := Bicat.of TwoPt)
      (Pseudofunctor.id TwoPt)
  have e : Bicategory.Equivalent (TwoPt ⥤ᵖ TwoPt) (Pseudofunctor.id TwoPt)
      ((Pseudofunctor.id TwoPt).comp (Pseudofunctor.id TwoPt)) := by
    rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨Pseudofunctor.id TwoPt, e, e⟩

/-- Any two parallel 2-cells of `TwoPt` are equal. -/
theorem twoPt_hom₂_eq {a b : TwoPt} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  rcases η with ⟨⟨_⟩⟩; rcases θ with ⟨⟨_⟩⟩; rfl

/-- A strong transformation between endo-pseudofunctors of `TwoPt` agreeing on objects. -/
def twoPtTrans (F G : TwoPt ⥤ᵖ TwoPt) (h : ∀ c, F.obj c = G.obj c) : F ⟶ G where
  app c := eqToHom (h c)
  naturality _ := twoPtIso _ _
  naturality_naturality _ := twoPt_hom₂_eq _ _
  naturality_id _ := twoPt_hom₂_eq _ _
  naturality_comp _ _ := twoPt_hom₂_eq _ _

/-- Any two strong transformations of endo-pseudofunctors of `TwoPt` are isomorphic. -/
def twoPtTransIso {F G : TwoPt ⥤ᵖ TwoPt} (σ τ : F ⟶ G) : σ ≅ τ where
  hom := ⟨⟨fun _ => (twoPtIso _ _).hom, fun _ => twoPt_hom₂_eq _ _⟩⟩
  inv := ⟨⟨fun _ => (twoPtIso _ _).hom, fun _ => twoPt_hom₂_eq _ _⟩⟩
  hom_inv_id := by ext; exact twoPt_hom₂_eq _ _
  inv_hom_id := by ext; exact twoPt_hom₂_eq _ _

/-- Every strong transformation between endo-pseudofunctors of `TwoPt` agreeing on objects is an
equivalence. -/
theorem twoPtTrans_mem {F G : TwoPt ⥤ᵖ TwoPt} (h : ∀ c, F.obj c = G.obj c) (σ : F ⟶ G) :
    (equivalenceClass (TwoPt ⥤ᵖ TwoPt)).mem σ :=
  ⟨twoPtTrans G F fun c => (h c).symm, ⟨twoPtTransIso _ _⟩, ⟨twoPtTransIso _ _⟩⟩

/-- The identity auto-equivalence `id_K` of `TwoPt`, an object of `Aut(TwoPt)`. -/
def idAut : AutEquiv TwoPt :=
  (⟨Pseudofunctor.id TwoPt, id_isEquivalence⟩ : {F : TwoPt ⥤ᵖ TwoPt // F.IsEquivalence})

/-- The constant pseudofunctor `Π₂(ℤ/2) ⥤ᵖ Aut(TwoPt)` at `id_K`: `g ↦ id`. -/
def trivialρ : FundamentalTwoGroupoid Z2 ⥤ᵖ AutEquiv TwoPt where
  obj _ := idAut
  map _ := 𝟙 idAut
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The trivial action of `ℤ/2` on `TwoPt`: `F_g = id`, `χ` and `ι` identities. -/
def trivialAction : GroupAction TwoPt Z2 where
  toPseudofunctor := trivialρ
  tensorator _ _ := twoPtTrans _ _ fun _ => rfl
  tensorator_mem _ _ := twoPtTrans_mem (fun _ => rfl) _
  unitor := twoPtTrans _ _ fun _ => rfl
  unitor_mem := twoPtTrans_mem (fun _ => rfl) _
  tensoratorPath _ _ := twoPtTransIso _ _
  associativity _ _ _ _ := twoPtIso _ _
  leftUnitality _ _ := twoPtIso _ _
  rightUnitality _ _ := twoPtIso _ _
  tensoratorPath_track_left := by intros; exact twoPt_hom₂_eq _ _
  tensoratorPath_track_right := by intros; exact twoPt_hom₂_eq _ _
  associativity_naturality := by intros; exact twoPt_hom₂_eq _ _
  leftUnitality_naturality := by intros; exact twoPt_hom₂_eq _ _
  rightUnitality_naturality := by intros; exact twoPt_hom₂_eq _ _
  tensoratorPath_trans := by intros; exact twoPt_hom₂_eq _ _
  tensoratorPath_refl := by intros; exact twoPt_hom₂_eq _ _
  associativity_path := by intros; exact twoPt_hom₂_eq _ _
  leftUnitality_path := by intros; exact twoPt_hom₂_eq _ _
  rightUnitality_path := by intros; exact twoPt_hom₂_eq _ _
  associativity_assoc := by intros; exact twoPt_hom₂_eq _ _
  associativity_unit := by intros; exact twoPt_hom₂_eq _ _

/-- The trivial homotopical action of the discrete group `ℤ/2` on the discrete 2-groupoid on two
objects (the constant map `Bℤ/2 → BAut₀(K)` at the basepoint): every `F_g = id_K` lies in
`Aut₀(K)`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §16, pp. 33-34. -/
def trivialHomotopicalAction : HomotopicalAction TwoPt Z2 where
  toGroupAction := trivialAction
  mem_identityComponent _ := ⟨twoPtTrans _ _ fun _ => rfl, twoPtTrans_mem (fun _ => rfl) _⟩

/-- The one-object 2-groupoid `B(ℤ/2)`: 1-cells the elements of `ℤ/2`, only identity 2-cells. -/
abbrev BZ2 : Type := LocallyDiscrete (SingleObj Z2)

/-- The carry 2-cocycle `ℤ/2 × ℤ/2 → ℤ/2` of the extension `ℤ/2 → ℤ/4 → ℤ/2`. -/
def carry (g h : Z2) : Z2 :=
  if g = Multiplicative.ofAdd 1 ∧ h = Multiplicative.ofAdd 1 then Multiplicative.ofAdd 1 else 1

/-- The cocycle law of `carry`. -/
theorem carry_cocycle (g h k : Z2) : carry g h * carry (g * h) k = carry h k * carry g (h * k) := by
  revert g h k; unfold carry; decide

theorem carry_one_left (g : Z2) : carry 1 g = 1 := by revert g; unfold carry; decide

theorem carry_one_right (g : Z2) : carry g 1 = 1 := by revert g; unfold carry; decide

/-- `carry` is not a coboundary: no normalised cochain `f` has `carry g h = f g f h f(gh)⁻¹`. -/
theorem carry_not_coboundary :
    ¬ ∃ f : Z2 → Z2, ∀ g h, carry g h = f g * f h * (f (g * h))⁻¹ := by
  unfold carry; decide

/-- Any two parallel 2-cells of `B(ℤ/2)` are equal. -/
theorem bz2_hom₂_eq {a b : BZ2} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  rcases η with ⟨⟨_⟩⟩; rcases θ with ⟨⟨_⟩⟩; rfl

/-- The element of `ℤ/2` underlying a 1-cell of `B(ℤ/2)`. -/
abbrev val {a b : BZ2} (f : a ⟶ b) : Z2 := f.as

/-- Parallel 1-cells of `B(ℤ/2)` with the same underlying element are 2-isomorphic. -/
def bz2Iso {a b : BZ2} (f g : a ⟶ b) (h : val f = val g) : f ≅ g :=
  eqToIso (by cases f; cases g; cases h; rfl)

theorem val_eqToHom {a b : BZ2} (p : a = b) : val (eqToHom p) = 1 := by
  subst p; rfl

theorem val_comp {a b c : BZ2} (f : a ⟶ b) (g : b ⟶ c) : val (f ≫ g) = val g * val f := rfl

/-- The strong transformation `F ⟶ G` between endo-pseudofunctors of `B(ℤ/2)` with the same
underlying action on 1-cells, with constant component `a`. -/
def bz2Trans (F G : BZ2 ⥤ᵖ BZ2) (hFG : ∀ {x y : BZ2} (f : x ⟶ y), val (F.map f) = val (G.map f))
    (a : Z2) : F ⟶ G where
  app _ := ⟨a⟩
  naturality f := bz2Iso _ _ (by
    change a * val (F.map f) = val (G.map f) * a; rw [hFG, mul_comm])
  naturality_naturality _ := bz2_hom₂_eq _ _
  naturality_id _ := bz2_hom₂_eq _ _
  naturality_comp _ _ := bz2_hom₂_eq _ _

/-- Strong transformations of endo-pseudofunctors of `B(ℤ/2)` with equal components are
isomorphic (by an invertible modification). -/
def bz2TransIso {F G : BZ2 ⥤ᵖ BZ2} (σ τ : F ⟶ G) (h : ∀ c, val (σ.app c) = val (τ.app c)) :
    σ ≅ τ where
  hom := ⟨⟨fun c => (bz2Iso _ _ (h c)).hom, fun _ => bz2_hom₂_eq _ _⟩⟩
  inv := ⟨⟨fun c => (bz2Iso _ _ (h c)).inv, fun _ => bz2_hom₂_eq _ _⟩⟩
  hom_inv_id := by ext; exact bz2_hom₂_eq _ _
  inv_hom_id := by ext; exact bz2_hom₂_eq _ _

/-- Every `bz2Trans` is an equivalence: its inverse has component `a⁻¹`. -/
theorem bz2Trans_mem (F G : BZ2 ⥤ᵖ BZ2)
    (hFG : ∀ {x y : BZ2} (f : x ⟶ y), val (F.map f) = val (G.map f)) (a : Z2) :
    (equivalenceClass (BZ2 ⥤ᵖ BZ2)).mem (bz2Trans F G hFG a) :=
  ⟨bz2Trans G F (fun f => (hFG f).symm) a⁻¹,
    ⟨bz2TransIso _ _ fun _ => by change (1 : Z2) = a⁻¹ * a; exact (inv_mul_cancel a).symm⟩,
    ⟨bz2TransIso _ _ fun _ => by change a * a⁻¹ = (1 : Z2); exact mul_inv_cancel a⟩⟩

/-- The identity of `B(ℤ/2)` is an auto-equivalence. -/
theorem bz2_id_isEquivalence : (Pseudofunctor.id BZ2).IsEquivalence := by
  have h : (Pseudofunctor.id BZ2).comp (Pseudofunctor.id BZ2) = Pseudofunctor.id BZ2 :=
    Category.id_comp (obj := Bicat.{0, 0, 0}) (X := Bicat.of BZ2) (Y := Bicat.of BZ2)
      (Pseudofunctor.id BZ2)
  have e : Bicategory.Equivalent (BZ2 ⥤ᵖ BZ2) (Pseudofunctor.id BZ2)
      ((Pseudofunctor.id BZ2).comp (Pseudofunctor.id BZ2)) := by
    rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨Pseudofunctor.id BZ2, e, e⟩

/-- The identity auto-equivalence of `B(ℤ/2)`, an object of `Aut(B(ℤ/2))`. -/
def bz2IdAut : AutEquiv BZ2 :=
  (⟨Pseudofunctor.id BZ2, bz2_id_isEquivalence⟩ : {F : BZ2 ⥤ᵖ BZ2 // F.IsEquivalence})

/-- The constant pseudofunctor `Π₂(ℤ/2) ⥤ᵖ Aut(B(ℤ/2))` at `id_K`. -/
def bz2ρ : FundamentalTwoGroupoid Z2 ⥤ᵖ AutEquiv BZ2 where
  obj _ := bz2IdAut
  map _ := 𝟙 bz2IdAut
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The endpoints of a path in the discrete group `ℤ/2` coincide. -/
theorem z2_path_eq {a b : Z2} (γ : Path a b) : a = b := by
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simpa using this

/-- The `G`-action of `ℤ/2` on `B(ℤ/2)` with `F_g = id`, `ι = id` and tensorator the carry
cocycle: `χ_{g,h}` has component `carry g h`. -/
def carryAction : GroupAction BZ2 Z2 where
  toPseudofunctor := bz2ρ
  tensorator g h := bz2Trans _ _ (fun _ => rfl) (carry g h)
  tensorator_mem g h := bz2Trans_mem _ _ (fun _ => rfl) (carry g h)
  unitor := bz2Trans _ _ (fun _ => rfl) 1
  unitor_mem := bz2Trans_mem _ _ (fun _ => rfl) 1
  tensoratorPath γ γ' := bz2TransIso _ _ fun _ => by
    obtain rfl := z2_path_eq γ; obtain rfl := z2_path_eq γ'
    change carry _ _ * (1 * 1) = 1 * carry _ _; simp
  associativity g h k _ := bz2Iso _ _ (by
    simp only [val_comp, val_eqToHom, one_mul]
    change carry (g * h) k * carry g h = carry g (h * k) * carry h k
    rw [mul_comm (carry (g * h) k), carry_cocycle]; exact mul_comm _ _)
  leftUnitality g _ := bz2Iso _ _ (by
    simp only [val_comp, val_eqToHom, one_mul]
    change carry 1 g * 1 = 1; rw [carry_one_left, one_mul])
  rightUnitality g _ := bz2Iso _ _ (by
    simp only [val_comp, val_eqToHom, one_mul]
    change carry g 1 * 1 = 1; rw [carry_one_right, one_mul])
  tensoratorPath_track_left := by intros; exact bz2_hom₂_eq _ _
  tensoratorPath_track_right := by intros; exact bz2_hom₂_eq _ _
  associativity_naturality := by intros; exact bz2_hom₂_eq _ _
  leftUnitality_naturality := by intros; exact bz2_hom₂_eq _ _
  rightUnitality_naturality := by intros; exact bz2_hom₂_eq _ _
  tensoratorPath_trans := by intros; exact bz2_hom₂_eq _ _
  tensoratorPath_refl := by intros; exact bz2_hom₂_eq _ _
  associativity_path := by intros; exact bz2_hom₂_eq _ _
  leftUnitality_path := by intros; exact bz2_hom₂_eq _ _
  rightUnitality_path := by intros; exact bz2_hom₂_eq _ _
  associativity_assoc := by intros; exact bz2_hom₂_eq _ _
  associativity_unit := by intros; exact bz2_hom₂_eq _ _

/-- The homotopical action of the discrete group `ℤ/2` on the 2-groupoid `B(ℤ/2)` classified by
the non-trivial class of `H²(ℤ/2; ℤ/2)` (the extension `ℤ/4`): a pointed map
`Bℤ/2 → BAut₀(B(ℤ/2)) ≃ K(ℤ/2, 2)` that is not null (`carry_not_coboundary`). Every `F_g = id_K`
lies in `Aut₀`; the tensorator `χ_{x,x}` of the generator is the non-identity 1-cell `x`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §16, pp. 33-34
  (a homotopical action of `G` on `K` is a pointed map `BG → BAut₀(K)`). -/
def carryHomotopicalAction : HomotopicalAction BZ2 Z2 where
  toGroupAction := carryAction
  mem_identityComponent _ :=
    ⟨bz2Trans _ _ (fun _ => rfl) 1, bz2Trans_mem _ _ (fun _ => rfl) 1⟩

/-- The tensorator of `carryHomotopicalAction` at the generator is not the identity 1-cell. -/
theorem carryHomotopicalAction_tensorator_ne :
    (carryHomotopicalAction.tensorator (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).app
      (⟨SingleObj.star Z2⟩ : BZ2) ≠ 𝟙 _ := fun h => by
  have := congrArg val h
  change carry (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = (1 : Z2) at this
  revert this; unfold carry; decide

end QT.Witnesses.CategoryTheory.Bicategory.TwoGroupoid.Action

