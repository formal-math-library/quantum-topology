import Canon.AlgebraicGeometry.DModule.FourierMukai
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.Tactic.Module


universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace RT.Witnesses.AlgebraicGeometry.DModule.FourierMukai

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SheafFormalism

/-- Restriction along a functor is monoidal for the pointwise tensor product. -/
noncomputable abbrev whiskeringLeftMonoidal {X Y : Type} [Category.{0} X] [Category.{0} Y]
    {A : Type 1} [Category.{0} A] [MonoidalCategory A] (F : X ⥤ Y) :
    ((Functor.whiskeringLeft X Y A).obj F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun G H K => NatTrans.ext (funext fun x => by
        change 𝟙 (G.obj (F.obj x) ⊗ H.obj (F.obj x)) ▷ K.obj (F.obj x) ≫ 𝟙 _ ≫
            (α_ (G.obj (F.obj x)) (H.obj (F.obj x)) (K.obj (F.obj x))).hom =
          (α_ (G.obj (F.obj x)) (H.obj (F.obj x)) (K.obj (F.obj x))).hom ≫
            G.obj (F.obj x) ◁ 𝟙 (H.obj (F.obj x) ⊗ K.obj (F.obj x)) ≫ 𝟙 _
        simp)
      left_unitality := fun G => NatTrans.ext (funext fun x => by
        change (λ_ (G.obj (F.obj x))).hom =
          𝟙 (𝟙_ A) ▷ G.obj (F.obj x) ≫ 𝟙 _ ≫ (λ_ (G.obj (F.obj x))).hom
        simp)
      right_unitality := fun G => NatTrans.ext (funext fun x => by
        change (ρ_ (G.obj (F.obj x))).hom =
          G.obj (F.obj x) ◁ 𝟙 (𝟙_ A) ≫ 𝟙 _ ≫ (ρ_ (G.obj (F.obj x))).hom
        simp) }

/-- Restriction along a functor is braided for the pointwise tensor product. -/
noncomputable instance whiskeringLeftBraided {X Y : Type} [Category.{0} X] [Category.{0} Y]
    {A : Type 1} [Category.{0} A] [MonoidalCategory A] [BraidedCategory A] (F : X ⥤ Y) :
    ((Functor.whiskeringLeft X Y A).obj F).Braided :=
  { toMonoidal := whiskeringLeftMonoidal F
    braided := fun G H => NatTrans.ext (funext fun x => by
      change 𝟙 (G.obj (F.obj x) ⊗ H.obj (F.obj x)) ≫
          (BraidedCategory.braiding (G.obj (F.obj x)) (H.obj (F.obj x))).hom =
        (BraidedCategory.braiding (G.obj (F.obj x)) (H.obj (F.obj x))).hom ≫
          𝟙 (H.obj (F.obj x) ⊗ G.obj (F.obj x))
      simp) }

noncomputable def localSystemModel : SheafFormalism.{0, 1, 0, 1} Cat.{0, 0} := by
  refine' {
    D := fun X => X ⥤ ModuleCat.{0} ℚ,
    cat := fun _ => Functor.category,
    pull := fun f => (Functor.whiskeringLeft _ _ _).obj f.toFunctor,
    push := fun f => f.toFunctor.ran,
    adj := fun f => f.toFunctor.ranAdjunction _,
    pullComp := fun w => eqToIso (by subst w; rfl),
    .. }
  -- The tensor product is pointwise, and restriction preserves it strictly.
  all_goals
    intros
    subst_vars
    first
      | infer_instance
      | exact whiskeringLeftMonoidal _
      | exact
          { toMonoidal := whiskeringLeftMonoidal _
            braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
      | exact Iso.refl _
      | rfl
      | (constructor <;> intros <;> first
          | rfl
          | (try intro _ _
             refine NatTrans.ext (funext fun _ => ?_)
             first
               | exact ModuleCat.hom_ext TensorProduct.map_id.symm
               | (refine ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => ?_)
                  rfl)))

section Pushforward

variable {J : Type}


def vert (j : J) {B : Type} [Category.{0} B] {y y' : B} (f : y ⟶ y') :
    ((⟨j⟩ : Discrete J), y) ⟶ (⟨j⟩, y') :=
  (𝟙 _, f)

@[simp]
lemma vert_id (j : J) {B : Type} [Category.{0} B] (y : B) : vert j (𝟙 y) = 𝟙 _ :=
  rfl

@[simp]
lemma vert_comp (j : J) {B : Type} [Category.{0} B] {y y' y'' : B} (f : y ⟶ y') (g : y' ⟶ y'') :
    vert j (f ≫ g) = vert j f ≫ vert j g := by
  simp [vert]

variable (J) [Fintype J] [DecidableEq J] (B : Type) [Category.{0} B]

@[simps]
noncomputable def fibreProduct : (Discrete J × B ⥤ ModuleCat.{0} ℚ) ⥤ (B ⥤ ModuleCat.{0} ℚ) where
  obj N :=
    { obj y := ModuleCat.of ℚ (∀ j : J, N.obj (⟨j⟩, y))
      map {y y'} f := ModuleCat.ofHom (LinearMap.pi fun j =>
        (N.map (vert j f)).hom ∘ₗ LinearMap.proj j)
      map_id y := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
        simp
      map_comp {y y' y''} f g := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
        rw [ModuleCat.hom_comp]
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
          ModuleCat.hom_ofHom]
        rw [vert_comp, Functor.map_comp]
        rfl }
  map {N N'} φ :=
    { app y := ModuleCat.ofHom (LinearMap.pi fun j => (φ.app (⟨j⟩, y)).hom ∘ₗ LinearMap.proj j)
      naturality {y y'} f := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
        simp }

abbrev pullSnd : (B ⥤ ModuleCat.{0} ℚ) ⥤ (Discrete J × B ⥤ ModuleCat.{0} ℚ) :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd (Discrete J) B)

noncomputable def pullAdjFibreProduct : pullSnd J B ⊣ fibreProduct J B :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app M :=
            { app y := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)
              naturality {y y'} f := by
                refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
                rfl }
          naturality {M M'} φ := by
            ext y v
            rfl }
      counit :=
        { app N :=
            { app x := ModuleCat.ofHom (LinearMap.proj x.1.as)
              naturality := by
                rintro ⟨⟨a⟩, y⟩ ⟨⟨a'⟩, y'⟩ ⟨e, f⟩
                obtain rfl : a = a' := Discrete.eq_of_hom e
                obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
                refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
                rfl }
          naturality {N N'} φ := by
            ext x v
            rfl }
      left_triangle := by
        ext M x v
        rfl
      right_triangle := by
        ext N y v
        rfl }

noncomputable def fibreProductAdjPull : fibreProduct J B ⊣ pullSnd J B :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app N :=
            { app x := ModuleCat.ofHom (LinearMap.single ℚ (fun j => N.obj (⟨j⟩, x.2)) x.1.as)
              naturality := by
                rintro ⟨⟨a⟩, y⟩ ⟨⟨a'⟩, y'⟩ ⟨e, f⟩
                obtain rfl : a = a' := Discrete.eq_of_hom e
                obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
                refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
                change Pi.single (M := fun j => N.obj (⟨j⟩, y')) a ((N.map (vert a f)).hom v) j =
                  (N.map (vert j f)).hom (Pi.single (M := fun j => N.obj (⟨j⟩, y)) a v j)
                exact (Pi.apply_single (fun j w => (N.map (vert j f)).hom w)
                  (fun j => map_zero _) a v j).symm }
          naturality {N N'} φ := by
            ext x v
            funext j
            change Pi.single (M := fun j => N'.obj (⟨j⟩, x.2)) x.1.as ((φ.app x).hom v) j =
              (φ.app (⟨j⟩, x.2)).hom (Pi.single (M := fun j => N.obj (⟨j⟩, x.2)) x.1.as v j)
            exact (Pi.apply_single (fun j w => (φ.app (⟨j⟩, x.2)).hom w)
              (fun j => map_zero _) x.1.as v j).symm }
      counit :=
        { app M :=
            { app y := (ConcreteCategory.ofHom (∑ j : J, LinearMap.proj j) :
                ModuleCat.of ℚ (J → M.obj y) ⟶ M.obj y)
              naturality {y y'} f := by
                refine ModuleCat.hom_ext (LinearMap.ext fun (v : J → M.obj y) => ?_)
                change (∑ j : J, LinearMap.proj j : (J → M.obj y') →ₗ[ℚ] M.obj y')
                    (fun j => (M.map f).hom (v j)) =
                  (M.map f).hom ((∑ j : J, LinearMap.proj j : (J → M.obj y) →ₗ[ℚ] M.obj y) v)
                rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
                rfl }
          naturality {M M'} φ := by
            refine NatTrans.ext (funext fun y =>
              ModuleCat.hom_ext (LinearMap.ext fun (v : J → M.obj y) => ?_))
            change (∑ j : J, LinearMap.proj j : (J → M'.obj y) →ₗ[ℚ] M'.obj y)
                (fun j => (φ.app y).hom (v j)) =
              (φ.app y).hom ((∑ j : J, LinearMap.proj j : (J → M.obj y) →ₗ[ℚ] M.obj y) v)
            rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
            rfl }
      left_triangle := by
        ext N y v
        change (∑ j : J, LinearMap.proj j :
            (J → (∀ i : J, N.obj (⟨i⟩, y))) →ₗ[ℚ] (∀ i : J, N.obj (⟨i⟩, y)))
          (fun j => Pi.single (M := fun i => N.obj (⟨i⟩, y)) j (v j)) = v
        rw [LinearMap.sum_apply]
        exact Finset.univ_sum_single v
      right_triangle := by
        refine NatTrans.ext (funext fun M => NatTrans.ext (funext fun x =>
          ModuleCat.hom_ext (LinearMap.ext fun (v : M.obj x.2) => ?_)))
        change (∑ j : J, LinearMap.proj j : (J → M.obj x.2) →ₗ[ℚ] M.obj x.2)
          (Pi.single (M := fun _ => M.obj x.2) x.1.as v) = v
        rw [LinearMap.sum_apply]
        simp }

end Pushforward

section Cartier

def chi : Bool → ℤˣ → ℚ
  | false, _ => 1
  | true, u => ((u : ℤ) : ℚ)

@[simp]
lemma chi_one (a : Bool) : chi a 1 = 1 := by
  cases a <;> simp [chi]

lemma chi_mul (a : Bool) (u v : ℤˣ) : chi a (u * v) = chi a u * chi a v := by
  cases a <;> simp [chi]

@[simp]
lemma chi_mul_self (a : Bool) (u : ℤˣ) : chi a u * chi a u = 1 := by
  rw [← chi_mul, Int.units_mul_self, chi_one]

abbrev Y₁ : Cat.{0, 0} := Cat.of (Discrete Bool)

abbrev Y₂ : Cat.{0, 0} := Cat.of (SingleObj ℤˣ)

noncomputable def dualityKernel : Discrete Bool × SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map {x _} g := ModuleCat.ofHom (chi x.1.as g.2 • LinearMap.id)
  map_id x := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change chi x.1.as 1 • r = r
    simp
  map_comp := by
    rintro ⟨⟨a⟩, x⟩ ⟨⟨b⟩, y⟩ ⟨⟨c⟩, z⟩ ⟨e, g⟩ ⟨e', h⟩
    obtain rfl : a = b := Discrete.eq_of_hom e
    obtain rfl : a = c := Discrete.eq_of_hom e'
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change chi a ((show ℤˣ from h) * (show ℤˣ from g)) • r =
      chi a (show ℤˣ from h) • chi a (show ℤˣ from g) • r
    rw [chi_mul, mul_smul]

noncomputable def dualityKernelSquare :
    MonoidalCategoryStruct.tensorObj dualityKernel dualityKernel ≅
      𝟙_ (Discrete Bool × SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ) :=
  NatIso.ofComponents (fun _ => λ_ (𝟙_ (ModuleCat.{0} ℚ))) fun {x _} g => by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (r s : ℚ) => ?_)
    change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom
        ((chi x.1.as g.2 • r) ⊗ₜ[ℚ] (chi x.1.as g.2 • s : ℚ)) =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom (r ⊗ₜ[ℚ] (s : ℚ))
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    simp only [smul_eq_mul]
    rw [mul_mul_mul_comm]
    exact (congrArg (· * (r * s)) (chi_mul_self _ _)).trans (one_mul _)

/-- The topology in which a sieve covers when it contains every point. -/
def pointTopology : GrothendieckTopology Cat.{0, 0} where
  sieves Z := {S | ∀ p : Cat.of (Discrete PUnit.{1}) ⟶ Z, S p}
  top_mem' := by
    intro X p
    trivial
  pullback_stable' := by
    intro X Y S f h p
    exact h (p ≫ f)
  transitive' := by
    intro X S hS R hR p
    have h : R (𝟙 _ ≫ p) := hR (hS p) (𝟙 _)
    rwa [Category.id_comp] at h

/-- The maps along which the duality kernel becomes trivial. -/
def trivialSieve : Sieve (Y₁ ⊗ Y₂) where
  arrows := fun U f =>
    Nonempty (f.toFunctor ⋙ dualityKernel ≅ 𝟙_ (U ⥤ ModuleCat.{0} ℚ))
  downward_closed := by
    rintro U V f ⟨e⟩ g
    have h := Functor.isoWhiskerLeft g.toFunctor e
    exact ⟨h⟩

lemma trivialSieve_mem : trivialSieve ∈ pointTopology (Y₁ ⊗ Y₂) := by
  intro p
  change Nonempty (p.toFunctor ⋙ dualityKernel ≅
    𝟙_ (Discrete PUnit.{1} ⥤ ModuleCat.{0} ℚ))
  exact ⟨Discrete.natIso fun _ => Iso.refl (ModuleCat.of ℚ ℚ)⟩

noncomputable def cartierLineBundle : localSystemModel.LineBundle pointTopology (Y₁ ⊗ Y₂) where
  obj := dualityKernel
  exists_inv := ⟨dualityKernel, ⟨dualityKernelSquare⟩⟩
  exists_cover := ⟨trivialSieve, trivialSieve_mem, fun _ _ h => h⟩

noncomputable def pushSndIso :
    localSystemModel.push (snd Y₁ Y₂) ≅ fibreProduct Bool (SingleObj ℤˣ) :=
  (localSystemModel.adj (snd Y₁ Y₂)).rightAdjointUniq (pullAdjFibreProduct Bool _)

lemma continuous_pushSnd : PreservesFilteredColimits (localSystemModel.push (snd Y₁ Y₂)) := by
  have : (localSystemModel.push (snd Y₁ Y₂)).IsLeftAdjoint :=
    ⟨_, ⟨(fibreProductAdjPull Bool (SingleObj ℤˣ)).ofNatIsoLeft pushSndIso.symm⟩⟩
  infer_instance

noncomputable def gradedToRep :
    (Discrete Bool ⥤ ModuleCat.{0} ℚ) ⥤ (SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ) where
  obj M :=
    { obj _ := ModuleCat.of ℚ (∀ b : Bool, M.obj ⟨b⟩)
      map u := ModuleCat.ofHom (LinearMap.pi fun b => chi b u • LinearMap.proj b)
      map_id _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, M.obj ⟨b⟩) =>
          funext fun b => ?_)
        change chi b 1 • v b = v b
        simp
      map_comp u w := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, M.obj ⟨b⟩) =>
          funext fun b => ?_)
        change chi b ((show ℤˣ from w) * (show ℤˣ from u)) • v b =
          chi b (show ℤˣ from w) • chi b (show ℤˣ from u) • v b
        rw [chi_mul, mul_smul] }
  map {M N} φ :=
    { app _ := ModuleCat.ofHom (LinearMap.pi fun b => (φ.app ⟨b⟩).hom ∘ₗ LinearMap.proj b)
      naturality _ _ u := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, M.obj ⟨b⟩) =>
          funext fun b => ?_)
        change (φ.app ⟨b⟩).hom (chi b u • v b) = chi b u • (φ.app ⟨b⟩).hom (v b)
        exact map_smul _ _ _ }

lemma lid_map_smul (X : Type) [AddCommGroup X] [Module ℚ X] (c : ℚ) (t : TensorProduct ℚ ℚ X) :
    TensorProduct.lid ℚ X (TensorProduct.map (c • LinearMap.id) LinearMap.id t) =
      c • TensorProduct.lid ℚ X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp [mul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

lemma lid_lTensor {X X' : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup X'] [Module ℚ X']
    (f : X →ₗ[ℚ] X') (t : TensorProduct ℚ ℚ X) :
    TensorProduct.lid ℚ X' (LinearMap.lTensor ℚ f t) = f (TensorProduct.lid ℚ X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

noncomputable abbrev fmExplicit :
    (Discrete Bool ⥤ ModuleCat.{0} ℚ) ⥤ (SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ) :=
  (localSystemModel.pull (fst Y₁ Y₂) ⋙ (localSystemModel.tensor _).obj cartierLineBundle.obj) ⋙
    fibreProduct Bool (SingleObj ℤˣ)

lemma map_discrete_self (M : Discrete Bool ⥤ ModuleCat.{0} ℚ) (b : Bool)
    (f : (⟨b⟩ : Discrete Bool) ⟶ ⟨b⟩) : M.map f = 𝟙 _ := by
  rw [Subsingleton.elim f (𝟙 _), M.map_id]

noncomputable def fmExplicitIso : fmExplicit ≅ gradedToRep :=
  NatIso.ofComponents (fun (M : Discrete Bool ⥤ ModuleCat.{0} ℚ) => NatIso.ofComponents
    (fun (_ : SingleObj ℤˣ) =>
      (LinearEquiv.piCongrRight fun b : Bool => TensorProduct.lid ℚ (M.obj ⟨b⟩)).toModuleIso)
    (fun {_ _ : SingleObj ℤˣ} u => by
      refine ModuleCat.hom_ext (LinearMap.ext
        fun (v : ∀ b : Bool, TensorProduct ℚ ℚ (M.obj ⟨b⟩)) => funext fun b => ?_)
      change TensorProduct.lid ℚ (M.obj ⟨b⟩) ((dualityKernel.map (vert b u) ⊗ₘ
          M.map ((CartesianMonoidalCategory.fst Y₁ Y₂).toFunctor.map (vert b u))).hom (v b)) =
        chi b u • TensorProduct.lid ℚ (M.obj ⟨b⟩) (v b)
      erw [map_discrete_self]
      exact lid_map_smul (M.obj ⟨b⟩) (chi b u) (v b)))
    (fun {M M'} φ => by
      refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
        fun (v : ∀ b : Bool, TensorProduct ℚ ℚ (M.obj ⟨b⟩)) => funext fun b => ?_))
      change TensorProduct.lid ℚ (M'.obj ⟨b⟩) (LinearMap.lTensor ℚ (φ.app ⟨b⟩).hom (v b)) =
        (φ.app ⟨b⟩).hom (TensorProduct.lid ℚ (M.obj ⟨b⟩) (v b))
      exact lid_lTensor _ _)

noncomputable def fourierMukaiIso : fourierMukai cartierLineBundle ≅ gradedToRep :=
  Functor.isoWhiskerLeft (localSystemModel.pull (fst Y₁ Y₂) ⋙
      (localSystemModel.tensor _).obj cartierLineBundle.obj) pushSndIso ≪≫ fmExplicitIso

lemma chi_neg_one_sub_ne {b c : Bool} (h : b ≠ c) : chi b (-1) - chi c (-1) ≠ 0 := by
  cases b <;> cases c <;> simp_all [chi]
  norm_num

instance : gradedToRep.Faithful where
  map_injective {M N} φ ψ h := by
    refine NatTrans.ext (funext fun ⟨b⟩ => ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
    have := congr((($h).app (SingleObj.star ℤˣ)).hom
      (Pi.single (M := fun c : Bool => M.obj ⟨c⟩) b m) b)
    change (φ.app ⟨b⟩).hom (Pi.single (M := fun c : Bool => M.obj ⟨c⟩) b m b) =
      (ψ.app ⟨b⟩).hom (Pi.single (M := fun c : Bool => M.obj ⟨c⟩) b m b) at this
    simpa using this

lemma apply_single_of_comm {X Y : Bool → Type} [∀ b, AddCommGroup (X b)] [∀ b, Module ℚ (X b)]
    [∀ b, AddCommGroup (Y b)] [∀ b, Module ℚ (Y b)] (f : (∀ b, X b) →ₗ[ℚ] (∀ b, Y b))
    (hf : ∀ v, f (fun c => chi c (-1) • v c) = fun c => chi c (-1) • f v c)
    {b c : Bool} (h : b ≠ c) (m : X b) : f (Pi.single b m) c = 0 := by
  have key := congr_fun (hf (Pi.single b m)) c
  have hs : (fun c' => chi c' (-1) • Pi.single (M := X) b m c') =
      chi b (-1) • Pi.single (M := X) b m := by
    funext c'
    by_cases hc : c' = b
    · subst hc
      simp
    · simp [Pi.single_eq_of_ne hc]
  rw [hs, map_smul, Pi.smul_apply, ← sub_eq_zero, ← sub_smul] at key
  exact (smul_eq_zero.mp key).resolve_left (chi_neg_one_sub_ne h)

lemma apply_single_self_of_comm {X Y : Bool → Type} [∀ b, AddCommGroup (X b)]
    [∀ b, Module ℚ (X b)] [∀ b, AddCommGroup (Y b)] [∀ b, Module ℚ (Y b)]
    (f : (∀ b, X b) →ₗ[ℚ] (∀ b, Y b))
    (hf : ∀ v, f (fun c => chi c (-1) • v c) = fun c => chi c (-1) • f v c)
    (v : ∀ b, X b) (c : Bool) : f (Pi.single c (v c)) c = f v c := by
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single c]
  · intro b _ hb
    exact apply_single_of_comm f hf hb _
  · intro h
    exact absurd (Finset.mem_univ c) h

lemma gradedToRep_comm {M N : Discrete Bool ⥤ ModuleCat.{0} ℚ}
    (ψ : gradedToRep.obj M ⟶ gradedToRep.obj N) (v : ∀ b : Bool, M.obj ⟨b⟩) :
    (show (∀ b : Bool, M.obj ⟨b⟩) →ₗ[ℚ] (∀ b : Bool, N.obj ⟨b⟩) from
      (ψ.app (SingleObj.star ℤˣ)).hom) (fun c => chi c (-1) • v c) =
    fun c => chi c (-1) • (show (∀ b : Bool, M.obj ⟨b⟩) →ₗ[ℚ] (∀ b : Bool, N.obj ⟨b⟩) from
      (ψ.app (SingleObj.star ℤˣ)).hom) v c :=
  congr(($(ψ.naturality (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)))).hom v)

instance : gradedToRep.Full where
  map_surjective {M N} ψ := by
    refine ⟨Discrete.natTrans fun ⟨b⟩ => ModuleCat.ofHom (LinearMap.proj b ∘ₗ
      (ψ.app (SingleObj.star ℤˣ)).hom ∘ₗ LinearMap.single ℚ (fun c : Bool => M.obj ⟨c⟩) b), ?_⟩
    refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
      fun (v : ∀ c : Bool, M.obj ⟨c⟩) => funext fun c => ?_))
    exact apply_single_self_of_comm _ (gradedToRep_comm ψ) v c

section EssSurj

variable (R : SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ)

noncomputable def sigma : R.obj (SingleObj.star ℤˣ) →ₗ[ℚ] R.obj (SingleObj.star ℤˣ) :=
  (R.map (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ))).hom

lemma sigma_sigma (w : R.obj (SingleObj.star ℤˣ)) : sigma R (sigma R w) = w := by
  have h : (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)) ≫
      (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)) = 𝟙 _ := by
    rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
    exact Int.units_mul_self _
  have h2 := congr((R.map $h).hom w)
  rw [R.map_comp, R.map_id] at h2
  exact h2

noncomputable def eigen (b : Bool) : Submodule ℚ (R.obj (SingleObj.star ℤˣ)) :=
  LinearMap.ker (sigma R - chi b (-1) • LinearMap.id)

lemma mem_eigen {b : Bool} {w : R.obj (SingleObj.star ℤˣ)} :
    w ∈ eigen R b ↔ sigma R w = chi b (-1) • w := by
  simp [eigen, sub_eq_zero]

noncomputable def eigenGraded : Discrete Bool ⥤ ModuleCat.{0} ℚ :=
  Discrete.functor fun b => ModuleCat.of ℚ (eigen R b)

lemma half_mem_eigen (b : Bool) (w : R.obj (SingleObj.star ℤˣ)) :
    (1 / 2 : ℚ) • (w + chi b (-1) • sigma R w) ∈ eigen R b := by
  rw [mem_eigen]
  have hc := chi_mul_self b (-1)
  simp only [map_smul, map_add, sigma_sigma, smul_add, smul_smul]
  rw [show chi b (-1) * (1 / 2 * chi b (-1)) = 1 / 2 by rw [mul_left_comm, hc, mul_one],
    add_comm, mul_comm (1 / 2 : ℚ)]

noncomputable def eigenEquiv : (∀ b : Bool, eigen R b) ≃ₗ[ℚ] R.obj (SingleObj.star ℤˣ) :=
  LinearEquiv.ofLinearMap (∑ b : Bool, (eigen R b).subtype ∘ₗ LinearMap.proj b)
    (LinearMap.pi fun b => LinearMap.codRestrict (eigen R b)
      ((1 / 2 : ℚ) • (LinearMap.id + chi b (-1) • sigma R)) (half_mem_eigen R b))
    (by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, Fintype.sum_bool,
        LinearMap.proj_apply, LinearMap.pi_apply, Submodule.subtype_apply,
        LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply]
      simp only [chi, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      module)
    (by
      refine LinearMap.ext fun v => funext fun b => Subtype.ext ?_
      have ht := (mem_eigen R).mp (v true).2
      have hf := (mem_eigen R).mp (v false).2
      simp only [chi, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at ht hf
      simp only [LinearMap.comp_apply, Fintype.sum_bool,
        LinearMap.proj_apply, LinearMap.pi_apply, Submodule.subtype_apply,
        LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_add, Submodule.coe_add, ht, hf]
      cases b <;> simp only [chi, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] <;>
        module)

noncomputable def gradedToRepEigenIso : gradedToRep.obj (eigenGraded R) ≅ R :=
  NatIso.ofComponents (fun _ => (eigenEquiv R).toModuleIso) fun {x y} u => by
    refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, eigen R b) => ?_)
    change ∑ b : Bool, ((chi b u • v b : eigen R b) : R.obj (SingleObj.star ℤˣ)) =
      (R.map u).hom (∑ b : Bool, (v b : R.obj (SingleObj.star ℤˣ)))
    obtain hu | hu := Int.units_eq_one_or (show ℤˣ from u)
    · have : u = 𝟙 _ := hu.trans (SingleObj.id_as_one ℤˣ _).symm
      subst this
      rw [R.map_id]
      simp [SingleObj.id_as_one]
    · have : u = (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)) := hu
      subst this
      change _ = sigma R _
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(mem_eigen R).mp (v b).2]
      rfl

end EssSurj

instance : gradedToRep.EssSurj where
  mem_essImage R := ⟨eigenGraded R, ⟨gradedToRepEigenIso R⟩⟩

instance : gradedToRep.IsEquivalence where

theorem isFourierMukaiType_cartier : IsFourierMukaiType cartierLineBundle where
  continuous := continuous_pushSnd
  isEquivalence :=
    (Functor.isEquivalence_iff_of_iso fourierMukaiIso).mpr
      (inferInstanceAs gradedToRep.IsEquivalence)

end Cartier

end RT.Witnesses.AlgebraicGeometry.DModule.FourierMukai
