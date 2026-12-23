import Canon.RepresentationTheory.GeometricLanglands.Vanishing.EquivariantDerived
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ShriekSheafFormalism
  AlgebraicGeometry AlgebraicGeometry.Laumon AlgebraicGeometry.Drinfeld

namespace VanishingEquivariantDerivedSanity

section Models

/-- `f^*` in the value model, `φ ↦ φ ∘ f`, as a monoid map. -/
def valPull {X Y : Type} (f : X ⟶ Y) : (Y → ℚ) →* (X → ℚ) :=
  MonoidHom.pi fun x ↦ Pi.evalMonoidHom (fun _ : Y ↦ ℚ) (f x)

/-- The shift `[n]` of the value model, multiplication by `3⁻ⁿ`. -/
def valShift (X : Type) : ShiftMkCore (Discrete (X → ℚ)) ℤ where
  F n := Discrete.functor fun φ ↦ Discrete.mk fun x ↦ (3 : ℚ) ^ (-n) * φ x
  zero := Discrete.natIso fun φ ↦ eqToIso (Discrete.ext (funext fun x ↦ by
    simp only [neg_zero, zpow_ofNat, pow_zero, one_mul, Discrete.functor_obj_eq_as,
      Discrete.mk_as, Functor.id_obj]))
  add a b := Discrete.natIso fun φ ↦ eqToIso (Discrete.ext (funext fun x ↦ by
    simp only [Discrete.functor_obj_eq_as, Functor.comp_obj, neg_add,
      zpow_add₀ (three_ne_zero : (3 : ℚ) ≠ 0)]
    ring))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The value model on `Type` (values in `ℚ`, `f_!` the sum over fibres). -/
def valModel : ShriekSheafFormalism.{0} Type where
  D X := Discrete (X → ℚ)
  monoidal X := Discrete.monoidal (X → ℚ)
  hasShift X := hasShiftMk _ _ (valShift X)
  pull f := Discrete.monoidalFunctor (valPull f)
  pullMonoidal f := Discrete.monoidalFunctorMonoidal (valPull f)
  pushShriek f := Discrete.functor fun φ ↦ ⟨fun y ↦ ∑ᶠ (x) (_ : f x = y), φ x⟩
  pullId _ := Discrete.natIso fun _ ↦ Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ ↦ Iso.refl _
  pushShriekId X := Discrete.natIso fun φ ↦ eqToIso (Discrete.ext (funext fun y ↦
    show ∑ᶠ (x : X) (_ : x = y), φ.as x = φ.as y by
      rw [finsum_eq_single _ y (fun x hx ↦ by simp only [hx, finsum_false])]
      simp only [finsum_true]))

/-- Sets, as a category with morphisms in `Type 1`, with the cartesian product. -/
abbrev SetLift : Type 1 :=
  Monoidal.Transported (ULiftHom.equiv : Type ≌ ULiftHom.{1} Type)

/-- The trivial shift `[n] = 𝟭` on `SetLift`. -/
def setShift : ShiftMkCore SetLift ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, Functor.id_map,
      Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Category.comp_id]

/-- The set model, `D(X) = Set` for every `X` and `f^* = f_! = 𝟭`. -/
def setModel : ShriekSheafFormalism.{1} Type where
  D _ := SetLift
  hasShift _ := hasShiftMk _ _ setShift
  pull _ := 𝟭 _
  pushShriek _ := 𝟭 _
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  pushShriekId _ := Iso.refl _

/-- A map of sets as a morphism of `SetLift`. -/
def setHom {X Y : Type} (f : X → Y) :
    (ULiftHom.objUp X : SetLift) ⟶ (ULiftHom.objUp Y : SetLift) :=
  ⟨TypeCat.ofHom f⟩

/-- A bijection of sets as an isomorphism of `SetLift`. -/
def setIso {X Y : Type} (e : X ≃ Y) :
    (ULiftHom.objUp X : SetLift) ≅ (ULiftHom.objUp Y : SetLift) where
  hom := setHom e
  inv := setHom e.symm
  hom_inv_id := ULift.ext _ _ (by ext x; exact e.symm_apply_apply x)
  inv_hom_id := ULift.ext _ _ (by ext x; exact e.apply_symm_apply x)

/-- `f^*` in the pointwise set model, `K ↦ K ∘ f`. -/
def piPull {X Y : Type} (f : X ⟶ Y) : (Y → SetLift) ⥤ (X → SetLift) :=
  Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ SetLift) (f x)

/-- `f^*` is monoidal for the pointwise `⊗`. -/
instance {X Y : Type} (f : X ⟶ Y) : (piPull f).Monoidal :=
  inferInstanceAs (Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ SetLift) (f x)).Monoidal

/-- `f_!` in the pointwise set model, `(f_! K)_y = ∏_{f x = y} K_x`. -/
def piPush {X Y : Type} (f : X ⟶ Y) : (X → SetLift) ⥤ (Y → SetLift) where
  obj K y := ULiftHom.objUp (∀ x : {x // f x = y}, ULiftHom.objDown (K x))
  map φ _ := setHom fun s x ↦ (φ x).down (s x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝟙_! ≅ 𝟭` in the pointwise set model, `∏_{x = y} K_x = K_y`. -/
def piPushId (X : Type) : piPush (𝟙 X) ≅ 𝟭 (X → SetLift) :=
  NatIso.ofComponents (fun K ↦ Pi.isoMk fun y ↦ setIso
    { toFun s := s ⟨y, rfl⟩
      invFun k x := by obtain ⟨x, rfl⟩ := x; exact k
      left_inv s := by funext ⟨x, hx⟩; subst hx; rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- The trivial shift `[n] = 𝟭` on `X → SetLift`. -/
def piShift (X : Type) : ShiftMkCore (X → SetLift) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, Functor.id_map,
      Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Category.comp_id]

/-- The pointwise set model, `D(X) = X → SetLift` with `f^*` precomposition. -/
def piModel : ShriekSheafFormalism.{1} Type where
  D X := X → SetLift
  hasShift X := hasShiftMk _ _ (piShift X)
  pull f := piPull f
  pushShriek f := piPush f
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  pushShriekId X := piPushId X

/-- The tower `Fin 1 ⊂ Fin 2 ⊂ ⋯`, with union `ℕ`. -/
def finTower : ℕ ⥤ Type where
  obj i := Fin (i + 1)
  map h := TypeCat.ofHom (Fin.castLE (Nat.succ_le_succ (leOfHom h)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Perm Bool` acting on `Bool`. -/
def permAct : Equiv.Perm Bool →* Aut Bool where
  toFun σ := σ.toIso
  map_one' := Iso.ext rfl
  map_mul' _ _ := Iso.ext rfl

/-- `ℚ`-valued functions on `X`, ordered pointwise, as a thin category. -/
def OrdFun (X : Type) : Type := X → ℚ

instance (X : Type) : Preorder (OrdFun X) := inferInstanceAs (Preorder (X → ℚ))

/-- `⊗ = +` pointwise on `OrdFun X`, unit `0`; every diagram commutes (thin). -/
instance (X : Type) : MonoidalCategory (OrdFun X) where
  tensorObj φ ψ := fun x ↦ (φ x + ψ x : ℚ)
  whiskerLeft φ _ _ h := homOfLE fun x ↦ add_le_add_right (leOfHom h x) (φ x)
  whiskerRight h ψ := homOfLE fun x ↦ add_le_add_left (leOfHom h x) (ψ x)
  tensorUnit := fun _ ↦ (0 : ℚ)
  associator φ ψ χ := eqToIso (funext fun x ↦ add_assoc (φ x) (ψ x) (χ x))
  leftUnitor φ := eqToIso (funext fun x ↦ zero_add (φ x))
  rightUnitor φ := eqToIso (funext fun x ↦ add_zero (φ x))
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- `f^*` in the order model, `φ ↦ φ ∘ f` (monotone). -/
def ordPull {X Y : Type} (f : X ⟶ Y) : OrdFun Y ⥤ OrdFun X :=
  Monotone.functor (f := fun (φ : OrdFun Y) (x : X) ↦ φ (f x)) fun _ _ h x ↦ h (f x)

/-- `f^*` preserves `+` and `0` on the nose. -/
instance {X Y : Type} (f : X ⟶ Y) : (ordPull f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ rfl
      μIso_hom_natural_right := fun _ _ ↦ rfl
      associativity := fun _ _ _ ↦ rfl
      left_unitality := fun _ ↦ rfl
      right_unitality := fun _ ↦ rfl }

open Classical in
/-- `f_! φ (y) = φ (x)` if `x` is the unique preimage of `y`, and `0` otherwise. -/
def pushVal {X Y : Type} (f : X → Y) (φ : X → ℚ) (y : Y) : ℚ :=
  if h : ∃! x, f x = y then φ h.exists.choose else 0

/-- `pushVal f` is monotone. -/
theorem pushVal_mono {X Y : Type} (f : X → Y) {φ ψ : X → ℚ} (h : φ ≤ ψ) :
    pushVal f φ ≤ pushVal f ψ := fun y ↦ by
  unfold pushVal
  split_ifs
  · exact h _
  · exact le_rfl

/-- `pushVal id = id`. -/
theorem pushVal_id {X : Type} (φ : X → ℚ) : pushVal id φ = φ := funext fun y ↦ by
  have h : ∃! x, id x = y := ⟨y, rfl, fun _ h ↦ h⟩
  unfold pushVal
  rw [dif_pos h]
  exact congrArg φ h.exists.choose_spec

/-- `f_!` in the order model. -/
def ordPush {X Y : Type} (f : X ⟶ Y) : OrdFun X ⥤ OrdFun Y :=
  Monotone.functor (f := pushVal f) fun _ _ h ↦ pushVal_mono f h

/-- The trivial shift `[n] = 𝟭` on `OrdFun X`. -/
def ordShift (X : Type) : ShiftMkCore (OrdFun X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := rfl
  zero_add_hom_app _ _ := rfl
  add_zero_hom_app _ _ := rfl

/-- The order model on `Type`, `D(X) = (X → ℚ, ≤)` and `f^*` precomposition. -/
def ordModel : ShriekSheafFormalism.{0} Type where
  D X := OrdFun X
  hasShift X := hasShiftMk _ _ (ordShift X)
  pull f := ordPull f
  pushShriek f := ordPush f
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  pushShriekId _ := NatIso.ofComponents (fun φ ↦ eqToIso (pushVal_id φ)) fun _ ↦ rfl

end Models

section DerivedCategory

/-- `D(⋃ Y_i)` for `Y_i = Fin (i+1)`: every object is a single function on `ℕ = ⋃ Y_i`.
Catalogue: rt-def-derived-category-d-stack. -/
theorem invLimit_finTower_global (K : valModel.InvLimit finTower) :
    ∃ φ : ℕ → ℚ, ∀ i (x : Fin (i + 1)), (K.obj i).as x = φ x := by
  have step : ∀ i (x : Fin (i + 1)), (K.obj (i + 1)).as (Fin.castSucc x) = (K.obj i).as x :=
    fun i x ↦ congrFun (Discrete.eq_of_hom (K.iso i).hom) x
  refine ⟨fun m ↦ (K.obj m).as (Fin.last m), fun i ↦ ?_⟩
  induction i with
  | zero =>
    intro x
    obtain ⟨m, hm⟩ := x
    obtain rfl : m = 0 := by omega
    rfl
  | succ i ih =>
    intro x
    obtain ⟨m, hm⟩ := x
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact (step i ⟨m, h⟩).trans (ih ⟨m, h⟩)
    · rfl

/-- Every function on `ℕ = ⋃ Fin (i+1)`, with nonzero values anywhere, is an object of `D(⋃ Y_i)`.
Catalogue: rt-def-derived-category-d-stack. -/
theorem invLimit_finTower_of_global (φ : ℕ → ℚ) :
    ∃ K : valModel.InvLimit finTower, ∀ i (x : Fin (i + 1)), (K.obj i).as x = φ x :=
  ⟨⟨fun i ↦ ⟨fun (x : Fin (i + 1)) ↦ φ x⟩, fun _ ↦ Iso.refl _⟩, fun _ _ ↦ rfl⟩

/-- The finite-type case: over the constant tower `Y_i = X` (every `j_i = 𝟙`), an object of
`D(⋃ Y_i)` has `K_i = K_0` at every level, i.e. it is one object of `D(X)`.
Catalogue: rt-def-derived-category-d-stack. -/
theorem invLimit_const_obj (X : Type) (K : valModel.InvLimit ((Functor.const ℕ).obj X)) (i : ℕ) :
    (K.obj i).as = (K.obj 0).as := by
  induction i with
  | zero => rfl
  | succ i ih => exact (Discrete.eq_of_hom (K.iso i).hom).trans ih

end DerivedCategory

section Equivariant

/-- For `Perm Bool` acting on `Bool`, a `Σ`-equivariant function is constant.
Catalogue: rt-def-equivariant-derived-category-3. -/
theorem equivariant_permAct_const (K : valModel.EquivariantObject permAct) :
    K.obj.as true = K.obj.as false :=
  congrFun (Discrete.eq_of_hom (K.iso (Equiv.swap true false)).hom) false

/-- For `ℤ/3` acting trivially on a point, `φ_g` is an action: `φ_1³ = id`.
Catalogue: rt-def-equivariant-derived-category-3. -/
theorem equivariant_trivial_cube (K : setModel.EquivariantObject
    (1 : Multiplicative (ZMod 3) →* Aut (PUnit : Type))) :
    (K.iso (.ofAdd 1)).hom ≫ (K.iso (.ofAdd 1)).hom ≫ (K.iso (.ofAdd 1)).hom = 𝟙 K.obj := by
  have hm : ∀ g h, (K.iso (g * h)).hom = (K.iso g).hom ≫ (K.iso h).hom := fun g h ↦ by
    rw [K.iso_mul]
    show 𝟙 _ ≫ 𝟙 _ ≫ (K.iso g).hom ≫ (K.iso h).hom = _
    simp only [MonoidHom.one_apply, Category.id_comp]
  have h1 : (K.iso 1).hom = 𝟙 K.obj := by
    rw [K.iso_one]
    show 𝟙 K.obj ≫ 𝟙 K.obj = 𝟙 K.obj
    simp only [Category.comp_id]
  have h1' : ∀ x : Multiplicative (ZMod 3), x = 1 → (K.iso x).hom = 𝟙 K.obj := by
    rintro x rfl
    exact h1
  suffices H : ∀ g : Multiplicative (ZMod 3), g * g * g = 1 →
      (K.iso g).hom ≫ (K.iso g).hom ≫ (K.iso g).hom = 𝟙 K.obj from H _ (by decide)
  intro g hg
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (K.iso g).hom) (hm g g).symm).trans ((hm (g * g) g).symm.trans (h1' _ hg)))

end Equivariant

section Quotient

/-- With `D_degen = 0`, `degenerateW` is exactly the isomorphisms of `D^Σ(Y)`: an equivariant
morphism has zero cone iff it is invertible.
Catalogue: rt-def-equivariant-quotient-category-d. -/
theorem degenerateW_isZero_iff {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {G : Type*} [Group G] {Y : C} {ρ : G →* Aut Y}
    [Preadditive (F.D Y)] [HasZeroObject (F.D Y)] [∀ n : ℤ, (shiftFunctor (F.D Y) n).Additive]
    [Pretriangulated (F.D Y)] {K L : F.EquivariantObject ρ} (f : K ⟶ L) :
    EquivariantObject.degenerateW ρ (fun Z ↦ IsZero Z) f ↔ IsIso f := by
  constructor
  · rintro ⟨Z, g, h, H, hZ⟩
    have : IsIso f.hom := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ H).1 hZ
    refine ⟨⟨⟨inv f.hom, fun σ ↦ ?_⟩, ?_, ?_⟩⟩
    · rw [← cancel_mono f.hom, Category.assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, ← f.comm, ← Functor.map_comp_assoc, IsIso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    · exact EquivariantObject.Hom.ext (IsIso.hom_inv_id f.hom)
    · exact EquivariantObject.Hom.ext (IsIso.inv_hom_id f.hom)
  · intro hf
    have : IsIso f.hom := (EquivariantObject.forget F ρ).map_isIso f
    obtain ⟨Z, g, h, H⟩ := Pretriangulated.distinguished_cocone_triangle f.hom
    exact ⟨Z, g, h, H, (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ H).2 this⟩

/-- If every object is degenerate, every morphism of `D^Σ` is invertible in `D̃^Σ`.
Catalogue: rt-def-equivariant-quotient-category-d. -/
theorem quotient_top_inverts {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {G : Type*} [Group G] {Y : C} {ρ : G →* Aut Y}
    [Preadditive (F.D Y)] [HasZeroObject (F.D Y)] [∀ n : ℤ, (shiftFunctor (F.D Y) n).Additive]
    [Pretriangulated (F.D Y)] {K L : F.EquivariantObject ρ} (f : K ⟶ L) :
    IsIso ((EquivariantObject.degenerateW ρ (⊤ : ObjectProperty (F.D Y))).Q.map f) := by
  obtain ⟨Z, g, h, H⟩ := Pretriangulated.distinguished_cocone_triangle f.hom
  exact (EquivariantObject.degenerateW ρ ⊤).Q_inverts f ⟨Z, g, h, H, trivial⟩

end Quotient

section Scaling

variable {X S : Scheme.{0}} {p : X ⟶ S} {T : Over S} {L : ℕ → (family p T).Modules} {n k : ℕ}

/-- Alternating maps `Λ^i E → N` agree if they agree on all sections. -/
theorem alternatingHom_ext {Y : Scheme.{0}} {E N : Y.Modules} {i : ℕ}
    {κ κ' : E.AlternatingHom N i} (h : ∀ U v, κ.app U v = κ'.app U v) : κ = κ' := by
  cases κ
  cases κ'
  congr
  funext U
  exact AlternatingMap.ext (h U)

/-- The action law: scaling by `s * t` is scaling by `t`, then by `s`, on every `κ_i`.
Catalogue: rt-con-g-m-action-q-k-equivariant-derived-category-d-g-m. -/
theorem scale_mul_kappa (s t : Γ(family p T, ⊤)ˣ) (q : PluckerData p T L n k) (i : ℕ)
    (hi : 0 < i) (hk : i ≤ k) :
    (q.scale (s * t)).kappa i hi hk = ((q.scale t).scale s).kappa i hi hk := by
  refine alternatingHom_ext fun U v ↦ ?_
  change (family p T).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ((s * t : Γ(family p T, ⊤)ˣ) :
    Γ(family p T, ⊤)) • (q.kappa i hi hk).app U v =
    (family p T).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s : Γ(family p T, ⊤)) •
      (family p T).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (t : Γ(family p T, ⊤)) •
        (q.kappa i hi hk).app U v
  rw [Units.val_mul, map_mul, mul_smul]

/-- `t = 1` acts trivially on `Q_k`: each `κ_i` is unchanged.
Catalogue: rt-con-g-m-action-q-k-equivariant-derived-category-d-g-m. -/
theorem scale_one_kappa (q : PluckerData p T L n k) (i : ℕ) (hi : 0 < i) (hk : i ≤ k)
    (U : (family p T).Opens) (v : Fin i → Γ(q.dual, U)) :
    ((q.scale 1).kappa i hi hk).app U v = (q.kappa i hi hk).app U v := by
  change (family p T).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    ((1 : Γ(family p T, ⊤)ˣ) : Γ(family p T, ⊤)) • (q.kappa i hi hk).app U v = _
  rw [Units.val_one, map_one, one_smul]

/-- `t = -1` negates every `κ_i`, for even `i` too: the factor is `t`, not `t^i` (which is `t`
acting on `E`, isomorphic to the trivial action).
Catalogue: rt-con-g-m-action-q-k-equivariant-derived-category-d-g-m. -/
theorem scale_neg_one_kappa (q : PluckerData p T L n k) (i : ℕ) (hi : 0 < i) (hk : i ≤ k)
    (U : (family p T).Opens) (v : Fin i → Γ(q.dual, U)) :
    ((q.scale (-1)).kappa i hi hk).app U v = -(q.kappa i hi hk).app U v := by
  change (family p T).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    ((-1 : Γ(family p T, ⊤)ˣ) : Γ(family p T, ⊤)) • (q.kappa i hi hk).app U v = _
  rw [Units.val_neg, Units.val_one, map_neg, map_one, neg_one_smul]

end Scaling

section OpenSubstack

variable {X S : Scheme.{0}} (p : X ⟶ S) (ω : X.CharacterLineBundles ℤ) (n : ℕ)

/-- Over a one-point base (`T.left` has exactly one point), on `Bun_n^d` exactly one of `U_d`,
`V_d` holds.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem extOne_partition_point (d : ℤ) (M : BunVect p n) [Unique M.obj.obj.base.left]
    (hM : BunVect.ofDegree p n d M) :
    (BunVect.extOneVanishingOfDegree p ω n d M ∨ BunVect.extOneNonvanishingOfDegree p ω n d M) ∧
      ¬ (BunVect.extOneVanishingOfDegree p ω n d M ∧
        BunVect.extOneNonvanishingOfDegree p ω n d M) := by
  refine ⟨(em (BunVect.extOneVanishing p ω n M)).imp (fun hU ↦ ⟨hM, hU⟩) fun hU ↦
    ⟨hM, fun t hs ↦ hU fun t' ↦ Subsingleton.elim t t' ▸ hs⟩, fun ⟨⟨_, hU⟩, ⟨_, hV⟩⟩ ↦
    hV default (hU default)⟩

/-- The empty family (`T.left = ∅`) lies in `V`, as in every substack.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem extOneNonvanishing_of_isEmpty (M : BunVect p n) (h : IsEmpty M.obj.obj.base.left) :
    BunVect.extOneNonvanishing p ω n M :=
  fun t ↦ isEmptyElim t

/-- Over a nonempty base, `U` and `V` are disjoint.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem extOne_disjoint (M : BunVect p n) (h : Nonempty M.obj.obj.base.left) :
    ¬ (BunVect.extOneVanishing p ω n M ∧ BunVect.extOneNonvanishing p ω n M) :=
  fun ⟨hU, hV⟩ ↦ h.elim fun t ↦ hV t (hU t)

/-- `U_d ⊆ Bun_n^d` and `V_d ⊆ V`.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem extOne_pieces_le (d : ℤ) (M : BunVect p n) :
    (BunVect.extOneVanishingOfDegree p ω n d M → BunVect.ofDegree p n d M) ∧
      (BunVect.extOneNonvanishingOfDegree p ω n d M → BunVect.extOneNonvanishing p ω n M) :=
  ⟨fun h ↦ h.1, fun h ↦ h.2⟩

/-- If `Ω^{n-1}` is projective on every fibre, then `Ext¹(Ω^{n-1}, M_t) = 0`: `M ∈ U`.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem extOneVanishing_of_projective (M : BunVect p n)
    (h : ∀ t : M.obj.obj.base.left, Projective
      (relativeModules.constFamily p (relativeModules.point t) (ω.line ((n : ℤ) - 1)))) :
    BunVect.extOneVanishing p ω n M := fun t ↦ by
  let := HasExt.standard ((Over.pullback p).obj (relativeModules.point t)).left.Modules
  have := h t
  exact Abelian.Ext.subsingleton_of_projective _ _ 0

/-- The free module on the empty set is zero. -/
theorem isZero_free_empty {Y : Scheme.{0}} :
    IsZero (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{0} (Fin 0))) :=
  (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.free _).freeHomEquiv.injective
    (funext fun i ↦ i.down.elim0))

/-- A zero module has generic rank `0`. -/
theorem isGenericallyOfRank_zero_of_isZero {Y : Scheme.{0}} {Z : Y.Modules} (hZ : IsZero Z) :
    Z.IsGenericallyOfRank 0 :=
  ⟨Y, 𝟙 Y, inferInstance, by
    simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.coe_id, Set.range_id, dense_univ],
    ⟨(Scheme.Modules.restrictFunctorId.app Z).trans (hZ.iso isZero_free_empty)⟩⟩

/-- A zero module has `h⁰ = 0` over a nonzero ring. -/
theorem hasGlobalRank_zero_of_isZero {Y : Scheme.{0}} {K : CommRingCat.{0}} [Nontrivial K]
    (π : Y ⟶ Spec K) {Z : Y.Modules} (hZ : IsZero Z) : Scheme.Modules.HasGlobalRank π 0 Z := by
  have : Subsingleton Γ(Z, ⊤) := ⟨fun a b ↦ by
    have h : ∀ x : Γ(Z, ⊤), x = 0 := fun x ↦ by
      have := congrArg (fun φ : Z ⟶ Z ↦ (φ.app ⊤).hom x) ((IsZero.iff_id_eq_zero _).1 hZ)
      simpa only [Scheme.Modules.Hom.id_app, AddCommGrpCat.hom_id, AddMonoidHom.id_apply,
        Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using this
    rw [h a, h b]⟩
  let : Module K Γ(Z, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
  exact ⟨inferInstance, Module.finrank_eq_zero_of_rank_eq_zero (rank_subsingleton' _ _)⟩

/-- A bundle whose fibres are all trivial, `M_t ≅ O^n`, lies in `Bun_n^0`: degree `0`.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem ofDegree_zero_of_fibre_trivial (M : BunVect p n)
    (h : ∀ t, Nonempty ((relativeModules.fibre p t).obj M.obj.obj.fiber ≅
      (SheafOfModules.free (ULift.{0} (Fin n)) :
        ((Over.pullback p).obj (relativeModules.point t)).left.Modules))) :
    BunVect.ofDegree p n 0 M := fun t ↦ by
  obtain ⟨e⟩ := h t
  have he : Epi e.hom := @IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)
  refine ⟨_, 𝟙 _, e.hom, 0, 0, inferInstance, @IsIso.mono_of_iso _ _ _ _ e.hom (Iso.isIso_hom e),
    isGenericallyOfRank_zero_of_isZero (isZero_cokernel_of_epi _),
    isGenericallyOfRank_zero_of_isZero (isZero_cokernel_of_epi _),
    hasGlobalRank_zero_of_isZero _ (isZero_cokernel_of_epi _),
    hasGlobalRank_zero_of_isZero _ (isZero_cokernel_of_epi _), rfl⟩

/-- For line bundles (`n = 1`, `Ω^{n-1} = Ω^0 = O` via `ω.zero`), `M ∈ U` iff
`H¹(X_t, M_t) = Ext¹(O_{X_t}, M_t) = 0` on every fibre, `O_{X_t}` the pullback of `O_X`.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
theorem extOneVanishing_one_iff (M : BunVect p 1) :
    BunVect.extOneVanishing p ω 1 M ↔ ∀ t : M.obj.obj.base.left,
      letI := HasExt.standard ((Over.pullback p).obj (relativeModules.point t)).left.Modules
      Subsingleton (Abelian.Ext.{1}
        (relativeModules.constFamily p (relativeModules.point t)
          (SheafOfModules.unit X.ringCatSheaf))
        ((relativeModules.fibre p t).obj M.obj.obj.fiber) 1) := by
  refine forall_congr' fun t ↦ ?_
  let := HasExt.standard ((Over.pullback p).obj (relativeModules.point t)).left.Modules
  have e : relativeModules.constFamily p (relativeModules.point t) (ω.line (((1 : ℕ) : ℤ) - 1)) ≅
      relativeModules.constFamily p (relativeModules.point t)
        (SheafOfModules.unit X.ringCatSheaf) :=
    (Scheme.Modules.pullback _).mapIso (eqToIso (by norm_num) ≪≫ ω.zero)
  have inj : ∀ {A B : _} (f : A ≅ B), Function.Injective
      (fun β : Abelian.Ext.{1} B ((relativeModules.fibre p t).obj M.obj.obj.fiber) 1 ↦
        (Abelian.Ext.mk₀ f.hom).comp β (zero_add 1)) := fun f β β' hβ ↦ by
    have := congrArg (fun α ↦ (Abelian.Ext.mk₀ f.inv).comp α (zero_add 1)) hβ
    simpa only [Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
      using this
  exact ⟨fun _ ↦ (inj e).subsingleton, fun _ ↦ (inj e.symm).subsingleton⟩

end OpenSubstack

section Inhabitants

/-- `D(⋃ Y_i)` for `Y_i = Fin (i+1)`, `⋃ Y_i = ℕ`, in the value model: the function `n ↦ n`,
restricted to each `Fin (i+1)`, with the identity `j_i^* K_{i+1} = K_i`. -/
def natFunction : valModel.InvLimit finTower where
  obj i := ⟨fun x : Fin (i + 1) ↦ ((x : ℕ) : ℚ)⟩
  iso _ := Iso.refl _

/-- `x ↦ x + c` on `Fin (i+1)` at level `i`, in the order model (`j_i^*` is restriction,
so the transition isomorphisms are identities). -/
def natOrd (c : ℚ) : ordModel.InvLimit finTower where
  obj i := fun x : Fin (i + 1) ↦ ((x : ℕ) : ℚ) + c
  iso _ := Iso.refl _

/-- A morphism of `D(⋃ Y_i)` in the order model: `n ≤ n + 1` at every level of the tower
`Fin 1 ⊂ Fin 2 ⊂ ⋯`, i.e. `natOrd 0 ⟶ natOrd 1` (`f^*` is precomposition with `Fin.castLE`; the
commuting squares hold as `D(Y_i)` is thin; `natOrd 1 ⟶ natOrd 0` has no morphism). -/
def natShiftUp : InvLimit.Hom (natOrd 0) (natOrd 1) where
  app i := homOfLE (X := OrdFun (Fin (i + 1))) fun x ↦ by
    change ((x : ℕ) : ℚ) + 0 ≤ ((x : ℕ) : ℚ) + 1
    linarith
  comm _ := rfl

/-- There is no morphism `natOrd 1 ⟶ natOrd 0` (`1 ≰ 0` at the point `0`). -/
theorem natOrd_no_hom_down : IsEmpty (InvLimit.Hom (natOrd 1) (natOrd 0)) := ⟨fun f ↦ by
  have := leOfHom (X := OrdFun (Fin 1)) (f.app 0) 0
  change ((0 : ℕ) : ℚ) + 1 ≤ ((0 : ℕ) : ℚ) + 0 at this
  norm_num at this⟩

/-- `D^Σ(Y)` for `Σ = Perm Bool` acting on `Y = Bool`, in the pointwise set model: the sheaf
with fibre `K_x = {y // y = x}` at `x`, and `φ_σ : σ^*K ≅ K` given on the fibre
`(σ^*K)_x = K_{σ x}` by `y ↦ σ⁻¹ y`; `φ_1 = id` and `φ_{στ} = φ_τ ∘ τ^*φ_σ`. -/
def boolFibres : piModel.EquivariantObject permAct where
  obj x := (ULiftHom.objUp {y : Bool // y = x} : SetLift)
  iso σ := Pi.isoMk fun x ↦ setIso (X := {y : Bool // y = σ x}) (Y := {y : Bool // y = x})
    { toFun y := ⟨σ⁻¹ y, by rw [y.2]; exact σ.symm_apply_apply x⟩
      invFun y := ⟨σ y, by rw [y.2]⟩
      left_inv y := Subtype.ext (σ.apply_symm_apply y)
      right_inv y := Subtype.ext (σ.symm_apply_apply y) }
  iso_one := by
    ext x
    exact ULift.ext _ _ (by ext y; rfl)
  iso_mul σ τ := by
    ext x
    exact ULift.ext _ _ (by ext y; rfl)

/-- `D^Σ(Y)` for `Perm Bool` acting on `Bool`, in the pointwise set model: the constant sheaf
`L_x = Bool`, with `φ_σ : (σ^*L)_x = Bool ≅ Bool = L_x` the map `b ↦ σ⁻¹ b` on every fibre. -/
def boolConst : piModel.EquivariantObject permAct where
  obj _ := (ULiftHom.objUp Bool : SetLift)
  iso σ := Pi.isoMk fun _ ↦ setIso (X := Bool) (Y := Bool) σ⁻¹
  iso_one := by
    ext x
    exact ULift.ext _ _ (by ext y; rfl)
  iso_mul σ τ := by
    ext x
    exact ULift.ext _ _ (by ext y; rfl)

/-- A morphism of `D^Σ(Y)`: the inclusion `K_x = {y // y = x} ↪ Bool = L_x` on every fibre. It
is equivariant: on `(σ^*K)_x = {y // y = σ x}` both `φ^L_σ ∘ σ^*f` and `f ∘ φ^K_σ` send `y` to
`σ⁻¹ y = x`. -/
def boolFibresIncl : EquivariantObject.Hom boolFibres boolConst where
  hom x := setHom (Subtype.val : {y : Bool // y = x} → Bool)
  comm σ := by
    funext x
    exact ULift.ext _ _ (by ext y; rfl)

end Inhabitants

end VanishingEquivariantDerivedSanity

