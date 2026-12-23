/-
Tests for central structures on monoidal functors.
-/
import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Canon.Lemmas.Links2.CentralStructure.Pointed
import Canon.Lemmas.Links2.CentralStructure.Unit
import Canon.Published2.CentralStructure
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for central structures

* Link with the library's `CategoryTheory.CentralFunctor`, the braided functors to the Drinfeld
  centre: a central structure on `F` is a central functor with underlying functor `F`.
* On the identity functor of a braided category the only central structure is the braiding.
* For groups, as monoidal categories with only identity morphisms, a homomorphism has a central
  structure exactly when its values are in the centre.
* For the pointed categories of bicharacters the central structures are the pairings that extend the
  bicharacter of the source.
-/

noncomputable section

namespace Published2.CentralStructureSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : B ⥤ D} [F.Monoidal]

/-- The functor to the centre that is given by a central structure. -/
def toCentre (τ : CentralStructure F) : B ⥤ Center D where
  obj x := ⟨F.obj x,
    { β := fun y => (τ.iso y x).symm
      monoidal := fun y y' => by
        rw [← cancel_epi (τ.iso (y ⊗ y') x).hom, Iso.symm_hom, Iso.hom_inv_id, τ.iso_tensor]
        simp
      naturality := fun {y y'} g => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, τ.whiskerRight_iso_hom,
          Iso.inv_hom_id_assoc] }⟩
  map {x x'} f := ⟨F.map f, fun y => by
    change F.map f ▷ y ≫ (τ.iso y x').inv = (τ.iso y x).inv ≫ y ◁ F.map f
    rw [Iso.comp_inv_eq, Category.assoc, τ.whiskerLeft_iso_hom, Iso.inv_hom_id_assoc]⟩

/-- It is monoidal. -/
def toCentreMonoidal (τ : CentralStructure F) : (toCentre τ).CoreMonoidal where
  εIso :=
    let f : 𝟙_ (Center D) ⟶ (toCentre τ).obj (𝟙_ B) := ⟨ε F, fun y => by
      change ε F ▷ y ≫ (τ.iso y (𝟙_ B)).inv = ((λ_ y).hom ≫ (ρ_ y).inv) ≫ y ◁ ε F
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, τ.iso_unit]
      simp⟩
    have : IsIso f.f := inferInstanceAs (IsIso (ε F))
    Center.isoMk f
  μIso x x' :=
    let f : (toCentre τ).obj x ⊗ (toCentre τ).obj x' ⟶ (toCentre τ).obj (x ⊗ x') :=
      ⟨μ F x x', fun y => by
        change μ F x x' ▷ y ≫ (τ.iso y (x ⊗ x')).inv =
          ((α_ _ _ _).hom ≫ F.obj x ◁ (τ.iso y x').inv ≫ (α_ _ _ _).inv ≫
            (τ.iso y x).inv ▷ F.obj x' ≫ (α_ _ _ _).hom) ≫ y ◁ μ F x x'
        rw [Iso.comp_inv_eq, Category.assoc, τ.tensor_iso]
        simp⟩
    have : IsIso f.f := inferInstanceAs (IsIso (μ F x x'))
    Center.isoMk f
  μIso_hom_natural_left f x := Center.ext _ _ (μ_natural_left F f x)
  μIso_hom_natural_right x f := Center.ext _ _ (μ_natural_right F x f)
  associativity x y z := Center.ext _ _ (associativity F x y z)
  left_unitality x := Center.ext _ _ (left_unitality F x)
  right_unitality x := Center.ext _ _ (right_unitality F x)

/-- It is a central functor. -/
def toCentralFunctor (τ : CentralStructure F) : CentralFunctor B D where
  toFunctor := toCentre τ
  braided :=
    letI := (toCentreMonoidal τ).toMonoidal
    letI : BraidedCategory (Center D) := reverseBraiding (Center D)
    { braided := fun x x' => Center.ext _ _ (by
        change μ F x x' ≫ F.map (β_ x x').hom = inv (τ.iso (F.obj x) x').inv ≫ μ F x' x
        rw [IsIso.Iso.inv_inv, τ.iso_obj]) }

section Centre

variable {Z Z' W : Center D}

private theorem inv_monoidal (Z : Center D) (y y' : D) :
    (Z.2.β (y ⊗ y')).inv = (α_ y y' Z.1).hom ≫ y ◁ (Z.2.β y').inv ≫
      (α_ y Z.1 y').inv ≫ (Z.2.β y).inv ▷ y' ≫ (α_ Z.1 y y').hom := by
  rw [← cancel_epi (Z.2.β (y ⊗ y')).hom, Iso.hom_inv_id, HalfBraiding.monoidal]
  simp

private theorem inv_naturality (f : Z ⟶ Z') {y y' : D} (g : y ⟶ y') :
    (g ⊗ₘ f.f) ≫ (Z'.2.β y').inv = (Z.2.β y).inv ≫ (f.f ⊗ₘ g) := by
  have h₁ := Z.2.naturality g
  have h₂ := f.comm y'
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, tensorHom_def g, tensorHom_def' f.f,
    ← Category.assoc, ← h₁, Category.assoc, Category.assoc, h₂]

private theorem inv_tensor {y z z' w : D} (b : z ⊗ y ≅ y ⊗ z) (b' : z' ⊗ y ≅ y ⊗ z')
    (c : w ⊗ y ≅ y ⊗ w) (m : z ⊗ z' ⟶ w)
    (h : m ▷ y ≫ c.hom = ((α_ z z' y).hom ≫ z ◁ b'.hom ≫ (α_ z y z').inv ≫ b.hom ▷ z' ≫
      (α_ y z z').hom) ≫ y ◁ m) :
    y ◁ m ≫ c.inv = (α_ y z z').inv ≫ b.inv ▷ z' ≫ (α_ z y z').hom ≫ z ◁ b'.inv ≫
      (α_ z z' y).inv ≫ m ▷ y := by
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [h]
  simp

end Centre

/-- A central functor is a central structure on its underlying functor. -/
def ofCentralFunctor (T : CentralFunctor B D) :
    letI := T.braided.toMonoidal
    CentralStructure (T.toFunctor ⋙ Center.forget D) :=
  letI := T.braided.toMonoidal
  { iso := fun y x => ((T.toFunctor.obj x).2.β y).symm
    iso_naturality := fun g _ _ f => inv_naturality (T.toFunctor.map f) g
    iso_tensor := fun y y' x => inv_monoidal (T.toFunctor.obj x) y y'
    tensor_iso := fun y x x' => by
      have h := inv_tensor ((T.toFunctor.obj x).2.β y) ((T.toFunctor.obj x').2.β y)
        ((T.toFunctor.obj (x ⊗ x')).2.β y) (μ T.toFunctor x x').f ((μ T.toFunctor x x').comm y)
      have e : μ (T.toFunctor ⋙ Center.forget D) x x' = (μ T.toFunctor x x').f := by
        rw [comp_μ]
        exact Category.id_comp (μ T.toFunctor x x').f
      rw [e]
      exact h
    iso_obj := fun x x' => by
      have e (x x' : B) : μ (T.toFunctor ⋙ Center.forget D) x x' = (μ T.toFunctor x x').f := by
        rw [comp_μ]
        exact Category.id_comp (μ T.toFunctor x x').f
      rw [e, e]
      let _ : BraidedCategory (Center D) := reverseBraiding (Center D)
      let _ : T.toFunctor.Braided := T.braided
      have h := congrArg Center.Hom.f (Functor.Braided.braided (F := T.toFunctor) x x')
      rw [Center.comp_f, Center.comp_f] at h
      refine Eq.trans ?_ h.symm
      congr 1
      exact (IsIso.Iso.inv_hom ((T.toFunctor.obj x').2.β (T.toFunctor.obj x).1)).symm }

/-- The half-braidings of a central structure are the inverses of those of the objects of the
centre. -/
theorem toCentralFunctor_obj (τ : CentralStructure F) (x : B) (y : D) :
    ((toCentralFunctor τ).toFunctor.obj x).1 = F.obj x ∧
      ((toCentralFunctor τ).toFunctor.obj x).2.β y = (τ.iso y x).symm :=
  ⟨rfl, rfl⟩

/-- Central structures on monoidal functors are the same as central functors. -/
theorem toCentralFunctor_ofCentralFunctor (T : CentralFunctor B D) :
    letI := T.braided.toMonoidal
    (toCentralFunctor (ofCentralFunctor T)).toFunctor = T.toFunctor :=
  rfl

/-- On the identity functor of a braided category the only central structure is the braiding. -/
theorem iso_id (τ : CentralStructure (𝟭 B)) (x x' : B) : τ.iso x x' = β_ x x' := by
  refine Iso.ext ?_
  have h := τ.iso_obj x x'
  simpa using h

end General

/-- **Example and non-example.** Groups as monoidal categories with only identity morphisms: a
homomorphism from an abelian group has a central structure exactly when its values are in the
centre. -/
theorem nonempty_discrete_iff {A H : Type u₁} [CommGroup A] [Group H] (f : A →* H) :
    Nonempty (CentralStructure (Discrete.monoidalFunctor f)) ↔ ∀ a, f a ∈ Subgroup.center H := by
  constructor
  · rintro ⟨τ⟩ a
    exact Subgroup.mem_center_iff.2 fun y => Discrete.eq_of_hom (τ.iso ⟨y⟩ ⟨a⟩).hom
  · intro h
    exact ⟨{ iso := fun y a => Discrete.eqToIso (Subgroup.mem_center_iff.1 (h a.as) y.as)
             iso_naturality := fun _ _ _ _ => Subsingleton.elim _ _
             iso_tensor := fun _ _ _ => Subsingleton.elim _ _
             tensor_iso := fun _ _ _ => Subsingleton.elim _ _
             iso_obj := fun _ _ => Subsingleton.elim _ _ }⟩

section Pointed

open TensorCat Pointed

/-- Between the pointed categories of two bicharacters `a` and `b` the central structures on the
functor given by a homomorphism `f` are the pairings that extend `a`, whatever `b` is. -/
theorem exists_scalar_iff : ∀ {A G R : Type} [AddCommGroup A] [AddCommGroup G] [CommRing R]
    (a : Bicharacter A R) (b : Bicharacter G R) (f : A →+ G) (s : G → A → Rˣ),
    (∃ τ : CentralStructure (mapFunctor a b f), ∀ y x, scalar (τ.iso y x).hom = s y.deg x.deg) ↔
      (∀ y y' x, s (y + y') x = s y x * s y' x) ∧ (∀ y x x', s y (x + x') = s y x * s y x') ∧
        ∀ x' x, s (f x') x = a.toFun x' x := by
  intro A G R _ _ _ a b f s
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun y y' x => Units.ext ?_, fun y x x' => Units.ext ?_, fun x' x => Units.ext ?_⟩
    · have h := congrArg scalar (τ.iso_tensor ⟨y⟩ ⟨y'⟩ ⟨x⟩)
      simp only [hτ, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_hom,
        scalar_associator_inv, deg_tensorObj] at h
      rw [h, Units.val_mul]
      ring
    · have h := congrArg scalar (τ.tensor_iso ⟨y⟩ ⟨x⟩ ⟨x'⟩)
      simp only [hτ, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_hom,
        scalar_associator_inv, deg_tensorObj, scalar_μ] at h
      rw [Units.val_mul]
      linear_combination h
    · have h := congrArg scalar (τ.iso_obj ⟨x'⟩ ⟨x⟩)
      simp only [hτ, scalar_comp, scalar_μ, scalar_mapFunctor_map, scalar_braiding_hom,
        deg_mapFunctor_obj] at h
      linear_combination h
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨{ iso := fun y x => isoOfUnit (s y.deg x.deg) (add_comm _ _)
              iso_naturality := fun {y y'} g {x x'} φ => hom_ext ?_
              iso_tensor := fun y y' x => hom_ext ?_
              tensor_iso := fun y x x' => hom_ext ?_
              iso_obj := fun x x' => hom_ext ?_ }, fun _ _ => rfl⟩
    · change scalar g * scalar φ * (s y'.deg x'.deg : R) =
        (s y.deg x.deg : R) * (scalar φ * scalar g)
      by_cases hy : y.deg = y'.deg
      · by_cases hx : x.deg = x'.deg
        · rw [hy, hx]
          ring
        · simp [scalar_eq_zero φ hx]
      · simp [scalar_eq_zero g hy]
    · change ((s (y.deg + y'.deg) x.deg : Rˣ) : R) = 1 * (s y'.deg x.deg *
        (scalar (α_ y ((mapFunctor a b f).obj x) y').inv * (s y.deg x.deg * 1)))
      rw [h₁, scalar_associator_inv, Units.val_mul]
      ring
    · change 1 * ((s y.deg (x.deg + x'.deg) : Rˣ) : R) =
        scalar (α_ y _ _).inv *
          (s y.deg x.deg * (1 * (s y.deg x'.deg * (scalar (α_ _ _ y).inv * 1))))
      rw [h₂, scalar_associator_inv, scalar_associator_inv, Units.val_mul]
      ring
    · change ((s (f x.deg) x'.deg : Rˣ) : R) * 1 = 1 * (a.toFun x.deg x'.deg : R)
      rw [h₃]
      ring

end Pointed

end Published2.CentralStructureSanity

end
