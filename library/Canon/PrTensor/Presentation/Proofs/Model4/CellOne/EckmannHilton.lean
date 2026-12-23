import Canon.Lemmas.BraidedDualizability.ThreeCells.Multiplication
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The argument of Eckmann and Hilton for functors of two variables

A monoidal functor `Ψ` on a product of two monoidal categories is determined by its two axes: it is
the tensor product of their values, and its structure maps exchange the middle factors by a
commutation between the values of the axes, which satisfies both hexagons. This gives the
braidings and half-braidings of planes with one row.

## Main definitions

* `BraidedDualizability.BrTensModel.Axes`: monoidal functors compared with the two axes of `Ψ`.
* `BraidedDualizability.BrTensModel.Axes.split`: a value as the tensor product of two on the axes.
* `BraidedDualizability.BrTensModel.Axes.commutation`: values on the two axes commute.

## Main results

* `BraidedDualizability.BrTensModel.Axes.split_tensor`: the structure maps of `Ψ` exchange middle
  factors by the commutation.
-/

open CategoryTheory MonoidalCategory Category

open Functor.LaxMonoidal Functor.OplaxMonoidal

open BraidedDualizability.ThreeCells (mappedCommutation mappedCommutation_naturality
  mappedCommutation_tensor_left mappedCommutation_tensor_right)

open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

variable {U : Type u₁} [Category.{v₁} U] [MonoidalCategory U] {V : Type u₂} [Category.{v₂} V]
  [MonoidalCategory V] {W : Type u₃} [Category.{v₃} W] [MonoidalCategory W]

/-- The exchange of the middle factors by a morphism between them. -/
def tensorMiddleExchange {a b c d : W} {c' b' : W} (s : b ⊗ c ⟶ c' ⊗ b') :
    (a ⊗ b) ⊗ (c ⊗ d) ⟶ (a ⊗ c') ⊗ (b' ⊗ d) :=
  (α_ _ _ _).hom ≫ a ◁ ((α_ _ _ _).inv ≫ s ▷ d ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- The exchange of middle factors is natural. -/
theorem tensorMiddleExchange_naturality {a b c d c' b' a₁ b₁ c₁ d₁ c₁' b₁' : W}
    {s : b ⊗ c ⟶ c' ⊗ b'} {s₁ : b₁ ⊗ c₁ ⟶ c₁' ⊗ b₁'} (f : a ⟶ a₁) (g : b ⟶ b₁) (h : c ⟶ c₁)
    (e : d ⟶ d₁)
    (g' : c' ⟶ c₁') (h' : b' ⟶ b₁') (w : (g ⊗ₘ h) ≫ s₁ = s ≫ (g' ⊗ₘ h')) :
    ((f ⊗ₘ g) ⊗ₘ (h ⊗ₘ e)) ≫ tensorMiddleExchange s₁ =
      tensorMiddleExchange s ≫ ((f ⊗ₘ g') ⊗ₘ (h' ⊗ₘ e)) := by
  have w' : (g ⊗ₘ (h ⊗ₘ e)) ≫ (α_ _ _ _).inv ≫ s₁ ▷ d₁ ≫ (α_ _ _ _).hom =
      ((α_ _ _ _).inv ≫ s ▷ d ≫ (α_ _ _ _).hom) ≫ (g' ⊗ₘ (h' ⊗ₘ e)) := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, w,
      comp_id, ← id_comp e, ← tensorHom_comp_tensorHom, assoc, associator_naturality,
      tensorHom_id, id_comp]
    simp
  simp only [tensorMiddleExchange]
  rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, w', comp_id,
    ← id_comp f, ← tensorHom_comp_tensorHom, id_comp, assoc, associator_inv_naturality,
    id_tensorHom]
  simp

/-- The composite of two exchanges in the second variable is natural. -/
theorem exchangeTwice_naturality_right {A B C A' B' C' : W} {a : A ⟶ A'} {b : B ⟶ B'}
    {c : C ⟶ C'} {g₁ : A ⊗ B ⟶ B ⊗ A} {g₁' : A' ⊗ B' ⟶ B' ⊗ A'} {g₂ : A ⊗ C ⟶ C ⊗ A}
    {g₂' : A' ⊗ C' ⟶ C' ⊗ A'} (w₁ : g₁ ≫ (b ⊗ₘ a) = (a ⊗ₘ b) ≫ g₁')
    (w₂ : g₂ ≫ (c ⊗ₘ a) = (a ⊗ₘ c) ≫ g₂') :
    (a ⊗ₘ (b ⊗ₘ c)) ≫ (α_ A' B' C').inv ≫ g₁' ▷ C' ≫ (α_ B' A' C').hom ≫ B' ◁ g₂' ≫
        (α_ B' C' A').inv =
      (α_ A B C).inv ≫ g₁ ▷ C ≫ (α_ B A C).hom ≫ B ◁ g₂ ≫ (α_ B C A).inv ≫
        ((b ⊗ₘ c) ⊗ₘ a) := by
  have e₁ : ((a ⊗ₘ b) ⊗ₘ c) ≫ g₁' ▷ C' = g₁ ▷ C ≫ ((b ⊗ₘ a) ⊗ₘ c) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w₁,
      id_comp, comp_id]
  have e₂ : (b ⊗ₘ (a ⊗ₘ c)) ≫ B' ◁ g₂' = B ◁ g₂ ≫ (b ⊗ₘ (c ⊗ₘ a)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w₂,
      id_comp, comp_id]
  rw [associator_inv_naturality_assoc, reassoc_of% e₁, associator_naturality_assoc,
    reassoc_of% e₂, associator_inv_naturality]

/-- The composite of two exchanges in the first variable is natural. -/
theorem exchangeTwice_naturality_left {A B C A' B' C' : W} {a : A ⟶ A'} {b : B ⟶ B'}
    {c : C ⟶ C'} {g₁ : A ⊗ C ⟶ C ⊗ A} {g₁' : A' ⊗ C' ⟶ C' ⊗ A'} {g₂ : B ⊗ C ⟶ C ⊗ B}
    {g₂' : B' ⊗ C' ⟶ C' ⊗ B'} (w₁ : g₁ ≫ (c ⊗ₘ a) = (a ⊗ₘ c) ≫ g₁')
    (w₂ : g₂ ≫ (c ⊗ₘ b) = (b ⊗ₘ c) ≫ g₂') :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ A' B' C').hom ≫ A' ◁ g₂' ≫ (α_ A' C' B').inv ≫ g₁' ▷ B' ≫
        (α_ C' A' B').hom =
      (α_ A B C).hom ≫ A ◁ g₂ ≫ (α_ A C B).inv ≫ g₁ ▷ B ≫ (α_ C A B).hom ≫
        (c ⊗ₘ (a ⊗ₘ b)) := by
  have e₁ : ((a ⊗ₘ c) ⊗ₘ b) ≫ g₁' ▷ B' = g₁ ▷ B ≫ ((c ⊗ₘ a) ⊗ₘ b) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w₁,
      id_comp, comp_id]
  have e₂ : (a ⊗ₘ (b ⊗ₘ c)) ≫ A' ◁ g₂' = A ◁ g₂ ≫ (a ⊗ₘ (c ⊗ₘ b)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w₂,
      id_comp, comp_id]
  rw [associator_naturality_assoc, reassoc_of% e₂, associator_inv_naturality_assoc,
    reassoc_of% e₁, associator_naturality]

/-- The image under a monoidal functor of an exchange of middle factors. -/
theorem tensorMiddleExchange_mapped (F : U ⥤ W) [F.Monoidal] {p q r t r' q' : U}
    (s : q ⊗ r ⟶ r' ⊗ q') :
    tensorMiddleExchange (a := F.obj p) (d := F.obj t) (μ F q r ≫ F.map s ≫ δ F r' q') ≫
        (μ F p r' ⊗ₘ μ F q' t) ≫ μ F (p ⊗ r') (q' ⊗ t) =
      (μ F p q ⊗ₘ μ F r t) ≫ μ F (p ⊗ q) (r ⊗ t) ≫ F.map (tensorMiddleExchange s) := by
  simp only [tensorMiddleExchange, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    assoc]
  simp only [tensorHom_def, assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  conv_rhs =>
    rw [whisker_exchange_assoc (δ F p q) (μ F r t), Functor.Monoidal.whiskerRight_μ_δ_assoc,
      associator_naturality_right_assoc]
  conv_rhs => rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc (μ F p r')]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj p) (F.obj q ◁ μ F r t),
    ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, id_comp]

variable (Ψ : U × V ⥤ W) [Ψ.Monoidal] (L : U ⥤ W) [L.Monoidal] (R : V ⥤ W) [R.Monoidal]

/-- The object `(u, 𝟙)` of the first axis. -/
abbrev fstAxis (V : Type u₂) [Category.{v₂} V] [MonoidalCategory V] (u : U) : U × V := (u, 𝟙_ V)

/-- The object `(𝟙, v)` of the second axis. -/
abbrev sndAxis (U : Type u₁) [Category.{v₁} U] [MonoidalCategory U] (v : V) : U × V := (𝟙_ U, v)

/-- Monoidal functors identified, as monoidal functors, with the restrictions of a monoidal
functor of two variables to its axes. -/
structure Axes where
  /-- The comparison on the first axis. -/
  left : ∀ u, L.obj u ≅ Ψ.obj (fstAxis V u)
  /-- The comparison on the second axis. -/
  right : ∀ v, R.obj v ≅ Ψ.obj (sndAxis U v)
  /-- The first comparison is natural. -/
  left_naturality : ∀ {u u' : U} (f : u ⟶ u'),
    L.map f ≫ (left u').hom = (left u).hom ≫ Ψ.map (f ×ₘ 𝟙 (𝟙_ V))
  /-- The second comparison is natural. -/
  right_naturality : ∀ {v v' : V} (g : v ⟶ v'),
    R.map g ≫ (right v').hom = (right v).hom ≫ Ψ.map (𝟙 (𝟙_ U) ×ₘ g)
  /-- The first comparison respects tensor products. -/
  left_tensor : ∀ u u' : U, μ L u u' ≫ (left (u ⊗ u')).hom =
    ((left u).hom ⊗ₘ (left u').hom) ≫ μ Ψ (fstAxis V u) (fstAxis V u') ≫
      Ψ.map (𝟙 (u ⊗ u') ×ₘ (λ_ (𝟙_ V)).hom)
  /-- The second comparison respects tensor products. -/
  right_tensor : ∀ v v' : V, μ R v v' ≫ (right (v ⊗ v')).hom =
    ((right v).hom ⊗ₘ (right v').hom) ≫ μ Ψ (sndAxis U v) (sndAxis U v') ≫
      Ψ.map ((λ_ (𝟙_ U)).hom ×ₘ 𝟙 (v ⊗ v'))
  /-- The first comparison respects the units. -/
  left_unit : ε L ≫ (left (𝟙_ U)).hom = ε Ψ
  /-- The second comparison respects the units. -/
  right_unit : ε R ≫ (right (𝟙_ V)).hom = ε Ψ

namespace Axes

variable {Ψ L R} (X : Axes Ψ L R)

/-- A value of a functor of two variables is the tensor product of two on the axes. -/
def split (u : U) (v : V) : L.obj u ⊗ R.obj v ≅ Ψ.obj (u, v) :=
  tensorIso (X.left u) (X.right v) ≪≫ Functor.Monoidal.μIso Ψ (fstAxis V u) (sndAxis U v) ≪≫
    Ψ.mapIso (Iso.prod (ρ_ u) (λ_ v))

/-- A value as the tensor product of two on the axes, in the other order. -/
def splitFlip (u : U) (v : V) : R.obj v ⊗ L.obj u ≅ Ψ.obj (u, v) :=
  tensorIso (X.right v) (X.left u) ≪≫ Functor.Monoidal.μIso Ψ (sndAxis U v) (fstAxis V u) ≪≫
    Ψ.mapIso (Iso.prod (λ_ u) (ρ_ v))

/-- Values on the two axes commute. -/
def commutation (u : U) (v : V) : L.obj u ⊗ R.obj v ≅ R.obj v ⊗ L.obj u :=
  X.split u v ≪≫ (X.splitFlip u v).symm

theorem split_hom (u : U) (v : V) :
    (X.split u v).hom = ((X.left u).hom ⊗ₘ (X.right v).hom) ≫ μ Ψ (fstAxis V u) (sndAxis U v) ≫
      Ψ.map ((ρ_ u).hom ×ₘ (λ_ v).hom) :=
  rfl

theorem splitFlip_hom (u : U) (v : V) :
    (X.splitFlip u v).hom = ((X.right v).hom ⊗ₘ (X.left u).hom) ≫
      μ Ψ (sndAxis U v) (fstAxis V u) ≫ Ψ.map ((λ_ u).hom ×ₘ (ρ_ v).hom) :=
  rfl

@[reassoc]
theorem commutation_splitFlip (u : U) (v : V) :
    (X.commutation u v).hom ≫ (X.splitFlip u v).hom = (X.split u v).hom := by
  simp [commutation]

/-- The commutation of `(u, 𝟙)` with `(𝟙, v)`. -/
def axisCommutation (u : U) (v : V) :
    fstAxis V u ⊗ sndAxis U v ≅ sndAxis U v ⊗ fstAxis V u :=
  Iso.prod (ρ_ u ≪≫ (λ_ u).symm) (λ_ v ≪≫ (ρ_ v).symm)

/-- The commutation is the image of that of the axes. -/
@[reassoc]
theorem commutation_tensorHom (u : U) (v : V) :
    (X.commutation u v).hom ≫ ((X.right v).hom ⊗ₘ (X.left u).hom) =
      ((X.left u).hom ⊗ₘ (X.right v).hom) ≫
        (mappedCommutation Ψ (axisCommutation u v)).hom := by
  simp [commutation, split, splitFlip, mappedCommutation, axisCommutation, ← Ψ.map_comp_assoc]

/-- Splitting is natural. -/
@[reassoc]
theorem split_naturality {u u' : U} (f : u ⟶ u') {v v' : V} (g : v ⟶ v') :
    (L.map f ⊗ₘ R.map g) ≫ (X.split u' v').hom = (X.split u v).hom ≫ Ψ.map (f ×ₘ g) := by
  rw [split_hom, split_hom, tensorHom_comp_tensorHom_assoc, X.left_naturality,
    X.right_naturality, ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, assoc, assoc,
    ← Ψ.map_comp, ← Ψ.map_comp]
  congr 3
  ext <;> simp

/-- Splitting in the other order is natural. -/
@[reassoc]
theorem splitFlip_naturality {u u' : U} (f : u ⟶ u') {v v' : V} (g : v ⟶ v') :
    (R.map g ⊗ₘ L.map f) ≫ (X.splitFlip u' v').hom =
      (X.splitFlip u v).hom ≫ Ψ.map (f ×ₘ g) := by
  rw [splitFlip_hom, splitFlip_hom, tensorHom_comp_tensorHom_assoc, X.left_naturality,
    X.right_naturality, ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, assoc, assoc,
    ← Ψ.map_comp, ← Ψ.map_comp]
  congr 3
  ext <;> simp

/-- The commutation is natural. -/
@[reassoc]
theorem commutation_naturality {u u' : U} (f : u ⟶ u') {v v' : V} (g : v ⟶ v') :
    (L.map f ⊗ₘ R.map g) ≫ (X.commutation u' v').hom =
      (X.commutation u v).hom ≫ (R.map g ⊗ₘ L.map f) := by
  rw [← cancel_mono (X.splitFlip u' v').hom, assoc, assoc, commutation_splitFlip,
    split_naturality, splitFlip_naturality, commutation_splitFlip_assoc]

/-- The commutation satisfies the hexagon in the second variable. -/
theorem commutation_tensor_right (u : U) (v v' : V) :
    L.obj u ◁ μ R v v' ≫ (X.commutation u (v ⊗ v')).hom =
      (α_ _ _ _).inv ≫ (X.commutation u v).hom ▷ R.obj v' ≫ (α_ _ _ _).hom ≫
        R.obj v ◁ (X.commutation u v').hom ≫ (α_ _ _ _).inv ≫ μ R v v' ▷ L.obj u := by
  have h := mappedCommutation_tensor_right Ψ
    (p := fstAxis V u) (q := sndAxis U v) (r := sndAxis U v') (t := sndAxis U (v ⊗ v'))
    ((λ_ (𝟙_ U)).hom ×ₘ 𝟙 (v ⊗ v')) (s₁ := axisCommutation u v) (s₂ := axisCommutation u v')
    (s := axisCommutation u (v ⊗ v')) (by ext <;> (simp [axisCommutation]; try monoidal))
  rw [← cancel_mono ((X.right (v ⊗ v')).hom ⊗ₘ (X.left u).hom)]
  calc _ = ((X.left u).hom ⊗ₘ ((X.right v).hom ⊗ₘ (X.right v').hom)) ≫
        Ψ.obj (fstAxis V u) ◁ (μ Ψ (sndAxis U v) (sndAxis U v') ≫
          Ψ.map ((λ_ (𝟙_ U)).hom ×ₘ 𝟙 (v ⊗ v'))) ≫
            (mappedCommutation Ψ (axisCommutation u (v ⊗ v'))).hom := by
        rw [assoc, commutation_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          id_comp, X.right_tensor, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_id]
    _ = _ := by
        rw [h, reassoc_of% exchangeTwice_naturality_right (X.commutation_tensorHom u v)
          (X.commutation_tensorHom u v')]
        simp only [assoc, ← tensorHom_id, tensorHom_comp_tensorHom, id_comp, comp_id,
          X.right_tensor]

/-- The commutation satisfies the hexagon in the first variable. -/
theorem commutation_tensor_left (u u' : U) (v : V) :
    μ L u u' ▷ R.obj v ≫ (X.commutation (u ⊗ u') v).hom =
      (α_ _ _ _).hom ≫ L.obj u ◁ (X.commutation u' v).hom ≫ (α_ _ _ _).inv ≫
        (X.commutation u v).hom ▷ L.obj u' ≫ (α_ _ _ _).hom ≫ R.obj v ◁ μ L u u' := by
  have h := mappedCommutation_tensor_left Ψ
    (p := fstAxis V u) (q := fstAxis V u') (r := sndAxis U v) (t := fstAxis V (u ⊗ u'))
    (𝟙 (u ⊗ u') ×ₘ (λ_ (𝟙_ V)).hom) (s₁ := axisCommutation u v) (s₂ := axisCommutation u' v)
    (s := axisCommutation (u ⊗ u') v) (by ext <;> (simp [axisCommutation]; try monoidal))
  rw [← cancel_mono ((X.right v).hom ⊗ₘ (X.left (u ⊗ u')).hom)]
  calc _ = (((X.left u).hom ⊗ₘ (X.left u').hom) ⊗ₘ (X.right v).hom) ≫
        (μ Ψ (fstAxis V u) (fstAxis V u') ≫
          Ψ.map (𝟙 (u ⊗ u') ×ₘ (λ_ (𝟙_ V)).hom)) ▷ Ψ.obj (sndAxis U v) ≫
            (mappedCommutation Ψ (axisCommutation (u ⊗ u') v)).hom := by
        rw [assoc, commutation_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          id_comp, X.left_tensor, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id]
    _ = _ := by
        rw [h, reassoc_of% exchangeTwice_naturality_left (X.commutation_tensorHom u v)
          (X.commutation_tensorHom u' v)]
        simp only [assoc, ← id_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id,
          X.left_tensor]

/-- The structure maps exchange the middle factors by the commutation. -/
theorem split_tensor (u u' : U) (v v' : V) :
    ((X.split u v).hom ⊗ₘ (X.split u' v').hom) ≫ μ Ψ ((u, v) : U × V) ((u', v') : U × V) =
      tensorMiddleExchange (X.commutation u' v).inv ≫ (μ L u u' ⊗ₘ μ R v v') ≫
        (X.split (u ⊗ u') (v ⊗ v')).hom := by
  let s : sndAxis U v ⊗ fstAxis V u' ⟶ fstAxis V u' ⊗ sndAxis U v := (axisCommutation u' v).inv
  have hn := tensorMiddleExchange_naturality (X.left u).hom (X.right v).hom (X.left u').hom
    (X.right v').hom (X.left u').hom (X.right v).hom
    (s := (X.commutation u' v).inv)
    (s₁ := μ Ψ (sndAxis U v) (fstAxis V u') ≫ Ψ.map s ≫ δ Ψ (fstAxis V u') (sndAxis U v))
    (by
      rw [← cancel_epi (X.commutation u' v).hom, Iso.hom_inv_id_assoc,
        commutation_tensorHom_assoc]
      simp only [mappedCommutation, s, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, assoc,
        Functor.Monoidal.δ_μ_assoc, ← Ψ.map_comp_assoc, Iso.hom_inv_id]
      simp [-prod_id])
  have hm := tensorMiddleExchange_mapped Ψ (p := fstAxis V u) (t := sndAxis U v') s
  have hP : tensorMiddleExchange (a := fstAxis V u) (d := sndAxis U v') s ≫
      ((𝟙 (u ⊗ u') ×ₘ (λ_ (𝟙_ V)).hom) ⊗ₘ ((λ_ (𝟙_ U)).hom ×ₘ 𝟙 (v ⊗ v'))) ≫
        ((ρ_ (u ⊗ u')).hom ×ₘ (λ_ (v ⊗ v')).hom) =
      (((ρ_ u).hom ×ₘ (λ_ v).hom) ⊗ₘ ((ρ_ u').hom ×ₘ (λ_ v').hom)) := by
    ext <;> (simp [tensorMiddleExchange, s, axisCommutation]; try monoidal)
  have hl : tensorMiddleExchange (X.commutation u' v).inv ≫ (μ L u u' ⊗ₘ μ R v v') ≫
      (X.split (u ⊗ u') (v ⊗ v')).hom =
      (tensorMiddleExchange (X.commutation u' v).inv ≫
        (((X.left u).hom ⊗ₘ (X.left u').hom) ⊗ₘ ((X.right v).hom ⊗ₘ (X.right v').hom))) ≫
      (μ Ψ (fstAxis V u) (fstAxis V u') ⊗ₘ μ Ψ (sndAxis U v) (sndAxis U v')) ≫
      (Ψ.map (𝟙 (u ⊗ u') ×ₘ (λ_ (𝟙_ V)).hom) ⊗ₘ Ψ.map ((λ_ (𝟙_ U)).hom ×ₘ 𝟙 (v ⊗ v'))) ≫
      μ Ψ _ _ ≫ Ψ.map ((ρ_ (u ⊗ u')).hom ×ₘ (λ_ (v ⊗ v')).hom) := by
    rw [split_hom, assoc, tensorHom_comp_tensorHom_assoc, X.left_tensor, X.right_tensor]
    simp only [← tensorHom_comp_tensorHom, assoc]
  rw [hl, ← hn, assoc, μ_natural_assoc, reassoc_of% hm, ← Ψ.map_comp, ← Ψ.map_comp, hP,
    split_hom, split_hom]
  simp only [← tensorHom_comp_tensorHom, assoc, μ_natural]

/-- Splitting over the units is the unit. -/
theorem split_unit :
    (λ_ (𝟙_ W)).inv ≫ (ε L ⊗ₘ ε R) ≫ (X.split (𝟙_ U) (𝟙_ V)).hom = ε Ψ := by
  have hu := Functor.LaxMonoidal.left_unitality Ψ (fstAxis V (𝟙_ U))
  rw [split_hom, tensorHom_comp_tensorHom_assoc, X.left_unit, X.right_unit]
  change (λ_ (𝟙_ W)).inv ≫ (ε Ψ ⊗ₘ ε Ψ) ≫ μ Ψ (𝟙_ (U × V)) (𝟙_ (U × V)) ≫
    Ψ.map ((ρ_ (𝟙_ U)).hom ×ₘ (λ_ (𝟙_ V)).hom) = ε Ψ
  rw [tensorHom_def', assoc, ← unitors_equal]
  change _ = ε Ψ
  rw [show (Prod.mkHom (λ_ (𝟙_ U)).hom (λ_ (𝟙_ V)).hom : _ ⟶ fstAxis V (𝟙_ U)) =
      (λ_ (fstAxis V (𝟙_ U))).hom from rfl]
  exact (congrArg (fun t ↦ (λ_ (𝟙_ W)).inv ≫ 𝟙_ W ◁ ε Ψ ≫ t) hu.symm).trans (by
    simp [← Ψ.map_comp, ← prod_id])

/-- Splitting next to the unit of the first axis is the comparison of the second axis. -/
theorem split_one_left (v : V) :
    ε L ▷ R.obj v ≫ (X.split (𝟙_ U) v).hom = (λ_ (R.obj v)).hom ≫ (X.right v).hom := by
  rw [split_hom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, X.left_unit, id_comp,
    tensorHom_def'_assoc, ← unitors_equal]
  have hu := Functor.LaxMonoidal.left_unitality Ψ (sndAxis U v)
  change _ ≫ _ ≫ _ ≫ Ψ.map (λ_ (sndAxis U v)).hom = _
  exact (congrArg (fun t ↦ 𝟙_ W ◁ (X.right v).hom ≫ t) hu.symm).trans
    (leftUnitor_naturality (X.right v).hom)

/-- Splitting in the other order next to the unit of the first axis. -/
theorem splitFlip_one_left (v : V) :
    R.obj v ◁ ε L ≫ (X.splitFlip (𝟙_ U) v).hom = (ρ_ (R.obj v)).hom ≫ (X.right v).hom := by
  rw [splitFlip_hom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, X.left_unit, id_comp,
    tensorHom_def_assoc, unitors_equal]
  have hu := Functor.LaxMonoidal.right_unitality Ψ (sndAxis U v)
  change _ ≫ _ ≫ _ ≫ Ψ.map (ρ_ (sndAxis U v)).hom = _
  exact (congrArg (fun t ↦ (X.right v).hom ▷ 𝟙_ W ≫ t) hu.symm).trans
    (rightUnitor_naturality (X.right v).hom)

/-- Splitting next to the unit of the second axis is the comparison of the first axis. -/
theorem split_one_right (u : U) :
    L.obj u ◁ ε R ≫ (X.split u (𝟙_ V)).hom = (ρ_ (L.obj u)).hom ≫ (X.left u).hom := by
  rw [split_hom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, X.right_unit, id_comp,
    tensorHom_def_assoc, unitors_equal]
  have hu := Functor.LaxMonoidal.right_unitality Ψ (fstAxis V u)
  change _ ≫ _ ≫ _ ≫ Ψ.map (ρ_ (fstAxis V u)).hom = _
  exact (congrArg (fun t ↦ (X.left u).hom ▷ 𝟙_ W ≫ t) hu.symm).trans
    (rightUnitor_naturality (X.left u).hom)

/-- The unit of the first axis commutes with everything by the unitors. -/
theorem commutation_one_left (v : V) :
    ε L ▷ R.obj v ≫ (X.commutation (𝟙_ U) v).hom =
      (λ_ (R.obj v)).hom ≫ (ρ_ (R.obj v)).inv ≫ R.obj v ◁ ε L := by
  rw [← cancel_mono (X.splitFlip (𝟙_ U) v).hom, assoc, assoc, assoc, commutation_splitFlip,
    split_one_left, splitFlip_one_left, Iso.inv_hom_id_assoc]

end Axes

end

end BraidedDualizability.BrTensModel
