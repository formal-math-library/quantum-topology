/-
Tests for tensor equivalences twisted by a 3-cocycle.
-/
import Canon.TensorCat.TwistedTensorEquivalence
import Canon.TensorCat.CocycleTwist
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.TwistedHexagon
import Canon.Lemmas.TensorCat.TensoratorHexagon

/-!
# Tests for twisted tensor equivalences

* The identity of `C`, read as a functor `toTwist` from `C` to its twist by `ω`, with identity
  isomorphisms, is a tensor equivalence twisted by `ω` (`toTwist_isTwistedTensorEquivalence`).
* A tensor equivalence is a tensor equivalence twisted by the trivial cocycle (`of_monoidal`),
  and a twisted tensor equivalence followed by a tensor equivalence is twisted by the same
  cocycle (`comp_monoidal`); so a category that is tensor equivalent to the twist of `C` by `ω`
  receives an `ω`-twisted tensor equivalence from `C` (`exists_of_isTensorEquivalent_twist`).
* The isomorphisms are natural in each object (`natural_left`, `natural_right`), and the
  values of the cocycle are determined by the functor and its isomorphisms on homogeneous
  objects with non-zero tensor product (`cocycle_apply_eq`).
* On all objects, homogeneous or not, a twisted tensor equivalence satisfies the associativity
  law of a tensor functor from the twist of `C` by `ω` (`associativity_twistAssociator`).
* Graded vector spaces: the functor `VecG.relabel ω'` from `Vec_G^ω` to `Vec_G^ω'` with the
  scalars `ψ g h` as isomorphisms is twisted by `χ` exactly when `χ` is a 3-cocycle and
  `ω' = χ ω dψ` (`relabel_iff`). So the functor from `Vec_G` to `Vec_G^ω` is twisted by `ω`
  (`relabel_isTwistedTensorEquivalence`) and, when `ω` has a value other than `1`, not by the
  trivial cocycle (`not_relabel_one`); a function that is not a 3-cocycle twists nothing, even
  if it has the value `1` at all degrees that occur (`not_of_not_cocycle`).
-/

namespace TensorCat

namespace Grading

namespace IsTwistedTensorEquivalence

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w' w v u v₂ u₂

section Twist

variable {k : Type w'} [Field k] {A : Type w} [Group A] [DecidableEq A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading A C) (ω : A → A → A → kˣ) (hω : IsMulCocycle₃B ω)

/-- The identity of `C`, read as a functor from `C` to its twist by `ω`. -/
noncomputable def toTwist : C ⥤ (γ.Twist ω hω).1 where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity isomorphism between the tensor product in the twist and the tensor product
in `C`, which are the same object. -/
noncomputable def toTwistIso (X Y : C) :
    (toTwist γ ω hω).obj X ⊗ (toTwist γ ω hω).obj Y ≅ (toTwist γ ω hω).obj (X ⊗ Y) :=
  Iso.refl ((toTwist γ ω hω).obj (X ⊗ Y))

/-- The identity of `C`, with identity isomorphisms, is a tensor equivalence twisted by `ω`
from `C` to the twist of `C` by `ω`. -/
theorem toTwist_isTwistedTensorEquivalence :
    γ.IsTwistedTensorEquivalence ω (toTwist γ ω hω) (toTwistIso γ ω hω) where
  cocycle := hω
  isEquivalence :=
    { faithful := ⟨fun h => h⟩
      full := ⟨fun f => ⟨f, rfl⟩⟩
      essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩ }
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩
  natural f g := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity {a b c X Y Z} hX hY hZ := by
    have h : (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
        X Y Z).hom = (ω a b c : k) • (α_ X Y Z).hom :=
      Twist.associator_hom_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ)
        (sum_degrees_proj γ) ω (by rw [proj_of_mem γ hX, if_pos rfl])
        (by rw [proj_of_mem γ hY, if_pos rfl]) (by rw [proj_of_mem γ hZ, if_pos rfl])
    change (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
        X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z)) =
      (ω a b c : k) • (𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom)
    rw [h, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
      Category.comp_id, Category.id_comp, Category.id_comp]

end Twist

section General

variable {k : Type w'} [Field k] {A : Type w} [Group A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A `k`-linear monoidal functor that is an equivalence, with its tensor isomorphisms, is a
tensor equivalence twisted by the trivial cocycle, for every grading of the source. -/
theorem of_monoidal (γ : Grading A C) (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive]
    [F.Linear k] :
    γ.IsTwistedTensorEquivalence (fun _ _ _ => (1 : kˣ)) F
      (fun X Y => Functor.Monoidal.μIso F X Y) where
  cocycle := fun _ _ _ _ => by simp
  isEquivalence := inferInstance
  additive := inferInstance
  linear := inferInstance
  natural f g := Functor.LaxMonoidal.μ_natural F f g
  associativity _ _ _ := by
    rw [Units.val_one, one_smul]
    exact (Functor.LaxMonoidal.associativity F _ _ _).symm

variable {γ : Grading A C} {ω ω' : A → A → A → kˣ} {F : C ⥤ D}
  {J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)}

/-- The isomorphisms of a twisted tensor equivalence are natural in the first object. -/
theorem natural_left (h : γ.IsTwistedTensorEquivalence ω F J) {X X' : C} (f : X ⟶ X')
    (Y : C) : F.map f ▷ F.obj Y ≫ (J X' Y).hom = (J X Y).hom ≫ F.map (f ▷ Y) := by
  have h1 := h.natural f (𝟙 Y)
  rwa [F.map_id, tensorHom_id, tensorHom_id] at h1

/-- The isomorphisms of a twisted tensor equivalence are natural in the second object. -/
theorem natural_right (h : γ.IsTwistedTensorEquivalence ω F J) (X : C) {Y Y' : C}
    (g : Y ⟶ Y') : F.obj X ◁ F.map g ≫ (J X Y').hom = (J X Y).hom ≫ F.map (X ◁ g) := by
  have h1 := h.natural (𝟙 X) g
  rwa [F.map_id, id_tensorHom, id_tensorHom] at h1

/-- The values of the cocycle are determined by the functor and its isomorphisms: two
cocycles that twist the same data agree at the degrees of homogeneous objects whose tensor
product is not a zero object. -/
theorem cocycle_apply_eq (h : γ.IsTwistedTensorEquivalence ω F J)
    (h' : γ.IsTwistedTensorEquivalence ω' F J) {a b c : A} {X Y Z : C} (hX : γ.component a X)
    (hY : γ.component b Y) (hZ : γ.component c Z) (hne : ¬ IsZero (X ⊗ (Y ⊗ Z))) :
    ω a b c = ω' a b c := by
  have := h.isEquivalence
  have := h.additive
  have e := (h.associativity hX hY hZ).symm.trans (h'.associativity hX hY hZ)
  by_contra hω
  have h2 : ((ω a b c : k) - (ω' a b c : k)) •
      ((J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact e
  have h3 : (ω a b c : k) - (ω' a b c : k) ≠ 0 := fun h0 => hω (Units.ext (sub_eq_zero.mp h0))
  have h4 : (J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom = 0 := by
    have := congrArg (fun f => ((ω a b c : k) - (ω' a b c : k))⁻¹ • f) h2
    simpa only [smul_smul, inv_mul_cancel₀ h3, one_smul, smul_zero] using this
  have h5 : 𝟙 (F.obj (X ⊗ (Y ⊗ Z))) = 0 := by
    have h6 := (whiskerRightIso (J X Y) (F.obj Z) ≪≫ J (X ⊗ Y) Z ≪≫
      F.mapIso (α_ X Y Z)).inv_hom_id
    simp only [Iso.trans_hom, whiskerRightIso_hom, Functor.mapIso_hom] at h6
    rw [← h6, h4, comp_zero]
  refine hne ((IsZero.iff_id_eq_zero _).2 (F.map_injective ?_))
  rw [F.map_id, h5, F.map_zero]

end General

section Composition

variable {k : Type w'} [Field k] {A : Type w} [Group A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {γ : Grading A C} {ω : A → A → A → kˣ} {F : C ⥤ D}
  {J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)}

/-- A tensor equivalence twisted by `ω`, followed by a `k`-linear monoidal equivalence, is a
tensor equivalence twisted by `ω`; its isomorphisms are the composites of those of the two
functors. -/
theorem comp_monoidal (h : γ.IsTwistedTensorEquivalence ω F J) (G : D ⥤ E) [G.Monoidal]
    [G.IsEquivalence] [G.Additive] [G.Linear k] :
    γ.IsTwistedTensorEquivalence ω (F ⋙ G)
      (fun X Y => Functor.Monoidal.μIso G (F.obj X) (F.obj Y) ≪≫ G.mapIso (J X Y)) where
  cocycle := h.cocycle
  isEquivalence := haveI := h.isEquivalence; inferInstance
  additive := haveI := h.additive; inferInstance
  linear := haveI := h.additive; haveI := h.linear; inferInstance
  natural f g := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Category.assoc]
    rw [← Category.assoc, Functor.LaxMonoidal.μ_natural, Category.assoc, ← G.map_comp,
      h.natural, G.map_comp]
  associativity {a b c X Y Z} hX hY hZ := by
    have := h.additive
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Category.assoc, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.LaxMonoidal.associativity_assoc,
      ← G.map_comp, ← G.map_comp, h.associativity hX hY hZ, G.map_smul, G.map_comp,
      G.map_comp, Functor.LaxMonoidal.μ_natural_left_assoc]
    simp only [Linear.comp_smul]

end Composition

section Transport

variable {k : Type w'} [Field k] {A : Type w} [Group A] [DecidableEq A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A category that is tensor equivalent to the twist of `C` by `ω` receives a tensor
equivalence twisted by `ω` from `C`. -/
theorem exists_of_isTensorEquivalent_twist (γ : Grading A C) (ω : A → A → A → kˣ)
    (hω : IsMulCocycle₃B ω) (h : IsTensorEquivalent k (γ.Twist ω hω).1 D) :
    ∃ (F : C ⥤ D) (J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)),
      γ.IsTwistedTensorEquivalence ω F J := by
  obtain ⟨G, hG, ⟨hadd, hlin, -, -, -⟩, heq⟩ := h
  exact ⟨toTwist γ ω hω ⋙ G, _, (toTwist_isTwistedTensorEquivalence γ ω hω).comp_monoidal G⟩

end Transport

section AllObjects

variable {k : Type w'} [Field k] {A : Type w} [Group A] [DecidableEq A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D]
  {γ : Grading A C} {ω : A → A → A → kˣ} {F : C ⥤ D}
  {J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)}

/-- On all objects, homogeneous or not, a tensor equivalence twisted by `ω` satisfies the
associativity law of a tensor functor with the associativity isomorphism of the twist of `C`
by `ω`, which multiplies the part of `(X ⊗ Y) ⊗ Z` of degrees `a`, `b`, `c` by `ω a b c`, in
place of that of `C`. -/
theorem associativity_twistAssociator (h : γ.IsTwistedTensorEquivalence ω F J) (X Y Z : C) :
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (J Y Z).hom ≫ (J X (Y ⊗ Z)).hom =
      (J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫
        F.map (γ.twistAssociator ω X Y Z).hom := by
  have := h.additive
  have := h.linear
  obtain ⟨n₁, g₁, X', b₁, hX', ⟨hb₁⟩, ⟨e₁⟩⟩ := γ.exists_decomposition X
  obtain ⟨n₂, g₂, Y', b₂, hY', ⟨hb₂⟩, ⟨e₂⟩⟩ := γ.exists_decomposition Y
  obtain ⟨n₃, g₃, Z', b₃, hZ', ⟨hb₃⟩, ⟨e₃⟩⟩ := γ.exists_decomposition Z
  refine Tensorator.hom_ext_of_sum (F := F) (r₁ := fun i => e₁.hom ≫ b₁.π i)
    (t₁ := fun i => b₁.ι i ≫ e₁.inv) (by simpa only [Category.assoc] using sum_bicone_idem hb₁ e₁)
    (r₂ := fun i => e₂.hom ≫ b₂.π i) (t₂ := fun i => b₂.ι i ≫ e₂.inv)
    (by simpa only [Category.assoc] using sum_bicone_idem hb₂ e₂)
    (r₃ := fun i => e₃.hom ≫ b₃.π i) (t₃ := fun i => b₃.ι i ≫ e₃.inv)
    (by simpa only [Category.assoc] using sum_bicone_idem hb₃ e₃) fun i j l => ?_
  have hf : (b₁.ι i ≫ e₁.inv) ≫ γ.proj (g₁ i) X = b₁.ι i ≫ e₁.inv := by
    rw [comp_proj_of_mem γ (hX' i), if_pos rfl]
  have hg : (b₂.ι j ≫ e₂.inv) ≫ γ.proj (g₂ j) Y = b₂.ι j ≫ e₂.inv := by
    rw [comp_proj_of_mem γ (hY' j), if_pos rfl]
  have hh : (b₃.ι l ≫ e₃.inv) ≫ γ.proj (g₃ l) Z = b₃.ι l ≫ e₃.inv := by
    rw [comp_proj_of_mem γ (hZ' l), if_pos rfl]
  have hτ : (((b₁.ι i ≫ e₁.inv) ⊗ₘ (b₂.ι j ≫ e₂.inv)) ⊗ₘ (b₃.ι l ≫ e₃.inv)) ≫
      (γ.twistAssociator ω X Y Z).hom =
      (ω (g₁ i) (g₂ j) (g₃ l) : k) • ((α_ (X' i) (Y' j) (Z' l)).hom ≫
        ((b₁.ι i ≫ e₁.inv) ⊗ₘ ((b₂.ι j ≫ e₂.inv) ⊗ₘ (b₃.ι l ≫ e₃.inv)))) :=
    Twist.tensorHom_comp_associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
      hf hg hh
  rw [Tensorator.tensorHom_comp_left h.natural, h.associativity (hX' i) (hY' j) (hZ' l),
    Tensorator.tensorHom_comp_right h.natural, hτ, F.map_smul, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, Category.assoc, Category.assoc, ← F.map_comp]

end AllObjects

section GradedVectorSpaces

open VecG

variable {k : Type} [Field k] {G : Type} [Group G] {Z : Type} [Group Z]

/-- Graded vector spaces, graded by a group `Z` through a homomorphism `φ : G →* Z`. The
functor from `Vec_G^ω` to `Vec_G^ω'` that keeps bases and matrices, with the scalar `ψ g h` on
`δ_g ⊗ δ_h` as isomorphisms, is a tensor equivalence twisted by `χ` exactly when `χ` is a
3-cocycle and `ω' a b c * ψ b c * ψ a (b * c) = χ (φ a) (φ b) (φ c) * (ω a b c * ψ a b *
ψ (a * b) c)` for all `a`, `b`, `c`. -/
theorem relabel_iff (φ : G →* Z) (ω ω' : mulCocycles₃ G kˣ) (ψ : G → G → kˣ)
    (χ : Z → Z → Z → kˣ) :
    (gradingOfHom (k := k) (ω := ω) φ).IsTwistedTensorEquivalence χ (relabel ω')
        (tensorator ψ) ↔
      IsMulCocycle₃B χ ∧ ∀ a b c : G, ω'.1 a b c * ψ b c * ψ a (b * c) =
        χ (φ a) (φ b) (φ c) * (ω.1 a b c * ψ a b * ψ (a * b) c) := by
  constructor
  · intro h
    refine ⟨h.cocycle, fun a b c => ?_⟩
    have e := h.associativity (fibre_single φ a) (fibre_single φ b) (fibre_single φ c)
    have e' := (relabel_hexagon_smul_iff ψ (χ (φ a) (φ b) (φ c) : k) (single k ω a)
      (single k ω b) (single k ω c)).1 e PUnit.unit PUnit.unit PUnit.unit
    apply Units.ext
    simpa only [Units.val_mul] using e'
  · rintro ⟨hχ, hrel⟩
    refine
      { cocycle := hχ
        isEquivalence := inferInstance
        additive := inferInstance
        linear := inferInstance
        natural := fun f g => tensorator_natural ψ f g
        associativity := ?_ }
    intro a b c X Y W hX hY hW
    refine (relabel_hexagon_smul_iff ψ (χ a b c : k) X Y W).2 fun i j l => ?_
    have hi : φ (X.deg i) = a := hX i
    have hj : φ (Y.deg j) = b := hY j
    have hl : φ (W.deg l) = c := hW l
    have e := congrArg Units.val (hrel (X.deg i) (Y.deg j) (W.deg l))
    rw [hi, hj, hl] at e
    simpa only [Units.val_mul] using e

/-- The functor from `Vec_G` to `Vec_G^ω` that keeps bases and matrices, with identity
isomorphisms, is a tensor equivalence twisted by `ω`, for the grading of `Vec_G` by `G`. -/
theorem relabel_isTwistedTensorEquivalence (ω : mulCocycles₃ G kˣ) :
    (gradingOfHom (k := k) (ω := (1 : mulCocycles₃ G kˣ))
      (MonoidHom.id G)).IsTwistedTensorEquivalence ω.1 (relabel ω) (tensorator 1) :=
  (relabel_iff (MonoidHom.id G) 1 ω 1 ω.1).2 ⟨mem_mulCocycles₃.1 ω.2, fun a b c => by simp⟩

/-- When `ω` has a value other than `1`, the functor from `Vec_G` to `Vec_G^ω` with identity
isomorphisms is not twisted by the trivial cocycle: it is not a tensor functor. -/
theorem not_relabel_one (ω : mulCocycles₃ G kˣ) {a b c : G} (h : ω.1 a b c ≠ 1) :
    ¬ (gradingOfHom (k := k) (ω := (1 : mulCocycles₃ G kˣ))
      (MonoidHom.id G)).IsTwistedTensorEquivalence (fun _ _ _ => (1 : kˣ)) (relabel ω)
      (tensorator 1) := by
  intro h'
  have e := ((relabel_iff (MonoidHom.id G) 1 ω 1 _).1 h').2 a b c
  exact h (by simpa using e)

/-- A function that is not a 3-cocycle twists nothing, even if it has the value `1` at all the
degrees that occur: for vector spaces graded by a group `Z` in degree `1` alone, and a function
with the value `1` at `(1, 1, 1)` and another value `u` elsewhere, the identity functor is not
twisted by this function, while it is twisted by the trivial cocycle. -/
theorem not_of_not_cocycle [DecidableEq Z] {x : Z} (hx : x ≠ 1) {u : kˣ} (hu : u ≠ 1) :
    ¬ (gradingOfHom (k := k) (ω := (1 : mulCocycles₃ Unit kˣ))
        (1 : Unit →* Z)).IsTwistedTensorEquivalence
        (fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then 1 else u) (relabel 1) (tensorator 1) ∧
      (gradingOfHom (k := k) (ω := (1 : mulCocycles₃ Unit kˣ))
        (1 : Unit →* Z)).IsTwistedTensorEquivalence (fun _ _ _ => (1 : kˣ)) (relabel 1)
        (tensorator 1) := by
  constructor
  · intro h
    have e := h.cocycle 1 x 1 1
    simp only [one_mul, mul_one, hx, and_true, and_self, if_false, and_false] at e
    exact hu (by simpa using e)
  · exact (relabel_iff 1 1 1 1 (fun _ _ _ => (1 : kˣ))).2
      ⟨fun _ _ _ _ => by simp, fun a b c => by simp⟩

end GradedVectorSpaces

end IsTwistedTensorEquivalence

end Grading

end TensorCat
