/-
Tests of the flips of bimodule categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.Lemmas.Links3.ModuleCategory.Flip
import Canon.Lemmas.TensorCat.PointedAction
import Canon.Published3.ModuleCategory.Flip

/-!
# Tests of the flips of bimodule categories

* The flips of the regular bimodule category of a monoidal category `C` are the actions of
  `C × Cᴹᵒᵖ` and of `Cᴹᵒᵖ × C` on `C` by tensoring on both sides. For the discrete category of a
  monoid the pair of `a` and `b` takes `c` to `a * c * b`. In a group the pairs of `g` and `g⁻¹` act
  by conjugation, so that all of them fix `x` only if `x` is central. For sets the associativity
  constraints move the brackets and nothing else.
* An action of the enveloping category of a tensor category `T` on `T` by tensoring on the two sides
  (`CategoryTheory.EnvelopingCategory.IsNaturalAction`) restricts on the objects `X ⊠ Y` to the flip
  of the regular bimodule category, with its associativity and unit constraints.
* The first factor of `C × Dᴹᵒᵖ` acts as `C` did, the second as `D` did from the right.
* The associator of a flip contains the middle associator: for a pointed category over itself with
  the scalars `ω` as middle associators, it has the scalar `ω c (c' + m) d'` on the left and
  `ω c' (c + m) d` on the right.
* The two bracketings of `c m d` give the same module category over `C × Dᴹᵒᵖ`.
* The reversal of the tensor product is needed: for a monoid `G` that is not commutative no action
  of `G × G` on `G` has the objects `g x h`.
* Flipping both actions of the regular bimodule category of `C` gives that of `Cᴹᵒᵖ`, and flipping
  them twice gives the bimodule category back.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

section Regular

/-- Example. In the discrete monoidal category of a monoid, the pair of `a` and `b` acts on the left
by `c ↦ a * c * b`. -/
theorem discrete_left (M : Type) [Monoid M] (a b c : M) :
    (flipToLeft (Discrete M) (Discrete M) (Discrete M)).actionObj (⟨a⟩, mop ⟨b⟩) ⟨c⟩ =
      ⟨a * c * b⟩ :=
  rfl

/-- Example. In the discrete monoidal category of a monoid, the pair of `a` and `b` acts on the
right by `c ↦ a * c * b`. -/
theorem discrete_right (M : Type) [Monoid M] (a b c : M) :
    (flipToRight (Discrete M) (Discrete M) (Discrete M)).actionObj ⟨c⟩ (mop ⟨a⟩, ⟨b⟩) =
      ⟨a * c * b⟩ :=
  rfl

/-- Example. The two factors do not play the same role: elements `a` and `b` of a monoid that do not
commute act in another way when they are exchanged. -/
theorem discrete_left_ne {M : Type} [Monoid M] {a b : M} (h : a * b ≠ b * a) :
    (flipToLeft (Discrete M) (Discrete M) (Discrete M)).actionObj (⟨a⟩, mop ⟨b⟩) ⟨1⟩ ≠
      (flipToLeft (Discrete M) (Discrete M) (Discrete M)).actionObj (⟨b⟩, mop ⟨a⟩) ⟨1⟩ := by
  intro e
  have e' : a * 1 * b = b * 1 * a := congrArg Discrete.as e
  rw [mul_one, mul_one] at e'
  exact h e'

/-- Example. Vector spaces `V` and `W` send `X` to `(V ⊗ X) ⊗ W`. -/
theorem moduleCat_left (k : Type u) [Field k] (V W X : ModuleCat.{u} k) :
    (flipToLeft (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)).actionObj (V, mop W) X =
      (V ⊗ X) ⊗ W :=
  rfl

/-- Example. The pairs of `g` and `g⁻¹` for the elements `g` of a group act by conjugation: all of
them fix `x` only if `x` is central. -/
theorem mem_center_of_discrete_left {G : Type} [Group G] (x : G)
    (h : ∀ g : G, (flipToLeft (Discrete G) (Discrete G) (Discrete G)).actionObj
      (⟨g⟩, mop ⟨g⁻¹⟩) ⟨x⟩ = ⟨x⟩) :
    x ∈ Subgroup.center G := by
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  have e : g * x * g⁻¹ = x := congrArg Discrete.as (h g)
  rwa [mul_inv_eq_iff_eq_mul] at e

/-- Value. In the category of sets the associativity constraint of the left action moves the
brackets and nothing else. -/
theorem type_actionAssocIso (X X' Y Y' V : Type) (x : X) (x' : X') (y : Y) (y' : Y') (v : V) :
    ((flipToLeft Type Type Type).actionAssocIso (X, mop Y) (X', mop Y') V).hom
      (((x, x'), v), (y', y)) = ((x, ((x', v), y')), y) :=
  rfl

/-- Value. In the category of sets the associativity constraint of the right action moves the
brackets and nothing else. -/
theorem type_actionAssocIso_right (X X' Y Y' V : Type) (x : X) (x' : X') (y : Y) (y' : Y')
    (v : V) :
    ((flipToRight Type Type Type).actionAssocIso V (mop Y', X') (mop Y, X)).hom
      (((y, y'), v), (x', x)) = ((y, ((y', v), x')), x) :=
  rfl

section Factors

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

attribute [local instance] flipToLeft

/-- Property. The first factor of the left action acts by tensoring on the left. -/
def leftFactorIso (X : C) :
    (MonoidalLeftAction.curriedAction (C × Cᴹᵒᵖ) C).obj (X, 𝟙_ Cᴹᵒᵖ) ≅ tensorLeft X :=
  NatIso.ofComponents (fun V => ρ_ (X ⊗ V)) fun f => rightUnitor_naturality (X ◁ f)

/-- Property. The second factor of the left action acts by tensoring on the right. -/
def rightFactorIso (Y : C) :
    (MonoidalLeftAction.curriedAction (C × Cᴹᵒᵖ) C).obj (𝟙_ C, mop Y) ≅ tensorRight Y :=
  NatIso.ofComponents (fun V => whiskerRightIso (λ_ V) Y) fun f => by
    change (𝟙_ C ◁ f) ▷ Y ≫ (λ_ _).hom ▷ Y = (λ_ _).hom ▷ Y ≫ f ▷ Y
    rw [← comp_whiskerRight, leftUnitor_naturality, comp_whiskerRight]

end Factors

section EnvelopingCategory

universe w v₁ u₁ v₃ u₃

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]

/-- Property. Let the enveloping category `P` of a tensor category `T`, a Deligne tensor product of
`T` with its monoidal opposite, act on `T` by tensoring on the two sides. Restricted to the objects
`X ⊠ Y`, this is the flip of the regular bimodule category: there are natural isomorphisms between
the two that carry the associativity and unit constraints of one to those of the other. -/
theorem exists_iso_of_isNaturalAction (E : EnvelopingCategory k T P) [MonoidalLeftAction P T]
    (h : E.IsNaturalAction) :
    letI := E.tensorMonoidal
    let F := Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor
    ∃ φ : ∀ (x : T × Tᴹᵒᵖ) (V : T), F.obj x ⊙ₗ V ≅ (flipToLeft T T T).actionObj x V,
      (∀ {x y : T × Tᴹᵒᵖ} {V W : T} (f : x ⟶ y) (g : V ⟶ W),
        (F.map f ⊙ₗₘ g) ≫ (φ y W).hom = (φ x V).hom ≫ (flipToLeft T T T).actionHom f g) ∧
      (∀ (x y : T × Tᴹᵒᵖ) (V : T),
        Functor.LaxMonoidal.μ F x y ⊵ₗ V ≫ (φ (x ⊗ y) V).hom ≫
            ((flipToLeft T T T).actionAssocIso x y V).hom =
          (MonoidalLeftAction.actionAssocIso (F.obj x) (F.obj y) V).hom ≫ F.obj x ⊴ₗ (φ y V).hom ≫
            (φ x ((flipToLeft T T T).actionObj y V)).hom) ∧
        ∀ V : T, Functor.LaxMonoidal.ε F ⊵ₗ V ≫ (φ (𝟙_ _) V).hom ≫
          ((flipToLeft T T T).actionUnitIso V).hom =
            (MonoidalLeftAction.actionUnitIso V).hom := by
  obtain ⟨-, φ, h₁, h₂⟩ := h
  refine ⟨fun x V => ((φ.app x.1).app x.2.unmop).app V, ?_,
    fun x y V => h₁ x.1 x.2.unmop y.1 y.2.unmop V, fun V => h₂ V⟩
  intro x y V W f g
  let ψ (X Y V : T) : (E.tensor.obj X).obj Y ⊙ₗ V ⟶ (X ⊗ V) ⊗ Y := ((φ.hom.app X).app Y).app V
  have e₁ : (E.tensor.map f.1).app x.2.unmop ⊵ₗ V ≫ ψ y.1 x.2.unmop V =
      ψ x.1 x.2.unmop V ≫ (f.1 ▷ V) ▷ x.2.unmop :=
    congrArg (fun t => (t.app x.2.unmop).app V) (φ.hom.naturality f.1)
  have e₂ : (E.tensor.obj y.1).map f.2.unmop ⊵ₗ V ≫ ψ y.1 y.2.unmop V =
      ψ y.1 x.2.unmop V ≫ (y.1 ⊗ V) ◁ f.2.unmop :=
    congrArg (fun t => t.app V) ((φ.hom.app y.1).naturality f.2.unmop)
  have e₃ : (E.tensor.obj y.1).obj y.2.unmop ⊴ₗ g ≫ ψ y.1 y.2.unmop W =
      ψ y.1 y.2.unmop V ≫ (y.1 ◁ g) ▷ y.2.unmop :=
    ((φ.hom.app y.1).app y.2.unmop).naturality g
  change (((E.tensor.map f.1).app x.2.unmop ≫ (E.tensor.obj y.1).map f.2.unmop) ⊙ₗₘ g) ≫
      ψ y.1 y.2.unmop W = ψ x.1 x.2.unmop V ≫ ((f.1 ⊗ₘ g) ⊗ₘ f.2.unmop)
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    Category.assoc, e₃, reassoc_of% e₂, reassoc_of% e₁, whisker_exchange, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def]

end EnvelopingCategory

end Regular

section Monoid

/-- For a monoid `G` that is not commutative there is no action of `G × G` on `G`, without reversing
the multiplication of the second factor, for which `(g, h)` takes `x` to `g x h`. -/
theorem not_exists_unreversed_action {G : Type u} [Monoid G] {g h : G} (hgh : g * h ≠ h * g) :
    ¬ ∃ a : MonoidalLeftAction (Discrete G × Discrete G) (Discrete G),
      ∀ (x : Discrete G × Discrete G) (m : Discrete G), a.actionObj x m = (x.1 ⊗ m) ⊗ x.2 := by
  rintro ⟨a, ha⟩
  have e := (a.actionAssocIso (𝟙_ _, ⟨h⟩) (𝟙_ _, ⟨g⟩) (𝟙_ _)).hom
  rw [ha, ha, ha] at e
  exact hgh (by simpa using (Discrete.eq_of_hom e).symm)

end Monoid

section Pointed

open Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- For a pointed category as a bimodule category over itself with middle associators `ω`, the
associator of the flip to the left has the scalar of the middle associator between the first acting
object and the second. -/
theorem scalar_flipToLeft_actionAssocIso
    [BimoduleCategory (Pointed b) (Pointed b) (Pointed b)] (ω : G → G → G → R)
    (hω : ∀ c m d : Pointed b,
      scalar (BimoduleCategory.middleAssocIso c m d).hom = ω c.deg m.deg d.deg)
    (c c' m d d' : Pointed b) :
    scalar ((flipToLeft (Pointed b) (Pointed b) (Pointed b)).actionAssocIso (c, mop d) (c', mop d')
      m).hom = ω c.deg (c'.deg + m.deg) d'.deg := by
  change scalar ((αᵣ ((c ⊗ c') ⊙ₗ m) d' d).hom ≫ ((αₗ c c' m).hom ⊵ᵣ d' ≫
    (BimoduleCategory.middleAssocIso c (c' ⊙ₗ m) d').hom) ⊵ᵣ d) = _
  simp [hω]

/-- For a pointed category as a bimodule category over itself with middle associators `ω`, the
associator of the flip to the right has the scalar of the middle associator between the second
acting object and the first. -/
theorem scalar_flipToRight_actionAssocIso
    [BimoduleCategory (Pointed b) (Pointed b) (Pointed b)] (ω : G → G → G → R)
    (hω : ∀ c m d : Pointed b,
      scalar (BimoduleCategory.middleAssocIso c m d).hom = ω c.deg m.deg d.deg)
    (c c' m d d' : Pointed b) :
    scalar ((flipToRight (Pointed b) (Pointed b) (Pointed b)).actionAssocIso m (mop c, d)
      (mop c', d')).hom = ω c'.deg (c.deg + m.deg) d.deg := by
  change scalar ((αᵣ ((c' ⊗ c) ⊙ₗ m) d d').hom ≫ ((αₗ c' c m).hom ⊵ᵣ d ≫
    (BimoduleCategory.middleAssocIso c' (c ⊙ₗ m) d).hom) ⊵ᵣ d') = _
  simp [hω]

end Pointed

section Bimodule

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The pair of `c` and `d` acts by `c` on the left and by `d` on the right, for both flips. -/
theorem flip_actionObj (c : C) (d : D) (m : M) :
    (flipToLeft C D M).actionObj (c, mop d) m = (c ⊙ₗ m) ⊙ᵣ d ∧
      (flipToRight C D M).actionObj m (mop c, d) = (c ⊙ₗ m) ⊙ᵣ d :=
  ⟨rfl, rfl⟩

/-- The product of two pairs acts by `c ⊗ c'` and `d' ⊗ d` in the left module category, and by
`c' ⊗ c` and `d ⊗ d'` in the right one. -/
theorem flip_tensor (c c' : C) (d d' : D) (m : M) :
    (flipToLeft C D M).actionObj ((c, mop d) ⊗ (c', mop d')) m = ((c ⊗ c') ⊙ₗ m) ⊙ᵣ (d' ⊗ d) ∧
      (flipToRight C D M).actionObj m ((mop c, d) ⊗ (mop c', d')) =
        ((c' ⊗ c) ⊙ₗ m) ⊙ᵣ (d ⊗ d') :=
  ⟨rfl, rfl⟩

/-- The two bracketings of `c m d` give equivalent module categories over `C × Dᴹᵒᵖ`. -/
theorem nonempty_flipToLeft_prodAction :
    Nonempty (@LeftLinearOver (C × Dᴹᵒᵖ) _ _ (C × Dᴹᵒᵖ) _ _ M _ M _ (flipToLeft C D M)
      (BimoduleCategory.prodAction C D M) (𝟭 _) _ (𝟭 M)) :=
  ⟨flipToLeftLinearOver C D M⟩

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

/-- The middle associator of the bimodule category with both actions moved is the inverse of the
given one. -/
theorem flipBoth_middleAssocIso (c : C) (m : M) (d : D) :
    (flipBoth C D M).middleAssocIso (mop d) m (mop c) =
      (BimoduleCategory.middleAssocIso c m d).symm :=
  rfl

/-- The regular bimodule category of `C` with both actions moved is the regular bimodule category of
`Cᴹᵒᵖ`: the actions are the tensor products of `Cᴹᵒᵖ` and the middle associator is the associator of
`Cᴹᵒᵖ`. -/
theorem flipBoth_regular (d c : Cᴹᵒᵖ) (x : C) :
    letI := flipBoth C C C
    d ⊙ₗ x = (d ⊗ mop x).unmop ∧ x ⊙ᵣ c = (mop x ⊗ c).unmop ∧
      (BimoduleCategory.middleAssocIso d x c).hom = (α_ d (mop x) c).hom.unmop :=
  ⟨rfl, rfl, rfl⟩

/-- Moving both actions twice gives the bimodule category back. -/
theorem flipBoth_flipBoth_middleAssocIso (c : C) (m : M) (d : D) :
    letI := flipBoth C D M
    (flipBoth Dᴹᵒᵖ Cᴹᵒᵖ M).middleAssocIso (mop (mop c)) m (mop (mop d)) =
      BimoduleCategory.middleAssocIso c m d :=
  rfl

end Bimodule

end Published3
