/-
Tests for `PointedTop`, the category of based spaces and based maps.
-/
import Canon.Topology.PointedTop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Tests for the category of based spaces

The examples are the real line based at `0` or `1`, the circle based at `1`, the two-point space
`S⁰`, the one-point space and the Sierpiński space.

* The morphisms `X ⟶ Y` are exactly the continuous maps which preserve the base point: the
  translation of the line based at `0` and a step function are not morphisms.
* Composition is composition of maps, in the order of the arrows.
* An isomorphism is a based homeomorphism.
* Every point of every space is a base point: a based space need not be Hausdorff or connected,
  and its base point need not be closed.
* The category is equivalent to the category of spaces under the one-point space.
-/

noncomputable section

namespace PointedTop.CategorySanity

universe u

open CategoryTheory Topology

/-! ### Objects -/

/-- The real line based at `a`. -/
abbrev line (a : ℝ) : PointedTop.{0} := ⟨ℝ, a⟩

/-- The circle based at `1`. -/
abbrev circle : PointedTop.{0} := ⟨Circle, 1⟩

/-- The two-point space `S⁰`, based at `false`. -/
abbrev sphereZero : PointedTop.{0} := ⟨Bool, false⟩

/-- The one-point space. -/
abbrev point : PointedTop.{0} := ⟨PUnit, PUnit.unit⟩

/-- The base point of the line based at `a` is `a`, a point of `ℝ`. -/
theorem base_line (a : ℝ) : (line a : PointedTop.{0}).base = a :=
  rfl

/-- The base point of the circle is `1`. -/
theorem base_circle : (circle : PointedTop.{0}).base = (1 : Circle) :=
  rfl

/-! ### Morphisms -/

/-- A morphism of based spaces sends the base point to the base point. -/
theorem hom_base {X Y : PointedTop.{u}} (f : X ⟶ Y) : f.1 X.base = Y.base :=
  f.2

/-- A morphism of based spaces is continuous. -/
theorem continuous_hom {X Y : PointedTop.{u}} (f : X ⟶ Y) : Continuous f.1 :=
  f.1.continuous

/-- Two morphisms of based spaces with the same values are equal. -/
theorem hom_ext {X Y : PointedTop.{u}} {f g : X ⟶ Y} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- **The morphisms are the based continuous maps.**  A map between the underlying spaces of two
objects of `PointedTop` underlies a morphism exactly when it is continuous and sends the base
point to the base point. -/
theorem exists_hom_iff (X Y : PointedTop.{u}) (φ : X → Y) :
    (∃ f : X ⟶ Y, ∀ x, f.1 x = φ x) ↔ Continuous φ ∧ φ X.base = Y.base := by
  constructor
  · rintro ⟨f, hf⟩
    have e : φ = f.1 := funext fun x => (hf x).symm
    rw [e]
    exact ⟨f.1.continuous, f.2⟩
  · rintro ⟨hc, hb⟩
    exact ⟨⟨⟨φ, hc⟩, hb⟩, fun _ => rfl⟩

/-- The identity morphism is the identity map. -/
theorem id_apply (X : PointedTop.{u}) (x : X) : (𝟙 X : X ⟶ X).1 x = x :=
  rfl

/-- Composition of morphisms is composition of maps: `f ≫ g` is `f` followed by `g`. -/
theorem comp_apply {X Y Z : PointedTop.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).1 x = g.1 (f.1 x) :=
  rfl

/-- Doubling, a based map of the line based at `0`. -/
def double : line 0 ⟶ line 0 :=
  ⟨⟨fun x : ℝ => 2 * x, by fun_prop⟩, mul_zero 2⟩

/-- Cubing, a based map of the line based at `0`. -/
def cube : line 0 ⟶ line 0 :=
  ⟨⟨fun x : ℝ => x ^ 3, by fun_prop⟩, by show (0 : ℝ) ^ 3 = 0; norm_num⟩

/-- Doubling followed by cubing sends `1` to `8`; cubing followed by doubling sends it to `2`. -/
theorem double_comp_cube :
    ((double ≫ cube : (line 0 : PointedTop.{0}) ⟶ line 0).1 (1 : ℝ) : ℝ) = 8 ∧
      ((cube ≫ double : (line 0 : PointedTop.{0}) ⟶ line 0).1 (1 : ℝ) : ℝ) = 2 := by
  constructor
  · show (2 * (1 : ℝ)) ^ 3 = 8
    norm_num
  · show 2 * (1 : ℝ) ^ 3 = 2
    norm_num

/-- The squaring map of the circle is a morphism of the circle based at `1`. -/
theorem exists_hom_circle_sq :
    ∃ f : (circle : PointedTop.{0}) ⟶ circle, ∀ z : Circle, f.1 z = z ^ 2 :=
  (exists_hom_iff circle circle fun z : Circle => z ^ 2).2
    ⟨by fun_prop, one_pow 2⟩

/-- The translation `x ↦ x + 1` is not a morphism of the line based at `0`: it moves the base
point. -/
theorem not_exists_hom_translation :
    ¬ ∃ f : (line 0 : PointedTop.{0}) ⟶ line 0, ∀ x : ℝ, f.1 x = x + 1 := by
  rintro ⟨f, hf⟩
  have h := f.2
  rw [hf] at h
  have h' : (0 : ℝ) + 1 = 0 := h
  norm_num at h'

/-- The translation `x ↦ x + 1` is a morphism from the line based at `0` to the line based at
`1`. -/
theorem exists_hom_translation :
    ∃ f : (line 0 : PointedTop.{0}) ⟶ line 1, ∀ x : ℝ, f.1 x = x + 1 :=
  (exists_hom_iff (line 0) (line 1) fun x : ℝ => x + 1).2 ⟨by fun_prop, zero_add 1⟩

/-- A step function is not a morphism of the line based at `0`, although it fixes the base
point: it is not continuous. -/
theorem not_exists_hom_step :
    ¬ ∃ f : (line 0 : PointedTop.{0}) ⟶ line 0, ∀ x : ℝ, f.1 x = if 0 < x then 1 else 0 := by
  rintro ⟨f, hf⟩
  have hc : Continuous fun x : ℝ => (if 0 < x then (1 : ℝ) else 0) := by
    have e : (fun x : ℝ => (if 0 < x then (1 : ℝ) else 0)) = f.1 := funext fun x => (hf x).symm
    rw [e]
    exact f.1.continuous
  have h1 : Filter.Tendsto (fun x : ℝ => (if 0 < x then (1 : ℝ) else 0)) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto 0
    simp only [lt_self_iff_false, if_false] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun x : ℝ => (if 0 < x then (1 : ℝ) else 0)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [if_pos (Set.mem_Ioi.1 hx)]
  exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-! ### Isomorphisms -/

/-- An isomorphism of based spaces is a homeomorphism of the underlying spaces which sends the
base point to the base point. -/
def homeomorphOfIso {X Y : PointedTop.{u}} (e : X ≅ Y) : X ≃ₜ Y where
  toFun := e.hom.1
  invFun := e.inv.1
  left_inv x := congrArg (fun f : X ⟶ X => f.1 x) e.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y => f.1 y) e.inv_hom_id
  continuous_toFun := e.hom.1.continuous
  continuous_invFun := e.inv.1.continuous

/-- The homeomorphism of an isomorphism of based spaces preserves the base point. -/
theorem homeomorphOfIso_base {X Y : PointedTop.{u}} (e : X ≅ Y) :
    homeomorphOfIso e X.base = Y.base :=
  e.hom.2

/-- The line based at `0` is isomorphic to the line based at `1`, by the translation. -/
theorem nonempty_iso_line : Nonempty ((line 0 : PointedTop.{0}) ≅ line 1) :=
  ⟨{ hom := ⟨⟨fun x : ℝ => x + 1, by fun_prop⟩, zero_add 1⟩
     inv := ⟨⟨fun x : ℝ => x - 1, by fun_prop⟩, sub_self 1⟩
     hom_inv_id := hom_ext fun x => add_sub_cancel_right (x : ℝ) 1
     inv_hom_id := hom_ext fun x => sub_add_cancel (x : ℝ) 1 }⟩

/-- The circle is not isomorphic to the line in `PointedTop`: the circle is compact. -/
theorem isEmpty_iso_circle_line : IsEmpty ((circle : PointedTop.{0}) ≅ line 0) :=
  ⟨fun e => by
    have hc : CompactSpace ℝ := (homeomorphOfIso e).compactSpace
    exact not_compactSpace_iff.2 inferInstance hc⟩

/-- The two-point space `S⁰` is not isomorphic to the one-point space in `PointedTop`. -/
theorem isEmpty_iso_sphereZero_point : IsEmpty ((sphereZero : PointedTop.{0}) ≅ point) :=
  ⟨fun e => by
    have h := (homeomorphOfIso e).injective (a₁ := true) (a₂ := false) rfl
    exact Bool.noConfusion h⟩

/-! ### Spaces under the point -/

/-- **Based spaces are the spaces under the one-point space.**  The category of based spaces is
equivalent to the category of spaces under the one-point space, by a functor which keeps the
underlying space and takes the base point to the image of the point. -/
theorem exists_equivalence_under :
    ∃ e : PointedTop.{u} ≌ Under (TopCat.of PUnit.{u + 1}), ∀ X : PointedTop.{u},
      ∃ h : (e.functor.obj X).right ≃ₜ X, h (PointedTopCat.pt (e.functor.obj X)) = X.base :=
  ⟨{ functor :=
       { obj := fun X => PointedTopCat.of X X.base
         map := fun f => Under.homMk (TopCat.ofHom f.1) (by ext; exact f.2) }
     inverse :=
       { obj := fun Y => ⟨Y.right, PointedTopCat.pt Y⟩
         map := fun g => ⟨g.right.hom, (congrArg (fun h => h.hom PUnit.unit) (Under.w g) :)⟩ }
     unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
     counitIso := NatIso.ofComponents
       (fun _ => Under.isoMk (Iso.refl _) (by ext ⟨⟩; rfl)) fun _ => Under.UnderMorphism.ext rfl
     functor_unitIso_comp := fun _ => Under.UnderMorphism.ext rfl },
    fun X => ⟨Homeomorph.refl X, rfl⟩⟩

/-- A based space need not be Hausdorff: the Sierpiński space, based at `False`, is one. -/
theorem exists_not_t2Space : ∃ X : PointedTop.{0}, ¬ T2Space X :=
  ⟨⟨Prop, False⟩, fun (h : T2Space Prop) => by
    obtain ⟨U, V, hU, -, hFU, hTV, hUV⟩ := t2_separation (show (False : Prop) ≠ True by simp)
    have hU' : U ∈ nhds False := hU.mem_nhds hFU
    rw [nhds_false, Filter.mem_top] at hU'
    exact Set.disjoint_left.1 hUV (hU' ▸ Set.mem_univ True) hTV⟩

/-- A based space need not be connected: the two-point space `S⁰` is one. -/
theorem exists_not_connectedSpace : ∃ X : PointedTop.{0}, ¬ ConnectedSpace X :=
  ⟨sphereZero, fun h => by
    have h' : ConnectedSpace Bool := h
    exact Bool.false_ne_true
      (PreconnectedSpace.constant h'.toPreconnectedSpace continuous_id)⟩

/-- The base point need not be closed: the Sierpiński space, based at `True`, is a based
space. -/
theorem exists_base_not_isClosed : ∃ X : PointedTop.{0}, ¬ IsClosed ({X.base} : Set X) :=
  ⟨⟨Prop, True⟩, fun h => by
    have hU : IsOpen ({True}ᶜ : Set Prop) := h.isOpen_compl
    have hU' : ({True}ᶜ : Set Prop) ∈ nhds False := hU.mem_nhds (by simp)
    rw [nhds_false, Filter.mem_top] at hU'
    exact (Set.eq_univ_iff_forall.1 hU' True) rfl⟩

/-- Every point of every topological space is the base point of a based space with that
space. -/
theorem exists_based (S : Type u) [TopologicalSpace S] (s : S) :
    ∃ (X : PointedTop.{u}) (h : X ≃ₜ S), h X.base = s :=
  ⟨⟨S, s⟩, Homeomorph.refl S, rfl⟩

end PointedTop.CategorySanity

end
