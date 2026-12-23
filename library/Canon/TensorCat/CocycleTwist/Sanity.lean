/-
Tests for the twist of a graded linear monoidal category by a 3-cocycle.
-/
import Canon.TensorCat.CocycleTwist
import Canon.Lemmas.TensorCat.TwistCohomologous
import Canon.Lemmas.TensorCat.VecG.Grading
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the twist of a graded category by a 3-cocycle

The identity of `C` is read as a functor `ofBase` from `C` to its twist and as a functor
`toBase` back. Through them the tests say: the twist has the morphisms, the tensor product and
the unit object of `C`; its associativity isomorphism is that of `C` multiplied by `ω a b c` on
homogeneous objects of degrees `a`, `b`, `c`, and in general the sum of these over the
homogeneous parts; its left and right unit isomorphisms on a homogeneous object of degree `a`
are those of `C` multiplied by `(ω 1 1 a)⁻¹` and by `ω a 1 1`; they are those of `C` for every
object exactly when `ω` is normalized, if the grading is faithful; a cocycle with `ω a b c ≠ 1`
changes the associativity isomorphism of non-zero objects.

Cohomologous cocycles give tensor equivalent twists (`cohomologous_isTensorEquivalent`), and
every twist is tensor equivalent to the twist by a normalized cocycle
(`exists_normalized_isTensorEquivalent`).

The definition uses the projections of each object onto its homogeneous parts. The tests
`associator_ofBase_of_decomposition`, `unitors_ofBase_of_decomposition` and
`proj_eq_sum_summandProj` compute the structure isomorphisms of the twist and these
projections from an arbitrary decomposition of the objects into homogeneous objects.

Example: the twist by `ω` of graded vector spaces with associator `ω₀`, graded by the degrees
of the basis vectors, for any group and any two 3-cocycles. Its associativity and unit
isomorphisms have the matrix entries `ω g h m * ω₀ g h m`, `(ω 1 1 g)⁻¹ * (ω₀ 1 1 g)⁻¹` and
`ω g 1 1 * ω₀ g 1 1`; for trivial `ω₀` these are the matrix entries of the structure
isomorphisms of the graded vector spaces with associator `ω`. Three cocycles are computed: the
cocycle `t ^ (a * b * c)` of the infinite cyclic group, a cocycle that is not normalized and
changes the right unit isomorphism, and the sign cocycle of the group with two elements.
-/

namespace TensorCat

namespace Grading

namespace Twist

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w' w v u

section Fixtures

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)

/-- The identity of `C`, read as a functor from `C` to its twist. -/
noncomputable def ofBase : C ⥤ (γ.Twist ω hω).1 where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity of `C`, read as a functor from the twist of `C` to `C`. -/
noncomputable def toBase : (γ.Twist ω hω).1 ⥤ C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection of `X` onto the `i`-th summand of a decomposition `e : X ≅ b.pt` of `X` as
a direct sum with bicone `b`. -/
def summandProj {C : Type u} [Category.{v} C] [Preadditive C] {n : ℕ} {Y : Fin n → C}
    (b : Bicone Y) {X : C} (e : X ≅ b.pt) (i : Fin n) : X ⟶ X :=
  e.hom ≫ b.π i ≫ b.ι i ≫ e.inv

end Fixtures

section General

theorem ofBase_comp_toBase : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω),
    ofBase γ ω hω ⋙ toBase γ ω hω = 𝟭 C ∧ toBase γ ω hω ⋙ ofBase γ ω hω = 𝟭 (γ.Twist ω hω).1 := by
  intros
  exact ⟨rfl, rfl⟩

theorem ofBase_map_linear : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X Y : C} (r : k) (f g : X ⟶ Y),
    (ofBase γ ω hω).map (r • f + g) = r • (ofBase γ ω hω).map f + (ofBase γ ω hω).map g := by
  intros
  rfl

theorem ofBase_tensor : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y'),
    (ofBase γ ω hω).obj (X ⊗ Y) = (ofBase γ ω hω).obj X ⊗ (ofBase γ ω hω).obj Y ∧
    (ofBase γ ω hω).obj (𝟙_ C) = 𝟙_ (γ.Twist ω hω).1 ∧
    (ofBase γ ω hω).map (f ⊗ₘ g) = (ofBase γ ω hω).map f ⊗ₘ (ofBase γ ω hω).map g := by
  intros
  exact ⟨rfl, rfl, rfl⟩

theorem associator_ofBase_of_mem : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X Y Z : C} {a b c : G},
    γ.component a X → γ.component b Y → γ.component c Z →
    (α_ ((ofBase γ ω hω).obj X) ((ofBase γ ω hω).obj Y) ((ofBase γ ω hω).obj Z)).hom =
      (ω a b c : k) • (ofBase γ ω hω).map (α_ X Y Z).hom := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X Y Z a b c hX hY hZ
  have h : (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
      X Y Z).hom = (ω a b c : k) • (α_ X Y Z).hom :=
    Twist.associator_hom_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
      (by rw [proj_of_mem γ hX, if_pos rfl]) (by rw [proj_of_mem γ hY, if_pos rfl])
      (by rw [proj_of_mem γ hZ, if_pos rfl])
  exact h

/-- On a homogeneous object of degree `a` the left unit isomorphism of the twist is that of
`C` multiplied by `(ω 1 1 a)⁻¹`. -/
theorem leftUnitor_ofBase_of_mem : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X : C} {a : G}, γ.component a X →
    (λ_ ((ofBase γ ω hω).obj X)).hom =
      (((ω 1 1 a)⁻¹ : kˣ) : k) • (ofBase γ ω hω).map (λ_ X).hom := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X a hX
  change (λ_ X).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) X = _
  rw [Twist.scale_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) _
    (by rw [proj_of_mem γ hX, if_pos rfl] : γ.proj a X = 𝟙 X), Linear.comp_smul,
    Category.comp_id]
  rfl

/-- On a homogeneous object of degree `a` the right unit isomorphism of the twist is that of
`C` multiplied by `ω a 1 1`. -/
theorem rightUnitor_ofBase_of_mem : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X : C} {a : G}, γ.component a X →
    (ρ_ ((ofBase γ ω hω).obj X)).hom = (ω a 1 1 : k) • (ofBase γ ω hω).map (ρ_ X).hom := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X a hX
  change (ρ_ X).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (ω a 1 1 : k)) X = _
  rw [Twist.scale_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) _
    (by rw [proj_of_mem γ hX, if_pos rfl] : γ.proj a X = 𝟙 X), Linear.comp_smul,
    Category.comp_id]
  rfl

theorem associator_ofBase : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (X Y Z : C),
    (α_ ((ofBase γ ω hω).obj X) ((ofBase γ ω hω).obj Y) ((ofBase γ ω hω).obj Z)).hom =
      ∑ a ∈ γ.degrees X, ∑ b ∈ γ.degrees Y, ∑ c ∈ γ.degrees Z, (ω a b c : k) •
        (ofBase γ ω hω).map (((γ.proj a X ⊗ₘ γ.proj b Y) ⊗ₘ γ.proj c Z) ≫ (α_ X Y Z).hom) := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X Y Z
  change (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
    X Y Z).hom = _
  rw [Twist.associator_hom, Twist.endo]
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  rfl

/-- The degrees of an object are the degrees in which it has a non-zero part, and the
projections onto the parts in these degrees add up to the identity. -/
theorem mem_degrees_iff_and_sum : ∀ {G : Type w} [Group G] [DecidableEq G] {C : Type u}
    [Category.{v} C] [Preadditive C] [MonoidalCategory C] (γ : Grading G C) (X : C),
    (∀ a : G, a ∈ γ.degrees X ↔ γ.proj a X ≠ 0) ∧ ∑ a ∈ γ.degrees X, γ.proj a X = 𝟙 X := by
  intro G _ _ C _ _ _ γ X
  exact ⟨fun a => mem_degrees γ, sum_degrees_proj γ X⟩

/-- For a normalized cocycle the unit isomorphisms of the twist are those of `C`. -/
theorem unitors_ofBase_of_normalized : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω), (∀ g h : G, ω g 1 h = 1) → ∀ X : C,
    (λ_ ((ofBase γ ω hω).obj X)).hom = (ofBase γ ω hω).map (λ_ X).hom ∧
      (ρ_ ((ofBase γ ω hω).obj X)).hom = (ofBase γ ω hω).map (ρ_ X).hom := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω hn X
  constructor
  · change (λ_ X).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) X =
      (λ_ X).hom
    simp only [hn, inv_one, Units.val_one]
    rw [Twist.scale_one γ.proj γ.degrees (sum_degrees_proj γ), Category.comp_id]
  · change (ρ_ X).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (ω a 1 1 : k)) X = (ρ_ X).hom
    simp only [hn, Units.val_one]
    rw [Twist.scale_one γ.proj γ.degrees (sum_degrees_proj γ), Category.comp_id]

/-- Over a field and for a faithful grading, the unit isomorphisms of the twist are those of
`C` only if the cocycle is normalized. -/
theorem normalized_of_unitors_ofBase : ∀ {k : Type w'} [Field k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω), γ.IsFaithful →
    (∀ X : C, (λ_ ((ofBase γ ω hω).obj X)).hom = (ofBase γ ω hω).map (λ_ X).hom ∧
      (ρ_ ((ofBase γ ω hω).obj X)).hom = (ofBase γ ω hω).map (ρ_ X).hom) →
    ∀ g h : G, ω g 1 h = 1 := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω hγ hu g h
  have key : ∀ {X Y : C} (e : X ≅ Y) (r : k), ¬ IsZero Y → r • e.hom = e.hom → r = 1 := by
    intro X Y e r hY hr
    by_contra hr1
    have h2 : (r - 1) • e.hom = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact hr
    have h4 : e.hom = 0 := by
      have := congrArg (fun f => (r - 1)⁻¹ • f) h2
      simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr1), one_smul, smul_zero]
        using this
    refine hY ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e.inv_hom_id, h4, comp_zero]
  have h1 : ω 1 1 h = 1 := by
    obtain ⟨X, hX, hX0⟩ := hγ h
    have e := (leftUnitor_ofBase_of_mem γ ω hω hX).symm.trans (hu X).1
    have := key (λ_ X) _ hX0 e
    exact inv_eq_one.1 (Units.ext this)
  have h2 : ω g 1 1 = 1 := by
    obtain ⟨X, hX, hX0⟩ := hγ g
    have e := (rightUnitor_ofBase_of_mem γ ω hω hX).symm.trans (hu X).2
    exact Units.ext (key (ρ_ X) _ hX0 e)
  rw [hω.map_one_mid, h1, h2, mul_one]

/-- Twisting by the trivial cocycle does not change the associativity isomorphism. -/
theorem associator_ofBase_one : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (h1 : IsMulCocycle₃B (fun _ _ _ : G => (1 : kˣ))) (X Y Z : C),
    (α_ ((ofBase γ _ h1).obj X) ((ofBase γ _ h1).obj Y) ((ofBase γ _ h1).obj Z)).hom =
      (ofBase γ _ h1).map (α_ X Y Z).hom := by
  intro k _ G _ _ C _ _ _ _ _ _ γ h1 X Y Z
  change (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) _
    X Y Z).hom = (α_ X Y Z).hom
  rw [Twist.associator_hom]
  simp only [Units.val_one]
  rw [Twist.endo_one γ.proj γ.degrees (sum_degrees_proj γ), Category.id_comp]

/-- On homogeneous objects with non-zero triple tensor product and `ω a b c ≠ 1`, the
associativity isomorphism of the twist differs from that of `C`. -/
theorem associator_ofBase_ne : ∀ {k : Type w'} [Field k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X Y Z : C} {a b c : G},
    γ.component a X → γ.component b Y → γ.component c Z → ¬ IsZero ((X ⊗ Y) ⊗ Z) →
    ω a b c ≠ 1 →
    (α_ ((ofBase γ ω hω).obj X) ((ofBase γ ω hω).obj Y) ((ofBase γ ω hω).obj Z)).hom ≠
      (ofBase γ ω hω).map (α_ X Y Z).hom := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X Y Z a b c hX hY hZ hne hω1 h
  rw [associator_ofBase_of_mem γ ω hω hX hY hZ] at h
  have h2 : ((ω a b c : k) - 1) • (α_ X Y Z).hom = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h
  have h3 : (ω a b c : k) - 1 ≠ 0 := by
    intro h0
    exact hω1 (Units.ext (sub_eq_zero.mp h0))
  have h4 : (α_ X Y Z).hom = 0 := by
    have := congrArg (fun f => ((ω a b c : k) - 1)⁻¹ • f) h2
    simpa only [smul_smul, inv_mul_cancel₀ h3, one_smul, smul_zero] using this
  refine hne ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← (α_ X Y Z).hom_inv_id, h4, zero_comp]

/-- The projection onto the part of degree `a` is computed by every decomposition into
homogeneous objects: it is the sum of the projections onto the summands of degree `a`. -/
theorem proj_eq_sum_summandProj : ∀ {G : Type w} [Group G] [DecidableEq G] {C : Type u}
    [Category.{v} C] [Preadditive C] [MonoidalCategory C] (γ : Grading G C) {X : C} {n : ℕ}
    {g : Fin n → G} {Y : Fin n → C} {b : Bicone Y}, (∀ i, γ.component (g i) (Y i)) →
    b.IsBilimit → ∀ (e : X ≅ b.pt) (a : G),
    γ.proj a X = ∑ i with g i = a, summandProj b e i := by
  intro G _ _ C _ _ _ γ X n g Y b hY hb e a
  exact proj_eq_decompositionProj γ hY hb e a

/-- The projections onto the summands of a decomposition add up to the identity, and the
projection onto a summand of degree `g i` ends in the part of degree `g i`. -/
theorem summandProj_sum_and_comp_proj : ∀ {G : Type w} [Group G] [DecidableEq G] {C : Type u}
    [Category.{v} C] [Preadditive C] [MonoidalCategory C] (γ : Grading G C) {X : C} {n : ℕ}
    {g : Fin n → G} {Y : Fin n → C} {b : Bicone Y}, (∀ i, γ.component (g i) (Y i)) →
    b.IsBilimit → ∀ (e : X ≅ b.pt),
    ∑ i, summandProj b e i = 𝟙 X ∧
      ∀ i, summandProj b e i ≫ γ.proj (g i) X = summandProj b e i := by
  intro G _ _ C _ _ _ γ X n g Y b hY hb e
  refine ⟨sum_bicone_idem hb e, fun i => ?_⟩
  have h := comp_proj_of_mem γ (hY i) (b.ι i ≫ e.inv) (g i)
  rw [if_pos rfl, Category.assoc] at h
  simp only [summandProj, Category.assoc]
  rw [h]

/-- The unit isomorphisms of the twist are computed by every decomposition of `X` into
homogeneous objects of degrees `g i`: they are the unit isomorphisms of `C` multiplied by
`(ω 1 1 (g i))⁻¹` and by `ω (g i) 1 1` on the `i`-th summand. -/
theorem unitors_ofBase_of_decomposition : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X : C} {n : ℕ} {g : Fin n → G}
    {Y : Fin n → C} {b : Bicone Y}, (∀ i, γ.component (g i) (Y i)) → b.IsBilimit →
    ∀ (e : X ≅ b.pt),
    (λ_ ((ofBase γ ω hω).obj X)).hom = ∑ i, (((ω 1 1 (g i))⁻¹ : kˣ) : k) •
        (ofBase γ ω hω).map ((λ_ X).hom ≫ summandProj b e i) ∧
      (ρ_ ((ofBase γ ω hω).obj X)).hom = ∑ i, (ω (g i) 1 1 : k) •
        (ofBase γ ω hω).map ((ρ_ X).hom ≫ summandProj b e i) := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X n g Y b hY hb e
  obtain ⟨h1, h2⟩ := summandProj_sum_and_comp_proj γ hY hb e
  have key : ∀ u : G → k, Twist.scale γ.proj γ.degrees u X = ∑ i, u (g i) • summandProj b e i := by
    intro u
    conv_lhs => rw [← Category.id_comp (Twist.scale γ.proj γ.degrees u X), ← h1,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ =>
      Twist.comp_scale γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) u (h2 i)
  constructor
  · change (λ_ X).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) X =
      ∑ i, (((ω 1 1 (g i))⁻¹ : kˣ) : k) • ((λ_ X).hom ≫ summandProj b e i)
    rw [key, Preadditive.comp_sum]
    simp only [Linear.comp_smul]
  · change (ρ_ X).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (ω a 1 1 : k)) X =
      ∑ i, (ω (g i) 1 1 : k) • ((ρ_ X).hom ≫ summandProj b e i)
    rw [key, Preadditive.comp_sum]
    simp only [Linear.comp_smul]

/-- The associativity isomorphism of the twist is computed by all decompositions of `X₁`,
`X₂`, `X₃` into homogeneous objects: it is the associativity isomorphism of `C` multiplied by
`ω (g₁ i) (g₂ j) (g₃ l)` on the tensor product of the `i`-th, `j`-th and `l`-th summands. -/
theorem associator_ofBase_of_decomposition : ∀ {k : Type w'} [CommRing k] {G : Type w}
    [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) {X₁ X₂ X₃ : C} {n₁ n₂ n₃ : ℕ}
    {g₁ : Fin n₁ → G} {g₂ : Fin n₂ → G} {g₃ : Fin n₃ → G} {Y₁ : Fin n₁ → C} {Y₂ : Fin n₂ → C}
    {Y₃ : Fin n₃ → C} {b₁ : Bicone Y₁} {b₂ : Bicone Y₂} {b₃ : Bicone Y₃},
    (∀ i, γ.component (g₁ i) (Y₁ i)) → (∀ i, γ.component (g₂ i) (Y₂ i)) →
    (∀ i, γ.component (g₃ i) (Y₃ i)) → b₁.IsBilimit → b₂.IsBilimit → b₃.IsBilimit →
    ∀ (e₁ : X₁ ≅ b₁.pt) (e₂ : X₂ ≅ b₂.pt) (e₃ : X₃ ≅ b₃.pt),
    (α_ ((ofBase γ ω hω).obj X₁) ((ofBase γ ω hω).obj X₂) ((ofBase γ ω hω).obj X₃)).hom =
      ∑ i, ∑ j, ∑ l, (ω (g₁ i) (g₂ j) (g₃ l) : k) • (ofBase γ ω hω).map
        (((summandProj b₁ e₁ i ⊗ₘ summandProj b₂ e₂ j) ⊗ₘ summandProj b₃ e₃ l) ≫
          (α_ X₁ X₂ X₃).hom) := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω X₁ X₂ X₃ n₁ n₂ n₃ g₁ g₂ g₃ Y₁ Y₂ Y₃ b₁ b₂ b₃ hY₁ hY₂ hY₃
    hb₁ hb₂ hb₃ e₁ e₂ e₃
  obtain ⟨h1, h1'⟩ := summandProj_sum_and_comp_proj γ hY₁ hb₁ e₁
  obtain ⟨h2, h2'⟩ := summandProj_sum_and_comp_proj γ hY₂ hb₂ e₂
  obtain ⟨h3, h3'⟩ := summandProj_sum_and_comp_proj γ hY₃ hb₃ e₃
  have hsum : ∑ i, ∑ j, ∑ l,
      ((summandProj b₁ e₁ i ⊗ₘ summandProj b₂ e₂ j) ⊗ₘ summandProj b₃ e₃ l) =
        𝟙 ((X₁ ⊗ X₂) ⊗ X₃) := by
    simp only [← tensor_sum, ← sum_tensor, h1, h2, h3, id_tensorHom_id]
  change Twist.endo γ.proj γ.degrees (fun a b c => (ω a b c : k)) X₁ X₂ X₃ ≫ (α_ X₁ X₂ X₃).hom =
    ∑ i, ∑ j, ∑ l, (ω (g₁ i) (g₂ j) (g₃ l) : k) •
      (((summandProj b₁ e₁ i ⊗ₘ summandProj b₂ e₂ j) ⊗ₘ summandProj b₃ e₃ l) ≫
        (α_ X₁ X₂ X₃).hom)
  conv_lhs => rw [← Category.id_comp (Twist.endo γ.proj γ.degrees _ X₁ X₂ X₃), ← hsum]
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [Twist.tensorHom_comp_endo γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) _
    (h1' i) (h2' j) (h3' l), Linear.smul_comp]

/-- The tensor product of the twist is additive and `k`-linear in each variable. -/
theorem monoidalLinear_twist : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω),
    MonoidalLinear k (γ.Twist ω hω).1 := by
  intros
  infer_instance

/-- Cohomologous cocycles give tensor equivalent twists: if `ω'` is `ω` divided by the
coboundary of a 2-cochain `ψ`, the identity functor with the tensor product of the parts of
degrees `a`, `b` multiplied by `ψ a b` is a tensor equivalence from the twist by `ω` to the
twist by `ω'`. -/
theorem cohomologous_isTensorEquivalent : ∀ {k : Type w'} [Field k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω ω' : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (hω' : IsMulCocycle₃B ω') (ψ : G → G → kˣ),
    (∀ a b c : G, ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c) →
    IsTensorEquivalent k (γ.Twist ω hω).1 (γ.Twist ω' hω').1 := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω ω' hω hω' ψ h
  exact isTensorEquivalent_of_cohomologous γ hω hω' ψ h

/-- Every twist is tensor equivalent to the twist by a normalized cocycle, whose unit
isomorphisms are those of `C`. -/
theorem exists_normalized_isTensorEquivalent : ∀ {k : Type w'} [Field k] {G : Type w}
    [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)
    (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω),
    ∃ (ω' : G → G → G → kˣ) (hω' : IsNormalizedMulCocycle₃ ω'),
      IsTensorEquivalent k (γ.Twist ω hω).1 (γ.Twist ω' hω'.1).1 := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω hω
  exact exists_isNormalized_isTensorEquivalent γ hω

end General

section VecGExample

/-- In the grading of graded vector spaces by the degrees of the basis vectors, the projection
onto the part of degree `a` has the diagonal matrix with entry `1` at the basis vectors of
degree `a`. -/
theorem vecG_mat_proj : ∀ (k : Type u) [Field k] (G : Type w) [Group G] [DecidableEq G]
    (ω₀ : mulCocycles₃ G kˣ) (X : VecG k ω₀) (a : G) (i j : X.ι),
    VecG.mat ((VecG.gradingOfHom (MonoidHom.id G)).proj a X) i j =
      if X.deg i = a ∧ i = j then 1 else 0 := by
  intro k _ G _ _ ω₀ X a i j
  have hM : VecG.PreservesDeg (VecG.single k ω₀ (X.deg i)).deg X.deg
      (Matrix.of fun (_ : PUnit) (j' : X.ι) => if i = j' then (1 : k) else 0) := by
    intro u j' h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl
  have h := comp_proj_of_mem (VecG.gradingOfHom (MonoidHom.id G))
    (VecG.fibre_single (k := k) (ω := ω₀) (MonoidHom.id G) (X.deg i))
    (VecG.ofMat _ hM) a
  rw [MonoidHom.id_apply] at h
  have h1 : VecG.mat (VecG.ofMat _ hM ≫ (VecG.gradingOfHom (MonoidHom.id G)).proj a X)
      PUnit.unit j = VecG.mat ((VecG.gradingOfHom (MonoidHom.id G)).proj a X) i j := by
    rw [VecG.mat_comp_apply, Finset.sum_eq_single i]
    · rw [VecG.mat_ofMat, Matrix.of_apply, if_pos rfl, one_mul]
    · intro j' _ hj'
      rw [VecG.mat_ofMat, Matrix.of_apply, if_neg (Ne.symm hj'), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← h1, h]
  by_cases ha : a = X.deg i
  · subst ha
    rw [if_pos rfl, VecG.mat_ofMat, Matrix.of_apply]
    simp only [true_and]
  · rw [if_neg ha, if_neg (fun h => ha h.1.symm)]
    rfl

/-- In the grading of graded vector spaces by the degrees of the basis vectors, the degrees of
an object are the degrees of its basis vectors. -/
theorem vecG_mem_degrees : ∀ (k : Type u) [Field k] (G : Type w) [Group G] [DecidableEq G]
    (ω₀ : mulCocycles₃ G kˣ) (X : VecG k ω₀) (a : G),
    a ∈ (VecG.gradingOfHom (MonoidHom.id G)).degrees X ↔ ∃ i : X.ι, X.deg i = a := by
  intro k _ G _ _ ω₀ X a
  rw [mem_degrees]
  constructor
  · intro h
    by_contra hne
    refine h (VecG.hom_ext fun i j => ?_)
    rw [vecG_mat_proj, if_neg fun hi => hne ⟨i, hi.1⟩]
    rfl
  · rintro ⟨i, rfl⟩ h
    have h1 := vecG_mat_proj k G ω₀ X (X.deg i) i i
    rw [h, if_pos ⟨rfl, rfl⟩] at h1
    exact zero_ne_one h1

/-- The endomorphism of a graded vector space that multiplies the part of degree `a` by `u a`
has the diagonal matrix with entry `u g` at the basis vectors of degree `g`. -/
theorem vecG_mat_scale : ∀ (k : Type u) [Field k] (G : Type w) [Group G] [DecidableEq G]
    (ω₀ : mulCocycles₃ G kˣ) (u : G → k) (X : VecG k ω₀) (i j : X.ι),
    VecG.mat ((VecG.gradingOfHom (MonoidHom.id G)).scale u X) i j =
      if i = j then u (X.deg i) else 0 := by
  intro k _ G _ _ ω₀ u X i j
  change VecG.mat (∑ a ∈ (VecG.gradingOfHom (MonoidHom.id G)).degrees X,
    u a • (VecG.gradingOfHom (MonoidHom.id G)).proj a X) i j = _
  simp only [VecG.mat_sum_apply, VecG.mat_smul_apply, vecG_mat_proj]
  rw [Finset.sum_eq_single_of_mem (X.deg i) ((vecG_mem_degrees k G ω₀ X _).2 ⟨i, rfl⟩)]
  · by_cases hij : i = j
    · rw [if_pos ⟨rfl, hij⟩, if_pos hij, mul_one]
    · rw [if_neg fun h => hij h.2, if_neg hij, mul_zero]
  · intro a _ ha
    rw [if_neg fun h => ha h.1.symm, mul_zero]

/-- The twist by `ω` of the graded vector spaces with associator `ω₀`: the associator
multiplies the basis vector of degrees `g`, `h`, `m` by `ω g h m * ω₀ g h m`. -/
theorem vecG_mat_associator : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω₀ : mulCocycles₃ G kˣ) (ω : G → G → G → kˣ)
    (hω : IsMulCocycle₃B ω) (X Y Z : VecG k ω₀) (p : (X.ι × Y.ι) × Z.ι)
    (q : X.ι × Y.ι × Z.ι),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (α_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj X)
        ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj Y)
        ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj Z)).hom) p q =
      if (p.1.1, p.1.2, p.2) = q then
        (ω (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k) *
          (ω₀.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k)
      else 0 := by
  intro k _ G _ _ ω₀ ω hω X Y Z p q
  have key : ∀ a b c : G,
      VecG.mat ((((VecG.gradingOfHom (MonoidHom.id G)).proj a X ⊗ₘ
        (VecG.gradingOfHom (MonoidHom.id G)).proj b Y) ⊗ₘ
          (VecG.gradingOfHom (MonoidHom.id G)).proj c Z) ≫ (α_ X Y Z).hom) p q =
        if X.deg p.1.1 = a ∧ Y.deg p.1.2 = b ∧ Z.deg p.2 = c then
          VecG.mat (α_ X Y Z).hom p q else 0 := by
    intro a b c
    rw [VecG.mat_comp_apply]
    refine (Finset.sum_eq_single p ?_ ?_).trans ?_
    rotate_left 2
    · rw [VecG.mat_tensorHom, VecG.mat_tensorHom, vecG_mat_proj, vecG_mat_proj, vecG_mat_proj]
      by_cases h1 : X.deg p.1.1 = a
      · by_cases h2 : Y.deg p.1.2 = b
        · by_cases h3 : Z.deg p.2 = c
          · simp [h1, h2, h3]
          · simp [h3]
        · simp [h2]
      · simp [h1]
    · intro r _ hr
      rw [VecG.mat_tensorHom, VecG.mat_tensorHom, vecG_mat_proj, vecG_mat_proj, vecG_mat_proj]
      have : ¬ (p.1.1 = r.1.1 ∧ p.1.2 = r.1.2 ∧ p.2 = r.2) := by
        rintro ⟨h1, h2, h3⟩
        exact hr (Prod.ext (Prod.ext h1.symm h2.symm) h3.symm)
      by_cases h1 : p.1.1 = r.1.1
      · by_cases h2 : p.1.2 = r.1.2
        · have h3 : ¬ p.2 = r.2 := fun h3 => this ⟨h1, h2, h3⟩
          simp [h3]
        · simp [h2]
      · simp [h1]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [associator_ofBase]
  change VecG.mat (∑ a ∈ (VecG.gradingOfHom (MonoidHom.id G)).degrees X,
    ∑ b ∈ (VecG.gradingOfHom (MonoidHom.id G)).degrees Y,
    ∑ c ∈ (VecG.gradingOfHom (MonoidHom.id G)).degrees Z, (ω a b c : k) •
    ((((VecG.gradingOfHom (MonoidHom.id G)).proj a X ⊗ₘ
        (VecG.gradingOfHom (MonoidHom.id G)).proj b Y) ⊗ₘ
          (VecG.gradingOfHom (MonoidHom.id G)).proj c Z) ≫ (α_ X Y Z).hom)) p q = _
  simp only [VecG.mat_sum_apply, VecG.mat_smul_apply, key]
  rw [Finset.sum_eq_single_of_mem (X.deg p.1.1) ((vecG_mem_degrees k G ω₀ X _).2 ⟨_, rfl⟩),
    Finset.sum_eq_single_of_mem (Y.deg p.1.2) ((vecG_mem_degrees k G ω₀ Y _).2 ⟨_, rfl⟩),
    Finset.sum_eq_single_of_mem (Z.deg p.2) ((vecG_mem_degrees k G ω₀ Z _).2 ⟨_, rfl⟩)]
  · rw [if_pos ⟨rfl, rfl, rfl⟩, VecG.mat_associator_hom]
    split_ifs
    · rfl
    · rw [mul_zero]
  · intro c _ hc
    rw [if_neg (fun h => hc h.2.2.symm), mul_zero]
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (fun h => hb h.2.1.symm), mul_zero]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (fun h => ha h.1.symm), mul_zero]

/-- The twist by `ω` of the graded vector spaces with associator `ω₀`: the left unit
isomorphism multiplies the basis vector of degree `g` by `(ω 1 1 g)⁻¹ * (ω₀ 1 1 g)⁻¹`. -/
theorem vecG_mat_leftUnitor : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω₀ : mulCocycles₃ G kˣ) (ω : G → G → G → kˣ)
    (hω : IsMulCocycle₃B ω) (X : VecG k ω₀) (p : PUnit × X.ι) (i : X.ι),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (λ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj X)).hom) p i =
      if p.2 = i then
        (((ω 1 1 (X.deg p.2))⁻¹ : kˣ) : k) * (((ω₀.1 1 1 (X.deg p.2))⁻¹ : kˣ) : k)
      else 0 := by
  intro k _ G _ _ ω₀ ω hω X p i
  change VecG.mat ((λ_ X).hom ≫
    (VecG.gradingOfHom (MonoidHom.id G)).scale (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) X) p i = _
  rw [VecG.mat_leftUnitor_hom_comp, vecG_mat_scale]
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]

/-- The twist by `ω` of the graded vector spaces with associator `ω₀`: the right unit
isomorphism multiplies the basis vector of degree `g` by `ω g 1 1 * ω₀ g 1 1`. -/
theorem vecG_mat_rightUnitor : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω₀ : mulCocycles₃ G kˣ) (ω : G → G → G → kˣ)
    (hω : IsMulCocycle₃B ω) (X : VecG k ω₀) (p : X.ι × PUnit) (i : X.ι),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (ρ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj X)).hom) p i =
      if p.1 = i then (ω (X.deg p.1) 1 1 : k) * (ω₀.1 (X.deg p.1) 1 1 : k) else 0 := by
  intro k _ G _ _ ω₀ ω hω X p i
  change VecG.mat ((ρ_ X).hom ≫
    (VecG.gradingOfHom (MonoidHom.id G)).scale (fun a => (ω a 1 1 : k)) X) p i = _
  rw [VecG.mat_rightUnitor_hom_comp, vecG_mat_scale]
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]

/-- The associator of the twist of graded vector spaces on the one-dimensional objects
`δ_g`, `δ_h`, `δ_m` is multiplication by `ω g h m`. -/
theorem vecG_associator_single : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (g h m : G),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (α_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj (VecG.single k 1 g))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj (VecG.single k 1 h))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj (VecG.single k 1 m))).hom)
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) =
        (ω g h m : k) := by
  intro k _ G _ _ ω hω g h m
  refine (vecG_mat_associator k G 1 ω hω (VecG.single k 1 g) (VecG.single k 1 h)
    (VecG.single k 1 m) ((PUnit.unit, PUnit.unit), PUnit.unit)
    (PUnit.unit, PUnit.unit, PUnit.unit)).trans ?_
  rw [if_pos rfl]
  change (ω g h m : k) * ((1 : kˣ) : k) = _
  rw [Units.val_one, mul_one]

/-- The left unit isomorphism of the twist of graded vector spaces on the one-dimensional
object `δ_g` is multiplication by `(ω 1 1 g)⁻¹`. -/
theorem vecG_leftUnitor_single : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (g : G),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (λ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj (VecG.single k 1 g))).hom)
      (PUnit.unit, PUnit.unit) PUnit.unit = (((ω 1 1 g)⁻¹ : kˣ) : k) := by
  intro k _ G _ _ ω hω g
  refine (vecG_mat_leftUnitor k G 1 ω hω (VecG.single k 1 g) (PUnit.unit, PUnit.unit)
    PUnit.unit).trans ?_
  rw [if_pos rfl]
  change (((ω 1 1 g)⁻¹ : kˣ) : k) * (((1 : kˣ)⁻¹ : kˣ) : k) = _
  rw [inv_one, Units.val_one, mul_one]

/-- The right unit isomorphism of the twist of graded vector spaces on the one-dimensional
object `δ_g` is multiplication by `ω g 1 1`. -/
theorem vecG_rightUnitor_single : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (g : G),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (ρ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj (VecG.single k 1 g))).hom)
      (PUnit.unit, PUnit.unit) PUnit.unit = (ω g 1 1 : k) := by
  intro k _ G _ _ ω hω g
  refine (vecG_mat_rightUnitor k G 1 ω hω (VecG.single k 1 g) (PUnit.unit, PUnit.unit)
    PUnit.unit).trans ?_
  rw [if_pos rfl]
  change (ω g 1 1 : k) * ((1 : kˣ) : k) = _
  rw [Units.val_one, mul_one]

/-- The twist by `ω` of the graded vector spaces with trivial associator has the associator
of the graded vector spaces with associator `ω`, on the same graded sets. -/
theorem vecG_associator_eq_vecG : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)
    (X Y Z : VecG k (1 : mulCocycles₃ G kˣ)) (p : (X.ι × Y.ι) × Z.ι) (q : X.ι × Y.ι × Z.ι),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (α_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj X)
        ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj Y)
        ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj Z)).hom) p q =
      VecG.mat (α_ (VecG.Obj.of k (⟨ω, hω⟩ : mulCocycles₃ G kˣ) X.ι X.deg)
        (VecG.Obj.of k (⟨ω, hω⟩ : mulCocycles₃ G kˣ) Y.ι Y.deg)
        (VecG.Obj.of k (⟨ω, hω⟩ : mulCocycles₃ G kˣ) Z.ι Z.deg)).hom p q := by
  intro k _ G _ _ ω hω X Y Z p q
  refine (vecG_mat_associator k G 1 ω hω X Y Z p q).trans ?_
  rw [VecG.mat_associator_hom]
  split_ifs
  · change (ω _ _ _ : k) * ((1 : kˣ) : k) = (ω _ _ _ : k)
    rw [Units.val_one, mul_one]
  · rfl

/-- The twist by `ω` of the graded vector spaces with trivial associator has the unit
isomorphisms of the graded vector spaces with associator `ω`, on the same graded sets. -/
theorem vecG_unitors_eq_vecG : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)
    (X : VecG k (1 : mulCocycles₃ G kˣ)) (i : X.ι),
    (∀ p : PUnit × X.ι, VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (λ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj X)).hom) p i =
      VecG.mat (λ_ (VecG.Obj.of k (⟨ω, hω⟩ : mulCocycles₃ G kˣ) X.ι X.deg)).hom p i) ∧
    ∀ p : X.ι × PUnit, VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).map
      (ρ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) ω hω).obj X)).hom) p i =
      VecG.mat (ρ_ (VecG.Obj.of k (⟨ω, hω⟩ : mulCocycles₃ G kˣ) X.ι X.deg)).hom p i := by
  intro k _ G _ _ ω hω X i
  constructor
  · intro p
    refine (vecG_mat_leftUnitor k G 1 ω hω X p i).trans ?_
    rw [VecG.mat_leftUnitor_hom]
    split_ifs
    · change (((ω _ _ _)⁻¹ : kˣ) : k) * (((1 : kˣ)⁻¹ : kˣ) : k) = (((ω _ _ _)⁻¹ : kˣ) : k)
      rw [inv_one, Units.val_one, mul_one]
    · rfl
  · intro p
    refine (vecG_mat_rightUnitor k G 1 ω hω X p i).trans ?_
    rw [VecG.mat_rightUnitor_hom]
    split_ifs
    · change (ω _ _ _ : k) * ((1 : kˣ) : k) = (ω _ _ _ : k)
      rw [Units.val_one, mul_one]
    · rfl

end VecGExample

section Cocycles

/-- The 3-cocycle `(a, b, c) ↦ t ^ (a * b * c)` of the infinite cyclic group, for a unit `t`. -/
def intCocycle {k : Type u} [CommRing k] (t : kˣ) (a b c : Multiplicative ℤ) : kˣ :=
  t ^ (a.toAdd * b.toAdd * c.toAdd)

theorem isMulCocycle₃_intCocycle : ∀ {k : Type u} [CommRing k] (t : kˣ),
    IsMulCocycle₃B (intCocycle t) := by
  intro k _ t a b c d
  simp only [intCocycle, toAdd_mul, ← zpow_add]
  congr 1
  ring

/-- An infinite grading group: in the twist of the vector spaces graded by the integers by the
cocycle `t ^ (a * b * c)`, the associator of three copies of the one-dimensional object of
degree `1` is multiplication by `t`, and the unit isomorphisms are those of the graded vector
spaces. -/
theorem vecG_int_associator_single : ∀ (k : Type u) [Field k] (t : kˣ),
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative ℤ))) (intCocycle t)
        (isMulCocycle₃_intCocycle t)).map
      (α_ ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative ℤ))) (intCocycle t)
          (isMulCocycle₃_intCocycle t)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative ℤ))) (intCocycle t)
          (isMulCocycle₃_intCocycle t)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative ℤ))) (intCocycle t)
          (isMulCocycle₃_intCocycle t)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))).hom)
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) = (t : k) := by
  intro k _ t
  rw [vecG_associator_single]
  simp [intCocycle]

/-- The 3-cocycle `(a, b, c) ↦ f b / f (a * b)` of a group, for a function `f` to the units; it
is not normalized unless `f` is constant. -/
def shiftCocycle {k : Type u} [CommRing k] {G : Type w} [Group G] (f : G → kˣ) (a b _ : G) :
    kˣ :=
  f b * (f (a * b))⁻¹

theorem isMulCocycle₃_shiftCocycle : ∀ {k : Type u} [CommRing k] {G : Type w} [Group G]
    (f : G → kˣ), IsMulCocycle₃B (shiftCocycle f) := by
  intro k _ G _ f a b c d
  simp only [shiftCocycle]
  rw [mul_assoc a b c]
  have h : f (b * c) * (f (a * (b * c)))⁻¹ * (f c * (f (b * c))⁻¹) =
      f c * (f (a * (b * c)))⁻¹ := by
    rw [mul_comm (f (b * c)), mul_assoc, mul_comm (f c), ← mul_assoc (f (b * c)),
      mul_inv_cancel, one_mul, mul_comm]
  rw [mul_assoc (f b * (f (a * b))⁻¹) (f (b * c) * _), h, mul_comm]

/-- A cocycle that is not normalized: in the twist of graded vector spaces by the cocycle
`f b / f (a * b)` with `f 1 = 1`, the right unit isomorphism of the one-dimensional object of
degree `g` is multiplication by `(f g)⁻¹`, and the left unit isomorphism is that of the graded
vector spaces. -/
theorem vecG_unitors_single_shiftCocycle : ∀ (k : Type u) [Field k] (G : Type w) [Group G]
    [DecidableEq G] (f : G → kˣ), f 1 = 1 → ∀ g : G,
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) (shiftCocycle f)
        (isMulCocycle₃_shiftCocycle f)).map
      (ρ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) (shiftCocycle f)
        (isMulCocycle₃_shiftCocycle f)).obj (VecG.single k 1 g))).hom)
      (PUnit.unit, PUnit.unit) PUnit.unit = (((f g)⁻¹ : kˣ) : k) ∧
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id G)) (shiftCocycle f)
        (isMulCocycle₃_shiftCocycle f)).map
      (λ_ ((ofBase (VecG.gradingOfHom (MonoidHom.id G)) (shiftCocycle f)
        (isMulCocycle₃_shiftCocycle f)).obj (VecG.single k 1 g))).hom)
      (PUnit.unit, PUnit.unit) PUnit.unit = 1 := by
  intro k _ G _ _ f hf g
  rw [vecG_rightUnitor_single, vecG_leftUnitor_single]
  simp [shiftCocycle, hf]

/-- The 3-cocycle of the group with two elements that is `-1` at three copies of the element
other than `1`, and `1` elsewhere. -/
def signCocycle (k : Type u) [CommRing k] (a b c : Multiplicative (ZMod 2)) : kˣ :=
  (-1) ^ (a.toAdd.val * b.toAdd.val * c.toAdd.val)

theorem isMulCocycle₃_signCocycle : ∀ (k : Type u) [CommRing k],
    IsMulCocycle₃B (signCocycle k) := by
  intro k _
  have key : ∀ a b c d : ZMod 2,
      ((a + b).val * c.val * d.val + a.val * b.val * (c + d).val) % 2 =
        (a.val * b.val * c.val + a.val * (b + c).val * d.val + b.val * c.val * d.val) % 2 := by
    decide
  intro a b c d
  simp only [signCocycle, toAdd_mul, ← pow_add]
  have h2 : (-1 : kˣ) ^ 2 = 1 := neg_one_sq
  rw [pow_eq_pow_mod _ h2, key, ← pow_eq_pow_mod _ h2]

/-- The twist of the vector spaces graded by the group with two elements by the sign cocycle:
three objects of degree `1` are associated with the sign `-1`, and a triple with an object of
degree `0` with the sign `1`. -/
theorem vecG_signCocycle_associator_single : ∀ (k : Type u) [Field k],
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
        (isMulCocycle₃_signCocycle k)).map
      (α_ ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
          (isMulCocycle₃_signCocycle k)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
          (isMulCocycle₃_signCocycle k)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
          (isMulCocycle₃_signCocycle k)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))).hom)
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) = -1 ∧
    VecG.mat ((toBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
        (isMulCocycle₃_signCocycle k)).map
      (α_ ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
          (isMulCocycle₃_signCocycle k)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
          (isMulCocycle₃_signCocycle k)).obj (VecG.single k 1 (Multiplicative.ofAdd 0)))
        ((ofBase (VecG.gradingOfHom (MonoidHom.id (Multiplicative (ZMod 2)))) (signCocycle k)
          (isMulCocycle₃_signCocycle k)).obj (VecG.single k 1 (Multiplicative.ofAdd 1)))).hom)
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) = 1 := by
  intro k _
  rw [vecG_associator_single, vecG_associator_single]
  simp [signCocycle, ZMod.val_one]

end Cocycles

end Twist

end Grading

end TensorCat
