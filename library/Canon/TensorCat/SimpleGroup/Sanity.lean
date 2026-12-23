/-
Tests for groups of simple objects.
-/
import Canon.TensorCat.SimpleGroup
import Canon.TensorCat.Ising
import Canon.Lemmas.TensorCat.PointedLocalRing
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.Simple.Bicone
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.ComponentRing
import Canon.Lemmas.TensorCat.FDRepFinite
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.TrivialRep
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for groups of simple objects

General consequences of `TensorCat.IsGroupOfSimples x`: the unit element and inverses, the
rank, uniqueness of the group, pointedness, and the comparison with the units of Mathlib's
monoid of isomorphism classes of objects; commutativity in a braided category, finiteness,
invariance under monoidal equivalences, existence of the group in every pointed category with
simple unit object, and the two possible groups in rank four.  In a pointed finite tensor category
the group exists, and `x` is one exactly when it is an isomorphism onto the classes of simple
objects.  Examples: the trivial group for vector spaces, the group `G` for `G`-graded vector
spaces, the characters of a finite commutative group for its representations, also where these are
not semisimple.  Non-examples: Ising categories, a group of order two for vector spaces, a family
that reverses products, and the residue module of `ℤ/4`.
-/

namespace TensorCat

namespace SimpleGroupSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v v' u u'

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {G : Type w} [Group G] {x : G → C}

/-- The unit element of the group corresponds to the unit object, when the latter is
simple. -/
theorem one_iso_unit (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) :
    Nonempty (x 1 ≅ 𝟙_ C) :=
  hx.unit_iso h1

/-- Inverses in the group correspond to inverses for the tensor product. -/
theorem inv_iso_tensorInverse (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    Nonempty (x g ⊗ x g⁻¹ ≅ 𝟙_ C) ∧ Nonempty (x g⁻¹ ⊗ x g ≅ 𝟙_ C) :=
  ⟨hx.tensor_inv_iso h1 g, hx.inv_tensor_iso h1 g⟩

/-- Distinct elements of the group give non-isomorphic objects. -/
theorem iso_iff_eq (hx : IsGroupOfSimples x) (g h : G) : Nonempty (x g ≅ x h) ↔ g = h :=
  hx.nonempty_iso_iff

/-- The number of isomorphism classes of simple objects is the order of the group. -/
theorem rank_eq_card (hx : IsGroupOfSimples x) : rank C = Nat.card G :=
  hx.rank_eq_card

/-- The tensor product of two simple objects is simple. -/
theorem simple_tensor (hx : IsGroupOfSimples x) {X Y : C} (hX : Simple X) (hY : Simple Y) :
    Simple (X ⊗ Y) :=
  hx.simple_tensor hX hY

/-- The group is determined by the category up to isomorphism, compatibly with the families
of objects. -/
theorem group_unique (hx : IsGroupOfSimples x) {H : Type w'} [Group H] {y : H → C}
    (hy : IsGroupOfSimples y) : ∃ e : G ≃* H, ∀ g : G, Nonempty (x g ≅ y (e g)) :=
  hx.exists_mulEquiv hy

/-- A category with a group of simple objects is pointed and its unit object is simple. -/
theorem isPointed (hx : IsGroupOfSimples x) : IsPointed C ∧ Simple (𝟙_ C) :=
  ⟨hx.isPointed, hx.simple_unit⟩

/-- The group is isomorphic to the group of units of Mathlib's monoid of isomorphism classes
of objects, the class of `x g` corresponding to `g`. -/
theorem mulEquiv_units_skeleton (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) :
    ∃ e : G ≃* (Skeleton C)ˣ, ∀ g : G, (e g : Skeleton C) = toSkeleton (x g) :=
  ⟨MulEquiv.ofBijective (hx.toUnitsSkeleton h1) (hx.toUnitsSkeleton_bijective h1),
    fun _ => rfl⟩

/-- In a braided category the group of simple objects is commutative. -/
theorem mul_comm_of_braided [BraidedCategory C] (hx : IsGroupOfSimples x) (g h : G) :
    g * h = h * g :=
  hx.mul_comm g h

/-- The group is finite, and there are finitely many classes of simple objects. -/
theorem finite_simples (hx : IsGroupOfSimples x) : Finite G ∧ Finite (SimpleClass C) :=
  have := hx.finite
  ⟨hx.finite, Finite.of_surjective _ hx.toSimpleClass_bijective.surjective⟩

/-- A monoidal equivalence carries a group of simple objects to a group of simple objects. -/
theorem map_of_isEquivalence {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (hx : IsGroupOfSimples x) :
    IsGroupOfSimples (fun g => F.obj (x g)) :=
  hx.map_of_isEquivalence F

/-- A monoidal category with simple unit object and finitely many classes of simple objects is
pointed exactly when it has a group of simple objects; the group is then the group of units of
Mathlib's monoid of isomorphism classes of objects, and the family chooses a representative of
each class. -/
theorem isPointed_iff_exists (h1 : Simple (𝟙_ C)) [Finite (SimpleClass C)] :
    IsPointed C ↔ ∃ y : (Skeleton C)ˣ → C,
      IsGroupOfSimples y ∧ ∀ a : (Skeleton C)ˣ, toSkeleton (y a) = a := by
  constructor
  · intro hC
    obtain ⟨y, hy⟩ := hC.exists_isGroupOfSimples h1
    obtain ⟨e, he⟩ := mulEquiv_units_skeleton hy h1
    refine ⟨y ∘ e.symm, ⟨fun a => hy.1 _, fun X hX => ?_, fun a b => ?_, hC, hy.finite⟩,
      fun a => ?_⟩
    · obtain ⟨a, ha, huniq⟩ := hy.2.1 X hX
      refine ⟨e a, by simpa using ha, fun b hb => ?_⟩
      rw [← huniq (e.symm b) hb, MulEquiv.apply_symm_apply]
    · simpa using hy.2.2.1 (e.symm a) (e.symm b)
    · rw [Function.comp_apply, ← he, MulEquiv.apply_symm_apply]
  · rintro ⟨y, hy, -⟩
    exact hy.isPointed

/-- In a pointed category of rank four with simple unit object the group of simple objects is
`ℤ/2 × ℤ/2` or `ℤ/4`. -/
theorem klein_or_cyclic_of_rank_eq_four (hC : IsPointed C) (h1 : Simple (𝟙_ C))
    (hr : rank C = 4) :
    (∃ y : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples y) ∨
      ∃ y : Multiplicative (ZMod 4) → C, IsGroupOfSimples y := by
  have : Finite (SimpleClass C) :=
    Nat.finite_of_card_ne_zero (by rw [show Nat.card (SimpleClass C) = 4 from hr]; norm_num)
  obtain ⟨y, hy⟩ := hC.exists_isGroupOfSimples h1
  have hcard : Nat.card (Skeleton C)ˣ = 4 := by rw [← hy.rank_eq_card, hr]
  by_cases h : ∀ g : (Skeleton C)ˣ, g * g = 1
  · obtain ⟨e⟩ := nonempty_mulEquiv_klein_of_card_eq_four hcard h
    exact Or.inl ⟨_, hy.comp_mulEquiv e⟩
  · obtain ⟨g, hg⟩ := not_forall.1 h
    obtain ⟨e⟩ := nonempty_mulEquiv_zmod_four_of_card_eq_four hcard hg
    exact Or.inr ⟨_, hy.comp_mulEquiv e⟩

/-- In a pointed category of rank four, a simple object `ψ` of square one other than the unit
sits at an element of order two of the group of simple objects: the group is `ℤ/2 × ℤ/2` when
every simple object has square one, and otherwise `ℤ/4`, where `ψ` sits at the only element
of order two. -/
theorem order_two_of_rank_eq_four (hC : IsPointed C) (h1 : Simple (𝟙_ C)) (hr : rank C = 4)
    {ψ : C} (hψ : Simple ψ) (hψ1 : IsEmpty (ψ ≅ 𝟙_ C)) (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ C)) :
    ((∀ Y : C, Simple Y → Nonempty (Y ⊗ Y ≅ 𝟙_ C)) →
      ∃ y : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples y ∧
        ∃ g, orderOf g = 2 ∧ Nonempty (y g ≅ ψ)) ∧
    ((∃ Y : C, Simple Y ∧ IsEmpty (Y ⊗ Y ≅ 𝟙_ C)) →
      ∃ y : Multiplicative (ZMod 4) → C, IsGroupOfSimples y ∧
        ∃ g, orderOf g = 2 ∧ Nonempty (y g ≅ ψ) ∧ ∀ h, orderOf h = 2 → h = g) :=
  hC.exists_isGroupOfSimples_of_rank_eq_four h1 hr hψ hψ1 hψψ

/-- The two groups of order four are told apart by the category: no category has both
`ℤ/2 × ℤ/2` and `ℤ/4` as its group of simple objects. -/
theorem not_klein_and_cyclic {y : Multiplicative (ZMod 2 × ZMod 2) → C}
    {z : Multiplicative (ZMod 4) → C} (hy : IsGroupOfSimples y) (hz : IsGroupOfSimples z) :
    False := by
  obtain ⟨e, -⟩ := hy.exists_mulEquiv hz
  have h1 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g * g = 1 := by decide
  have h2 : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 := by
    decide
  apply h2
  have h3 := congrArg e (h1 (e.symm (Multiplicative.ofAdd (1 : ZMod 4))))
  rwa [e.map_mul, MulEquiv.apply_symm_apply, e.map_one] at h3

/-- An Ising category has no group of simple objects: the square of its third simple object
is not simple. -/
theorem not_isGroupOfSimples_of_isIsing (h : IsIsing C) : ¬ IsGroupOfSimples x := by
  obtain ⟨h1, δ, X, hδ, hX, -, -, -, -, -, b, -, ⟨e⟩⟩ := h
  intro hx
  have hXX : Simple (X ⊗ X) := hx.simple_tensor hX hX
  exact not_simple_binaryBicone_pt b (Simple.of_iso e.symm)

end General

section Vec

variable (k : Type u) [Field k]

/-- The trivial group is the group of simple objects of the category of finite-dimensional
vector spaces. -/
theorem isGroupOfSimples_fgModuleCat :
    IsGroupOfSimples (fun _ : Unit => 𝟙_ (FGModuleCat.{u} k)) := by
  refine IsGroupOfSimples.of_simple_unit fgModuleCat_simple_field
    (fun _ => fgModuleCat_simple_field) (fun X hX => ?_) (fun _ _ => ⟨λ_ _⟩)
  exact ⟨(), fgModuleCat_simple_iso X, fun _ _ => rfl⟩

/-- Only the trivial group is a group of simple objects of the category of
finite-dimensional vector spaces. -/
theorem subsingleton_of_isGroupOfSimples_fgModuleCat {G : Type w} [Group G]
    {x : G → FGModuleCat.{u} k} (hx : IsGroupOfSimples x) : Subsingleton G := by
  refine ⟨fun g h => hx.eq_of_iso ?_⟩
  have := hx.simple g
  have := hx.simple h
  exact (fgModuleCat_simple_iso (x g)).some ≪≫ (fgModuleCat_simple_iso (x h)).some.symm

/-- The group of order two is not the group of simple objects of the category of
finite-dimensional vector spaces, whatever the family of objects. -/
theorem not_isGroupOfSimples_fgModuleCat_zmod_two
    (x : Multiplicative (ZMod 2) → FGModuleCat.{u} k) : ¬ IsGroupOfSimples x := by
  intro hx
  have := subsingleton_of_isGroupOfSimples_fgModuleCat k hx
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 1))
    (by decide)

end Vec

section VecG

variable (k : Type u) [Field k] {G : Type w} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The group of simple objects of the category of `G`-graded vector spaces, with the
associativity constraint of any 3-cocycle, is `G` for a finite `G`: the family of the
one-dimensional objects `δ_g` is a group of simple objects. -/
theorem isGroupOfSimples_vecG_single [Finite G] :
    IsGroupOfSimples (fun g : G => VecG.single k ω g) :=
  VecG.isGroupOfSimples_single k ω

/-- The rank of the category of `G`-graded vector spaces is the order of `G`. -/
theorem rank_vecG [Finite G] : rank (VecG k ω) = Nat.card G :=
  (isGroupOfSimples_vecG_single k ω).rank_eq_card

/-- The order of the tensor product matters: for the symmetric group on three letters, the
family `g ↦ δ_{g⁻¹}`, which lists the simple objects of graded vector spaces once each but
reverses products, is not a group of simple objects. -/
theorem not_isGroupOfSimples_vecG_single_inv
    (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    ¬ IsGroupOfSimples (fun g : Equiv.Perm (Fin 3) => VecG.single k ω g⁻¹) := by
  intro hx
  obtain ⟨e⟩ := hx.2.2.1 (Equiv.swap 0 1) (Equiv.swap 1 2)
  obtain ⟨e'⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω)
    (Equiv.swap (0 : Fin 3) 1)⁻¹ (Equiv.swap (1 : Fin 3) 2)⁻¹
  exact absurd (VecG.single_iso_iff.1 ⟨e'.symm ≪≫ e⟩) (by decide)

/-- Non-example outside the finite categories: for an infinite group `G` the graded vector
spaces have infinitely many classes of simple objects, and the family of the objects `δ_g` is
not a group of simple objects. -/
theorem not_isGroupOfSimples_vecG_single_of_infinite [Infinite G] :
    ¬ IsGroupOfSimples (fun g : G => VecG.single k ω g) :=
  fun hx => not_finite_iff_infinite.2 ‹Infinite G› hx.finite

end VecG

section LocalRing

/-- Non-example outside the pointed categories: over `ℤ/4` the residue module is the only simple
module and is its own tensor square, but it is not invertible, so the trivial group is not the
group of simple objects of the category of `ℤ/4`-modules. -/
theorem not_isGroupOfSimples_zmodFourResidue :
    ¬ IsGroupOfSimples (fun _ : Unit => zmodFourResidue) :=
  fun hx => not_isPointed_moduleCat_zmod_four hx.isPointed

end LocalRing

section TensorCategory

variable (k : Type u) [Field k] {C : Type u'} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C]

include k in
/-- The unit object of a tensor category is not zero. -/
theorem not_isZero_unit_of_isTensor : ¬ IsZero (𝟙_ C) := fun h =>
  one_ne_zero (α := k) ((IsTensor.unit_end (k := k) (C := C)).1 (h.eq_of_src _ _))

include k in
/-- The unit object of a finite tensor category is simple, semisimple or not, provided it is not
zero: its non-zero endomorphisms are scalars, hence invertible. -/
theorem simple_unit_of_isTensor (h0 : ¬ IsZero (𝟙_ C)) : Simple (𝟙_ C) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := fun U : C => preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  have := fun U : C => preservesFiniteLimits_tensorRight_of_hasLeftDual U
  have : IsArtinianObject (𝟙_ C) :=
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject _).1
      (IsLocallyFinite.hasFiniteLength k _)).1
  refine simple_unit_of_rightDuals h0 fun f hf => ?_
  obtain ⟨c, rfl⟩ := (IsTensor.unit_end (k := k) (C := C)).2 f
  have hc : c ≠ 0 := by
    rintro rfl
    exact hf (map_zero (algebraMap k (End (𝟙_ C))))
  exact (isUnit_iff_isIso _).1 ((Ne.isUnit hc).map (algebraMap k (End (𝟙_ C))))

include k in
/-- The case of the source. In a pointed finite tensor category, semisimple or not, the
isomorphism classes of simple objects form a finite group, unique up to isomorphism. -/
theorem exists_of_isPointed_finite [IsFiniteAbelian k C] (hC : IsPointed C) :
    ∃ y : (Skeleton C)ˣ → C, IsGroupOfSimples y ∧
      ∀ (H : Type w) [Group H] (z : H → C), IsGroupOfSimples z →
        Nonempty ((Skeleton C)ˣ ≃* H) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨y, hy⟩ := hC.exists_isGroupOfSimples
    (simple_unit_of_isTensor k (not_isZero_unit_of_isTensor k))
  refine ⟨y, hy, fun H _ z hz => ?_⟩
  obtain ⟨e, -⟩ := hy.exists_mulEquiv hz
  exact ⟨e⟩

include k in
/-- In a pointed finite tensor category, semisimple or not, the family `x` is a group of simple
objects exactly when `g ↦ [x g]` is an isomorphism from `G` to the group of isomorphism classes of
simple objects, which are the units of Mathlib's monoid of isomorphism classes of objects. -/
theorem isGroupOfSimples_iff_mulEquiv [IsFiniteAbelian k C] (hC : IsPointed C) {G : Type w}
    [Group G] (x : G → C) :
    IsGroupOfSimples x ↔ ∃ e : G ≃* (Skeleton C)ˣ, ∀ g, (e g : Skeleton C) = toSkeleton (x g) := by
  have h1 := simple_unit_of_isTensor k (not_isZero_unit_of_isTensor k (C := C))
  refine ⟨fun hx => mulEquiv_units_skeleton hx h1, fun ⟨e, he⟩ => ?_⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨y, hy, hy'⟩ := (isPointed_iff_exists h1).1 hC
  have hi (g : G) : Nonempty (y (e g) ≅ x g) := Quotient.exact ((hy' (e g)).trans (he g))
  have hz := hy.comp_mulEquiv e
  refine ⟨fun g => ?_, fun X hX => ?_, fun g h => ?_, hC, hz.finite⟩
  · have := hz.simple g
    exact Simple.of_iso (hi g).some.symm
  · obtain ⟨g, ⟨i⟩, hg⟩ := hz.2.1 X hX
    exact ⟨g, ⟨i ≪≫ (hi g).some⟩, fun h ⟨j⟩ => hg h ⟨j ≪≫ (hi h).some.symm⟩⟩
  · exact ⟨((hi g).some.symm ⊗ᵢ (hi h).some.symm) ≪≫ (hz.tensor_iso g h).some ≪≫ (hi (g * h)).some⟩

end TensorCategory

section Characters

variable {k : Type u} [Field k] {A : Type u} [CommGroup A]

/-- The line on which the group `A` acts through the character `χ`. -/
noncomputable def characterLine (χ : A →* kˣ) : FDRep k A :=
  FDRep.of (V := k) ((algebraMap k (Module.End k k)).toMonoidHom.comp ((Units.coeHom k).comp χ))

/-- The line of a character is a simple representation. -/
theorem simple_characterLine (χ : A →* kˣ) : Simple (characterLine χ) :=
  fdRep_simple_of_simple_forget _ (fgModuleCat_simple_of_finrank_eq_one (Module.finrank_self k))

/-- A vector on which the group acts through a character gives a morphism from its line. -/
theorem exists_hom_characterLine (X : FDRep k A) (x : X) (χ : A →* kˣ)
    (hx : ∀ a, X.ρ a x = (χ a : k) • x) :
    ∃ f : characterLine χ ⟶ X, f.hom.hom.hom (1 : k) = x := by
  refine ⟨{ hom := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x))
            comm := fun a => ?_ }, ?_⟩
  · apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    show ((χ a : k) * 1) • x = X.ρ a ((1 : k) • x)
    rw [mul_one, one_smul, hx]
  · show (1 : k) • x = x
    rw [one_smul]

/-- Different characters have lines that are not isomorphic. -/
theorem characterLine_iso_iff {χ ψ : A →* kˣ} :
    Nonempty (characterLine χ ≅ characterLine ψ) ↔ χ = ψ := by
  refine ⟨fun ⟨e⟩ => MonoidHom.ext fun a => Units.ext ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  let l : k →ₗ[k] k := e.hom.hom.hom.hom
  have h0 : l 1 ≠ 0 := fun h0 => by
    have := simple_characterLine ψ
    exact (Simple.mono_isIso_iff_nonzero e.hom).1 inferInstance
      (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring h0)))
  have h : l ((χ a : k) * 1) = (ψ a : k) * l 1 := fdRep_hom_comm_apply e.hom a (1 : k)
  rw [← smul_eq_mul, map_smul, smul_eq_mul] at h
  exact mul_right_cancel₀ h0 h

/-- The tensor product of the lines of two characters is the line of their product. -/
theorem nonempty_characterLine_tensor_iso (χ ψ : A →* kˣ) :
    Nonempty (characterLine χ ⊗ characterLine ψ ≅ characterLine (χ * ψ)) := by
  refine ⟨Action.mkIso (λ_ (𝟙_ (FGModuleCat.{u} k))) fun a => ?_⟩
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext' fun (x y : k) => ?_
  show ((χ a : k) * x) * ((ψ a : k) * y) = ((χ a * ψ a : kˣ) : k) * (x * y)
  rw [Units.val_mul]
  ring

/-- Over an algebraically closed field every simple representation of a commutative group is the
line of a character. -/
theorem exists_iso_characterLine [IsAlgClosed k] (X : FDRep k A) [Simple X] :
    ∃ χ : A →* kˣ, Nonempty (X ≅ characterLine χ) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x => h x)))
  have key (a : A) : ∃ c : k, ∀ y : X, X.ρ a y = c • y := by
    let f : X ⟶ X :=
      { hom := Action.ρ X a
        comm := fun b => FGModuleCat.hom_ext (LinearMap.ext fun y => by
          show X.ρ a (X.ρ b y) = X.ρ b (X.ρ a y)
          rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]) }
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, fun y => (congrArg (fun g : X ⟶ X => g.hom.hom.hom y) hc).symm⟩
  choose c hc using key
  let χ : A →* k :=
    { toFun := c
      map_one' := smul_left_injective k hx (by simp [← hc])
      map_mul' := fun a b => smul_left_injective k hx (by
        simp only [← hc, map_mul, Module.End.mul_apply, mul_smul]) }
  obtain ⟨f, hf⟩ := exists_hom_characterLine X x χ.toHomUnits fun a => hc a x
  have := simple_characterLine χ.toHomUnits
  have hf0 : f ≠ 0 := fun h => hx (by rw [← hf, h]; rfl)
  have := isIso_of_hom_simple hf0
  exact ⟨_, ⟨(asIso f).symm⟩⟩

/-- Over an algebraically closed field of any characteristic the finite-dimensional representations
of a finite commutative group `A` are a pointed finite tensor category, and its group of simple
objects is the group of characters `A → kˣ`. -/
theorem isGroupOfSimples_characterLine [IsAlgClosed k] [Finite A] :
    IsFiniteAbelian k (FDRep k A) ∧ IsTensor k (FDRep k A) ∧ IsPointed (FDRep k A) ∧
      IsGroupOfSimples (characterLine : (A →* kˣ) → FDRep k A) := by
  have h : IsGroupOfSimples (characterLine : (A →* kˣ) → FDRep k A) :=
    IsGroupOfSimples.of_simple_unit (fdRep_simple_unit k A) simple_characterLine
      (fun X hX => by
        obtain ⟨χ, ⟨e⟩⟩ := exists_iso_characterLine X
        exact ⟨χ, ⟨e⟩, fun ψ ⟨e'⟩ => characterLine_iso_iff.1 ⟨e'.symm ≪≫ e⟩⟩)
      nonempty_characterLine_tensor_iso
  exact ⟨RegularRep.isFiniteAbelian k A, inferInstance, h.isPointed, h⟩

/-- If the characteristic divides the order of the group, this category is not semisimple. -/
theorem not_isSemisimple_fdRep_of_card_eq_zero [Finite A] (h : (Nat.card A : k) = 0) :
    ¬ IsSemisimple (FDRep k A) := fun _ => by
  have := Fintype.ofFinite A
  let π := RegularRep.orbitHom (𝟙_ (FDRep k A)) (1 : k)
  have hπ (v : MonoidAlgebra k A) :
      π.hom.hom.hom v = v.coeff.linearCombination k (fun _ => (1 : k)) := rfl
  have : Epi π := (Action.forget (FGModuleCat.{u} k) A).epi_of_epi_map
    ((fgModuleCat_epi_iff_surjective π.hom).2 fun c => ⟨MonoidAlgebra.single 1 c, by
      rw [hπ]; simp⟩)
  have := IsSemisimple.isSplitEpi_of_epi π
  let v : MonoidAlgebra k A := (section_ π).hom.hom.hom (1 : k)
  have hv (g : A) : Representation.leftRegular k A g v = v :=
    (fdRep_hom_comm_apply (section_ π) g (1 : k)).symm
  have h1 : π.hom.hom.hom v = (1 : k) :=
    congrArg (fun f : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) => f.hom.hom.hom (1 : k)) (IsSplitEpi.id π)
  have h0 : (Representation.leftRegular k A).norm v = 0 := by
    rw [Representation.norm, LinearMap.sum_apply, Finset.sum_congr rfl fun g _ => hv g,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, h,
      zero_smul]
  rw [Representation.leftRegular_norm_eq_zero_iff, ← hπ, h1] at h0
  exact one_ne_zero h0

end Characters

end SimpleGroupSanity

end TensorCat
