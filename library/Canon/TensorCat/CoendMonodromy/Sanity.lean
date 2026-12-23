import Canon.TensorCat.CoendMonodromy
import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.Lemmas.TensorCat.StrandTwist
import Canon.Lemmas.TensorCat.PointedFiberMonoidal
import Canon.Lemmas.CoendAlgebra.VectCoend
import Canon.CategoryTheory.Monoidal.Ribbon.Modular
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Tests for the monodromies of the coend of `X ⊗ X∨`

`TensorCat.IsLeftMonodromy ι F i X Ω`, `TensorCat.IsRightMonodromy ι F i X Ω` and
`TensorCat.IsCoendMonodromy ι F i Ω` say that `Ω` is Lyubashenko's monodromy `Ω^l_{X,F}` of
`X ⊗ F`, `Ω^r_{F,X}` of `F ⊗ X`, or `Ω_{F,F}` of `F ⊗ F`, for the coend `F` of a braided
category `C` in the target of a monoidal functor `ι`.

General properties: every object of `C` has exactly one left and one right monodromy as soon
as `F` is the coend, because the objects of `C` have duals; the monodromy of the coend with
itself is unique, and it exists when tensoring with `F` preserves the coend, which it does when
the functor `- ⊗ F` is a left adjoint; in a symmetric category the monodromies are identities;
the monodromies of the unit object are identities; when the coend lies in a rigid category `C`
itself, the monodromy of the coend with itself is the monodromy of the universal cowedge of
`C`, and it exists.

Examples: finite-dimensional complex vector spaces, where the coend is the unit object and
every monodromy is the identity; the pointed category of a bicharacter `b` on a group `G`,
read in modules, whose coend is the free module on `G`: there the left monodromy of the object
of degree `x` multiplies the basis vector of `g` by `b(x, g) b(g, x)`, the right monodromy by
`b(-g, x) b(x, -g)`, and the monodromy of the coend with itself multiplies the tensor of the
basis vectors of `l` and `m` by `b(-l, m) b(m, -l)`.  For `b(x, y) = 2^(xy)` on `ℤ/3` with
values in `ℤ/7` these are the diagonal maps with entries `1, 4, 2` and `1, 2, 4`; they are not
identities and the left and right ones are different.  An object that is not the coend has no
monodromy.
-/

namespace TensorCat

namespace CoendMonodromySanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Limits Pointed

universe v₁ v₂ u₁ u₂ u

/-! ### Uniqueness and existence -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- The left monodromy is unique: two endomorphisms of `X ⊗ F` that are left monodromies are
equal. -/
theorem isLeftMonodromy_unique {X : C} {Ω Ω' : ι.obj X ⊗ F ⟶ ι.obj X ⊗ F}
    (h : IsLeftMonodromy ι F i X Ω) (h' : IsLeftMonodromy ι F i X Ω') : Ω = Ω' :=
  (h.1.whiskerLeft X).hom_ext fun L => (h.2 L).trans (h'.2 L).symm

/-- Every object `X` of `C` has exactly one left monodromy, as soon as `F` is the coend. -/
theorem existsUnique_isLeftMonodromy (h : IsDualCoend ι F i) (X : C) :
    ∃! Ω : ι.obj X ⊗ F ⟶ ι.obj X ⊗ F, IsLeftMonodromy ι F i X Ω := by
  obtain ⟨Ω, hΩ, -⟩ := (h.whiskerLeft X).existsUnique_endo
    (fun A B => μ ι X (A ⊗ (ᘁB : C)) ≫ ι.map (twistLeft X A (ᘁB : C)) ≫ δ ι X (A ⊗ (ᘁB : C)))
    (fun A B f => whiskerLeft_comp_μ_map_δ ι (f ▷ (ᘁB : C))
      (twistLeft_naturality_mid X f (ᘁB : C)))
    (fun A B f => whiskerLeft_comp_μ_map_δ ι (A ◁ (ᘁf))
      (twistLeft_naturality_right X A (ᘁf)))
  exact ⟨Ω, ⟨h, hΩ⟩, fun Ω' h' => isLeftMonodromy_unique h' ⟨h, hΩ⟩⟩

/-- The right monodromy is unique. -/
theorem isRightMonodromy_unique {X : C} {Ω Ω' : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X}
    (h : IsRightMonodromy ι F i X Ω) (h' : IsRightMonodromy ι F i X Ω') : Ω = Ω' :=
  (h.1.whiskerRight X).hom_ext fun L => (h.2 L).trans (h'.2 L).symm

/-- Every object `X` of `C` has exactly one right monodromy, as soon as `F` is the coend. -/
theorem existsUnique_isRightMonodromy (h : IsDualCoend ι F i) (X : C) :
    ∃! Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X, IsRightMonodromy ι F i X Ω := by
  obtain ⟨Ω, hΩ, -⟩ := (h.whiskerRight X).existsUnique_endo
    (fun A B => μ ι (A ⊗ (ᘁB : C)) X ≫ ι.map (twistRight A (ᘁB : C) X) ≫ δ ι (A ⊗ (ᘁB : C)) X)
    (fun A B f => whiskerRight_comp_μ_map_δ ι (f ▷ (ᘁB : C))
      (twistRight_naturality_left f (ᘁB : C) X))
    (fun A B f => whiskerRight_comp_μ_map_δ ι (A ◁ (ᘁf))
      (twistRight_naturality_mid A (ᘁf) X))
  exact ⟨Ω, ⟨h, hΩ⟩, fun Ω' h' => isRightMonodromy_unique h' ⟨h, hΩ⟩⟩

omit [BraidedCategory C] in
/-- When tensoring with `F` on the right preserves the coend, the morphisms out of `F ⊗ F` are
determined by their restrictions along the morphisms `i_L ⊗ i_M`. -/
theorem tensorHom_hom_ext (h : IsDualCoend ι F i)
    (hR : IsDualCoend (ι ⋙ tensorRight F) (F ⊗ F) fun L => i L ▷ F) {Z : D}
    {a b : F ⊗ F ⟶ Z} (hab : ∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) : a = b := by
  refine hR.hom_ext fun L => (h.whiskerLeft (L ⊗ (ᘁL : C))).hom_ext fun M => ?_
  have := hab L M
  rw [tensorHom_def', Category.assoc, Category.assoc] at this
  exact this

/-- The monodromy of the coend with itself is unique. -/
theorem isCoendMonodromy_unique {Ω Ω' : F ⊗ F ⟶ F ⊗ F} (h : IsCoendMonodromy ι F i Ω)
    (h' : IsCoendMonodromy ι F i Ω') : Ω = Ω' :=
  h.2.1 _ _ fun L M => (h.2.2 L M).trans (h'.2.2 L M).symm

/-- The monodromy of the coend with itself exists and is unique when tensoring with `F` on the
right preserves the coend. -/
theorem existsUnique_isCoendMonodromy (h : IsDualCoend ι F i)
    (hR : IsDualCoend (ι ⋙ tensorRight F) (F ⊗ F) fun L => i L ▷ F) :
    ∃! Ω : F ⊗ F ⟶ F ⊗ F, IsCoendMonodromy ι F i Ω := by
  have h1 : ∀ A B : C, ∃ Ψ : ι.obj (A ⊗ B) ⊗ F ⟶ ι.obj (A ⊗ B) ⊗ F, ∀ M : C,
      ι.obj (A ⊗ B) ◁ i M ≫ Ψ =
        (μ ι (A ⊗ B) (M ⊗ (ᘁM : C)) ≫ ι.map (twistMid A B M (ᘁM : C)) ≫
          δ ι (A ⊗ B) (M ⊗ (ᘁM : C))) ≫ ι.obj (A ⊗ B) ◁ i M := fun A B =>
    ((h.whiskerLeft (A ⊗ B)).existsUnique_endo
      (fun M N => μ ι (A ⊗ B) (M ⊗ (ᘁN : C)) ≫ ι.map (twistMid A B M (ᘁN : C)) ≫
        δ ι (A ⊗ B) (M ⊗ (ᘁN : C)))
      (fun M N f => whiskerLeft_comp_μ_map_δ ι (f ▷ (ᘁN : C))
        (twistMid_naturality_third A B f (ᘁN : C)))
      (fun M N f => whiskerLeft_comp_μ_map_δ ι (M ◁ (ᘁf))
        (twistMid_naturality_fourth A B M (ᘁf)))).exists
  choose Ψ hΨ using h1
  obtain ⟨Ω, hΩ, -⟩ := hR.existsUnique_endo (fun A B => Ψ A (ᘁB : C))
    (fun A B f => (h.whiskerLeft (A ⊗ (ᘁB : C))).hom_ext fun M => by
      change ι.obj (A ⊗ (ᘁB : C)) ◁ i M ≫ ι.map (f ▷ (ᘁB : C)) ▷ F ≫ Ψ B (ᘁB : C) =
        ι.obj (A ⊗ (ᘁB : C)) ◁ i M ≫ Ψ A (ᘁB : C) ≫ ι.map (f ▷ (ᘁB : C)) ▷ F
      rw [whisker_exchange_assoc, hΨ, reassoc_of% hΨ A (ᘁB : C) M, whisker_exchange]
      simp only [Category.assoc]
      rw [reassoc_of% whiskerRight_comp_μ_map_δ ι (f ▷ (ᘁB : C))
        (twistMid_naturality_first f (ᘁB : C) M (ᘁM : C))])
    (fun A B f => (h.whiskerLeft (A ⊗ (ᘁB : C))).hom_ext fun M => by
      change ι.obj (A ⊗ (ᘁB : C)) ◁ i M ≫ ι.map (A ◁ (ᘁf)) ▷ F ≫ Ψ A (ᘁA : C) =
        ι.obj (A ⊗ (ᘁB : C)) ◁ i M ≫ Ψ A (ᘁB : C) ≫ ι.map (A ◁ (ᘁf)) ▷ F
      rw [whisker_exchange_assoc, hΨ, reassoc_of% hΨ A (ᘁB : C) M, whisker_exchange]
      simp only [Category.assoc]
      rw [reassoc_of% whiskerRight_comp_μ_map_δ ι (A ◁ (ᘁf))
        (twistMid_naturality_second A (ᘁf) M (ᘁM : C))])
  have hlaw : IsCoendMonodromy ι F i Ω := ⟨h, fun Z a b hab => tensorHom_hom_ext h hR hab,
    fun L M => by
      change (i L ⊗ₘ i M) ≫ Ω =
        (μ ι (L ⊗ (ᘁL : C)) (M ⊗ (ᘁM : C)) ≫ ι.map (twistMid L (ᘁL : C) M (ᘁM : C)) ≫
          δ ι (L ⊗ (ᘁL : C)) (M ⊗ (ᘁM : C))) ≫ (i L ⊗ₘ i M)
      rw [tensorHom_def', Category.assoc, hΩ, reassoc_of% hΨ L (ᘁL : C) M]
      simp only [Category.assoc]⟩
  exact ⟨Ω, hlaw, fun Ω' h' => isCoendMonodromy_unique h' hlaw⟩

/-- The monodromy of the coend with itself exists and is unique when the functor `- ⊗ F` of
`Ĉ` is a left adjoint, as it is when `Ĉ` is closed. -/
theorem existsUnique_isCoendMonodromy_of_adjunction (h : IsDualCoend ι F i) {G : D ⥤ D}
    (adj : tensorRight F ⊣ G) : ∃! Ω : F ⊗ F ⟶ F ⊗ F, IsCoendMonodromy ι F i Ω :=
  existsUnique_isCoendMonodromy h (h.comp_of_adjunction adj)

/-- The left monodromy of the unit object is the identity: braiding with the unit object
does nothing. -/
theorem isLeftMonodromy_unit (h : IsDualCoend ι F i) : IsLeftMonodromy ι F i (𝟙_ C) (𝟙 _) :=
  ⟨h, fun L => by simp [onTensor, braiding_tensorUnit_left, braiding_tensorUnit_right]⟩

/-- The right monodromy of the unit object is the identity. -/
theorem isRightMonodromy_unit (h : IsDualCoend ι F i) : IsRightMonodromy ι F i (𝟙_ C) (𝟙 _) :=
  ⟨h, fun L => by simp [onTensor, braiding_tensorUnit_left, braiding_tensorUnit_right]⟩

end General

/-! ### Symmetric categories -/

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- In a symmetric category the left monodromy is the identity, and nothing else is. -/
theorem isLeftMonodromy_iff_of_symmetric (h : IsDualCoend ι F i) (X : C)
    (Ω : ι.obj X ⊗ F ⟶ ι.obj X ⊗ F) : IsLeftMonodromy ι F i X Ω ↔ Ω = 𝟙 _ := by
  have hid : IsLeftMonodromy ι F i X (𝟙 _) := ⟨h, fun L => by simp [onTensor]⟩
  exact ⟨fun hΩ => isLeftMonodromy_unique hΩ hid, fun hΩ => hΩ ▸ hid⟩

/-- In a symmetric category the right monodromy is the identity, and nothing else is. -/
theorem isRightMonodromy_iff_of_symmetric (h : IsDualCoend ι F i) (X : C)
    (Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X) : IsRightMonodromy ι F i X Ω ↔ Ω = 𝟙 _ := by
  have hid : IsRightMonodromy ι F i X (𝟙 _) := ⟨h, fun L => by simp [onTensor]⟩
  exact ⟨fun hΩ => isRightMonodromy_unique hΩ hid, fun hΩ => hΩ ▸ hid⟩

/-- In a symmetric category a monodromy of the coend with itself is the identity. -/
theorem eq_id_of_isCoendMonodromy_of_symmetric {Ω : F ⊗ F ⟶ F ⊗ F}
    (h : IsCoendMonodromy ι F i Ω) : Ω = 𝟙 _ :=
  h.2.1 _ _ fun L M => by rw [h.2.2 L M]; simp [onTensor]

/-- In a symmetric category in which tensoring with `F` on the right preserves the coend, the
monodromy of the coend with itself is the identity, and nothing else is. -/
theorem isCoendMonodromy_iff_of_symmetric (h : IsDualCoend ι F i)
    (hR : IsDualCoend (ι ⋙ tensorRight F) (F ⊗ F) fun L => i L ▷ F) (Ω : F ⊗ F ⟶ F ⊗ F) :
    IsCoendMonodromy ι F i Ω ↔ Ω = 𝟙 _ := by
  refine ⟨eq_id_of_isCoendMonodromy_of_symmetric, fun hΩ => ?_⟩
  subst hΩ
  exact ⟨h, fun Z a b hab => tensorHom_hom_ext h hR hab, fun L M => by simp [onTensor]⟩

end Symmetric

/-! ### The coend inside the category -/

section Identity

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C]

/-- For the identity functor of a rigid category, so that the coend lies in `C` itself, the
monodromy of the coend with itself is the morphism that double-braids `X∨` with `Y` on the legs
`i_X ⊗ i_Y` of a universal cowedge: there the morphisms `i_L ⊗ i_M` always determine the morphisms
out of `F ⊗ F`. -/
theorem isCoendMonodromy_id_iff (c : Cowedge (leftDualBifunctor C))
    (Ω : c.pt ⊗ c.pt ⟶ c.pt ⊗ c.pt) :
    IsCoendMonodromy (𝟭 C) c.pt (fun L => c.π L) Ω ↔
      Nonempty (IsColimit c) ∧ ∀ X Y : C, (c.π X ⊗ₘ c.π Y) ≫ Ω =
        (α_ X (ᘁX) (Y ⊗ (ᘁY))).hom ≫ X ◁ (α_ (ᘁX) Y (ᘁY)).inv ≫
          X ◁ (((β_ (ᘁX) Y).hom ≫ (β_ Y (ᘁX)).hom) ▷ (ᘁY)) ≫ X ◁ (α_ (ᘁX) Y (ᘁY)).hom ≫
            (α_ X (ᘁX) (Y ⊗ (ᘁY))).inv ≫ (c.π X ⊗ₘ c.π Y) := by
  constructor
  · intro h
    refine ⟨(isDualCoend_id_iff_isColimit c).mp h.1, fun L M => ?_⟩
    exact (h.2.2 L M).trans (by simp [onTensor])
  · rintro ⟨hc, hΩ⟩
    have h := (isDualCoend_id_iff_isColimit c).mpr hc
    refine ⟨h, fun Z a b hab => tensorHom_hom_ext h
      (h.comp_of_adjunction (tensorRightAdjunction c.pt c.ptᘁ)) hab, fun L M => ?_⟩
    exact (hΩ L M).trans (by simp [onTensor]; rfl)

/-- In a rigid braided category whose coend lies in the category, the coend has exactly one
monodromy with itself. -/
theorem existsUnique_isCoendMonodromy_id (c : Cowedge (leftDualBifunctor C))
    (hc : IsColimit c) :
    ∃! Ω : c.pt ⊗ c.pt ⟶ c.pt ⊗ c.pt, IsCoendMonodromy (𝟭 C) c.pt (fun L => c.π L) Ω :=
  existsUnique_isCoendMonodromy_of_adjunction ((isDualCoend_id_iff_isColimit c).mpr ⟨hc⟩)
    (tensorRightAdjunction c.pt c.ptᘁ)

end Identity

/-! ### Finite-dimensional complex vector spaces -/

section Vect

open CategoryTheory.VectCoend

attribute [local instance] rigidV

/-- On finite-dimensional complex vector spaces the coend is the unit object with the
evaluations `L ⊗ L∨ ⟶ 𝟙`, and the left monodromy of every object is the identity, and nothing
else is. -/
theorem isLeftMonodromy_vect_iff (X : FGModuleCat ℂ)
    (Ω : X ⊗ 𝟙_ (FGModuleCat ℂ) ⟶ X ⊗ 𝟙_ (FGModuleCat ℂ)) :
    IsLeftMonodromy (𝟭 (FGModuleCat ℂ)) (𝟙_ (FGModuleCat ℂ)) (fun L => ε_ (ᘁL) L) X Ω ↔
      Ω = 𝟙 _ :=
  isLeftMonodromy_iff_of_symmetric
    ((isDualCoend_id_iff_isColimit cowedgeV).mpr ⟨isColimit_cowedgeV⟩) X Ω

/-- On finite-dimensional complex vector spaces the right monodromy of every object is the
identity, and nothing else is. -/
theorem isRightMonodromy_vect_iff (X : FGModuleCat ℂ)
    (Ω : 𝟙_ (FGModuleCat ℂ) ⊗ X ⟶ 𝟙_ (FGModuleCat ℂ) ⊗ X) :
    IsRightMonodromy (𝟭 (FGModuleCat ℂ)) (𝟙_ (FGModuleCat ℂ)) (fun L => ε_ (ᘁL) L) X Ω ↔
      Ω = 𝟙 _ :=
  isRightMonodromy_iff_of_symmetric
    ((isDualCoend_id_iff_isColimit cowedgeV).mpr ⟨isColimit_cowedgeV⟩) X Ω

/-- On finite-dimensional complex vector spaces the monodromy of the coend with itself is the
identity, and nothing else is. -/
theorem isCoendMonodromy_vect_iff
    (Ω : 𝟙_ (FGModuleCat ℂ) ⊗ 𝟙_ (FGModuleCat ℂ) ⟶ 𝟙_ (FGModuleCat ℂ) ⊗ 𝟙_ (FGModuleCat ℂ)) :
    IsCoendMonodromy (𝟭 (FGModuleCat ℂ)) (𝟙_ (FGModuleCat ℂ)) (fun L => ε_ (ᘁL) L) Ω ↔
      Ω = 𝟙 _ :=
  have h := (isDualCoend_id_iff_isColimit cowedgeV).mpr ⟨isColimit_cowedgeV⟩
  isCoendMonodromy_iff_of_symmetric h
    (h.comp_of_adjunction (tensorRightAdjunction (𝟙_ V) (𝟙_ V)ᘁ)) Ω

end Vect

/-! ### The pointed category of a bicharacter, read in modules

The functor `fiber b` sends every object of the pointed category of the bicharacter `b` on `G`
to the module `R` and a morphism to the multiplication by its scalar.  The coend is the free
module on `G`, and `i_L` is the basis vector of the degree of `L`. -/

section PointedModel

attribute [local instance] Pointed.rigidCategory Pointed.fiberMonoidal

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of a bicharacter `b`, read in modules, the endomorphism of
`X ⊗ F` that multiplies the basis vector of `g` by `c g` is the left monodromy of the object
of degree `x` exactly when `c g = b(x, g) b(g, x)` for every `g`. -/
theorem isLeftMonodromy_fiber_iff (x : Pointed b) (c : G → R) :
    IsLeftMonodromy (fiber b) (ModuleCat.of R (G →₀ R))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) x
        ((fiber b).obj x ◁ ModuleCat.ofHom
          (Finsupp.lsum R fun g => c g • (Finsupp.lsingle g : R →ₗ[R] G →₀ R))) ↔
      ∀ g : G, c g = (b.toFun x.deg g : R) * b.toFun g x.deg := by
  change IsLeftMonodromy (fiber b) (ModuleCat.of R (G →₀ R)) coendLeg x
    ((fiber b).obj x ◁ ModuleCat.ofHom (diag c)) ↔ _
  constructor
  · intro h g
    have h1 := h.2 ⟨g⟩
    rw [whiskerLeft_coendLeg_comp_diag] at h1
    change _ = (μ (fiber b) x _ ≫ (fiber b).map (twistLeft x ⟨g⟩ (ᘁ(⟨g⟩ : Pointed b))) ≫
      δ (fiber b) x _) ≫ _ at h1
    rw [μ_map_δ_fiber_comp, scalar_twistLeft] at h1
    exact smul_whiskerLeft_coendLeg_injective x ⟨g⟩ h1
  · intro hc
    refine ⟨isDualCoend_fiber, fun L => ?_⟩
    rw [whiskerLeft_coendLeg_comp_diag]
    change _ = (μ (fiber b) x _ ≫ (fiber b).map (twistLeft x L (ᘁL : Pointed b)) ≫
      δ (fiber b) x _) ≫ _
    rw [μ_map_δ_fiber_comp, scalar_twistLeft, hc]

/-- In the pointed category of a bicharacter `b`, read in modules, the endomorphism of
`F ⊗ X` that multiplies the basis vector of `g` by `c g` is the right monodromy of the object
of degree `x` exactly when `c g = b(-g, x) b(x, -g)` for every `g`: the strand `L∨`, of degree
`-g`, is the one braided with `X`. -/
theorem isRightMonodromy_fiber_iff (x : Pointed b) (c : G → R) :
    IsRightMonodromy (fiber b) (ModuleCat.of R (G →₀ R))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) x
        (ModuleCat.ofHom (Finsupp.lsum R fun g => c g • (Finsupp.lsingle g : R →ₗ[R] G →₀ R)) ▷
          (fiber b).obj x) ↔
      ∀ g : G, c g = (b.toFun (-g) x.deg : R) * b.toFun x.deg (-g) := by
  change IsRightMonodromy (fiber b) (ModuleCat.of R (G →₀ R)) coendLeg x
    (ModuleCat.ofHom (diag c) ▷ (fiber b).obj x) ↔ _
  constructor
  · intro h g
    have h1 := h.2 ⟨g⟩
    rw [coendLeg_whiskerRight_comp_diag] at h1
    change _ = (μ (fiber b) _ x ≫ (fiber b).map (twistRight ⟨g⟩ (ᘁ(⟨g⟩ : Pointed b)) x) ≫
      δ (fiber b) _ x) ≫ _ at h1
    rw [μ_map_δ_fiber_comp, scalar_twistRight, deg_leftDual] at h1
    exact smul_coendLeg_whiskerRight_injective ⟨g⟩ x h1
  · intro hc
    refine ⟨isDualCoend_fiber, fun L => ?_⟩
    rw [coendLeg_whiskerRight_comp_diag]
    change _ = (μ (fiber b) _ x ≫ (fiber b).map (twistRight L (ᘁL : Pointed b) x) ≫
      δ (fiber b) _ x) ≫ _
    rw [μ_map_δ_fiber_comp, scalar_twistRight, deg_leftDual, hc]

/-- In the pointed category of a bicharacter `b`, read in modules, a left monodromy of the
object of degree `x` multiplies the vector `1 ⊗ e_g` of `X ⊗ F = R ⊗ R[G]` by
`b(x, g) b(g, x)`. -/
theorem isLeftMonodromy_fiber_apply {x : Pointed b}
    {Ω : (fiber b).obj x ⊗ ModuleCat.of R (G →₀ R) ⟶ (fiber b).obj x ⊗ ModuleCat.of R (G →₀ R)}
    (h : IsLeftMonodromy (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) x Ω) (g : G) :
    Ω.hom ((1 : R) ⊗ₜ[R] (Finsupp.single g 1 : G →₀ R)) =
      ((b.toFun x.deg g : R) * b.toFun g x.deg) •
        ((1 : R) ⊗ₜ[R] (Finsupp.single g 1 : G →₀ R)) := by
  have h1 := h.2 ⟨g⟩
  change (fiber b).obj x ◁ coendLeg ⟨g⟩ ≫ Ω =
    (μ (fiber b) x _ ≫ (fiber b).map (twistLeft x ⟨g⟩ (ᘁ(⟨g⟩ : Pointed b))) ≫
      δ (fiber b) x _) ≫ (fiber b).obj x ◁ coendLeg ⟨g⟩ at h1
  rw [μ_map_δ_fiber_comp, scalar_twistLeft] at h1
  exact congrArg (fun p : (fiber b).obj x ⊗ ModuleCat.of R R ⟶
    (fiber b).obj x ⊗ ModuleCat.of R (G →₀ R) => p.hom ((1 : R) ⊗ₜ[R] (1 : R))) h1

/-- In the pointed category of a bicharacter `b`, read in modules, a right monodromy of the
object of degree `x` multiplies the vector `e_g ⊗ 1` of `F ⊗ X = R[G] ⊗ R` by
`b(-g, x) b(x, -g)`. -/
theorem isRightMonodromy_fiber_apply {x : Pointed b}
    {Ω : ModuleCat.of R (G →₀ R) ⊗ (fiber b).obj x ⟶ ModuleCat.of R (G →₀ R) ⊗ (fiber b).obj x}
    (h : IsRightMonodromy (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) x Ω) (g : G) :
    Ω.hom ((Finsupp.single g 1 : G →₀ R) ⊗ₜ[R] (1 : R)) =
      ((b.toFun (-g) x.deg : R) * b.toFun x.deg (-g)) •
        ((Finsupp.single g 1 : G →₀ R) ⊗ₜ[R] (1 : R)) := by
  have h1 := h.2 ⟨g⟩
  change coendLeg ⟨g⟩ ▷ (fiber b).obj x ≫ Ω =
    (μ (fiber b) _ x ≫ (fiber b).map (twistRight ⟨g⟩ (ᘁ(⟨g⟩ : Pointed b)) x) ≫
      δ (fiber b) _ x) ≫ coendLeg ⟨g⟩ ▷ (fiber b).obj x at h1
  rw [μ_map_δ_fiber_comp, scalar_twistRight, deg_leftDual] at h1
  exact congrArg (fun p : ModuleCat.of R R ⊗ (fiber b).obj x ⟶
    ModuleCat.of R (G →₀ R) ⊗ (fiber b).obj x => p.hom ((1 : R) ⊗ₜ[R] (1 : R))) h1

/-- In the pointed category of a bicharacter `b`, read in modules, a monodromy of the coend
with itself multiplies the vector `e_l ⊗ e_m` of `F ⊗ F = R[G] ⊗ R[G]` by `b(-l, m) b(m, -l)`:
the strand `L∨`, of degree `-l`, is braided with the strand `M`. -/
theorem isCoendMonodromy_fiber_apply
    {Ω : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶
      ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R)}
    (h : IsCoendMonodromy (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) Ω) (l m : G) :
    Ω.hom ((Finsupp.single l 1 : G →₀ R) ⊗ₜ[R] (Finsupp.single m 1 : G →₀ R)) =
      ((b.toFun (-l) m : R) * b.toFun m (-l)) •
        ((Finsupp.single l 1 : G →₀ R) ⊗ₜ[R] (Finsupp.single m 1 : G →₀ R)) := by
  have h1 := h.2.2 ⟨l⟩ ⟨m⟩
  change (coendLeg ⟨l⟩ ⊗ₘ coendLeg ⟨m⟩) ≫ Ω = (μ (fiber b) _ _ ≫
    (fiber b).map (twistMid ⟨l⟩ (ᘁ(⟨l⟩ : Pointed b)) ⟨m⟩ (ᘁ(⟨m⟩ : Pointed b))) ≫
      δ (fiber b) _ _) ≫ (coendLeg ⟨l⟩ ⊗ₘ coendLeg ⟨m⟩) at h1
  rw [μ_map_δ_fiber_comp, scalar_twistMid, deg_leftDual] at h1
  exact congrArg (fun p : ModuleCat.of R R ⊗ ModuleCat.of R R ⟶
    ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) => p.hom ((1 : R) ⊗ₜ[R] (1 : R))) h1

/-- In the pointed category of a bicharacter, read in modules, the coend has exactly one
monodromy with itself: the category of modules is closed. -/
theorem existsUnique_isCoendMonodromy_fiber :
    ∃! Ω : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶
        ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R),
      IsCoendMonodromy (fiber b) (ModuleCat.of R (G →₀ R))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) Ω :=
  existsUnique_isCoendMonodromy_of_adjunction isDualCoend_fiber
    ((ihom.adjunction _).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight _))

end PointedModel

/-! ### The bicharacter `2^(xy)` on `ℤ/3` with values in `ℤ/7` -/

section Three

attribute [local instance] Pointed.rigidCategory Pointed.fiberMonoidal

/-- For `b(x, y) = 2^(xy)` on `ℤ/3` with values in `ℤ/7`, the left monodromy of the object of
degree `1` is the diagonal map with entries `1, 4, 2`: the basis vector of `g` is multiplied by
`b(1, g) b(g, 1) = 4^g`. -/
theorem isLeftMonodromy_bicharThree :
    (∀ x y : ZMod 3, (bicharThree.toFun x y : ZMod 7) = 2 ^ (x.val * y.val)) ∧
      IsLeftMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ⟨1⟩
        ((fiber bicharThree).obj ⟨1⟩ ◁ ModuleCat.ofHom (Finsupp.lsum (ZMod 7) fun g : ZMod 3 =>
          (4 : ZMod 7) ^ g.val • (Finsupp.lsingle g : ZMod 7 →ₗ[ZMod 7] ZMod 3 →₀ ZMod 7))) :=
  ⟨by decide, (isLeftMonodromy_fiber_iff _ _).mpr (by decide)⟩

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the right monodromy of the object of degree `1` is the
diagonal map with entries `1, 2, 4`, the inverse of the left one: the basis vector of `g` is
multiplied by `b(-g, 1) b(1, -g) = 2^g`. -/
theorem isRightMonodromy_bicharThree :
    (∀ x y : ZMod 3, (bicharThree.toFun x y : ZMod 7) = 2 ^ (x.val * y.val)) ∧
      IsRightMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ⟨1⟩
        (ModuleCat.ofHom (Finsupp.lsum (ZMod 7) fun g : ZMod 3 =>
          (2 : ZMod 7) ^ g.val • (Finsupp.lsingle g : ZMod 7 →ₗ[ZMod 7] ZMod 3 →₀ ZMod 7)) ▷
            (fiber bicharThree).obj ⟨1⟩) :=
  ⟨by decide, (isRightMonodromy_fiber_iff _ _).mpr (by decide)⟩

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the diagonal map with entries `1, 2, 4` is not the left
monodromy of the object of degree `1`: the left and right monodromies are different. -/
theorem not_isLeftMonodromy_bicharThree_inv :
    ¬ IsLeftMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ⟨1⟩
      ((fiber bicharThree).obj ⟨1⟩ ◁ ModuleCat.ofHom (Finsupp.lsum (ZMod 7) fun g : ZMod 3 =>
        (2 : ZMod 7) ^ g.val • (Finsupp.lsingle g : ZMod 7 →ₗ[ZMod 7] ZMod 3 →₀ ZMod 7))) :=
  fun h => absurd ((isLeftMonodromy_fiber_iff _ _).mp h 1) (by decide)

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the diagonal map with entries `1, 4, 2` is not the right
monodromy of the object of degree `1`. -/
theorem not_isRightMonodromy_bicharThree_inv :
    ¬ IsRightMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ⟨1⟩
      (ModuleCat.ofHom (Finsupp.lsum (ZMod 7) fun g : ZMod 3 =>
        (4 : ZMod 7) ^ g.val • (Finsupp.lsingle g : ZMod 7 →ₗ[ZMod 7] ZMod 3 →₀ ZMod 7)) ▷
          (fiber bicharThree).obj ⟨1⟩) :=
  fun h => absurd ((isRightMonodromy_fiber_iff _ _).mp h 1) (by decide)

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the identity is not the left monodromy of the object of
degree `1`: the category is not symmetric. -/
theorem not_isLeftMonodromy_bicharThree_id :
    ¬ IsLeftMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ⟨1⟩ (𝟙 _) := fun h =>
  absurd (smul_one_tmul_single_injective (1 : ZMod 3)
    ((one_smul (ZMod 7) _).trans (isLeftMonodromy_fiber_apply h 1))) (by decide)

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the identity is not the right monodromy of the object of
degree `1`. -/
theorem not_isRightMonodromy_bicharThree_id :
    ¬ IsRightMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ⟨1⟩ (𝟙 _) := fun h =>
  absurd (smul_single_tmul_one_injective (1 : ZMod 3)
    ((one_smul (ZMod 7) _).trans (isRightMonodromy_fiber_apply h 1))) (by decide)

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the coend has a monodromy with itself, and it multiplies
the tensor square `e₁ ⊗ e₁` of the basis vector of `1` by `b(-1, 1) b(1, -1) = 2`. -/
theorem exists_isCoendMonodromy_bicharThree :
    ∃ Ω : ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⊗ ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⟶
        ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) ⊗ ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7),
      IsCoendMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
          (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) Ω ∧
        Ω.hom ((Finsupp.single 1 1 : ZMod 3 →₀ ZMod 7) ⊗ₜ[ZMod 7]
            (Finsupp.single 1 1 : ZMod 3 →₀ ZMod 7)) =
          (2 : ZMod 7) • ((Finsupp.single 1 1 : ZMod 3 →₀ ZMod 7) ⊗ₜ[ZMod 7]
            (Finsupp.single 1 1 : ZMod 3 →₀ ZMod 7)) := by
  obtain ⟨Ω, hΩ, -⟩ := existsUnique_isCoendMonodromy_fiber (b := bicharThree)
  refine ⟨Ω, hΩ, ?_⟩
  rw [isCoendMonodromy_fiber_apply hΩ]
  congr 1

/-- For `b(x, y) = 2^(xy)` on `ℤ/3`, the identity is not the monodromy of the coend with
itself. -/
theorem not_isCoendMonodromy_bicharThree_id :
    ¬ IsCoendMonodromy (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) (𝟙 _) := fun h =>
  absurd (smul_single_tmul_single_injective (1 : ZMod 3) (1 : ZMod 3)
    ((one_smul (ZMod 7) _).trans (isCoendMonodromy_fiber_apply h 1 1))) (by decide)

end Three

/-! ### An object that is not the coend -/

section NotCoend

attribute [local instance] Pointed.rigidCategory Pointed.fiberMonoidal

/-- For the trivial bicharacter on `ℤ/2`, the free module on `ℤ/2` with one more basis vector,
which receives the same basis vectors, is not the coend, and the identity is not a left
monodromy on it, although the identity satisfies the equation of the left monodromy. -/
theorem not_isLeftMonodromy_fiber_option (x : Pointed bicharTwo) :
    ¬ IsLeftMonodromy (fiber bicharTwo) (ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle (some L.deg))) x (𝟙 _) := fun h =>
  haveI : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by decide)
  not_isDualCoend_fiber_some h.1

/-- The identity is not a right monodromy on the free module with one more basis vector, which
is not the coend. -/
theorem not_isRightMonodromy_fiber_option (x : Pointed bicharTwo) :
    ¬ IsRightMonodromy (fiber bicharTwo) (ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle (some L.deg))) x (𝟙 _) := fun h =>
  haveI : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by decide)
  not_isDualCoend_fiber_some h.1

/-- The identity is not a monodromy of the zero module with itself: the zero module is not
the coend, although the morphisms out of its tensor square are determined by their
restrictions and the identity satisfies the equations of the monodromy. -/
theorem not_isCoendMonodromy_fiber_zero :
    ¬ IsCoendMonodromy (fiber bicharTwo) (ModuleCat.of (ZMod 7) PUnit.{1}) (fun _ => 0)
      (𝟙 _) := fun h =>
  haveI : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by decide)
  not_isDualCoend_fiber_zero h.1

end NotCoend

end CoendMonodromySanity

end TensorCat
