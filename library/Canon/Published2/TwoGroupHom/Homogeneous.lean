/-
Homogeneous objects of the category glued from invertible bimodule categories.
-/
import Canon.Lemmas.Links2.TwoGroupHom.GluedTensor

/-!
# Homogeneous objects of a glued category

An object of the category glued from the bimodule categories `M_g` of a homomorphism from a finite
group to the Brauer–Picard 2-group is homogeneous of degree `g` when its components in the other
degrees are zero. The tensor product of homogeneous objects is homogeneous, and is given by the
product of the components.

## Main definitions

* `Published2.TwoGroupHom.Glued.single F g`: the object of degree `g` with a given component.
* `Published2.TwoGroupHom.Glued.singleTensorIso p`: the tensor product of homogeneous objects.
-/

noncomputable section

namespace Published2.TwoGroupHom.Glued

open CategoryTheory CategoryTheory.Limits TensorCat ZeroObject

open scoped CategoryTheory.Prod

universe w v u t s

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}
  {G : Type s} [Group G] {F : TwoGroupHom S G} {g h m : G}

attribute [local instance] hasZeroObject_of_hasFiniteBiproducts

variable (F) in
open Classical in
/-- The **homogeneous object** of degree `g` of the glued category `⨁ M_g` with the component `x` in
`M_g`: the components in the other degrees are zero.

See more: bbcw-symmetry-fractionalization-defects p.165 -/
def single (g : G) : (S.toBimod (F.obj g)).carrier ⥤ F.Glued :=
  Functor.pi' fun h => if p : g = h then p ▸ 𝟭 _ else (Functor.const _).obj 0

section Single

variable {x y : (S.toBimod (F.obj g)).carrier} {X : F.Glued}

private theorem single_comp_eval : single F g ⋙ Pi.eval _ g = 𝟭 _ :=
  dif_pos rfl

/-- The component of a homogeneous object. -/
def singleIso (x : (S.toBimod (F.obj g)).carrier) : (single F g).obj x g ≅ x :=
  (eqToIso single_comp_eval).app x

@[reassoc]
theorem map_singleIso (f : x ⟶ y) :
    (single F g).map f g ≫ (singleIso y).hom = (singleIso x).hom ≫ f :=
  (eqToIso single_comp_eval).hom.naturality f

@[reassoc]
theorem singleIso_inv_map (f : x ⟶ y) :
    (singleIso x).inv ≫ (single F g).map f g = f ≫ (singleIso y).inv :=
  ((eqToIso single_comp_eval).inv.naturality f).symm

theorem isZero_single (p : g ≠ h) (x : (S.toBimod (F.obj g)).carrier) :
    IsZero ((single F g).obj x h) := by
  rw [show (single F g).obj x h = 0 by simp [single, p]]
  exact isZero_zero _

theorem single_hom_ext {a b : (single F g).obj x ⟶ X} (hab : a g = b g) : a = b := by
  funext j
  by_cases p : g = j
  · subst p
    exact hab
  · exact (isZero_single p x).eq_of_src _ _

open Classical in
/-- The morphism from a homogeneous object with a given component. -/
def singleDesc (f : x ⟶ X g) : (single F g).obj x ⟶ X := fun h =>
  if p : g = h then p ▸ ((singleIso x).hom ≫ f) else (isZero_single p x).to_ (X h)

theorem singleDesc_self (f : x ⟶ X g) : singleDesc f g = (singleIso x).hom ≫ f :=
  dif_pos rfl

theorem isIso_singleDesc (f : x ⟶ X g) [IsIso f] (hX : ∀ {h}, g ≠ h → IsZero (X h)) :
    IsIso (singleDesc f) := by
  refine (isIso_pi_iff _).2 fun j => ?_
  by_cases p : g = j
  · subst p
    rw [singleDesc_self]
    infer_instance
  · exact ⟨(hX p).to_ _, (isZero_single p x).eq_of_src _ _, (hX p).eq_of_src _ _⟩

end Single

theorem isZero_box (p : g * h = m) {x : (S.toBimod (F.obj g)).carrier}
    {y : (S.toBimod (F.obj h)).carrier} (hxy : IsZero x ∨ IsZero y) :
    IsZero (((box p).obj x).obj y) :=
  hxy.elim (fun hx => ((box p).flip.obj y).map_isZero hx) fun hy => ((box p).obj x).map_isZero hy

variable [Finite G] {X Y : F.Glued}

theorem isIso_ι (p : g * h = m) (hz : ∀ {g' h' : G} (p' : g' * h' = m), g ≠ g' →
      IsZero (((box p').obj (X g')).obj (Y h'))) : IsIso (ι X Y p) := by
  refine ⟨biproduct.π (fun p : {p : G × G // p.1 * p.2 = m} =>
    ((box p.2).obj (X p.1.1)).obj (Y p.1.2)) ⟨(g, h), p⟩, biproduct.ι_π_self _ _,
    hom_ext fun {g' h'} p' => ?_⟩
  by_cases q : g = g'
  · subst q
    obtain rfl : h' = h := mul_left_cancel (p'.trans p.symm)
    exact (biproduct.ι_π_self_assoc _ _ _).trans (Category.comp_id _).symm
  · exact (hz p' q).eq_of_src _ _

theorem isZero_tensor (hXY : ∀ {g h : G} (p : g * h = m), IsZero (((box p).obj (X g)).obj (Y h))) :
    IsZero ((tensor F).obj (X, Y) m) :=
  (IsZero.iff_id_eq_zero _).2 (hom_ext fun p => (hXY p).eq_of_src _ _)

private def singleTensorInv (p : g * h = m) :
    Functor.uncurry.obj (box p) ⋙ single F m ⟶ (single F g).prod (single F h) ⋙ tensor F where
  app X := singleDesc (((box p).map (singleIso X.1).inv).app X.2 ≫
    ((box p).obj _).map (singleIso X.2).inv ≫
      ι ((single F g).obj X.1) ((single F h).obj X.2) p)
  naturality X Y f := single_hom_ext <| by
    change ((single F m).map ((Functor.uncurry.obj (box p)).map f)) m ≫ singleDesc _ m =
      singleDesc _ m ≫ (tensor F).map ((single F g).map f.1 ×ₘ (single F h).map f.2) m
    have h1 := ((box p).map ((single F g).map f.1 g)).naturality (singleIso X.2).inv
    have h2 := ((box p).map (singleIso Y.1).inv).naturality f.2
    rw [singleDesc_self, singleDesc_self, map_singleIso_assoc, Category.assoc, Category.assoc,
      Category.assoc, ι_map, reassoc_of% h1, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      singleIso_inv_map, ← Functor.map_comp_assoc, singleIso_inv_map, Functor.map_comp,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, ← reassoc_of% h2]
    exact congrArg _ (Category.assoc _ _ _)

private theorem isIso_singleTensorInv (p : g * h = m) : IsIso (singleTensorInv (F := F) p) := by
  have (X : (S.toBimod (F.obj g)).carrier × (S.toBimod (F.obj h)).carrier) :
      IsIso ((singleTensorInv (F := F) p).app X) := by
    have : IsIso (ι ((single F g).obj X.1) ((single F h).obj X.2) p) :=
      isIso_ι p fun p' q => isZero_box p' (Or.inl (isZero_single q _))
    refine isIso_singleDesc _ fun {j} q => isZero_tensor fun {g' h'} p' => isZero_box p' ?_
    by_cases r : g = g'
    · refine Or.inr (isZero_single (fun r' => q ?_) _)
      rw [← p, ← p', r, r']
    · exact Or.inl (isZero_single r _)
  exact NatIso.isIso_of_isIso_app _

/-- The **tensor product of homogeneous objects** of the glued category: the product of an object of
degree `g` and an object of degree `h` has degree `g h`, and its component is the product `x ⊠ y` of
the components. This is a natural isomorphism.

See more: bbcw-symmetry-fractionalization-defects p.165 -/
def singleTensorIso (p : g * h = m) :
    (single F g).prod (single F h) ⋙ tensor F ≅ Functor.uncurry.obj (box p) ⋙ single F m :=
  have := isIso_singleTensorInv (F := F) p
  (asIso (singleTensorInv p)).symm

end Published2.TwoGroupHom.Glued

end
