/-
Tests for `Canon.Published2.TwoGroupHom.Homogeneous`.
-/
import Canon.Lemmas.Links2.TwoGroupHom.Pointed
import Canon.Published2.TwoGroupHom.Homogeneous

/-!
# Tests for homogeneous objects of a glued category

* The objects of `M_g` are the objects of the glued category whose other components are zero, with
  all morphisms between them.
* There is no morphism between objects of different degrees except zero.
* Over vector spaces a homogeneous object has the dimension of its component in its degree.
* The isomorphism of the tensor product of homogeneous objects with the object of the product is the
  identity on the only summand that is not zero.
-/

noncomputable section

namespace Published2.HomogeneousSanity

open CategoryTheory CategoryTheory.Limits TensorCat groupCohomology TwoGroupHom TwoGroupHom.Glued

universe w v u t s

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}
  {G : Type s} [Group G] (F : TwoGroupHom S G) {g h m : G}

/-- The objects that are isomorphic to a homogeneous object of degree `g` are those whose other
components are zero. -/
theorem nonempty_iso_single_iff (X : F.Glued) (x : (S.toBimod (F.obj g)).carrier) :
    Nonempty (X ≅ (single F g).obj x) ↔ Nonempty (X g ≅ x) ∧ ∀ h, g ≠ h → IsZero (X h) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨(Pi.eval _ g).mapIso e ≪≫ singleIso x⟩, fun h p =>
      (isZero_single p x).of_iso ((Pi.eval _ h).mapIso e)⟩
  · rintro ⟨⟨e⟩, hX⟩
    have := isIso_singleDesc (X := X) e.inv fun {h} p => hX h p
    exact ⟨(asIso (singleDesc e.inv)).symm⟩

/-- The morphisms between homogeneous objects of the same degree. -/
theorem single_full_faithful : (single F g).Full ∧ (single F g).Faithful := by
  refine ⟨⟨fun {x y} f => ⟨(singleIso x).inv ≫ f g ≫ (singleIso y).hom, single_hom_ext ?_⟩⟩,
    ⟨fun {x y a b} hab => ?_⟩⟩
  · rw [← cancel_mono (singleIso y).hom, map_singleIso, Iso.hom_inv_id_assoc]
  · rw [← cancel_epi (singleIso x).hom, ← map_singleIso, ← map_singleIso, hab]

/-- The morphisms between homogeneous objects of different degrees. -/
theorem subsingleton_hom_single (p : g ≠ h) (x : (S.toBimod (F.obj g)).carrier)
    (y : (S.toBimod (F.obj h)).carrier) :
    Subsingleton ((single F g).obj x ⟶ (single F h).obj y) :=
  ⟨fun a b => single_hom_ext ((isZero_single p.symm y).eq_of_tgt (a g) (b g))⟩

/-- The isomorphism for the tensor product of homogeneous objects is the identity on the summand
`x ⊠ y`. -/
theorem ι_singleTensorIso [Finite G] (p : g * h = m) (x : (S.toBimod (F.obj g)).carrier)
    (y : (S.toBimod (F.obj h)).carrier) :
    ι ((single F g).obj x) ((single F h).obj y) p ≫ (singleTensorIso p).hom.app (x, y) m ≫
        (singleIso (((box p).obj x).obj y)).hom =
      ((box p).map (singleIso x).hom).app _ ≫ ((box p).obj x).map (singleIso y).hom := by
  have h1 : (singleTensorIso p).inv.app (x, y) m = (singleIso (((box p).obj x).obj y)).hom ≫
      ((box p).map (singleIso x).inv).app y ≫ ((box p).obj _).map (singleIso y).inv ≫ ι _ _ p :=
    singleDesc_self _
  have h2 : (singleTensorIso p).inv.app (x, y) m ≫ (singleTensorIso p).hom.app (x, y) m = 𝟙 _ :=
    congrFun ((singleTensorIso (F := F) p).inv_hom_id_app (x, y)) m
  let i := ((box p).mapIso (singleIso x)).app ((single F h).obj y h) ≪≫
    ((box p).obj x).mapIso (singleIso y)
  refine (Iso.inv_comp_eq_id i).1 ?_
  have h3 : i.inv = ((box p).map (singleIso x).inv).app y ≫ ((box p).obj _).map (singleIso y).inv :=
    ((box p).map (singleIso x).inv).naturality (singleIso y).inv
  rw [h1] at h2
  rw [h3, ← cancel_epi (singleIso (((box p).obj x).obj y)).hom]
  simpa using h2 =≫ (singleIso (((box p).obj x).obj y)).hom

end General

/-- The dimensions of the components of a homogeneous object. -/
theorem vectDim_single {G : Type} [Group G] [DecidableEq G] (ω : G → G → G → ℚˣ)
    (hω : IsMulCocycle₃B ω) (g h : G) (n : ℕ) :
    vectDim ((single (ofCocycle ω hω) g).obj (vectPow ℚ n) h) = if g = h then n else 0 := by
  split_ifs with p
  · subst p
    exact ((nonempty_iso_iff_vectDim _ _).1 ⟨singleIso _⟩).trans (vectDim_vectPow n)
  · exact (fgModuleCat_isZero_iff_finrank _).1 (isZero_single p _)

end Published2.HomogeneousSanity

end
