import Canon.Algebra.PDG.Module.Sanity
import Canon.Lemmas.PDG.Fixture
import Canon.Published3.PDG.DerivedBox

/-!
# Tests of the exterior tensor product on homotopy categories and derived categories

* On the homotopy categories the classes of `M ⊠ N` and `f ⊠ g` are the values.
* On the derived categories the image of `M ⊠ N` is the value, naturally in both modules, and no
  other bifunctor has these values.
* Over the field with two elements the product of two points is not zero, and the product with a
  module that is zero in the derived category is.
-/

namespace Published3.PDG

open CategoryTheory
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  {M M' : PDG.Mod A} {N N' : PDG.Mod B}

/-- Property. On the homotopy categories the value at the images of `M` and `N` is the image of
`M ⊠ N`, and the value at the classes of `f` and `g` is the class of `f ⊠ g`. -/
theorem homotopyBox_map (f : M ⟶ M') (g : N ⟶ N') :
    (((homotopyBox A B).map ((Quotient.functor (PDG.homotopic A)).map f)).app
        ((Quotient.functor (PDG.homotopic B)).obj N) ≫
      ((homotopyBox A B).obj ((Quotient.functor (PDG.homotopic A)).obj M')).map
        ((Quotient.functor (PDG.homotopic B)).map g) :
        (Quotient.functor (PDG.homotopic (PDG.Alg.tensor A B))).obj (M.box N) ⟶
          (Quotient.functor (PDG.homotopic (PDG.Alg.tensor A B))).obj (M'.box N')) =
      (Quotient.functor (PDG.homotopic (PDG.Alg.tensor A B))).map (boxMap f g) :=
  (congrArg (Quotient.functor (PDG.homotopic (PDG.Alg.tensor A B))).map
    (boxMap_comp f (𝟙 M') (𝟙 N) g)).symm

/-- Property. The bifunctor on the derived categories is determined up to isomorphism by its values
on p-DG modules, which are the images of the `M ⊠ N`, naturally in `M` and `N`. -/
theorem nonempty_iso_derivedBox_iff
    (F : (PDG.quasiIso A).Localization ⥤ (PDG.quasiIso B).Localization ⥤
      (PDG.quasiIso (PDG.Alg.tensor A B)).Localization) :
    Nonempty (F ≅ derivedBox A B) ↔
      Nonempty ((((Functor.whiskeringLeft₂ _).obj (PDG.quasiIso A).Q).obj
          (PDG.quasiIso B).Q).obj F ≅
        homotopyBox A B ⋙ (Functor.whiskeringRight _ _ _).obj
          (PDG.quasiIso (PDG.Alg.tensor A B)).Q) := by
  let G := homotopyBox A B ⋙ (Functor.whiskeringRight _ _ _).obj
    (PDG.quasiIso (PDG.Alg.tensor A B)).Q
  change Nonempty (F ≅ Localization.lift₂ G isInvertedBy_homotopyBox (PDG.quasiIso A).Q
    (PDG.quasiIso B).Q) ↔ _
  refine ⟨fun ⟨e⟩ => ⟨(((Functor.whiskeringLeft₂ _).obj (PDG.quasiIso A).Q).obj
    (PDG.quasiIso B).Q).mapIso e ≪≫ Localization.Lifting₂.iso (PDG.quasiIso A).Q (PDG.quasiIso B).Q
      (PDG.quasiIso A) (PDG.quasiIso B) G _⟩, fun ⟨e⟩ => ?_⟩
  have hF : Localization.Lifting₂ (PDG.quasiIso A).Q (PDG.quasiIso B).Q (PDG.quasiIso A)
    (PDG.quasiIso B) G F := ⟨e⟩
  exact ⟨Localization.lift₂NatIso (PDG.quasiIso A).Q (PDG.quasiIso B).Q (PDG.quasiIso A)
    (PDG.quasiIso B) G G F _ (Iso.refl _)⟩

/-- Property. On the derived categories the value at the images of `M` and `N` is the image of
`M ⊠ N`. -/
theorem nonempty_derivedBox_obj_iso (M : PDG.Mod A) (N : PDG.Mod B) :
    Nonempty (((derivedBox A B).obj (PDG.toDerived M)).obj (PDG.toDerived N) ≅
      PDG.toDerived (M.box N)) := by
  obtain ⟨e⟩ := (nonempty_iso_derivedBox_iff (derivedBox A B)).1 ⟨Iso.refl _⟩
  exact ⟨(e.app ((Quotient.functor (PDG.homotopic A)).obj M)).app
    ((Quotient.functor (PDG.homotopic B)).obj N)⟩

section FieldTwo

open PDG.Fixture
open PDG.ModuleSanity (Cohomology derivedCohomology)

/-- The module `𝔽₂ ⊠ 𝔽₂` is not zero in the derived category: it is one-dimensional with zero
differential. -/
theorem isEmpty_toDerived_box_point_iso :
    IsEmpty (PDG.toDerived (PDG.Mod.box pointMod pointMod) ≅
      PDG.toDerived (zeroMod (PDG.Alg.tensor baseAlg baseAlg))) := by
  refine ⟨fun e => ?_⟩
  have e' : Cohomology (PDG.Mod.box pointMod pointMod) ≃
      Cohomology (zeroMod (PDG.Alg.tensor baseAlg baseAlg)) :=
    ((derivedCohomology _).mapIso (X := PDG.toDerived (PDG.Mod.box pointMod pointMod))
      (Y := PDG.toDerived (zeroMod (PDG.Alg.tensor baseAlg baseAlg))) e).toEquiv
  have : Subsingleton (Cohomology (zeroMod (PDG.Alg.tensor baseAlg baseAlg))) := ⟨fun a b => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => exact congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim _ _))⟩
  have hd (z : K ⊗[K] K) : (PDG.Mod.box pointMod pointMod).d z = (0 : K ⊗[K] K) := by
    change TensorProduct.map (0 : K →ₗ[K] K) LinearMap.id z +
      TensorProduct.map LinearMap.id (0 : K →ₗ[K] K) z = 0
    rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply, add_zero]
  have hs : Subsingleton (Cohomology (PDG.Mod.box pointMod pointMod)) := e'.subsingleton
  let v : Cohomology (PDG.Mod.box pointMod pointMod) → K ⊗[K] K :=
    Quot.lift (fun x => x.1) fun x y ⟨z, hz⟩ => sub_eq_zero.1 (hz.trans (hd z))
  have h : (1 : K) ⊗ₜ[K] (1 : K) = 0 := congrArg v (hs.elim
    (Quot.mk _ ⟨(1 : K) ⊗ₜ[K] (1 : K), hd _⟩) (Quot.mk _ ⟨(0 : K ⊗[K] K), hd _⟩))
  simpa using congrArg (TensorProduct.lid K K) h

/-- Non-example. The product of the complex `𝔽₂` in degree `0` with itself is not zero in the
homotopy category. -/
theorem not_iso_zero_homotopyBox_point :
    ¬ Nonempty (((homotopyBox baseAlg baseAlg).obj
        ((Quotient.functor (PDG.homotopic baseAlg)).obj pointMod)).obj
          ((Quotient.functor (PDG.homotopic baseAlg)).obj pointMod) ≅
      (Quotient.functor (PDG.homotopic (PDG.Alg.tensor baseAlg baseAlg))).obj
        (zeroMod (PDG.Alg.tensor baseAlg baseAlg))) := fun ⟨e⟩ =>
  isEmpty_toDerived_box_point_iso.false ((PDG.quasiIso _).Q.mapIso e)

/-- Non-example. Nor is it zero in the derived category. -/
theorem not_iso_zero_box_point :
    ¬ Nonempty (((derivedBox baseAlg baseAlg).obj (PDG.toDerived pointMod)).obj
      (PDG.toDerived pointMod) ≅ PDG.toDerived (zeroMod (PDG.Alg.tensor baseAlg baseAlg))) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := nonempty_derivedBox_obj_iso pointMod pointMod
  exact isEmpty_toDerived_box_point_iso.false (f.symm ≪≫ e)

/-- Degenerate case. The product with a module that is zero in the derived category is zero. -/
theorem box_zero (M N : PDG.Mod baseAlg)
    (hM : Nonempty (PDG.toDerived M ≅ PDG.toDerived (zeroMod baseAlg))) :
    Nonempty (((derivedBox baseAlg baseAlg).obj (PDG.toDerived M)).obj
      (PDG.toDerived N) ≅ PDG.toDerived (zeroMod (PDG.Alg.tensor baseAlg baseAlg))) := by
  obtain ⟨e⟩ := hM
  obtain ⟨f⟩ := nonempty_derivedBox_obj_iso (zeroMod baseAlg) N
  have h0 : ∀ z : (PDG.Mod.box (zeroMod baseAlg) N).carrier, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a n => exact TensorProduct.zero_tmul _ n
    | add x y hx hy => rw [hx, hy]; exact add_zero _
  let i : PDG.Mod.box (zeroMod baseAlg) N ≅ zeroMod (PDG.Alg.tensor baseAlg baseAlg) :=
    { hom := ⟨0, fun _ _ _ => zero_mem _, fun _ => Subsingleton.elim _ _⟩
      inv := ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero _).symm⟩
      hom_inv_id := PDG.Mod.Hom.ext (LinearMap.ext fun z => (h0 _).trans (h0 _).symm)
      inv_hom_id := PDG.Mod.Hom.ext (LinearMap.ext fun z => Subsingleton.elim _ _) }
  exact ⟨((derivedBox baseAlg baseAlg).mapIso e).app (PDG.toDerived N) ≪≫ f ≪≫
    (PDG.quasiIso _).Q.mapIso ((Quotient.functor (PDG.homotopic _)).mapIso i)⟩

end FieldTwo

end Published3.PDG
