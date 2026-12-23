import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.Module

universe u

open CategoryTheory MonoidalCategory Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.Integral

section Sign

/-- The scalar `ε ∈ {±1} ⊆ ℚ` of a unit `ε : ℤˣ`. -/
abbrev sc (ε : ℤˣ) : ℚ := ((ε : ℤ) : ℚ)

/-- The homogeneous component of sign `ε`: the representations on which `-1` acts by `ε`. -/
def signComponent (ε : ℤˣ) : ObjectProperty (Rep.{0} ℚ ℤˣ) :=
  fun X => ∀ v : X, X.ρ (-1) v = sc ε • v

theorem rho_neg_one_neg_one (X : Rep.{0} ℚ ℤˣ) (v : X) : X.ρ (-1) (X.ρ (-1) v) = v := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, show (-1 : ℤˣ) * -1 = 1 by decide, map_one,
    Module.End.one_apply]

theorem rho_comm (X : Rep.{0} ℚ ℤˣ) (g : ℤˣ) (v : X) :
    X.ρ (-1) (X.ρ g v) = X.ρ g (X.ρ (-1) v) := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_comm, Rep.ρ_mul, LinearMap.comp_apply]

instance signComponent_closed (ε : ℤˣ) : (signComponent ε).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e hX v => by
    have h := Rep.hom_comm_apply e.hom (-1) (e.inv.hom v)
    rw [hX, map_smul, Rep.hom_inv_apply] at h
    exact h.symm⟩

theorem signComponent_hom_eq_zero {ε η : ℤˣ} (h : ε ≠ η) {X Y : Rep.{0} ℚ ℤˣ}
    (hX : signComponent ε X) (hY : signComponent η Y) (f : X ⟶ Y) : f = 0 := by
  ext v
  have h1 := Rep.hom_comm_apply f (-1) v
  rw [hX, hY, map_smul] at h1
  have key : f.hom v = -f.hom v := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl
    · exact (h rfl).elim
    · simpa [sc] using h1
    · simpa [sc] using h1.symm
    · exact (h rfl).elim
  have h2 : (2 : ℚ) • f.hom v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [key]
    exact neg_add_cancel _
  simpa using (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem signComponent_tensor {ε η : ℤˣ} {X Y : Rep.{0} ℚ ℤˣ} (hX : signComponent ε X)
    (hY : signComponent η Y) : signComponent (ε * η) (X ⊗ Y) := by
  intro t
  change TensorProduct ℚ X Y at t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change TensorProduct.map (X.ρ (-1)) (Y.ρ (-1)) (x ⊗ₜ y) = _
    rw [TensorProduct.map_tmul, hX x, hY y, TensorProduct.smul_tmul_smul]
    simp [sc]
  | add s t hs ht => rw [map_add, hs, ht, smul_add]

/-- The sign representation of `ℤˣ` on `ℚ`: `u` acts by the scalar `u`. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := sc u • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [sc, mul_comm]

theorem exists_signComponent_not_isZero (ε : ℤˣ) :
    ∃ X : Rep.{0} ℚ ℤˣ, signComponent ε X ∧ ¬ IsZero X := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨Rep.trivial ℚ ℤˣ ℚ, fun v => by simp [sc], ?_⟩
    rw [Rep.isZero_iff]
    exact not_subsingleton ℚ
  · refine ⟨Rep.of signRep, fun v => by simp [signRep], ?_⟩
    rw [Rep.isZero_iff]
    exact not_subsingleton ℚ

/-- The `ε`-eigenspace of `-1`. -/
def eigen (X : Rep.{0} ℚ ℤˣ) (ε : ℤˣ) : Submodule ℚ X :=
  LinearMap.ker (X.ρ (-1) - sc ε • LinearMap.id)

theorem mem_eigen {X : Rep.{0} ℚ ℤˣ} {ε : ℤˣ} {v : X} :
    v ∈ eigen X ε ↔ X.ρ (-1) v = sc ε • v := by
  simp [eigen, sub_eq_zero]

theorem eigen_le_comap (X : Rep.{0} ℚ ℤˣ) (ε : ℤˣ) (g : ℤˣ) :
    eigen X ε ≤ (eigen X ε).comap (X.ρ g) := by
  intro v hv
  rw [Submodule.mem_comap, mem_eigen, rho_comm, mem_eigen.1 hv, map_smul]

/-- The eigen-subrepresentation `X_ε`. -/
abbrev eigenRep (X : Rep.{0} ℚ ℤˣ) (ε : ℤˣ) : Rep.{0} ℚ ℤˣ :=
  Rep.subrepresentation X (eigen X ε) (eigen_le_comap X ε)

theorem eigenRep_mem (X : Rep.{0} ℚ ℤˣ) (ε : ℤˣ) : signComponent ε (eigenRep X ε) :=
  fun w => Subtype.ext (mem_eigen.1 w.2)

theorem sc_mul_self (ε : ℤˣ) : sc ε * sc ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sc]

/-- The projector `v ↦ (v + ε (-1)·v) / 2` onto the `ε`-eigenspace, as a linear map. -/
def projLin (X : Rep.{0} ℚ ℤˣ) (ε : ℤˣ) : X →ₗ[ℚ] eigen X ε :=
  LinearMap.codRestrict (eigen X ε) ((1 / 2 : ℚ) • (LinearMap.id + sc ε • X.ρ (-1))) fun v => by
    rw [mem_eigen]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      rho_neg_one_neg_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sc] <;> module

theorem projLin_total (X : Rep.{0} ℚ ℤˣ) (v : X) :
    (projLin X 1 v : X) + (projLin X (-1) v : X) = v := by
  change (1 / 2 : ℚ) • (v + sc 1 • X.ρ (-1) v) + (1 / 2 : ℚ) • (v + sc (-1) • X.ρ (-1) v) = v
  simp only [sc, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
  module

/-- The projection `X ⟶ X_ε`. -/
def proj (X : Rep.{0} ℚ ℤˣ) (ε : ℤˣ) : X ⟶ eigenRep X ε :=
  Rep.ofHom ⟨projLin X ε, fun g => by
    ext v
    simp [projLin, rho_comm, Representation.subrepresentation]⟩

/-- The bicone exhibiting `X` as `X₊ ⊕ X₋`. -/
def eigenBicone (X : Rep.{0} ℚ ℤˣ) : Bicone (eigenRep X) where
  pt := X
  π := proj X
  ι ε := Rep.subtype X (eigen X ε) (eigen_le_comap X ε)
  ι_π ε η := by
    split_ifs with h
    · subst h
      ext w
      have hw := mem_eigen.1 w.2
      simp [proj, projLin, hw]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sc] <;> module
    · ext w
      have hw := mem_eigen.1 w.2
      simp [proj, projLin, hw]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or η with rfl | rfl
      · exact (h rfl).elim
      · simp [sc]
      · simp [sc]
      · exact (h rfl).elim

/-- Every representation of `ℤ/2` is the biproduct `X₊ ⊕ X₋` of its eigen-subrepresentations. -/
def eigenBiconeIsBilimit (X : Rep.{0} ℚ ℤˣ) : (eigenBicone X).IsBilimit :=
  isBilimitOfTotal _ (by
    rw [UnitsInt.univ, Finset.sum_pair (by decide)]
    ext v
    exact projLin_total X v)

/-- `Rep(ℤ/2) = Vec_{ℤ/2}` over `ℚ`, faithfully graded by `ℤ/2 = ℤˣ`: the component `C_ε`
consists of the representations on which `-1` acts by `ε` (ENO, Fusion categories and homotopy
theory, §2.3: `Vec_G` graded by `G`). -/
def z2Grading : MonoidalCategory.Grading (Rep.{0} ℚ ℤˣ) ℤˣ where
  component := signComponent
  isClosedUnderIsomorphisms ε := signComponent_closed ε
  hom_eq_zero := signComponent_hom_eq_zero
  exists_iso_biproduct X := ⟨eigenRep X, eigenRep_mem X,
    ⟨biproduct.uniqueUpToIso _ (eigenBiconeIsBilimit X)⟩⟩
  tensor_mem := signComponent_tensor
  exists_not_isZero := exists_signComponent_not_isZero

end Sign

section Extension

/-- The trivial-representation functor `Vec ⥤ Rep(ℤ/2)`. -/
abbrev triv : ModuleCat.{0} ℚ ⥤ Rep.{0} ℚ ℤˣ := Rep.trivialFunctor ℚ ℤˣ

/-- `triv X ⊗ triv Y ≅ triv (X ⊗ Y)`: the identity of `X ⊗ Y`. -/
noncomputable def trivμIso (X Y : ModuleCat.{0} ℚ) :
    triv.obj X ⊗ triv.obj Y ≅ triv.obj (X ⊗ Y) :=
  Rep.mkIso
    { __ := LinearEquiv.refl ℚ (TensorProduct ℚ X Y)
      isIntertwining' g := by
        ext x y
        simp }

/-- The trivial-representation functor is monoidal (all structure maps identities). -/
noncomputable def trivCoreMonoidal : triv.CoreMonoidal where
  εIso := Iso.refl _
  μIso := trivμIso
  μIso_hom_natural_left f X' := by
    ext : 2
    exact TensorProduct.ext' fun _ _ => rfl
  μIso_hom_natural_right X' f := by
    ext : 2
    exact TensorProduct.ext' fun _ _ => rfl
  associativity X Y Z := by
    ext : 2
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  left_unitality X := by
    ext : 2
    exact TensorProduct.ext' fun _ _ => rfl
  right_unitality X := by
    ext : 2
    exact TensorProduct.ext' fun _ _ => rfl

noncomputable instance trivMonoidal : triv.Monoidal := trivCoreMonoidal.toMonoidal

instance trivAdditive : triv.Additive where
  map_add := rfl

instance trivLinear : triv.Linear ℚ where
  map_smul _ _ := rfl

/-- The trivial-representation functor is fully faithful: every linear map between trivial
representations is equivariant. -/
def trivFullyFaithful : triv.FullyFaithful where
  preimage f := ModuleCat.ofHom f.hom.toLinearMap
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem trivial_mem (V : ModuleCat.{0} ℚ) : signComponent 1 (triv.obj V) :=
  fun v => by simp [sc]

/-- A representation on which `-1` acts trivially is isomorphic to a trivial representation. -/
def isoTriv (X : Rep.{0} ℚ ℤˣ) (hX : signComponent 1 X) : triv.obj (ModuleCat.of ℚ X) ≅ X :=
  Rep.mkIso
    { __ := LinearEquiv.refl ℚ X
      isIntertwining' g := by
        ext v
        rcases Int.units_eq_one_or g with rfl | rfl
        · simp
        · simp [hX v, sc] }

theorem essImage_triv : triv.essImage = signComponent 1 := by
  funext X
  refine propext ⟨fun ⟨V, ⟨e⟩⟩ => (signComponent 1).prop_of_iso e (trivial_mem V), fun hX =>
    ⟨ModuleCat.of ℚ X, ⟨isoTriv X hX⟩⟩⟩

/-- `Rep(ℤ/2) = Vec_{ℤ/2}` is a `ℤ/2`-extension of `Vec`: graded by the sign of `-1`, with trivial
component the trivial representations, the image of `Vec` under the (monoidal, `ℚ`-linear, fully
faithful) trivial-representation functor (ENO, Definition 2.1). -/
noncomputable def z2ExtVec :
    MonoidalCategory.Extension ℚ (Rep.{0} ℚ ℤˣ) ℤˣ (ModuleCat.{0} ℚ) where
  toGrading := z2Grading
  functor := triv
  fullyFaithful := trivFullyFaithful
  essImage_eq := essImage_triv

end Extension

section Regular

/-- A linear map between finite-dimensional spaces, as a morphism of `Vec_ℚ`. -/
noncomputable abbrev linHom {X Y : FGModuleCat.{0} ℚ} (f : X →ₗ[ℚ] Y) : X ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

@[simp]
lemma linHom_apply {X Y : FGModuleCat.{0} ℚ} (f : X →ₗ[ℚ] Y) (x : X) :
    (linHom f).hom.hom x = f x :=
  rfl

/-- The line `ℚ` (the tensor unit) is a simple object of `Vec_ℚ`. -/
theorem simple_tensorUnit : Simple (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have : Simple ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj (𝟙_ _)) :=
    show Simple (ModuleCat.of ℚ ℚ) from inferInstance
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) _

/-- The bicone exhibiting `X` as `ℚ ^ dim X` through a basis. -/
noncomputable def basisBicone (X : FGModuleCat.{0} ℚ) :
    Bicone (fun _ : Fin (finrank ℚ X) => 𝟙_ (FGModuleCat.{0} ℚ)) where
  pt := X
  π i := linHom ((Module.finBasis ℚ X).coord i)
  ι i := linHom (LinearMap.toSpanSingleton ℚ X (Module.finBasis ℚ X i))
  ι_π i j := by
    split_ifs with h
    · subst h
      ext
      simp
    · ext
      simp [h]

/-- Every object of `Vec_ℚ` is a finite biproduct of copies of `ℚ`. -/
noncomputable def basisBiconeIsBilimit (X : FGModuleCat.{0} ℚ) : (basisBicone X).IsBilimit :=
  isBilimitOfTotal _ (by
    apply (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    ext x
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Module.finBasis ℚ X).sum_repr x)

/-- `Vec_ℚ` (finite-dimensional rational vector spaces) acting on itself by `⊗` is a finite
semisimple `Vec_ℚ`-module category: one simple object `ℚ`, every object `ℚ ^ n` (the regular
module category, ENO, Weakly group-theoretical and solvable fusion categories, Definition 1.4). -/
theorem isFiniteSemisimple_regular :
    MonoidalCategory.MonoidalLeftAction.IsFiniteSemisimple ℚ (FGModuleCat.{0} ℚ)
      (FGModuleCat.{0} ℚ) where
  finiteDimensional_hom X Y := inferInstance
  exists_iso_biproduct_simple X :=
    ⟨finrank ℚ X, fun _ => 𝟙_ _, fun _ => simple_tensorUnit,
      ⟨biproduct.uniqueUpToIso _ (basisBiconeIsBilimit X)⟩⟩
  exists_simple_representatives := by
    refine ⟨1, fun _ => 𝟙_ _, fun X hX => ⟨0, ?_⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
      by_contra! H
      exact id_nonzero X (by ext y; simp [H y])
    let f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X := linHom (LinearMap.toSpanSingleton ℚ X x)
    have : Mono f := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).mono_of_mono_map (by
      rw [ModuleCat.mono_iff_injective]
      exact smul_left_injective ℚ hx)
    have : IsIso f := isIso_of_mono_of_nonzero (fun h => hx (by
      have h1 := congrArg (fun g => g.hom.hom (1 : ℚ)) h
      exact (one_smul ℚ x).symm.trans (h1.trans rfl)))
    exact ⟨(asIso f).symm⟩
  linear_left X := ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.whiskerLeft_add _ _⟩,
    ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _⟩⟩
  linear_right m := ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.add_whiskerRight _ _⟩,
    ⟨fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _⟩⟩

end Regular

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.Integral
