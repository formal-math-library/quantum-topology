import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.SpectralProjector
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace SpectralProjectorSanity

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The middle associator of `Discrete S₃` acting on itself on both sides. -/
def βS3 (V n W : Discrete S3) : (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W := α_ V n W

/-- The middle associator of `Type` acting on itself on both sides. -/
def βType (V n W : Type) : (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W := α_ V n W

/-- The unit `1 ∈ S₃` with its (unique) eigen-isomorphisms `V · 1 = 1 · V`. -/
def unitEigen : HeckeEigen βS3 where
  obj := Discrete.mk 1
  eigen V := eqToIso (Discrete.ext (show V.as * 1 = 1 * V.as by rw [mul_one, one_mul]))
  eigen_naturality _ := Subsingleton.elim _ _
  eigen_tensor _ _ := Subsingleton.elim _ _
  eigen_unit := Subsingleton.elim _ _

/-- A type `X` of `Type` over itself, with the symmetry `V × X ≅ X × V` as its
eigen-isomorphisms (a Drinfeld-centre object of the symmetric monoidal category `Type`). -/
def swapEigen (X : Type) : HeckeEigen βType where
  obj := X
  eigen V := (Equiv.prodComm V X).toIso
  eigen_naturality _ := rfl
  eigen_tensor _ _ := rfl
  eigen_unit := rfl

/-- The two-element type `Bool` of `Type` acting on itself on both sides, with the symmetry
`V × Bool ≅ Bool × V` as eigen-isomorphisms: a Hecke eigen-object (a Drinfeld-centre object). -/
def boolEigen : HeckeEigen βType := swapEigen Bool

/-- Negation `Bool → Bool` commutes with the symmetry, so it is a morphism of Hecke
eigen-objects `boolEigen ⟶ boolEigen`; it is not the identity (`notEigenHom_ne_id`). -/
def notEigenHom : HeckeEigen.Hom boolEigen boolEigen where
  hom := TypeCat.ofHom not
  comm _ := rfl

/-- The eigen-morphism `notEigenHom` is not the identity of `Bool`. -/
theorem notEigenHom_ne_id : notEigenHom.hom ≠ 𝟙 boolEigen.obj := fun h => by
  have h' := ConcreteCategory.congr_hom h true
  exact Bool.false_ne_true h'

/-- `M ⊗ QCoh(∅) = 0`, the one-object category. -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- The middle associator of `Pt` acting on itself. -/
def βPt (V n W : Pt) : (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W := α_ V n W

/-- The unique (zero) Hecke eigen-object over `Z = ∅`. -/
def zeroEigen : HeckeEigen βPt where
  obj := ⟨⟨⟩⟩
  eigen _ := eqToIso (Subsingleton.elim _ _)
  eigen_naturality _ := Subsingleton.elim _ _
  eigen_tensor _ _ := Subsingleton.elim _ _
  eigen_unit := Subsingleton.elim _ _

/-- Any two Hecke eigen-objects over `Z = ∅` are isomorphic. -/
def isoZeroEigen (X Y : HeckeEigen βPt) : X ≅ Y where
  hom := HeckeEigen.Hom.mk (eqToHom (Subsingleton.elim _ _)) fun _ => Subsingleton.elim _ _
  inv := HeckeEigen.Hom.mk (eqToHom (Subsingleton.elim _ _)) fun _ => Subsingleton.elim _ _
  hom_inv_id := HeckeEigen.Hom.ext (Subsingleton.elim _ _)
  inv_hom_id := HeckeEigen.Hom.ext (Subsingleton.elim _ _)

/-- `Id ⊗ O_∅ : Type → Type ⊗ QCoh(∅) = 0`. -/
def unitEmpty : Type ⥤ Pt := (Functor.const Type).obj ⟨⟨⟩⟩

/-- `Id ⊗ O_∅` is left adjoint to the functor picking the terminal type. -/
def unitEmptyAdj : unitEmpty ⊣ (Functor.const Pt).obj PUnit :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun _ := TypeCat.ofHom fun _ => PUnit.unit
          invFun _ := eqToHom (Subsingleton.elim _ _)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }

instance : unitEmpty.IsLeftAdjoint := unitEmptyAdj.isLeftAdjoint

/-- The constant functor at the zero eigen-object is left adjoint to the forgetful
functor `oblvHecke (HeckeEigen.oblv βPt) unitEmpty`. -/
def zeroProjectorAdj :
    (Functor.const Type).obj zeroEigen ⊣ oblvHecke (HeckeEigen.oblv βPt) unitEmpty :=
  Adjunction.mkOfHomEquiv
    { homEquiv X h :=
        { toFun _ := (Adjunction.ofIsLeftAdjoint unitEmpty).homEquiv X h.obj
            (eqToHom (Subsingleton.elim _ _))
          invFun _ := (isoZeroEigen zeroEigen h).hom
          left_inv _ := HeckeEigen.Hom.ext (Subsingleton.elim _ _)
          right_inv _ := ((Adjunction.ofIsLeftAdjoint unitEmpty).homEquiv X h.obj).symm.injective
            (Subsingleton.elim _ _) }
      homEquiv_naturality_left_symm _ _ := HeckeEigen.Hom.ext (Subsingleton.elim _ _)
      homEquiv_naturality_right _ _ :=
        ((Adjunction.ofIsLeftAdjoint unitEmpty).homEquiv _ _).symm.injective
          (Subsingleton.elim _ _) }

instance : (oblvHecke (HeckeEigen.oblv βPt) unitEmpty).IsRightAdjoint :=
  ⟨_, ⟨zeroProjectorAdj⟩⟩

/-- In `Type` over itself every eigen-isomorphism is the swap `(v, x) ↦ (x, v)`: it is
forced by naturality along `v : PUnit → V` and the unit law. -/
theorem heckeEigen_type_eigen_apply (X : HeckeEigen βType) (V : Type) (v : V) (x : X.obj) :
    (X.eigen V).hom (show V ⊙ₗ X.obj from ((v, x) : V × X.obj)) =
      (show X.obj ⊙ᵣ V from ((x, v) : X.obj × V)) := by
  have h := ConcreteCategory.congr_hom (X.eigen_naturality (TypeCat.ofHom fun _ : PUnit => v))
    (show 𝟙_ Type ⊙ₗ X.obj from ((PUnit.unit, x) : PUnit × X.obj))
  have hu := ConcreteCategory.congr_hom X.eigen_unit
    (show 𝟙_ Type ⊙ₗ X.obj from ((PUnit.unit, x) : PUnit × X.obj))
  simp only [CategoryTheory.comp_apply] at h hu
  erw [hu] at h
  exact h

/-- `X ↦ (X, swap)`, the functor `Type ⥤ HeckeEigen βType`. -/
def swapFunctor : Type ⥤ HeckeEigen βType where
  obj X := swapEigen X
  map f := ⟨f, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every map of types `X → Y.obj` is a morphism `swapEigen X ⟶ Y` (the eigen-isomorphism
of `Y` is the swap). -/
def swapHom {X : Type} {Y : HeckeEigen βType} (f : X ⟶ Y.obj) : swapEigen X ⟶ Y :=
  ⟨f, fun V => ConcreteCategory.hom_ext _ _ fun ⟨v, x⟩ => by
    simp only [CategoryTheory.comp_apply]
    erw [heckeEigen_type_eigen_apply Y V v (f x)]
    rfl⟩

/-- `swapFunctor ⊣ oblv βType`. -/
def swapOblvAdj : swapFunctor ⊣ HeckeEigen.oblv βType :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun g := g.hom
          invFun f := swapHom f
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- `(X ↦ swapEigen X) ⊣ oblv_{Hecke,σ}` in the `Type` model. -/
def swapAdj : swapFunctor ⊣ HeckeEigen.oblvHeckeAt βType :=
  ((Adjunction.ofIsLeftAdjoint (𝟭 Type)).comp swapOblvAdj).ofNatIsoLeft (Functor.leftUnitor _)

instance : (HeckeEigen.oblvHeckeAt βType).IsRightAdjoint := ⟨_, ⟨swapAdj⟩⟩

/-- The constant functor at `zeroEigen` is left adjoint to `oblv βPt`. -/
def zeroOblvAdj : (Functor.const Pt).obj zeroEigen ⊣ HeckeEigen.oblv βPt :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ Y :=
        { toFun _ := eqToHom (Subsingleton.elim _ _)
          invFun _ := (isoZeroEigen zeroEigen Y).hom
          left_inv _ := HeckeEigen.Hom.ext (Subsingleton.elim _ _)
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := HeckeEigen.Hom.ext (Subsingleton.elim _ _)
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

instance : (HeckeEigen.oblvHeckeAt βPt).IsRightAdjoint :=
  ⟨_, ⟨(Adjunction.ofIsLeftAdjoint (𝟭 Pt)).comp zeroOblvAdj⟩⟩

/-- The unit `1 ∈ S₃` is a Hecke eigen-object of `Discrete S₃` over itself (it is central). -/
theorem exists_heckeEigen_one : ∃ X : HeckeEigen βS3, X.obj = Discrete.mk 1 :=
  ⟨unitEigen, rfl⟩

/-- The transposition `(0 1) ∈ S₃` is not a Hecke eigen-object of `Discrete S₃` over itself: it
does not commute with `(1 2)`. -/
theorem not_exists_heckeEigen_swap :
    ¬ ∃ X : HeckeEigen βS3, X.obj = Discrete.mk (Equiv.swap 0 1) := by
  rintro ⟨X, hX⟩
  have h := Discrete.eq_of_hom (X.eigen (Discrete.mk (Equiv.swap 1 2))).hom
  change Equiv.swap 1 2 * X.obj.as = X.obj.as * Equiv.swap 1 2 at h
  rw [hX] at h
  exact absurd h (by decide)

/-- In `Type` over itself, every Hecke eigen-object's eigen-isomorphism at the unit is the
identity on points: `(*, x) ↦ (x, *)`, with no twist by an automorphism of `x`'s type. -/
theorem heckeEigen_type_eigen_unit_apply (X : HeckeEigen βType) (x : X.obj) :
    (X.eigen (𝟙_ Type)).hom (show 𝟙_ Type ⊙ₗ X.obj from ((PUnit.unit, x) : PUnit × X.obj)) =
      (show X.obj ⊙ᵣ 𝟙_ Type from ((x, PUnit.unit) : X.obj × PUnit)) :=
  (ConcreteCategory.congr_hom X.eigen_unit
    (show 𝟙_ Type ⊙ₗ X.obj from ((PUnit.unit, x) : PUnit × X.obj))).trans rfl

/-- Agreement with Mathlib's Drinfeld centre: for a monoidal category `C` acting on itself on both
sides with `β = α_`, the inverses of the eigen-isomorphisms of a Hecke eigen-object form a
half-braiding `X ⊗ U ≅ U ⊗ X` (`CategoryTheory.HalfBraiding`, so `(X.obj, b) : Center C`); the
tensor law `eigen_tensor` is exactly `HalfBraiding.monoidal`. -/
theorem exists_halfBraiding_of_heckeEigen_self {C : Type*} [Category C] [MonoidalCategory C]
    (X : HeckeEigen (C := C) (N := C) fun V n W => α_ V n W) :
    ∃ b : HalfBraiding X.obj, ∀ U, b.β U = (X.eigen U).symm := by
  refine ⟨⟨fun U => (X.eigen U).symm, fun U U' => ?_, fun f => ?_⟩, fun _ => rfl⟩
  · simp only [Iso.symm_hom]
    rw [← cancel_epi (X.eigen (U ⊗ U')).hom, Iso.hom_inv_id, X.eigen_tensor]
    simp
  · simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (X.eigen_naturality f).symm

/-- `oblv_{Hecke,Z}` is conservative (AGKRRV §13.1.5). -/
theorem oblv_reflectsIsomorphisms {C N : Type*} [Category C] [MonoidalCategory C] [Category N]
    [MonoidalLeftAction C N] [MonoidalRightAction C N]
    (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) :
    (HeckeEigen.oblv β).ReflectsIsomorphisms := by
  refine ⟨fun {X Y} f hf => ?_⟩
  have : IsIso f.hom := hf
  refine ⟨HeckeEigen.Hom.mk (inv f.hom) fun V => ?_, HeckeEigen.Hom.ext (IsIso.hom_inv_id f.hom),
    HeckeEigen.Hom.ext (IsIso.inv_hom_id f.hom)⟩
  rw [← cancel_epi (V ⊴ₗ f.hom), reassoc_of% f.comm V]
  simp only [MonoidalLeftAction.actionHomRight_hom_inv'_assoc,
    MonoidalRightAction.hom_inv_actionHomLeft', Category.comp_id]

/-- `oblv_{Hecke,σ}` returns the underlying object of a Hecke eigen-object (up to isomorphism). -/
theorem oblvHeckeAt_obj_iso {C M : Type*} [Category C] [MonoidalCategory C] [Category M]
    [MonoidalLeftAction C M] [MonoidalRightAction C M]
    (β : ∀ (V : C) (n : M) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (X : HeckeEigen β) :
    Nonempty ((HeckeEigen.oblvHeckeAt β).obj X ≅ X.obj) :=
  ⟨(Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (𝟭 M)) Adjunction.id).app X.obj⟩

/-- In `Discrete S₃`, `oblv_{Hecke,σ}` sends the central eigen-object to `1`. -/
theorem oblvHeckeAt_unitEigen : (HeckeEigen.oblvHeckeAt βS3).obj unitEigen = Discrete.mk 1 :=
  Discrete.ext (Discrete.eq_of_hom (oblvHeckeAt_obj_iso βS3 unitEigen).some.hom)

/-- `oblv_{Hecke,σ}` is conservative. -/
theorem oblvHeckeAt_reflectsIsomorphisms {C M : Type*} [Category C] [MonoidalCategory C]
    [Category M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
    (β : ∀ (V : C) (n : M) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) :
    (HeckeEigen.oblvHeckeAt β).ReflectsIsomorphisms := by
  refine ⟨fun {X Y} f hf => ?_⟩
  have := oblv_reflectsIsomorphisms β
  have e := (Adjunction.ofIsLeftAdjoint (𝟭 M)).rightAdjointUniq Adjunction.id
  have : IsIso ((HeckeEigen.oblv β).map f) :=
    (NatIso.isIso_map_iff e ((HeckeEigen.oblv β).map f)).mp hf
  exact isIso_of_reflects_iso f (HeckeEigen.oblv β)

/-- Degenerate case `C = M = Discrete PUnit`: every Hecke eigen-object is the zero one, and
`oblv_{Hecke,σ}` is essentially surjective. -/
theorem oblvHeckeAt_pt :
    (∀ X : HeckeEigen βPt, Nonempty (X ≅ zeroEigen)) ∧ (HeckeEigen.oblvHeckeAt βPt).EssSurj :=
  ⟨fun X => ⟨isoZeroEigen X zeroEigen⟩,
    ⟨fun _ => ⟨zeroEigen, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩⟩

/-- `Type` over itself: `P^enh_σ` exists and is `X ↦ (X, swap)`. -/
theorem spectralProjectorAt_type (X : Type) :
    Nonempty ((HeckeEigen.spectralProjectorAt βType).obj X ≅ swapEigen X) :=
  ⟨((Adjunction.ofIsRightAdjoint _).leftAdjointUniq swapAdj).app X⟩

/-- Degenerate case `C = M = Discrete PUnit`: `P^enh_σ` exists and sends the point to the zero
eigen-object. -/
theorem spectralProjectorAt_pt (X : Pt) :
    Nonempty ((HeckeEigen.spectralProjectorAt βPt).obj X ≅ zeroEigen) :=
  ⟨isoZeroEigen _ _⟩

/-- `P^enh_σ ≅ P^enh_Z` for `Z = pt` (`Id ⊗ O_pt = 𝟭 M`). -/
theorem spectralProjectorAt_iso_spectralProjector {C M : Type*} [Category C]
    [MonoidalCategory C] [Category M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
    (β : ∀ (V : C) (n : M) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W)
    [(HeckeEigen.oblvHeckeAt β).IsRightAdjoint] :
    Nonempty (HeckeEigen.spectralProjectorAt β ≅ HeckeEigen.spectralProjector β (𝟭 M)) :=
  ⟨(Adjunction.ofIsRightAdjoint (HeckeEigen.oblvHeckeAt β)).leftAdjointUniq
    (Adjunction.ofIsRightAdjoint (oblvHecke (HeckeEigen.oblv β) (𝟭 M)))⟩

/-- `P^enh_Z` is left adjoint to the forgetful functor
`oblvHecke (HeckeEigen.oblv β) unitZ = (Id ⊗ O_Z)^R ∘ oblv_{Hecke,Z}`. -/
theorem spectralProjector_adjunction {C N M : Type*} [Category C] [MonoidalCategory C]
    [Category N] [MonoidalLeftAction C N] [MonoidalRightAction C N] [Category M]
    (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (unitZ : M ⥤ N)
    [unitZ.IsLeftAdjoint] [(oblvHecke (HeckeEigen.oblv β) unitZ).IsRightAdjoint] :
    Nonempty (HeckeEigen.spectralProjector β unitZ ⊣ oblvHecke (HeckeEigen.oblv β) unitZ) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- `P^enh_Z ≅ ind_{Hecke,Z} ∘ (Id ⊗ O_Z)`, with `ind_{Hecke,Z}` the left adjoint of
`oblv_{Hecke,Z}` (AGKRRV §13.1.10). -/
theorem spectralProjector_iso_ind {C N M : Type*} [Category C] [MonoidalCategory C]
    [Category N] [MonoidalLeftAction C N] [MonoidalRightAction C N] [Category M]
    (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (unitZ : M ⥤ N)
    [unitZ.IsLeftAdjoint] [(HeckeEigen.oblv β).IsRightAdjoint]
    [(oblvHecke (HeckeEigen.oblv β) unitZ).IsRightAdjoint] :
    Nonempty (HeckeEigen.spectralProjector β unitZ ≅ unitZ ⋙ (HeckeEigen.oblv β).leftAdjoint) :=
  ⟨(Adjunction.ofIsRightAdjoint _).leftAdjointUniq
    ((Adjunction.ofIsLeftAdjoint unitZ).comp (Adjunction.ofIsRightAdjoint (HeckeEigen.oblv β)))⟩

/-- `Type` over itself with `Id ⊗ O_Z = 𝟭 Type`: `P^enh_Z` exists and is `X ↦ (X, swap)`. -/
theorem spectralProjector_type (X : Type) :
    Nonempty ((HeckeEigen.spectralProjector βType (𝟭 Type)).obj X ≅ swapEigen X) :=
  ⟨((Adjunction.ofIsRightAdjoint _).leftAdjointUniq swapAdj).app X⟩

/-- `Z = ∅` on `M = Type`: `P^enh_∅` is defined and sends every type to the zero eigen-object. -/
theorem spectralProjector_empty (X : Type) :
    Nonempty ((HeckeEigen.spectralProjector βPt unitEmpty).obj X ≅ zeroEigen) :=
  ⟨isoZeroEigen _ _⟩

/-- `Z = ∅` on `M = Type`: the forgetful functor `oblvHecke (HeckeEigen.oblv βPt) unitEmpty` has
no right adjoint (the terminal type is not initial), so a spectral projector taken as a right
adjoint would not exist. -/
theorem not_isLeftAdjoint_oblvHecke_empty :
    ¬ (oblvHecke (HeckeEigen.oblv βPt) unitEmpty).IsLeftAdjoint := by
  intro h
  let adj := Adjunction.ofIsLeftAdjoint (oblvHecke (HeckeEigen.oblv βPt) unitEmpty)
  let g := (adj.homEquiv zeroEigen PEmpty).symm (isoZeroEigen _ _).hom
  let pt := (Adjunction.ofIsLeftAdjoint unitEmpty).homEquiv PUnit zeroEigen.obj
    (eqToHom (Subsingleton.elim _ _))
  exact (g (pt PUnit.unit)).elim

/-- A prime `p` lies on the component `LS_α` exactly when `e_α ∉ p` (`e_α` is `1` on `LS_α`). -/
theorem mem_component_iff {R : Type*} [CommRing R]
    (α : ConnectedComponents (PrimeSpectrum R)) (hα : IsClopen (PrimeSpectrum.component α))
    (p : PrimeSpectrum R) :
    p ∈ PrimeSpectrum.component α ↔ PrimeSpectrum.componentIdempotent α hα ∉ p.asIdeal :=
  (SetLike.ext_iff.mp
    (PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm ⟨_, hα⟩) p).symm.trans
    (PrimeSpectrum.mem_basicOpen _ _)

/-- `Spec ℚ` is one point: its single component has idempotent `e_α = 1`. -/
theorem componentIdempotent_rat (α : ConnectedComponents (PrimeSpectrum ℚ))
    (hα : IsClopen (PrimeSpectrum.component α)) : PrimeSpectrum.componentIdempotent α hα = 1 := by
  have huniv : PrimeSpectrum.component α = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe α
    exact congrArg ConnectedComponents.mk (Subsingleton.elim p q)
  have htop : (⟨PrimeSpectrum.component α, hα⟩ : TopologicalSpace.Clopens _) = ⊤ :=
    TopologicalSpace.Clopens.ext huniv
  unfold PrimeSpectrum.componentIdempotent
  rw [htop, PrimeSpectrum.isIdempotentElemEquivClopens_symm_top]

/-- `Spec ℚ`: the idempotent `O_{LS,α}` of its single component is nonzero (it is `O = ℚ`). -/
theorem nontrivial_componentStructureSheaf_rat (α : ConnectedComponents (PrimeSpectrum ℚ))
    (hα : IsClopen (PrimeSpectrum.component α)) :
    Nontrivial (PrimeSpectrum.componentStructureSheaf α hα) := by
  change Nontrivial (ℚ ⧸ Ideal.span {1 - PrimeSpectrum.componentIdempotent α hα})
  rw [componentIdempotent_rat, sub_self, Ideal.Quotient.nontrivial_iff,
    Ideal.span_singleton_eq_bot.mpr rfl]
  exact bot_ne_top

/-- Idempotents of distinct components are orthogonal, `e_α e_{α'} = 0` for `α ≠ α'`
(`O_{LS,α} ⊗ O_{LS,α'} = 0`): a prime avoiding both would lie on `LS_α` and on `LS_{α'}`. -/
theorem componentIdempotent_mul_eq_zero {R : Type*} [CommRing R]
    {α α' : ConnectedComponents (PrimeSpectrum R)} (hne : α ≠ α')
    (hα : IsClopen (PrimeSpectrum.component α)) (hα' : IsClopen (PrimeSpectrum.component α')) :
    PrimeSpectrum.componentIdempotent α hα * PrimeSpectrum.componentIdempotent α' hα' = 0 := by
  have he : IsIdempotentElem (PrimeSpectrum.componentIdempotent α hα) :=
    (PrimeSpectrum.isIdempotentElemEquivClopens.symm ⟨_, hα⟩).2
  have he' : IsIdempotentElem (PrimeSpectrum.componentIdempotent α' hα') :=
    (PrimeSpectrum.isIdempotentElemEquivClopens.symm ⟨_, hα'⟩).2
  refine (he.mul he').eq_zero_of_isNilpotent (nilpotent_iff_mem_prime.mpr fun J hJ => ?_)
  by_cases h1 : PrimeSpectrum.componentIdempotent α hα ∈ J
  · exact J.mul_mem_right _ h1
  by_cases h2 : PrimeSpectrum.componentIdempotent α' hα' ∈ J
  · exact J.mul_mem_left _ h2
  have hp : ConnectedComponents.mk (⟨J, hJ⟩ : PrimeSpectrum R) = α :=
    (mem_component_iff α hα ⟨J, hJ⟩).mpr h1
  have hp' : ConnectedComponents.mk (⟨J, hJ⟩ : PrimeSpectrum R) = α' :=
    (mem_component_iff α' hα' ⟨J, hJ⟩).mpr h2
  exact absurd (hp.symm.trans hp') hne

/-- `e_α` acts as the identity on `O_{LS,α}` (`O_{LS,α} ⊗ O_{LS,α} ≅ O_{LS,α}`: `O_{LS,α}` is
supported on `LS_α`). -/
theorem componentIdempotent_smul {R : Type*} [CommRing R]
    (α : ConnectedComponents (PrimeSpectrum R)) (hα : IsClopen (PrimeSpectrum.component α))
    (x : PrimeSpectrum.componentStructureSheaf α hα) :
    PrimeSpectrum.componentIdempotent α hα • x = x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {1 - PrimeSpectrum.componentIdempotent α hα}) x
  change Ideal.Quotient.mk _ (PrimeSpectrum.componentIdempotent α hα * r) = Ideal.Quotient.mk _ r
  rw [Ideal.Quotient.eq, show PrimeSpectrum.componentIdempotent α hα * r - r =
    (1 - PrimeSpectrum.componentIdempotent α hα) * (-r) by ring]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- `Spec (ℚ × ℚ)` has two components: the component of the prime `ker(fst)` is not all of
`Spec (ℚ × ℚ)` (it misses `ker(snd)`, separated by the clopen `D((1, 0))`). -/
theorem component_ne_univ_prod :
    PrimeSpectrum.component
        (ConnectedComponents.mk (⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩ :
          PrimeSpectrum (ℚ × ℚ))) ≠ Set.univ := by
  intro h
  let p : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩
  let q : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.snd ℚ ℚ), RingHom.ker_isPrime _⟩
  have hU : IsClopen (PrimeSpectrum.basicOpen ((1, 0) : ℚ × ℚ) : Set (PrimeSpectrum (ℚ × ℚ))) :=
    PrimeSpectrum.isClopen_basicOpen_of_mul_add _ ((0, 1) : ℚ × ℚ)
      (by ext <;> simp only [Prod.mk_mul_mk, mul_zero, mul_one, Prod.fst_zero, Prod.snd_zero])
      (by ext <;> simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.fst_one, Prod.snd_one])
  have hp : p ∈ (PrimeSpectrum.basicOpen ((1, 0) : ℚ × ℚ) : Set (PrimeSpectrum (ℚ × ℚ))) := by
    change ((1, 0) : ℚ × ℚ) ∉ RingHom.ker (RingHom.fst ℚ ℚ)
    simp only [RingHom.mem_ker, RingHom.coe_fst, one_ne_zero, not_false_eq_true]
  have hq : q ∉ (PrimeSpectrum.basicOpen ((1, 0) : ℚ × ℚ) : Set (PrimeSpectrum (ℚ × ℚ))) := by
    change ¬ ((1, 0) : ℚ × ℚ) ∉ RingHom.ker (RingHom.snd ℚ ℚ)
    simp only [RingHom.mem_ker, RingHom.coe_snd, not_true_eq_false, not_false_eq_true]
  have hqα : q ∈ PrimeSpectrum.component (ConnectedComponents.mk p) := by
    rw [h]
    exact Set.mem_univ q
  have hqp : ConnectedComponents.mk q = ConnectedComponents.mk p := hqα
  exact hq (hU.connectedComponent_subset hp (ConnectedComponents.coe_eq_coe'.mp hqp))

end SpectralProjectorSanity
