/-
Tests for the structure sheaf of a stack and the quasi-coherent modules over it.
-/
import Canon.CharacterStack.QCoh.Sanity
import Canon.CharacterStack.Points
import Canon.LanglandsStatement.SatakeTorus.Crystals
import Canon.Published3.CharacterStack.RepresentationPrestack
import Canon.Published3.CharacterStack.StructureSheaf
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Tests for the structure sheaf of a stack and the quasi-coherent modules over it

* the global sections of the structure sheaf of `Spec A` are the ring `A`
  (`nonempty_sections_ringEquiv`);
* the structure sheaf has the sheaf property for every faithfully flat arrow
  (`bijOn_map_of_faithfullyFlat`);
* on the quotient of the representations of `Γ` in an affine group scheme by conjugation, the value
  of a class function at the image of an element of `Γ` is a global section
  (`classFunction_mem_sections`);
* the quasi-coherent modules over the structure sheaf are the quasi-coherent sheaves in the sense of
  the families of modules `CategoryTheory.BasedCategory.QCoh`: the functor from the latter to the
  presheaves of modules is fully faithful with the quasi-coherent modules as its essential image
  (`full_qcohFunctor`, `faithful_qcohFunctor`, `isQuasicoherent_iff_essImage`);
* on a functor with values in sets they are the quasi-coherent modules on a functor of points
  `StatementNotions.SatakeTorus.QuasicoherentModule` (`isQuasicoherent_iff_isCartesianModule`);
* the structure sheaf is quasi-coherent as a module (`isQuasicoherent_unit`);
* the restriction map of a quasi-coherent module along an arrow over an isomorphism of algebras is
  bijective (`bijective_map_of_isIso`);
* the differentials `R ↦ Ω[R⁄k]` are not quasi-coherent on `Spec k`
  (`not_isQuasicoherent_differentials`).
-/

namespace Published3

open CategoryTheory Opposite BasedCategory

universe u v w

section StructureSheaf

/-- The global sections of the structure sheaf of an affine scheme `Spec A` are the ring `A`.  The
points of `Spec A` are the algebras under `A`. -/
theorem nonempty_sections_ringEquiv (k : Type u) [CommRing k] (A : CommAlgCat.{u} k) :
    Nonempty (RingCat.sectionsSubring (structureSheaf (.ofFunctor (Under.forget A))) ≃+* A) :=
  ⟨{ toFun := fun s => s.1 (op (op (Under.mk (𝟙 A))))
     invFun := fun a => ⟨fun X => X.unop.unop.hom.hom a, fun f =>
       congrArg (fun h => CommAlgCat.Hom.hom h a) (Under.w f.unop.unop)⟩
     left_inv := fun s => Subtype.ext (funext fun X =>
       s.2 (Under.homMk X.unop.unop.hom : Under.mk (𝟙 A) ⟶ X.unop.unop).op.op)
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl
     map_add' := fun _ _ => rfl }⟩

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}

open TensorProduct in
/-- The structure sheaf has the sheaf property for a faithfully flat arrow `φ : x ⟶ y`: if `z` is a
point over the fibre product of `y` with itself, then the functions at `x` are the functions at `y`
whose two restrictions to `z` agree. -/
theorem bijOn_map_of_faithfullyFlat {x y z : 𝒳.obj} (φ : x ⟶ y) (ψ ψ' : y ⟶ z)
    (hφ : (𝒳.p.map φ).hom.toRingHom.FaithfullyFlat)
    (h : IsPushout (𝒳.p.map φ) (𝒳.p.map φ) (𝒳.p.map ψ) (𝒳.p.map ψ')) :
    Set.BijOn ((structureSheaf 𝒳).map φ.op.op) Set.univ
      {b | (structureSheaf 𝒳).map ψ.op.op b = (structureSheaf 𝒳).map ψ'.op.op b} := by
  let A := 𝒳.p.obj x
  let B := 𝒳.p.obj y
  let f : A →ₐ[k] B := (𝒳.p.map φ).hom
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : Module.FaithfullyFlat A B := hφ
  let l : 𝒳.p.obj y ⟶ CommAlgCat.of k (B ⊗[A] B) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := A) (S := k) (A := B) (B := B))
  let r : 𝒳.p.obj y ⟶ CommAlgCat.of k (B ⊗[A] B) :=
    CommAlgCat.ofHom
      ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).restrictScalars k)
  have w : 𝒳.p.map φ ≫ l = 𝒳.p.map φ ≫ r := by
    ext a
    exact ((Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B)).commutes
      a).trans ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).commutes a).symm
  refine ⟨fun a _ => ?_, fun a _ a' _ h' => ?_, fun b hb => ?_⟩
  · exact congrArg (fun g : 𝒳.p.obj x ⟶ 𝒳.p.obj z => g.hom a) h.w
  · exact FaithfulSMul.algebraMap_injective A B h'
  · have h1 : l.hom b = r.hom b :=
      (congrArg (fun g : 𝒳.p.obj y ⟶ CommAlgCat.of k (B ⊗[A] B) => g.hom b)
        (h.inl_desc l r w)).symm.trans ((congrArg (h.desc l r w).hom hb).trans
          (congrArg (fun g : 𝒳.p.obj y ⟶ CommAlgCat.of k (B ⊗[A] B) => g.hom b)
            (h.inr_desc l r w)))
    have h2 := Algebra.IsEffective.eqLocus_includeLeft_includeRight
      (Algebra.IsEffective.of_faithfullyFlat A B)
    have h3 : b ∈ Set.range (algebraMap A B) := by
      rw [← h2]
      exact h1
    obtain ⟨a, ha⟩ := h3
    exact ⟨a, trivial, ha⟩

/-- Let `h` be a class function on the affine group scheme `G = Spec H`.  On the quotient of the
representations `Γ → G` by conjugation, the function that sends a representation `ρ` to the value
of `h` at `ρ γ`, for a fixed `γ` in `Γ`, is a global section of the structure sheaf. -/
theorem classFunction_mem_sections {H : Type u} [CommRing H] [HopfAlgebra k H] {Γ : Type w}
    [Group Γ] (h : H) (hh : ∀ (R : CommAlgCat.{u} k) (a g : AffineGroup.Points k H R),
      (a * g * a⁻¹).hom h = g.hom h) (γ : Γ) :
    (fun X => (X.unop.unop.rep γ).hom h) ∈ RingCat.sectionsSubring
      (structureSheaf (representationPrestack (AffineGroup.points k H) Γ)) := by
  intro X Y f
  let φ : RepresentationPoint.Hom X.unop.unop Y.unop.unop := f.unop.unop
  exact (hh _ φ.elt (AffineGroup.Points.map φ.map.hom (X.unop.unop.rep γ))).symm.trans
    (congrArg (fun g : AffineGroup.Points k H Y.unop.unop.ring => g.hom h) (φ.conj γ))

end StructureSheaf

section Quasicoherent

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}

/-- The module over the structure sheaf of a quasi-coherent sheaf given by a family of modules. -/
noncomputable def ofQCoh (N : 𝒳.QCoh) : PresheafOfModules.{u} (structureSheaf 𝒳) where
  obj X := ModuleCat.of (𝒳.p.obj X.unop.unop) (N.module X.unop.unop)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv (𝒳.p.map f.unop.unop).hom.toRingHom
    (ModuleCat.of (𝒳.p.obj X.unop.unop) (N.module X.unop.unop))
    (ModuleCat.of (𝒳.p.obj Y.unop.unop) (N.module Y.unop.unop)) (N.map f.unop.unop)
  map_id X := by
    ext m
    exact N.map_id X.unop.unop m
  map_comp f g := by
    ext m
    exact N.map_comp f.unop.unop g.unop.unop m

/-- The module of a quasi-coherent sheaf given by a family of modules is quasi-coherent. -/
theorem isQuasicoherent_ofQCoh (N : 𝒳.QCoh) : IsQuasicoherent (ofQCoh N) :=
  fun _ _ φ => QCoh.isIso_extendScalars N φ

/-- The family of modules of a quasi-coherent module over the structure sheaf. -/
noncomputable def toQCoh (F : PresheafOfModules.{u} (structureSheaf 𝒳))
    (hF : IsQuasicoherent F) : 𝒳.QCoh where
  module x := F.obj (op (op x))
  map φ := F.restrictₛₗ φ.op.op
  map_id x m := by
    change F.map (𝟙 _) m = m
    rw [F.map_id]
    rfl
  map_comp φ ψ m := F.map_comp_apply φ.op.op ψ.op.op m
  cartesian {x y} φ := (QCoh.isIso_extendScalars_iff_existsUnique (R := 𝒳.p.obj x)
    (S := 𝒳.p.obj y) (𝒳.p.map φ).hom.toRingHom (F.obj (op (op x))) (F.obj (op (op y)))
    (F.restrictₛₗ φ.op.op)).1 (hF φ)

/-- The functor from the quasi-coherent sheaves given by families of modules to the modules over the
structure sheaf. -/
noncomputable def qcohFunctor (𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)) :
    𝒳.QCoh ⥤ PresheafOfModules.{u} (structureSheaf 𝒳) where
  obj := ofQCoh
  map α :=
    { app := fun X => ModuleCat.ofHom (α.1 X.unop.unop)
      naturality := fun f => ModuleCat.hom_ext (LinearMap.ext fun m => α.2 f.unop.unop m) }

/-- Every map between the modules of two quasi-coherent sheaves is a map of the sheaves. -/
theorem full_qcohFunctor : (qcohFunctor 𝒳).Full :=
  ⟨fun β => ⟨⟨fun x => (β.app (op (op x))).hom, fun φ m =>
    PresheafOfModules.naturality_apply β φ.op.op m⟩, rfl⟩⟩

/-- A map of quasi-coherent sheaves is determined by the map of the modules. -/
theorem faithful_qcohFunctor : (qcohFunctor 𝒳).Faithful :=
  ⟨fun h => Subtype.ext (funext fun x => congrArg ModuleCat.Hom.hom
    (congrArg (fun γ => PresheafOfModules.Hom.app γ (op (op x))) h))⟩

/-- A module that is isomorphic to a quasi-coherent one is quasi-coherent. -/
theorem isQuasicoherent_of_iso {F F' : PresheafOfModules.{u} (structureSheaf 𝒳)} (e : F ≅ F')
    (h : IsQuasicoherent F) : IsQuasicoherent F' := by
  intro x y φ
  let L := ModuleCat.extendScalars (𝒳.p.map φ).hom.toRingHom
  let R := ModuleCat.restrictScalars (𝒳.p.map φ).hom.toRingHom
  let adj : L ⊣ R := ModuleCat.extendRestrictScalarsAdj (𝒳.p.map φ).hom.toRingHom
  let A (F : PresheafOfModules.{u} (structureSheaf 𝒳)) : ModuleCat.{u} (𝒳.p.obj x) :=
    F.obj (op (op x))
  let B (F : PresheafOfModules.{u} (structureSheaf 𝒳)) : ModuleCat.{u} (𝒳.p.obj y) :=
    F.obj (op (op y))
  let r (F : PresheafOfModules.{u} (structureSheaf 𝒳)) : A F ⟶ R.obj (B F) := F.map φ.op.op
  let a : A F' ⟶ A F := e.inv.app (op (op x))
  let b : B F ⟶ B F' := e.hom.app (op (op y))
  have ha : IsIso a := inferInstanceAs
    (IsIso ((PresheafOfModules.evaluation _ (op (op x))).map e.inv))
  have hb : IsIso b := inferInstanceAs
    (IsIso ((PresheafOfModules.evaluation _ (op (op y))).map e.hom))
  have hF : IsIso ((adj.homEquiv (A F) (B F)).symm (r F)) := h φ
  let c : A F ⟶ A F' := e.hom.app (op (op x))
  have h1 : r F ≫ R.map b = c ≫ r F' := e.hom.naturality φ.op.op
  have h2 : a ≫ c = 𝟙 (A F') :=
    congrArg (fun γ => PresheafOfModules.Hom.app γ (op (op x))) e.inv_hom_id
  have key : r F' = a ≫ r F ≫ R.map b := by
    rw [h1, ← Category.assoc, h2, Category.id_comp]
  change IsIso ((adj.homEquiv (A F') (B F')).symm (r F'))
  rw [key, adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm]
  infer_instance

/-- The quasi-coherent modules over the structure sheaf are those of the quasi-coherent sheaves
given by families of modules. -/
theorem isQuasicoherent_iff_essImage (F : PresheafOfModules.{u} (structureSheaf 𝒳)) :
    IsQuasicoherent F ↔ (qcohFunctor 𝒳).essImage F := by
  constructor
  · intro hF
    exact ⟨toQCoh F hF, ⟨PresheafOfModules.isoMk (fun X => Iso.refl _) fun X Y f => by
      ext
      rfl⟩⟩
  · rintro ⟨N, ⟨e⟩⟩
    exact isQuasicoherent_of_iso e (isQuasicoherent_ofQCoh N)

/-- On a functor `G` on the commutative `k`-algebras with values in sets, the quasi-coherent modules
are those on the functor of points `G`. -/
theorem isQuasicoherent_iff_isCartesianModule (G : CommAlgCat.{u} k ⥤ Type w)
    (F : StatementNotions.SatakeTorus.AffineModules G) :
    IsQuasicoherent (𝒳 := .ofFunctor (CategoryOfElements.π G)) F ↔
      StatementNotions.SatakeTorus.IsCartesianModule G F :=
  ⟨fun h _ _ f => h f.unop.unop, fun h _ _ φ => h φ.op.op⟩

/-- The structure sheaf is a quasi-coherent module over itself. -/
theorem isQuasicoherent_unit : IsQuasicoherent (PresheafOfModules.unit (structureSheaf 𝒳)) :=
  (isQuasicoherent_iff_essImage _).2 ⟨QCoh.structureSheaf 𝒳,
    ⟨PresheafOfModules.isoMk (fun X => Iso.refl _) fun X Y f => by
      ext
      rfl⟩⟩

/-- The restriction map of a quasi-coherent sheaf along an arrow over an isomorphism of algebras is
bijective. -/
theorem bijective_qcohMap_of_isIso (N : 𝒳.QCoh) {x y : 𝒳.obj} (φ : x ⟶ y)
    (hφ : IsIso (𝒳.p.map φ)) : Function.Bijective (N.map φ) := by
  let f : 𝒳.p.obj x →ₐ[k] 𝒳.p.obj y := (𝒳.p.map φ).hom
  let f' : 𝒳.p.obj y →ₐ[k] 𝒳.p.obj x := (inv (𝒳.p.map φ)).hom
  have h₁ : ∀ a, f' (f a) = a := fun a =>
    congrArg (fun g : 𝒳.p.obj x ⟶ 𝒳.p.obj x => g.hom a) (IsIso.hom_inv_id (𝒳.p.map φ))
  have h₂ : ∀ b, f (f' b) = b := fun b =>
    congrArg (fun g : 𝒳.p.obj y ⟶ 𝒳.p.obj y => g.hom b) (IsIso.inv_hom_id (𝒳.p.map φ))
  constructor
  · let P : ModuleCat.{u} (𝒳.p.obj y) := (ModuleCat.restrictScalars f'.toRingHom).obj (N.module x)
    let g : N.module x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] P :=
      { toFun := fun m => m
        map_add' := fun _ _ => rfl
        map_smul' := fun a (m : N.module x) =>
          congrArg (fun c : 𝒳.p.obj x => (c • m : N.module x)) (h₁ a).symm }
    obtain ⟨h, hh, -⟩ := N.cartesian φ P g
    intro m m' e
    exact (hh m).symm.trans ((congrArg h e).trans (hh m'))
  · intro n
    have h1 : n ∈ Submodule.span (𝒳.p.obj y) (Set.range (N.map φ)) := by
      rw [QCoh.span_range_map]
      trivial
    induction h1 using Submodule.span_induction with
    | mem n h => exact h
    | zero => exact ⟨0, map_zero (N.map φ)⟩
    | add n n' _ _ h h' =>
      obtain ⟨m, rfl⟩ := h
      obtain ⟨m', rfl⟩ := h'
      exact ⟨m + m', map_add (N.map φ) m m'⟩
    | smul b n _ h =>
      obtain ⟨m, rfl⟩ := h
      refine ⟨f' b • m, ((N.map φ).map_smulₛₗ (f' b) m).trans ?_⟩
      exact congrArg (· • N.map φ m) (h₂ b)

/-- Over an isomorphism of algebras the restriction map of a quasi-coherent module is bijective; so
the automorphisms of a point act on the module over it. -/
theorem bijective_map_of_isIso {F : PresheafOfModules.{u} (structureSheaf 𝒳)}
    (hF : IsQuasicoherent F) {x y : 𝒳.obj} (φ : x ⟶ y) (hφ : IsIso (𝒳.p.map φ)) :
    Function.Bijective (F.map φ.op.op) :=
  bijective_qcohMap_of_isIso (toQCoh F hF) φ hφ

end Quasicoherent

section Differentials

open PresheafOfModules.DifferentialsConstruction

open scoped Polynomial KaehlerDifferential

variable (k : Type u) [Field k]

/-- The structure maps of the commutative `k`-algebras, from the constant presheaf with value `k` to
the structure sheaf of `Spec k`. -/
def structureMap : (Functor.const _).obj (CommRingCat.of k) ⟶
    unopUnop (CommAlgCat.{u} k) ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} where
  app X := CommRingCat.ofHom (algebraMap k X.unop.unop)
  naturality X Y f := by
    ext a
    exact (f.unop.unop.hom.commutes a).symm

/-- The presheaf of modules of differentials `R ↦ Ω[R⁄k]` on `Spec k` is not quasi-coherent. -/
theorem not_isQuasicoherent_differentials :
    ¬ IsQuasicoherent (𝒳 := QCoh.point k) (relativeDifferentials' (structureMap k)) := by
  intro h
  let φ : CommAlgCat.of k k ⟶ CommAlgCat.of k k[X] := CommAlgCat.ofHom (Algebra.ofId k k[X])
  have h1 := QCoh.span_range_map (𝒳 := QCoh.point k) (toQCoh _ h) φ
  have h0 : Subsingleton ((toQCoh _ h).module (CommAlgCat.of k k)) := by
    let : Algebra k k := (algebraMap k k).toAlgebra
    exact KaehlerDifferential.subsingleton_of_surjective k k Function.surjective_id
  have h2 : Subsingleton ((toQCoh _ h).module (CommAlgCat.of k k[X])) := by
    refine (Submodule.subsingleton_iff k[X]).1 (subsingleton_of_bot_eq_top ?_)
    rw [← h1, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨m, rfl⟩
    rw [Subsingleton.elim m 0, map_zero]
  have key : ∀ i : Algebra k k[X], i = Polynomial.algebraOfAlgebra →
      ¬ Subsingleton (@KaehlerDifferential k k[X] _ _ i) := by
    rintro _ rfl h3
    exact not_subsingleton k[X]
      (KaehlerDifferential.polynomialEquiv k).symm.toEquiv.subsingleton
  exact key (algebraMap k k[X]).toAlgebra (Algebra.algebra_ext _ _ fun _ => rfl) h2

end Differentials

end Published3
