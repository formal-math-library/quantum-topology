import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem
import Canon.StatementNotions.WebsterWilliamson.OpenPart
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# The restriction of Weil sheaves to an open substack

An open substack of a quotient stack is the quotient of an open subspace by the same group. Weil
sheaves on the stack have a restriction to it, and so have `ℓ`-adic systems.

## Main definitions

* `WebsterWilliamson.Weil.openSubstack U`: the open substack of an open subspace `U`.
* `WebsterWilliamson.Weil.restriction F U R`: the restriction of Weil sheaves of `R`-modules.
* `WebsterWilliamson.Adic.restriction F E U`: the restriction `j^*` of `ℓ`-adic systems.
* `Supplements.WebsterWilliamson.Adic.inverseImage F E U`: the inverse image `j^*` of complexes.
-/

open CategoryTheory Functor

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack LisseEtale

section Systems

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C} {Q : D ⥤ D} (G : C ⥤ D)
  (α : G ⋙ Q ≅ P ⋙ G)

/-- Let a functor `G` commute with endofunctors `P` and `Q`. It takes a projective system with an
isomorphism with its image under `P` to one with an isomorphism with its image under `Q`. -/
def mapSystem : ObjectProperty.FullSubcategory (fun V : Endofunctor.Algebra
      ((whiskeringRight ℕᵒᵖ C C).obj P) ↦ IsIso V.str) ⥤
    ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra
      ((whiskeringRight ℕᵒᵖ D D).obj Q) ↦ IsIso V.str where
  obj V := ⟨⟨V.obj.a ⋙ G, whiskerLeft V.obj.a α.hom ≫ whiskerRight V.obj.str G⟩,
    have : IsIso V.obj.str := V.property
    IsIso.comp_isIso' (isIso_whiskerLeft ..) (isIso_whiskerRight ..)⟩
  map {V W} f := ObjectProperty.homMk ⟨whiskerRight f.hom.f G, by
    ext n
    have h₁ := α.hom.naturality (f.hom.f.app n)
    have h₂ := congr(G.map ($(f.hom.h).app n))
    dsimp at h₁ h₂ ⊢
    rw [reassoc_of% h₁, ← G.map_comp, h₂, G.map_comp, Category.assoc]⟩

end Systems

section OpenSubstack

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- The open substack of an open subspace that the group preserves: its quotient by the same
group. -/
def openSubstack (U : OpenPart S) : QuotientStack k :=
  .mk S.group
    { obj A := U.1 A
      map f := ↾fun x ↦ ⟨mapPoint f.hom x.1, OpenPart.map f.hom x.2⟩
      map_id A := by
        ext x
        exact mapPoint_id x.1
      map_comp f g := by
        ext x
        exact mapPoint_comp g.hom f.hom x.1 }
    (fun A ↦ (inferInstance : MulAction (S.Group A) (U.1 A)))
    fun f g x ↦ Subtype.ext (mapPoint_smul f.hom g x.1)

end OpenSubstack

section Smooth

variable {k : Type} [Field k] {S : QuotientStack k} {U : OpenPart S} {A : Type} [CommRing A]
  [Algebra k A]

theorem isSmooth_val {x : (openSubstack U).Points A} (hx : IsSmooth x) : IsSmooth (S := S) x.1 := by
  intro B _ _ I hI y f g h
  have hy : y ∈ U.1 B := OpenPart.of_quotient ⟨2, hI⟩ (h ▸ (U.1 _).smul_mem g (OpenPart.map f x.2))
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI ⟨y, hy⟩ f g (Subtype.ext h)
  exact ⟨f', g', h₁, h₂, congrArg Subtype.val h₃⟩

theorem isSmooth_mk {x : S.Points A} (hx : IsSmooth x) (h : x ∈ U.1 A) :
    IsSmooth (S := openSubstack U) ⟨x, h⟩ := by
  intro B _ _ I hI y f g h
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI y.1 f g (congrArg Subtype.val h)
  exact ⟨f', g', h₁, h₂, Subtype.ext h₃⟩

end Smooth

variable {k : Type} [Field k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] (U : OpenPart S)

/-- The inclusion of the open substack takes smooth maps to the open substack to smooth maps to the
whole stack. -/
def openInclusion : LisseEtale (openSubstack U) F ⥤ LisseEtale S F where
  obj p := ⟨⟨p.ring, p.structureMap, p.point.1⟩, p.finiteType, isSmooth_val p.isSmooth⟩
  map f := .mk f.algHom f.comp_structureMap f.translation (congrArg Subtype.val f.translation_smul)

instance : (openInclusion F U).Faithful where
  map_injective h := Hom.ext (congrArg Hom.algHom h :) (congrArg Hom.translation h :)

instance : (openInclusion F U).Full where
  map_surjective {p q} f := ⟨Hom.mk (p := p) (q := q) f.algHom f.comp_structureMap f.translation
    (Subtype.ext f.translation_smul), rfl⟩

instance : (openInclusion F U).IsContinuous (lisseEtaleTopology (openSubstack U) F)
    (lisseEtaleTopology S F) := by
  refine isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ _ fun {p q} f ↦ ?_) ⟨fun {p R} hR P ↦ ?_⟩
  · have h : q.point ∈ U.1 q.ring := ((U.1 _).smul_mem_iff' f.translation).1
      (f.translation_smul ▸ OpenPart.map f.algHom p.point.2)
    exact ⟨⟨⟨q.ring, q.structureMap, ⟨q.point, h⟩⟩, q.finiteType, isSmooth_mk q.isSmooth h⟩,
      Iso.refl _⟩
  · obtain ⟨q, f, hf, hf', hP⟩ := hR P
    exact ⟨_, (openInclusion F U).map f, ⟨q, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hf', hP⟩

variable (R : Type) [CommRing R]

/-- The restriction of sheaves on the lisse-étale site to the open substack. -/
abbrev sheafRestriction : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology (openSubstack U) F) (ModuleCat.{0} R) :=
  (openInclusion F U).sheafPushforwardContinuous _ _ _

/-- Restriction commutes with the inverse image under an automorphism of `F`. -/
def restrictionConj (σ : F ≃ₐ[k] F) :
    sheafRestriction F U R ⋙ (conj σ).sheafPushforwardContinuous _ _ _ ≅
      (conj σ).sheafPushforwardContinuous _ _ (lisseEtaleTopology S F) ⋙ sheafRestriction F U R :=
  NatIso.ofComponents fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun p ↦ Iso.refl _)

/-- The restriction `j^*` of Weil sheaves to an open substack.

See more: bbd-faisceaux-pervers p.44
See more: webster-williamson-geometric-construction-colored p.10
Convention: the Weil sheaves are all projective systems of sheaves of `R`-modules with a Frobenius isomorphism. They are the modules on a ringed topos, as in 1.4.1, and the `ℓ`-adic sheaves are among them. -/
def restriction [Fintype k] [Algebra.IsAlgebraic k F] :
    WeilSystem S F R ⥤ WeilSystem (openSubstack U) F R :=
  mapSystem (sheafRestriction F U R) (restrictionConj F U R _)

instance : (sheafRestriction F U R).Additive where

end WebsterWilliamson.Weil

/-- If a number kills an object, then it kills the image under an additive functor. -/
theorem CategoryTheory.Functor.nsmul_id_obj_eq_zero {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Additive] {X : C} {n : ℕ} (h : n • 𝟙 X = 0) :
    n • 𝟙 (G.obj X) = 0 := by
  rw [← G.map_id, ← G.map_nsmul, h, G.map_zero]

namespace WebsterWilliamson.Adic

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The restriction `j^*` to an open substack, for the modules over the projective system of the
rings `O / ℓ ^ m`, where `O` is the ring of integers of an extension `E` of the `ℓ`-adic numbers.

See more: bbd-faisceaux-pervers p.44
See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
Convention: this is the functor `j^*` of 1.4.1 between modules. The inverse image `f^*` of complexes is `inverseImage`. The ringed topos is that of the projective systems of Weil sheaves on a quotient stack, with the projective system of the rings `O / ℓ ^ m`. Its modules are the systems where `ℓ ^ m` kills the `m`-th sheaf. -/
def restriction : ModuleSystem S F E ⥤ ModuleSystem (openSubstack U) F E :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ mapSystem (sheafRestriction F U _) (restrictionConj F U _ _))
      fun V m ↦ (sheafRestriction F U _).nsmul_id_obj_eq_zero (V.property m)

instance : (restriction F E U).Additive where

end WebsterWilliamson.Adic

namespace Supplements.WebsterWilliamson.Adic

open _root_.WebsterWilliamson _root_.WebsterWilliamson.Adic Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : QuotientStack.OpenPart S)

/-- The inverse image `j^*` of complexes for the inclusion `j` of an open substack: the right
derived functor of the restriction `j^*` of `ℓ`-adic systems, which is exact.

See more: bbd-faisceaux-pervers p.45
See more: bbd-faisceaux-pervers p.44
Convention: the ringed topos is that of the projective systems of Weil sheaves on a quotient stack, with the projective system of the rings `O / ℓ ^ m`, where `O` is the ring of integers of an extension of the `ℓ`-adic numbers. -/
def inverseImage : DerivedCategory.Plus (ModuleSystem S F E) ⥤
    DerivedCategory.Plus (ModuleSystem (openSubstack U) F E) :=
  (restriction F E U).rightDerivedFunctorPlus

end Supplements.WebsterWilliamson.Adic
