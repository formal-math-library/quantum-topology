/-
Tests for the Deligne–Kelly tensor product.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Products
import Canon.TensorCat.DeligneKelly
import Canon.TensorCat.DeligneTensor.Sanity
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

namespace TensorCat.DeligneKellySanity

open CategoryTheory CategoryTheory.Limits

universe w v u

section link

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- Over a field the right exact functors are the right exact linear functors of Douglas,
Schommer-Pries and Snyder. -/
theorem rexFunctors_iff_isRightExactLinear (G : C ⥤ E) :
    rexFunctors k C E G ↔ IsRightExactLinear k G :=
  Iff.rfl

/-- Over a field the bilinear functors are the right exact bilinear functors of Douglas,
Schommer-Pries and Snyder. -/
theorem rexBifunctors_iff_isRightExactBilinear (F : C ⥤ D ⥤ E) :
    rexBifunctors k C D E F ↔ IsRightExactBilinear k F :=
  Iff.rfl

end link

section

variable {k : Type w} [CommRing k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The universal functor of a Deligne–Kelly tensor product is `k`-linear on morphisms in its
first variable. -/
theorem map_left {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) {c c' : C} (r s : k)
    (f f' : c ⟶ c') (d : D) :
    (T.map (r • f + s • f')).app d = r • (T.map f).app d + s • (T.map f').app d := by
  obtain ⟨h₁, h₂, -⟩ := h.rexBifunctor.2 d
  have e : (T.flip.obj d).map (r • f + s • f') =
      r • (T.flip.obj d).map f + s • (T.flip.obj d).map f' := by
    rw [Functor.map_add, Functor.map_smul, Functor.map_smul]
  exact e

/-- The universal functor of a Deligne–Kelly tensor product is `k`-linear on morphisms in its
second variable. -/
theorem map_right {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) (c : C) {d d' : D}
    (r s : k) (g g' : d ⟶ d') :
    (T.obj c).map (r • g + s • g') = r • (T.obj c).map g + s • (T.obj c).map g' := by
  obtain ⟨h₁, h₂, -⟩ := h.rexBifunctor.1 c
  rw [Functor.map_add, Functor.map_smul, Functor.map_smul]

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] in
/-- The composite of the universal functor with a right exact functor is right exact in the
second variable: it sends the epimorphisms of `D` to epimorphisms. -/
theorem epi_map_map {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) {G : P ⥤ E}
    (hG : rexFunctors k P E G) (c : C) {d d' : D} (g : d ⟶ d') [Epi g] :
    Epi (G.map ((T.obj c).map g)) := by
  have := (rexFunctors_comp k E (h.rexBifunctor.1 c) hG).2.2
  exact preserves_epi_of_preservesColimit (T.obj c ⋙ G) g

/-- The factorization property: every bilinear functor from `C × D` to a finitely cocomplete
linear category is, up to isomorphism, the composite of the universal functor with a right
exact functor. -/
theorem exists_factorization {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E] (B : C ⥤ D ⥤ E)
    (hB : rexBifunctors k C D E B) :
    ∃ G : P ⥤ E, rexFunctors k P E G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight D P E).obj G ≅ B) := by
  have := h.isEquivalence E
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (restrictRex k E T h.rexBifunctor).core)
    ⟨⟨B, hB⟩⟩
  exact ⟨X.of.obj, X.of.property,
    ⟨(rexBifunctors k C D E).ι.mapIso ((Core.inclusion _).mapIso e)⟩⟩

/-- The objects `T (c, d)` detect natural isomorphisms: two isomorphisms between right exact
functors out of a Deligne–Kelly tensor product that agree at these objects are equal. -/
theorem natIso_ext {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E] {G G' : P ⥤ E}
    (hG : rexFunctors k P E G) (hG' : rexFunctors k P E G') (θ θ' : G ≅ G')
    (hθ : ∀ (c : C) (d : D), θ.hom.app ((T.obj c).obj d) = θ'.hom.app ((T.obj c).obj d)) :
    θ = θ' := by
  have := h.isEquivalence E
  let X : Core (rexFunctors k P E).FullSubcategory := ⟨⟨G, hG⟩⟩
  let X' : Core (rexFunctors k P E).FullSubcategory := ⟨⟨G', hG'⟩⟩
  let f : X ⟶ X' := ⟨ObjectProperty.isoMk _ θ⟩
  let f' : X ⟶ X' := ⟨ObjectProperty.isoMk _ θ'⟩
  have hf : (restrictRex k E T h.rexBifunctor).core.map f =
      (restrictRex k E T h.rexBifunctor).core.map f' := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    ext c d
    exact hθ c d
  have e := (restrictRex k E T h.rexBifunctor).core.map_injective hf
  have e' : θ.hom = θ'.hom := congrArg (fun t : X ⟶ X' => t.iso.hom.hom) e
  exact Iso.ext e'

/-- Every natural isomorphism between the composites of the universal functor with two right
exact functors is induced by exactly one natural isomorphism between these: composition with
the universal functor is fully faithful on the groupoids of right exact functors. -/
theorem existsUnique_natIso {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E] {G G' : P ⥤ E}
    (hG : rexFunctors k P E G) (hG' : rexFunctors k P E G')
    (β : T ⋙ (Functor.whiskeringRight D P E).obj G ≅
      T ⋙ (Functor.whiskeringRight D P E).obj G') :
    ∃! θ : G ≅ G', ∀ (c : C) (d : D),
      θ.hom.app ((T.obj c).obj d) = (β.hom.app c).app d := by
  have := h.isEquivalence E
  let X : Core (rexFunctors k P E).FullSubcategory := ⟨⟨G, hG⟩⟩
  let X' : Core (rexFunctors k P E).FullSubcategory := ⟨⟨G', hG'⟩⟩
  let g : (restrictRex k E T h.rexBifunctor).core.obj X ⟶
      (restrictRex k E T h.rexBifunctor).core.obj X' := ⟨ObjectProperty.isoMk _ β⟩
  obtain ⟨f, hf⟩ := (restrictRex k E T h.rexBifunctor).core.map_surjective g
  refine ⟨(rexFunctors k P E).ι.mapIso f.iso, fun c d => ?_, fun θ' hθ' => ?_⟩
  · have e : ((restrictRex k E T h.rexBifunctor).core.map f).iso.hom.hom = g.iso.hom.hom := by
      rw [hf]
    exact congrArg (fun t : T ⋙ (Functor.whiskeringRight D P E).obj G ⟶
      T ⋙ (Functor.whiskeringRight D P E).obj G' => (t.app c).app d) e
  · refine natIso_ext h hG hG' θ' _ fun c d => ?_
    rw [hθ' c d]
    have e : ((restrictRex k E T h.rexBifunctor).core.map f).iso.hom.hom = g.iso.hom.hom := by
      rw [hf]
    exact (congrArg (fun t : T ⋙ (Functor.whiskeringRight D P E).obj G ⟶
      T ⋙ (Functor.whiskeringRight D P E).obj G' => (t.app c).app d) e).symm

/-- The identity functor is right exact. -/
theorem rexFunctors_id : rexFunctors k P P (𝟭 P) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- The Deligne–Kelly tensor product is unique up to equivalence: any two universal bilinear
functors out of `C × D` differ by a right exact equivalence between their targets. -/
theorem exists_equivalence {T : C ⥤ D ⥤ P} {T' : C ⥤ D ⥤ P'}
    (h : IsDeligneKellyProduct k T) (h' : IsDeligneKellyProduct k T') :
    ∃ e : P ≌ P', rexFunctors k P P' e.functor ∧
      Nonempty (T ⋙ (Functor.whiskeringRight D P P').obj e.functor ≅ T') := by
  have := h.hasFiniteColimits
  have := h'.hasFiniteColimits
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_factorization h T' h'.rexBifunctor
  obtain ⟨G', hG', ⟨i'⟩⟩ := exists_factorization h' T h.rexBifunctor
  let β : T ⋙ (Functor.whiskeringRight D P P).obj (G ⋙ G') ≅
      T ⋙ (Functor.whiskeringRight D P P).obj (𝟭 P) :=
    Functor.isoWhiskerRight i ((Functor.whiskeringRight D P' P).obj G') ≪≫ i'
  let β' : T' ⋙ (Functor.whiskeringRight D P' P').obj (G' ⋙ G) ≅
      T' ⋙ (Functor.whiskeringRight D P' P').obj (𝟭 P') :=
    Functor.isoWhiskerRight i' ((Functor.whiskeringRight D P P').obj G) ≪≫ i
  obtain ⟨θ, -, -⟩ := existsUnique_natIso h (rexFunctors_comp k P hG hG') rexFunctors_id β
  obtain ⟨θ', -, -⟩ := existsUnique_natIso h' (rexFunctors_comp k P' hG' hG) rexFunctors_id β'
  exact ⟨CategoryTheory.Equivalence.mk G G' θ.symm θ', hG, ⟨i⟩⟩

/-- The Deligne–Kelly tensor product is symmetric: a functor of two variables that exhibits a
category as the product of `C` and `D` exhibits it, with the variables exchanged, as the product
of `D` and `C`. -/
theorem isDeligneKellyProduct_flip {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) :
    IsDeligneKellyProduct k T.flip where
  hasFiniteColimits := h.hasFiniteColimits
  rexBifunctor := h.rexBifunctor.symm
  isEquivalence E _ _ _ _ := by
    have := h.isEquivalence E
    let S : (rexBifunctors k C D E).FullSubcategory ⥤ (rexBifunctors k D C E).FullSubcategory :=
      (rexBifunctors k D C E).lift ((rexBifunctors k C D E).ι ⋙ flipFunctor C D E)
        fun B => B.property.symm
    let S' : (rexBifunctors k D C E).FullSubcategory ⥤ (rexBifunctors k C D E).FullSubcategory :=
      (rexBifunctors k C D E).lift ((rexBifunctors k D C E).ι ⋙ flipFunctor D C E)
        fun B => B.property.symm
    have : S.IsEquivalence :=
      (CategoryTheory.Equivalence.mk S S' (Iso.refl _) (Iso.refl _)).isEquivalence_functor
    have : S.core.IsEquivalence := S.asEquivalence.core.isEquivalence_functor
    exact Functor.isEquivalence_of_iso
      (Functor.coreComp (restrictRex k E T h.rexBifunctor) S).symm

/-- A Deligne–Kelly tensor product has a zero object: it is finitely cocomplete, and an
initial object of a category enriched in abelian groups is a zero object. -/
theorem hasZeroObject {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) : HasZeroObject P := by
  have := h.hasFiniteColimits
  exact hasZeroObject_of_hasInitial_object

end

section field

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- The universal property does not depend on the functor of two variables beyond its
isomorphism class. -/
theorem of_iso {T T' : C ⥤ D ⥤ P} (e : T ≅ T') (h : IsDeligneKellyProduct k T) :
    IsDeligneKellyProduct k T' where
  hasFiniteColimits := h.hasFiniteColimits
  rexBifunctor := IsRightExactBilinear.of_iso e h.rexBifunctor
  isEquivalence E _ _ _ _ := by
    have h₁ : (postcompBilinear k E T h.rexBifunctor).core.IsEquivalence := h.isEquivalence E
    exact (Functor.isEquivalence_iff_of_iso (Iso.core (postcompBilinearIsoOfIso e h.rexBifunctor
      (IsRightExactBilinear.of_iso e h.rexBifunctor) E))).1 h₁

/-- A universal bilinear functor followed by a right exact equivalence is universal. -/
theorem postcomp_of_isEquivalence {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T)
    (G : P ⥤ P') [G.IsEquivalence] (hG : rexFunctors k P P' G) :
    IsDeligneKellyProduct k (T ⋙ (Functor.whiskeringRight D P P').obj G) where
  hasFiniteColimits := by
    have := h.hasFiniteColimits
    exact ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence G.inv⟩
  rexBifunctor := IsRightExactBilinear.postcomp h.rexBifunctor hG
  isEquivalence E _ _ _ _ := by
    have : (postcompBilinear k E T h.rexBifunctor).core.IsEquivalence := h.isEquivalence E
    have := precompRightExactLinear_isEquivalence G hG E
    have h₁ : (precompRightExactLinear G hG E).core.IsEquivalence :=
      (precompRightExactLinear G hG E).asEquivalence.core.isEquivalence_functor
    have h₂ : (precompRightExactLinear G hG E ⋙
        postcompBilinear k E T h.rexBifunctor).core.IsEquivalence :=
      Functor.isEquivalence_of_iso (Functor.coreComp (precompRightExactLinear G hG E)
        (postcompBilinear k E T h.rexBifunctor)).symm
    exact (Functor.isEquivalence_iff_of_iso
      (Iso.core (postcompBilinearCompIso T h.rexBifunctor G hG E).symm)).1 h₂

end field

section examples

open MonoidalCategory TensorProduct

open scoped ZeroObject

variable (k : Type w) [Field k]

/-- The tensor product of finite-dimensional vector spaces over a field `k` is a
Deligne–Kelly tensor product of the category of finite-dimensional vector spaces with
itself: `Vect ⊠ Vect` is `Vect`. -/
theorem isDeligneKellyProduct_tensor_fgModuleCat :
    IsDeligneKellyProduct k (Functor.curry.obj (tensor (FGModuleCat.{w} k))) where
  hasFiniteColimits := inferInstance
  rexBifunctor := fgModuleCat_isRightExactBilinear_curry_tensor k
  isEquivalence E _ _ _ _ := by
    have hT := fgModuleCat_isRightExactBilinear_curry_tensor k
    have : (postcompBilinear k E (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
        hT).IsEquivalence :=
      { faithful := DeligneTensorSanity.postcompBilinear_faithful hT
        full := DeligneTensorSanity.postcompBilinear_full
          (fgModuleCat_exists_unit_decomposition k) hT
        essSurj := DeligneTensorSanity.postcompBilinear_essSurj
          (fgModuleCat_exists_unit_decomposition k) (fgModuleCat_unit_end_exists_smul k) hT }
    exact (postcompBilinear k E (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
      hT).asEquivalence.core.isEquivalence_functor

/-- The tensor product of modules is a Deligne–Kelly tensor product: for finite-dimensional
algebras `A` and `B` over a field `k`, the finitely generated modules over `A ⊗ B` are the
product of those over `A` and those over `B`. -/
theorem isDeligneKellyProduct_tensorFunctor (A B : Type v) [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    IsDeligneKellyProduct k (FiniteModules.tensorFunctor k (A := A) (B := B)) where
  hasFiniteColimits :=
    have : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k _
    inferInstance
  rexBifunctor := FiniteModules.isRightExactBilinear_tensorFunctor k
  isEquivalence E _ _ _ _ := by
    have : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k _
    have hT := FiniteModules.isRightExactBilinear_tensorFunctor k (A := A) (B := B)
    have hA := FiniteModules.tensorFunctor_map_mulRight_comp_iso k A B
    have hB := FiniteModules.tensorFunctor_obj_map_mulRight_comp_iso k A B
    have : (postcompBilinear k E (FiniteModules.tensorFunctor k (A := A) (B := B))
        hT).IsEquivalence :=
      { faithful := ⟨fun {G G'} θ θ' h => by
          obtain ⟨hadd, -, hcolim⟩ := G.property
          exact ObjectProperty.hom_ext _ (FiniteModules.natTrans_ext_of_whiskerLeft
            (FiniteModules.tensorRingIso k A B) (congrArg (fun t => t.hom) h))⟩
        full := ⟨fun {G G'} η => by
          obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_of_whiskerLeft k
            (FiniteModules.tensorRingIso k A B) (AlgHom.id k _) Function.surjective_id hT hA hB
            G.property G'.property.1 η.hom
          exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ⟩⟩
        essSurj := ⟨fun F => by
          obtain ⟨G, hG, ⟨e⟩⟩ := FiniteModules.exists_functor_of_bilinear k
            (FiniteModules.tensorRingIso k A B) AlgEquiv.refl hT hA hB F.property
          exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
    exact (postcompBilinear k E (FiniteModules.tensorFunctor k (A := A) (B := B))
      hT).asEquivalence.core.isEquivalence_functor

/-- A functor `Vect × Vect → Vect` that vanishes at the pair of one-dimensional spaces is
not a Deligne–Kelly tensor product of `Vect` with itself: the tensor product, which does not
vanish there, would factor through it. -/
theorem not_isDeligneKellyProduct_of_isZero_vect
    (T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k)
    (hT : IsZero ((T.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k)))) :
    ¬ IsDeligneKellyProduct k T := by
  intro h
  have : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization h (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
    (fgModuleCat_isRightExactBilinear_curry_tensor k)
  have := hG.1
  have h0 : IsZero (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) :=
    (G.map_isZero hT).of_iso ((e.app _).app _).symm
  exact Simple.not_isZero (FGModuleCat.of k k) (h0.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)

/-- There is a bilinear functor `Vect × Vect → Vect` that is not a Deligne–Kelly tensor
product: one that sends every pair of spaces to a zero object. -/
theorem exists_rexBifunctors_not_isDeligneKellyProduct_vect :
    ∃ T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k,
      rexBifunctors k _ _ _ T ∧ (∀ X Y : FGModuleCat.{w} k, IsZero ((T.obj X).obj Y)) ∧
        ¬ IsDeligneKellyProduct k T :=
  ⟨Functor.curry.obj (tensor (FGModuleCat.{w} k)) ⋙
      (Functor.whiskeringRight _ _ _).obj ((Functor.const _).obj (0 : FGModuleCat.{w} k)),
    (fgModuleCat_isRightExactBilinear_curry_tensor k).postcomp
      (isRightExactLinear_const_of_isZero (isZero_zero _)),
    fun _ _ => isZero_zero _,
    not_isDeligneKellyProduct_of_isZero_vect k _ (isZero_zero _)⟩

/-- For functors of two variables on finitely generated modules the Deligne–Kelly tensor
product is the Deligne tensor product of Douglas, Schommer-Pries and Snyder: for
finite-dimensional algebras `A` and `B`, a functor `A-mod × B-mod → E` is universal among the
bilinear functors to finitely cocomplete linear categories, up to isomorphism, exactly when `E`
is abelian and the functor is universal among the right exact bilinear functors to linear
abelian categories. -/
theorem isDeligneKellyProduct_iff_isDeligneTensorProduct {A B : Type v} [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] {E : Type (v + 1)}
    [Category.{v} E] [Preadditive E] [Linear k E]
    (T : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ E) :
    IsDeligneKellyProduct k T ↔ IsDeligneTensorProduct k T := by
  have h0 := isDeligneKellyProduct_tensorFunctor k A B
  have h1 := FiniteModules.isDeligneTensorProduct_tensorFunctor k A B
  constructor
  · intro h
    obtain ⟨e, he, ⟨φ⟩⟩ := exists_equivalence h0 h
    exact (h1.postcomp_of_isEquivalence e.functor he).of_iso φ
  · intro h
    obtain ⟨e, he, ⟨φ⟩⟩ := h1.exists_equivalence h
    exact of_iso φ (postcomp_of_isEquivalence h0 e.functor he)

end examples

section presentable

variable {k : Type u} [Field k]
variable {C₀ : Type (u + 1)} [Category.{u} C₀] [Preadditive C₀] [Linear k C₀]
  [HasFiniteColimits C₀]
variable {D₀ : Type (u + 1)} [Category.{u} D₀] [Preadditive D₀] [Linear k D₀]
  [HasFiniteColimits D₀]
variable {P₀ : Type (u + 1)} [Category.{u} P₀] [Preadditive P₀] [Linear k P₀]
variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [IsLocallyPresentable.{u} C]
variable {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  [IsLocallyPresentable.{u} D]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [IsLocallyPresentable.{u} P]

/-- The link with the Deligne–Kelly tensor product of presentable categories: it is the
ind-completion of this one. When `T` is a tensor product of linear categories with finite colimits,
its cocontinuous extension `U` to the ind-completions is a tensor product of presentable
categories. -/
theorem isDeligneKellyProduct_indCompletion {I : C₀ ⥤ C} {J : D₀ ⥤ D} {K : P₀ ⥤ P}
    (hI : PrTensor.IsIndCompletion I) (hI' : IsRightExactLinear k I)
    (hJ : PrTensor.IsIndCompletion J) (hJ' : IsRightExactLinear k J)
    (hK : PrTensor.IsIndCompletion K) (hK' : IsRightExactLinear k K) {T : C₀ ⥤ D₀ ⥤ P₀}
    (hT : IsDeligneKellyProduct k T) {U : C ⥤ D ⥤ P} (hU : PrTensor.IsCocontinuousBilinear k U)
    (e : I ⋙ U ⋙ (Functor.whiskeringLeft D₀ D P).obj J ≅
      T ⋙ (Functor.whiskeringRight D₀ P₀ P).obj K) : PrTensor.IsDeligneKellyProduct k U :=
  SharedLemmasB.IndCompletions.isDeligneKellyProduct_of_restriction hI hI' hJ hJ' hK hK' hT hU e

end presentable

end TensorCat.DeligneKellySanity
