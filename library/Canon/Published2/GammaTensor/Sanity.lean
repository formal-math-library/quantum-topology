import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.Checks.HigherCatHomotopy.Recursion
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarExtension
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.Links2.GammaTensor.Discrete
import Canon.Lemmas.Links2.GammaTensor.Strict
import Canon.Published2.GammaTensor
import Canon.TensorCat.TC.Presentation

/-!
# Tests for tensor products in a symmetric monoidal Segal space

Any two objects have a tensor product, which is unique up to isomorphism. In a symmetric monoidal
Segal space the tensor products of `a` and `b` are the objects isomorphic to `a ⊗ b` in the
symmetric monoidal homotopy category. In the `Γ`-object of a commutative monoid they are the sum. On
classes of 1-morphisms the tensor product is that of the homotopy category. In the symmetric
monoidal 2-category with one object and the natural numbers as 1-morphisms it is the addition.
-/

namespace Published2.GammaTensorTests

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie GammaTensor MonoidalCategory StatementNotions

variable {n : ℕ}

section Objects

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {hA : IsSymmetricMonoidal A}
  {a b c a' b' c' : (A.obj (1 : ℕ)).Obj}

/-- The factors of an object of `A⟨m⟩` in a symmetric monoidal Segal space can be prescribed, up to
isomorphism. -/
theorem exists_factors (hA : IsSymmetricMonoidal A) {m : ℕ} (x : Fin m → (A.obj (1 : ℕ)).Obj) :
    ∃ p : (A.obj m).Obj, ∀ i, Nonempty (ImageIso hA (SegalGamma.segalMorphism m i) p (x i)) := by
  obtain ⟨k, hk⟩ := (bijective_π₀_of_pi_lift
    (fun i => (A.map (SegalGamma.segalMorphism m i)).app (op (zeroIndex (n + 1))))
    (hA.2 m _)).2 fun i => SSet.π₀.mk (x i)
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective k
  have := (hA.1 (1 : ℕ)).1.kanComplex_obj 0 (zeroIndex (n + 1))
  exact ⟨p, fun i => FirstHoCat.nonempty_iso_of_π₀_eq
    ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hk i))⟩

/-- Any two objects of a symmetric monoidal Segal space have a tensor product. -/
theorem exists_tensorWitness (hA : IsSymmetricMonoidal A) (a b : (A.obj (1 : ℕ)).Obj) :
    ∃ c, Nonempty (TensorWitness hA a b c) := by
  obtain ⟨p, hp⟩ := exists_factors hA ![a, b]
  exact ⟨_, ⟨p, (hp 0).some, (hp 1).some, .refl _⟩⟩

/-- The tensor products of two objects are the objects isomorphic to one of them. -/
theorem nonempty_tensorWitness_iff_nonempty_iso (t : TensorWitness hA a b c) :
    Nonempty (TensorWitness hA a b c') ↔ Nonempty
      ((⟨c⟩ : FirstHoCat (A.obj (1 : ℕ)) (isSegalSpace_zeroSlice (hA.1 _))) ≅ ⟨c'⟩) := by
  refine ⟨fun ⟨t'⟩ => ?_, fun ⟨e⟩ => ⟨t.pair, t.fst, t.snd, t.fold ≪≫ e⟩⟩
  let F := Functor.pi' fun i => FirstHoCat.map (h := isSegalSpace_zeroSlice (hA.1 (2 : ℕ)))
    (h' := isSegalSpace_zeroSlice (hA.1 (1 : ℕ))) (A.map (SegalGamma.segalMorphism 2 i))
  have : F.IsEquivalence := isEquivalence_pi'_firstHoCatMap _
    (fun K => (hA.1 (2 : ℕ)).1.kanComplex_obj 0 K.unop)
    (fun _ K => (hA.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop) (hA.2 2)
  let e : (⟨t.pair⟩ : FirstHoCat _ _) ≅ ⟨t'.pair⟩ := F.preimageIso (Pi.isoMk
    (Fin.cons (t.fst ≪≫ t'.fst.symm) (Fin.cons (t.snd ≪≫ t'.snd.symm) finZeroElim)))
  exact ⟨t.fold.symm ≪≫ (FirstHoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).mapIso e ≪≫ t'.fold⟩

/-- In a symmetric monoidal complete Segal space the tensor products of two objects are those of
`TensorCat.IsTensorObj`. -/
theorem nonempty_tensorWitness_iff_isTensorObj (hA : IsSymmetricMonoidalComplete A) :
    Nonempty (TensorWitness hA.1 a b c) ↔ TensorCat.IsTensorObj A a b c := by
  have h {m : SegalGamma} (f : m ⟶ (1 : ℕ)) (p : (A.obj m).Obj) (x : (A.obj (1 : ℕ)).Obj) :
      Nonempty (ImageIso hA.1 f p x) ↔ IsEquivalentObj _ (objMap (A.map f) p) x := by
    have := (hA.1.1 (1 : ℕ)).1.kanComplex_obj 0 (zeroIndex (n + 1))
    refine ⟨fun ⟨i⟩ => (Checks.HomotopyCategory.isEquivalentObj_iff_nonempty_iso (hA.1.1 _) _ _).2
      ⟨FirstHoCat.toHoCat.mapIso i⟩, fun h => FirstHoCat.nonempty_iso_of_π₀_eq ?_⟩
    exact (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
      (hA.2 _) _ _).1 h
  have e : TensorCat.foldMorphism = SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  unfold TensorCat.IsTensorObj TensorCat.IsTensorWitness
  rw [e]
  exact ⟨fun ⟨p, f, g, k⟩ => ⟨p, (h _ _ _).1 ⟨f⟩, (h _ _ _).1 ⟨g⟩, (h _ _ _).1 ⟨k⟩⟩,
    fun ⟨p, f, g, k⟩ => ⟨p, ((h _ _ _).2 f).some, ((h _ _ _).2 g).some, ((h _ _ _).2 k).some⟩⟩

/-- The isomorphism with the tensor product of the homotopy category. -/
noncomputable def tensorIso [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (I : InducedComparisons A)
    (t : TensorWitness hA a b c) : hoCat.mk a ⊗ hoCat.mk b ≅ hoCat.mk c :=
  (FirstHoCat.toHoCat.mapIso t.fst ⊗ᵢ FirstHoCat.toHoCat.mapIso t.snd).symm ≪≫
    I.tensorIso.app (hoCat.mk t.pair) ≪≫ FirstHoCat.toHoCat.mapIso t.fold

/-- In a symmetric monoidal Segal space the tensor products of `a` and `b` are the objects
isomorphic to `a ⊗ b` in the symmetric monoidal homotopy category. -/
theorem nonempty_tensorWitness_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (I : InducedComparisons A) (a b c : (A.obj (1 : ℕ)).Obj) :
    Nonempty (TensorWitness I.isSymmetricMonoidal a b c) ↔
      Nonempty (hoCat.mk a ⊗ hoCat.mk b ≅ hoCat.mk c) := by
  refine ⟨fun ⟨t⟩ => ⟨tensorIso I t⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨c', ⟨t⟩⟩ := exists_tensorWitness I.isSymmetricMonoidal a b
  have := FirstHoCat.isEquivalence_toHoCat (h := isSegalSpace_zeroSlice
    (I.isSymmetricMonoidal.1 (1 : ℕ)))
  exact (nonempty_tensorWitness_iff_nonempty_iso t).2
    ⟨FirstHoCat.toHoCat.preimageIso ((tensorIso I t).symm ≪≫ e)⟩

/-- In a commutative monoid, a symmetric monoidal category with only identity morphisms, an element
is a tensor product of two others exactly when it is their sum. -/
theorem nonempty_tensorWitness_gammaConst_iff {M : Type u} [AddCommMonoid M] (n : ℕ) (a b c : M) :
    Nonempty (TensorWitness (isSymmetricMonoidalComplete_gammaConst (n + 1) M).1
      (gammaConst.ofElement _ _ a) (gammaConst.ofElement _ _ b) (gammaConst.ofElement _ _ c)) ↔
        c = a + b := by
  have hfold : SegalGamma.ofFun ![1, 1] = SegalGamma.fold := SegalGamma.hom_ext (by decide)
  constructor
  · rintro ⟨p, h₀, h₁, h₂⟩
    replace h₂ := eq_of_iso_gammaConst h₂
    rw [hfold] at h₂
    have e₀ := congrFun ((gammaConst_map_segalMorphism 2 0 p _ _).symm.trans
      (eq_of_iso_gammaConst h₀)) 0
    have e₁ := congrFun ((gammaConst_map_segalMorphism 2 1 p _ _).symm.trans
      (eq_of_iso_gammaConst h₁)) 0
    have e := congrFun ((gammaConst_map_fold p _ _).symm.trans h₂) 0
    exact e.symm.trans (congrArg₂ (· + ·) e₀ e₁)
  · rintro rfl
    exact ⟨.ofEq ![a, b] (gammaConst_map_segalMorphism 2 0 _ _ _)
      (gammaConst_map_segalMorphism 2 1 _ _ _)
      ((congrArg (fun f => objMap (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).map f) _)
        hfold).trans (gammaConst_map_fold _ _ _))⟩

/-- In the natural numbers `2` is a tensor product of `1` and `1`. -/
theorem nonempty_tensorWitness_one_one_two :
    Nonempty (TensorWitness (isSymmetricMonoidalComplete_gammaConst 1 ℕ).1
      (gammaConst.ofElement _ _ 1) (gammaConst.ofElement _ _ 1) (gammaConst.ofElement _ _ 2)) :=
  (nonempty_tensorWitness_gammaConst_iff 0 1 1 2).2 rfl

end Objects

section Choices

/-- Let `L` be a functor and let the pairs of objects of two categories be equivalent to the objects
of its domain. The functor of two variables that `L` gives is known from its values. -/
theorem nonempty_iso_inv_comp_iff {C D D' E : Type*} [Category C] [Category D] [Category D']
    [Category E] {P Q : C ⥤ D} {P' Q' : C ⥤ D'} {L M : C ⥤ E} (h : (P.prod' P').IsEquivalence)
    (i : Nonempty (P ≅ Q)) (i' : Nonempty (P' ≅ Q')) (k : Nonempty (L ≅ M)) {T : D × D' ⥤ E} :
    Nonempty (T ≅ (P.prod' P').inv ⋙ L) ↔ Nonempty (Q.prod' Q' ⋙ T ≅ M) := by
  obtain ⟨i⟩ := i
  obtain ⟨i'⟩ := i'
  obtain ⟨k⟩ := k
  let F := P.prod' P'
  let j : F ≅ Q.prod' Q' := NatIso.ofComponents (fun u => Iso.prod (i.app u) (i'.app u))
  exact ⟨fun ⟨e⟩ => ⟨Functor.isoWhiskerRight j.symm T ≪≫ Functor.isoWhiskerLeft F e ≪≫
      (Functor.associator F F.inv _).symm ≪≫
        Functor.isoWhiskerRight F.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _ ≪≫ k⟩,
    fun ⟨e⟩ => ⟨(Functor.leftUnitor T).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso.symm T ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft F.inv (Functor.isoWhiskerRight j T ≪≫ e ≪≫ k.symm)⟩⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {hA : IsSymmetricMonoidal A}
  {a b c a' b' c' : (A.obj (1 : ℕ)).Obj}

/-- The equivalences of the homotopy 2-category that represent an isomorphism of the homotopy
category. -/
abbrev Representative {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p : (A.obj m).Obj}
    (i : ImageIso hA f p a) :=
  {e : Bicategory.Equivalence (⟨objMap (A.map f) p⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _))
    ⟨a⟩ // SSet.π₀.mk (HomotopyBicategory.Hom.arrow e.hom) = i.hom}

/-- The image of a 1-morphism from `p` to `p'`, composed with equivalences that represent
isomorphisms from the images of `p` and `p'`. -/
noncomputable abbrev conj {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p p' : (A.obj m).Obj}
    {i : ImageIso hA f p a} {i' : ImageIso hA f p' a'} (e : Representative i)
    (e' : Representative i') : ((⟨p⟩ : HomotopyBicategory (A.obj m) (hA.1 m)) ⟶ ⟨p'⟩) ⥤
      ((⟨a⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨a'⟩) :=
  mapHom hA f p p' ⋙ precomp _ e.1.inv ⋙ postcomp _ e'.1.hom

/-- The tensor product is, up to isomorphism, the functor whose values at the images of the
1-morphisms of `A⟨2⟩` under the two Segal morphisms are their images under the fold map. The
equivalences that represent the isomorphisms may be chosen. -/
theorem nonempty_iso_tensorHom_iff (t : TensorWitness hA a b c) (t' : TensorWitness hA a' b' c')
    (e₁ : Representative t.fst) (e₁' : Representative t'.fst) (e₂ : Representative t.snd)
    (e₂' : Representative t'.snd) (e : Representative t.fold) (e' : Representative t'.fold) {T} :
    Nonempty (T ≅ t.tensorHom t') ↔
      Nonempty ((conj e₁ e₁').prod' (conj e₂ e₂') ⋙ T ≅ conj e e') :=
  nonempty_iso_inv_comp_iff (t.isEquivalence_homFunctor t')
    (nonempty_homFunctor_iso hA t.fst t'.fst e₁.1 e₁'.1 e₁.2 e₁'.2)
    (nonempty_homFunctor_iso hA t.snd t'.snd e₂.1 e₂'.1 e₂.2 e₂'.2)
    (nonempty_homFunctor_iso hA t.fold t'.fold e.1 e'.1 e.2 e'.2)

end Choices

section Arrows

/-- The class of a 1-morphism in the homotopy category. -/
noncomputable abbrev cls {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    {x y : HomotopyBicategory X hX} (f : x ⟶ y) : hoCat.mk x.obj ⟶ hoCat.mk y.obj :=
  hoCat.homMk (HomotopyBicategory.Hom.arrow f)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- The class of an arrow is the image of its path component. -/
theorem homMk_eq_toHoCat_map {X : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace X.zeroSlice}
    {x y : FirstHoCat X h} {f : (X.homSpace x.obj y.obj).Obj} {i : x ⟶ y} (hf : SSet.π₀.mk f = i) :
    hoCat.homMk f = FirstHoCat.toHoCat.map i :=
  (FirstHoCat.classMap_mk (a := x) (b := y) f).symm.trans (congrArg FirstHoCat.classMap hf)

/-- The class of a quasi-inverse is the inverse. -/
theorem cls_inv {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
    {x y : HomotopyBicategory X hX.1} (e : Bicategory.Equivalence x y)
    (i : hoCat.mk x.obj ≅ hoCat.mk y.obj) (h : cls e.hom = i.hom) : cls e.inv = i.inv :=
  (Iso.comp_hom_eq_id i).1 ((congrArg (cls e.inv ≫ ·) h.symm).trans
    ((FieldTheoryResults.homMk_arrow_comp hX _ _).symm.trans
      ((FieldTheoryResults.homMk_arrow_eq_of_iso hX e.counit).trans (FieldTheoryResults.homMk_arrow_id _))))

/-- Composition with equivalences carries the classes along isomorphisms. -/
theorem cls_precomp_postcomp {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
    {x y x' y' : HomotopyBicategory X hX.1} (e : Bicategory.Equivalence x y)
    (e' : Bicategory.Equivalence x' y') (i : hoCat.mk x.obj ≅ hoCat.mk y.obj)
    (i' : hoCat.mk x'.obj ≅ hoCat.mk y'.obj) (h : cls e.hom = i.hom) (h' : cls e'.hom = i'.hom)
    (u : x ⟶ x') :
    cls ((precomp x' e.inv ⋙ postcomp y e'.hom).obj u) = i.inv ≫ cls u ≫ i'.hom := by
  refine (FieldTheoryResults.homMk_arrow_comp hX (e.inv ≫ u) e'.hom).trans ?_
  refine (congrArg₂ (· ≫ ·) ((FieldTheoryResults.homMk_arrow_comp hX e.inv u).trans
    (congrArg (· ≫ cls u) (cls_inv hX e i h))) h').trans (Category.assoc _ _ _)

variable (hA : IsSymmetricMonoidalComplete A) {a b c a' b' c' : (A.obj (1 : ℕ)).Obj}

/-- The class of the image of a 1-morphism. -/
theorem cls_homFunctor {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p p' : (A.obj m).Obj}
    {x x' : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA.1 f p x) (i' : ImageIso hA.1 f p' x')
    (u : (⟨p⟩ : HomotopyBicategory (A.obj m) (hA.1.1 m)) ⟶ ⟨p'⟩) :
    cls ((homFunctor hA.1 i i').obj u) = (FirstHoCat.toHoCat.mapIso i).inv ≫
      (hoCat.map (A.map f)).map (cls u) ≫ (FirstHoCat.toHoCat.mapIso i').hom := by
  have hm {p : (A.obj m).Obj} {x : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA.1 f p x) :
      cls (i.equivalence hA.1).1.hom = (FirstHoCat.toHoCat.mapIso i).hom :=
    homMk_eq_toHoCat_map (i.equivalence hA.1).2
  have hc : cls ((mapHom hA.1 f p p').obj u) = (hoCat.map (A.map f)).map (cls u) :=
    (hoCat.map_map_homMk (A.map f) _).symm
  have h := cls_precomp_postcomp (hA.2 (1 : ℕ)) (i.equivalence hA.1).1 (i'.equivalence hA.1).1
    (FirstHoCat.toHoCat.mapIso i) (FirstHoCat.toHoCat.mapIso i') (hm i) (hm i')
    ((mapHom hA.1 f p p').obj u)
  exact h.trans (congrArg (fun t => (FirstHoCat.toHoCat.mapIso i).inv ≫ t ≫
    (FirstHoCat.toHoCat.mapIso i').hom) hc)

/-- The value at `(f, g)` of a functor `L` after a quasi-inverse of a functor to pairs is the value
of `L` at an object whose components are isomorphic to `f` and `g`. -/
theorem exists_inv_obj {C D D' E : Type*} [Category C] [Category D] [Category D'] [Category E]
    {P : C ⥤ D} {P' : C ⥤ D'} (h : (P.prod' P').IsEquivalence) (L : C ⥤ E) (f : D) (g : D') :
    ∃ u, Nonempty (P.obj u ≅ f) ∧ Nonempty (P'.obj u ≅ g) ∧
      ((P.prod' P').inv ⋙ L).obj (f, g) = L.obj u :=
  let e := (P.prod' P').asEquivalence.counitIso.app (f, g)
  ⟨(P.prod' P').inv.obj (f, g), ⟨(CategoryTheory.Prod.fst _ _).mapIso e⟩,
    ⟨(CategoryTheory.Prod.snd _ _).mapIso e⟩, rfl⟩

/-- A natural isomorphism carried along isomorphisms. -/
theorem conj_tensorHom {C : Type*} [Category C] [MonoidalCategory C]
    {x y z x' y' z' a b c a' b' c' : C} (e : x ≅ a) (i : y ≅ b) (k : z ≅ c) (e' : x' ≅ a')
    (i' : y' ≅ b') (k' : z' ≅ c') {τ : x ⊗ y ≅ z} {τ' : x' ⊗ y' ≅ z'} {p : x ⟶ x'} {q : y ⟶ y'}
    {r : z ⟶ z'} (h : (p ⊗ₘ q) ≫ τ'.hom = τ.hom ≫ r) : k.inv ≫ r ≫ k'.hom =
      ((e ⊗ᵢ i).symm ≪≫ τ ≪≫ k).inv ≫ ((e.inv ≫ p ≫ e'.hom) ⊗ₘ (i.inv ≫ q ≫ i'.hom)) ≫
        ((e' ⊗ᵢ i').symm ≪≫ τ' ≪≫ k').hom := by
  simp [reassoc_of% h]

/-- On classes of 1-morphisms the tensor product is that of the symmetric monoidal homotopy
category. -/
theorem cls_tensorHom [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (I : InducedComparisons A)
    (t : TensorWitness hA.1 a b c) (t' : TensorWitness hA.1 a' b' c')
    (f : (⟨a⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1.1 _)) ⟶ ⟨a'⟩)
    (g : (⟨b⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1.1 _)) ⟶ ⟨b'⟩) :
    cls ((t.tensorHom t').obj (f, g)) =
      (tensorIso I t).inv ≫ (cls f ⊗ₘ cls g) ≫ (tensorIso I t').hom := by
  obtain ⟨u, ⟨i⟩, ⟨j⟩, h⟩ := exists_inv_obj (t.isEquivalence_homFunctor t')
    (homFunctor hA.1 t.fold t'.fold) f g
  have h₀ := (FieldTheoryResults.homMk_arrow_eq_of_iso (hA.2 _) i).symm.trans
    (cls_homFunctor hA t.fst t'.fst u)
  have h₁ := (FieldTheoryResults.homMk_arrow_eq_of_iso (hA.2 _) j).symm.trans
    (cls_homFunctor hA t.snd t'.snd u)
  refine (congrArg (fun f => cls f) h).trans ((cls_homFunctor hA t.fold t'.fold u).trans ?_)
  exact (conj_tensorHom (FirstHoCat.toHoCat.mapIso t.fst) (FirstHoCat.toHoCat.mapIso t.snd)
    (FirstHoCat.toHoCat.mapIso t.fold) (FirstHoCat.toHoCat.mapIso t'.fst)
    (FirstHoCat.toHoCat.mapIso t'.snd) (FirstHoCat.toHoCat.mapIso t'.fold)
    (I.tensorIso.hom.naturality (cls u))).trans (congrArg₂
      (fun f g => (tensorIso I t).inv ≫ (f ⊗ₘ g) ≫ (tensorIso I t').hom) h₀.symm h₁.symm)

end Arrows

section Naturals

/-- The natural numbers as the 1-morphisms of a symmetric monoidal 2-category with one object and
only identity 2-morphisms, whose composition and tensor product are the addition. -/
abbrev natArrows : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  (barGamma 1).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 1

/-- It is a symmetric monoidal complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_natArrows : IsSymmetricMonoidalComplete natArrows :=
  have h (m : ℕ) := isCompleteNFoldSegal_barGamma_extension ℕ
    (fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h) 1 m
  ⟨⟨fun m => (h m).1, fun m _ => (isSymmetricMonoidal_barGamma (k := 1) ℕ).2 m _⟩, h⟩

/-- The numbers that make up an arrow over `⟨m⟩`. -/
def arrowNumbers (m : ℕ) :
    (natArrows.obj m).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 (discrete.obj (Fin m → ℕ)) where
  app K := discrete.map (↾fun (c : Fin m → boxSubmonoid ℕ
    ((initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, K.unop)))) i =>
    boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (c i))
  naturality K K' φ := by
    ext l c
    let c' : Fin m → boxSubmonoid ℕ ((initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, K.unop))) := c
    refine funext fun i => congrArg₂ (c' i).1 (funext fun j => ?_) (funext fun j => ?_)
    all_goals
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl

/-- The arrow that a 1-morphism is, without the paths to its ends. -/
noncomputable def arrow {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    X.homSpace x y ⟶ X.curry _⦋1⦌ where
  app _ := hoPullback.fst _ _
  naturality _ _ _ := by
    dsimp only [homSpace, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

/-- A map of Segal spaces acts on the arrows. -/
theorem homSpaceMapOfEq_comp_arrow {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x x' : X.Obj} {y y' : Y.Obj} (h : objMap f x = y) (h' : objMap f x' = y') :
    homSpaceMapOfEq f h h' ≫ arrow Y y y' = arrow X x x' ≫ (curryMap f).app (op ⦋1⦌) := by
  subst h h'
  exact NatTrans.ext (funext fun K => homSpaceMap_app_comp_fst f x x' K)

/-- The value of a function of the arrows of `X` at a 1-morphism. -/
noncomputable def value {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    {S : Type u} (ν : X.curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
    {x y : HomotopyBicategory X hX} (f : x ⟶ y) : S :=
  objMap ν (objMap (arrow X x.obj y.obj) (HomotopyBicategory.Hom.arrow f))

/-- The 1-morphism that an arrow between two objects gives. -/
noncomputable def ofArrow {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)
    {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hx : edgeSource X.zeroSlice e = X.objZero x)
    (hy : edgeTarget X.zeroSlice e = X.objZero y) : (⟨x⟩ : HomotopyBicategory X hX) ⟶ ⟨y⟩ :=
  let p : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌ :=
    mapSpace.point X.zeroSlice e hx hy
  HomotopyBicategory.homMk (a := ⟨x⟩) (b := ⟨y⟩) p

/-- The value at the 1-morphism of an arrow is the value at the arrow. -/
theorem value_ofArrow {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)
    {S : Type u} (ν : X.curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
    {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hx : edgeSource X.zeroSlice e = X.objZero x)
    (hy : edgeTarget X.zeroSlice e = X.objZero y) : value ν (ofArrow hX e hx hy) = objMap ν e := by
  have h : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.point X.zeroSlice e hx hy) = e := by
    unfold mapSpace.point
    refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
    rw [hoPullback.lift_fst]
    exact SSet.yonedaEquiv_const e
  exact congrArg (objMap ν) h

/-- Isomorphic 1-morphisms have the same value. -/
theorem value_eq_of_iso {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    {S : Type u} (ν : X.curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
    {x y : HomotopyBicategory X hX} {f g : x ⟶ y} (e : f ≅ g) : value ν f = value ν g :=
  objMap_eq_of_iso (X := simplexSpace X (LabelledSimplex.pair x.obj y.obj).vert)
    (arrow X x.obj y.obj ≫ ν) e

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hA : IsSymmetricMonoidal A)
  {a b c a' b' c' : (A.obj (1 : ℕ)).Obj}

/-- A morphism of `Γ` acts on the values. -/
theorem value_homFunctor {S T : Type u} {m : SegalGamma} (f : m ⟶ (1 : ℕ))
    (ν : (A.obj m).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
    (ξ : (A.obj (1 : ℕ)).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj T))
    (g : S → T) (hg : ∀ c, objMap ξ (objMap ((curryMap (A.map f)).app (op ⦋1⦌)) c) = g (objMap ν c))
    {p p' : (A.obj m).Obj} (h : objMap (A.map f) p = a) (h' : objMap (A.map f) p' = a')
    (u : (⟨p⟩ : HomotopyBicategory (A.obj m) (hA.1 m)) ⟶ ⟨p'⟩) :
    value ξ ((homFunctor hA (.ofEq h) (.ofEq h')).obj u) = g (value ν u) := by
  subst h h'
  obtain ⟨i⟩ := nonempty_homFunctor_ofEq_iso hA f p p'
  exact (value_eq_of_iso ξ (i.app u)).trans ((congrArg (fun ψ => objMap ξ (objMap ψ
    (HomotopyBicategory.Hom.arrow u))) (homSpaceMapOfEq_comp_arrow (A.map f) rfl rfl)).trans (hg _))

/-- Let tuples of elements of a commutative monoid be given by the arrows over `⟨m⟩`, such that the
morphisms of `Γ` add them. Then they add in a tensor product of 1-morphisms. -/
theorem value_tensorHom {M : Type u} [AddCommMonoid M]
    (ν : ∀ m : ℕ, (A.obj m).curry _⦋1⦌ ⟶
      NUpleSimplicialSpace.const (n + 1) (discrete.obj (Fin m → M)))
    (hν : ∀ {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m') (c : ((A.obj m).curry _⦋1⦌).Obj),
      objMap (ν m') (objMap ((curryMap (A.map φ)).app (op ⦋1⦌)) c) =
        gammaPush φ.hom.toFun (objMap (ν m) c)) {p p' : (A.obj (2 : ℕ)).Obj} {h₁ h₂ h h₁' h₂' h'}
    (f : (⟨a⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨a'⟩)
    (g : (⟨b⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨b'⟩) :
    value (ν 1) (((.ofEq p h₁ h₂ h : TensorWitness hA a b c).tensorHom
      (.ofEq p' h₁' h₂' h' : TensorWitness hA a' b' c')).obj (f, g)) =
        value (ν 1) f + value (ν 1) g := by
  obtain ⟨u, ⟨i⟩, ⟨j⟩, e⟩ := exists_inv_obj (TensorWitness.isEquivalence_homFunctor
    (hA := hA) (.ofEq p h₁ h₂ h) (.ofEq p' h₁' h₂' h')) (homFunctor hA (.ofEq h) (.ofEq h')) f g
  have e₁ := (value_homFunctor hA _ (ν 2) (ν 1) _ (hν _) h₁ h₁' u).symm.trans
    (value_eq_of_iso (ν 1) i)
  have e₂ := (value_homFunctor hA _ (ν 2) (ν 1) _ (hν _) h₂ h₂' u).symm.trans
    (value_eq_of_iso (ν 1) j)
  refine (congrArg (fun k => value (ν 1) k) e).trans
    ((value_homFunctor hA _ (ν 2) (ν 1) _ (hν _) h h' u).trans (funext fun i => ?_))
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrFun e₁ i) (congrFun e₂ i))
  rw [gammaPush_segalMorphism, gammaPush_segalMorphism]
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (Fin.sum_univ_two _).trans (congrArg₂ (· + ·) (if_pos rfl) (if_pos rfl))

/-- The pairs of numbers that make up the arrows are added by the morphisms of `Γ`. -/
theorem arrowNumbers_map {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m')
    (c : ((natArrows.obj m).curry _⦋1⦌).Obj) :
    objMap (arrowNumbers m') (objMap ((curryMap (natArrows.map φ)).app (op ⦋1⦌)) c) =
      gammaPush φ.hom.toFun (objMap (arrowNumbers m) c) :=
  gammaPush_map (boxSubmonoid.eval (A := ℕ)
    (m := (initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) (fun _ => 0)
    (fun _ => Fin.last _)) φ.hom.toFun c

/-- Every number is that of an arrow. -/
theorem exists_arrowNumbers_eq (p : ℕ) : ∃ e : ((natArrows.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌,
    objMap (arrowNumbers 1) e 0 = p := by
  have hl : (initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)) = fun _ => ⦋1⦌ :=
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  obtain ⟨c, hc⟩ := (boxSubmonoid.eval_corner_bijective (A := ℕ) hl).2 p
  exact ⟨fun _ : Fin 1 => c, hc⟩

/-- There is a symmetric monoidal 2-category with an object `o` whose product with itself is `o`
and whose 1-morphisms from `o` to `o` are the natural numbers, such that their tensor product is
the addition. -/
theorem exists_tensorHom_eq_add : ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (hA : IsSymmetricMonoidalComplete A) (o : (A.obj (1 : ℕ)).Obj) (t : TensorWitness hA.1 o o o)
    (v : ((⟨o⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1.1 _)) ⟶ ⟨o⟩) → ℕ),
    Function.Surjective v ∧ (∀ f g, Nonempty (f ≅ g) → v f = v g) ∧
      ∀ f g, v ((t.tensorHom t).obj (f, g)) = v f + v g := by
  have hs : Subsingleton (natArrows.obj (1 : ℕ)).Obj :=
    barGamma.subsingleton_obj (A := ℕ) (k := 1) 1 (i := 0) rfl
  have hs' : Subsingleton (((natArrows.obj (1 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌) :=
    barGamma.subsingleton_obj (A := ℕ) (k := 1) 1 (i := 0) rfl
  refine ⟨natArrows, isSymmetricMonoidalComplete_natArrows, fun _ => 0,
    .ofEq (fun _ => 0) (hs.elim _ _) (hs.elim _ _) (hs.elim _ _),
    fun f => value (arrowNumbers 1) f 0, fun p => ?_,
    fun f g ⟨e⟩ => congrFun (value_eq_of_iso _ e) 0,
    fun f g => congrFun (value_tensorHom _ arrowNumbers arrowNumbers_map f g) 0⟩
  obtain ⟨e, he⟩ := exists_arrowNumbers_eq p
  exact ⟨_, (congrFun (value_ofArrow _ (arrowNumbers 1) e (hs'.elim _ _) (hs'.elim _ _)) 0).trans
    he⟩

end Naturals

end Published2.GammaTensorTests
