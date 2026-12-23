/-
Tests for the state spaces of framed field theories and the actions of framed mapping class
groups on them.
-/
import Canon.HigherCat.ClosedCellsValue.Sanity
import Canon.HigherCat.LoopAction.Sanity
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.Lemmas.Bordism.Higher.MappingLoopClass
import Canon.Lemmas.BraidedDualizability.ClosedFramedTorus
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.IdentityTheory
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Independence
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MarkingMonodromy
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Markings
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.ThreeTori
import Canon.Lemmas.BraidedDualizability.MarkingConjugation
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.EmptyCells
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.FramedDiffeomorphism
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.MarkedEmbedding
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.TorusPair
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.PrTensor.ClosedCellEmptiness
import Canon.Lemmas.SSet.DiscreteOfNullSpheres
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Manifold.ClosedTangentFramed.Sanity
import Canon.PrTensor.FramedFieldTheory.Sanity
import Canon.PrTensor.FramedFieldTheory.StateSpace
import Canon.PrTensor.FramedFieldTheory.Witnesses.ScalarTransformation

/-!
# Tests for state spaces of framed field theories

* Reading values: for the identity theory of the classifying space of a group, read through an
  equivalence, the loop of an element other than `1` stays non-trivial; closed cells are read as
  isomorphic objects exactly when their values are isomorphic; at the field the identity
  endofunctor gives a line, on which transformations act by their scalars.
* Values: the endofunctors of the values are the only ones whose loops are the values of the theory;
  a theory takes a closed framed manifold, however it is embedded, to one endofunctor up to
  isomorphism, framed diffeomorphic manifolds to isomorphic ones, the empty one to the identity.
* Closed manifolds: each has a marked bordism at the level `(1, …, 1)`, whose embedding is
  injective and determines the framing and whose cell has it as underlying bordism; every
  embedding is the identification of one, and two identifications of one bordism differ by
  exactly one diffeomorphism, which preserves the framing; markings of
  one manifold give cells joined by paths, and one cell only diffeomorphic manifolds; every class
  has a loop, and a path is a loop of one class only.
* Cells: the cells of two closed manifolds are isomorphic, and joined by a path, exactly when the
  manifolds are framed diffeomorphic, so not for a torus and two tori; the cell of a manifold is an
  identity of the unit exactly when the manifold is empty; it carries the framing of the manifold
  and determines its image; a morphism of cells joins two empty or two non-empty manifolds.
* Spaces and actions: the space is the value at the field of any endofunctor whose loop is the
  value; the actions are exactly those that the word categorified asks for; they depend neither
  on the bordism nor on the inverse chosen; all loops of a class have the same monodromy; for the
  identity theory every endofunctor is a value and every scalar is the value of an arrow of
  closed cells; the theory constant at the unit gives lines with trivial actions; values are
  natural in the source.

Tests of the Morita theories take a presentation strict at a unit as a hypothesis: that one
exists over every field is proved in `BraidedDualizability.FFT.exists_strict_tens` and
`BraidedDualizability.FFT.exists_strict_brTens_of_exists`.
-/

namespace PrTensor.StateSpaceSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open BraidedDualizability BrTensPresentation.IsScalarValue
open scoped Manifold ContDiff

/-! ### Reading values -/

section Generic

open LoopActionSanity in
/-- The value of the identity theory of a classifying space is an equivalence of homotopy
categories. -/
theorem isEquivalence_map_closedCellsValue_classifying (H : Type) [Group H] :
    (hoCat.map (symmMonoidalFun.closedCellsValue 0 (n := 1)
      (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H))))).IsEquivalence := by
  unfold symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.strictify_ofNatTrans, Category.id_comp]
  exact LoopActionSanity.isEquivalence_map_resolutionUnit H

open LoopActionSanity in
/-- Reading keeps paths apart: for the identity theory of the classifying space of a group, read
through an equivalence, the loop of an element other than `1` is not sent to the identity. -/
theorem exists_readValue_map_ne_id :
    ∀ (H : Type) [Group H] (h : H), h ≠ 1 →
      ∃ (L : hoCat (closedCells 0 (n := 1) (classifyingGamma H)) ⥤
          hoCat (closedCells 0 (n := 1) (symmMonoidalFun.resolution (classifyingGamma H))))
        (_ : L.IsEquivalence),
        (readValue (symmMonoidalFun.closedCellsValue 0 (n := 1)
            (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H)))) L).map
          (hoCat.homOfPath (x := point H) (y := point H) (loopOf h) (GroupNerve.hom_point_ext _ _)
            (GroupNerve.hom_point_ext _ _)) ≠ 𝟙 _ := by
  intro H _ h hh
  let L := hoCat.map (symmMonoidalFun.closedCellsValue 0 (n := 1)
    (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H))))
  have : L.IsEquivalence := isEquivalence_map_closedCellsValue_classifying H
  refine ⟨L, this, fun he => hh (monodromy_bijective.1 ((L.map_injective ?_).trans
    monodromy_one.symm))⟩
  exact (L.inv.map_injective (he.trans (L.inv.map_id _).symm)).trans (L.map_id _).symm

/-- Reading keeps different values apart: maps are read alike exactly when they have one
value. -/
theorem readValue_map_eq_iff {X Y : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C]
    (f : X ⟶ Y) (L : C ⥤ hoCat Y) [L.IsEquivalence] {c c' : hoCat X} (g g' : c ⟶ c') :
    (readValue f L).map g = (readValue f L).map g' ↔ (hoCat.map f).map g = (hoCat.map f).map g' :=
  ⟨fun h => L.inv.map_injective h, fun h => congrArg L.inv.map h⟩

/-- Objects of a space with Kan levels in one component are isomorphic in the homotopy
category. -/
theorem nonempty_iso_of_π₀_eq {W : NUpleSimplicialSpace.{v} 1}
    (kW : ∀ K, SSet.KanComplex (W.obj K)) {x y : W.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  have : SSet.KanComplex (W.zeroSlice _⦋0⦌) := kW _
  obtain ⟨γ⟩ := SSet.exists_edge_of_π₀_eq
    (congrArg (SSet.mapπ₀ (W.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)) h)
  let q := SSet.yonedaEquiv.symm γ.edge
  have := LoopActionSanity.isIso_homOfPath (x := x) (y := y) q
    (intervalVertex_zero_comp_edge γ) (intervalVertex_one_comp_edge γ)
  exact ⟨asIso (hoCat.homOfPath q (intervalVertex_zero_comp_edge γ)
    (intervalVertex_one_comp_edge γ))⟩

/-- An object whose image is the value is the value read. -/
theorem nonempty_iso_readValue_obj {U W : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C]
    (f : U ⟶ W) (L : C ⥤ hoCat W) [L.IsEquivalence] {x : hoCat U} {g : C}
    (θ : L.obj g ≅ (hoCat.map f).obj x) : Nonempty (g ≅ (readValue f L).obj x) :=
  ⟨L.asEquivalence.unitIso.app g ≪≫ L.inv.mapIso θ⟩

/-- Two closed cells are read as isomorphic objects exactly when their values are isomorphic. -/
theorem nonempty_iso_readValue_obj_iff {X Y : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C]
    (f : X ⟶ Y) (L : C ⥤ hoCat Y) [L.IsEquivalence] (x x' : hoCat X) :
    Nonempty ((readValue f L).obj x ≅ (readValue f L).obj x') ↔
      Nonempty ((hoCat.map f).obj x ≅ (hoCat.map f).obj x') :=
  ⟨fun ⟨i⟩ => ⟨L.inv.preimageIso i⟩, fun ⟨i⟩ => ⟨L.inv.mapIso i⟩⟩

/-- Reading has one answer: a functor is the reading of the values of `f`, up to isomorphism,
exactly when `L` carries it to the values. -/
theorem nonempty_iso_readValue_iff {X Y : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C]
    (f : X ⟶ Y) (L : C ⥤ hoCat Y) [L.IsEquivalence] (V : hoCat X ⥤ C) :
    Nonempty (V ≅ readValue f L) ↔ Nonempty (V ⋙ L ≅ hoCat.map f) :=
  ⟨fun ⟨i⟩ => ⟨Functor.isoWhiskerRight i L ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ L.asEquivalence.counitIso ≪≫ Functor.rightUnitor _⟩,
    fun ⟨i⟩ => ⟨(Functor.rightUnitor V).symm ≪≫
      Functor.isoWhiskerLeft V L.asEquivalence.unitIso ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i L.inv⟩⟩

/-- On the theory constant at the unit every path is read as the identity. -/
theorem readValue_map_unitObj {d : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)}
    {C : Type*} [Category C]
    (L : C ⥤ hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A))) [L.IsEquivalence]
    (e : (A.obj (0 : ℕ)).Obj) {c : (closedCells d (n := 1) F).Obj}
    (q : Δ[1] ⟶ (closedCells d (n := 1) F).zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((closedCells d (n := 1) F).objZero c))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((closedCells d (n := 1) F).objZero c)) :
    (readValue (symmMonoidalFun.closedCellsValue d (n := 1) (symmMonoidalFun.unitObj F A e)) L).map
      (hoCat.homOfPath q h₀ h₁) = 𝟙 _ :=
  (congrArg L.inv.map (symmMonoidalFun.map_homOfPath_unitObj d e q h₀ h₁)).trans (L.inv.map_id _)

/-- The identity endofunctor gives a line. -/
theorem finrank_evalAtField_id :
    ∀ (k : Type) [Field k], Module.finrank k
      ((TensPresentation.evalAtField (k := k)).obj (𝟙 (TensPresentation.unitBimod k))) = 1 :=
  fun k _ => Module.finrank_self k

/-- Every scalar is the value of a transformation of the identity endofunctor. -/
theorem exists_evalAtField_map_eq_smul :
    ∀ (k : Type) [Field k] (c : k), ∃ η : (𝟙 (TensPresentation.unitBimod k)) ⟶ 𝟙 _,
      (TensPresentation.evalAtField.map η).hom = c • LinearMap.id := by
  intro k _ c
  obtain ⟨η, hη⟩ := FramedFieldTheorySanity.exists_app_eq_smul c
  exact ⟨η, congrArg ModuleCat.Hom.hom (hη (ModuleCat.of k k))⟩

/-- In a sub-4-category too the identity endofunctor gives a line. -/
theorem finrank_evalAtField_unitThree {k : Type u} [Field k] (S : SubBrTens k) :
    Module.finrank k (BrTensPresentation.evalAtField.obj (unitThree S)) = 1 :=
  Module.finrank_self k

/-- There the transformation of a scalar acts by the scalar. -/
theorem evalAtField_map_unitFour :
    ∀ (k : Type) [Field k] (S : SubBrTens k) (c : k),
      ((BrTensPresentation.evalAtField (S := S)).map
        (InducedCategory.homMk (X := (unitThree S : BrTensPresentation.UnitEndofunctor S))
          (Y := (unitThree S : BrTensPresentation.UnitEndofunctor S)) (unitFour k c))).hom =
          c • LinearMap.id :=
  fun _ _ _ _ => rfl

/-- A representation given by a map is not trivial when the map is not: the scalars act on the
line, `-1` non-trivially. -/
theorem representationOfMap_scalars_ne_one :
    ∀ (h₁ : (fun a : ℚˣ => (a : ℚ) • (1 : Module.End ℚ ℚ)) 1 = 1)
      (h : ∀ a b, (fun a : ℚˣ => (a : ℚ) • (1 : Module.End ℚ ℚ)) (a * b) =
        (fun a : ℚˣ => (a : ℚ) • (1 : Module.End ℚ ℚ)) a *
          (fun a : ℚˣ => (a : ℚ) • (1 : Module.End ℚ ℚ)) b),
      representationOfMap (fun a : ℚˣ => (a : ℚ) • (1 : Module.End ℚ ℚ)) h₁ h (-1) ≠ 1 := by
  intro h₁ h e
  have := LinearMap.congr_fun e (1 : ℚ)
  norm_num [representationOfMap] at this

/-- The loops of the endofunctors are an equivalence with the closed 2-morphisms of the target, and
a functor to the endofunctors gives the values of a theory exactly when the loops of its
endofunctors are the values. -/
theorem nonempty_natIso_valueEndofunctor_iff {k : Type u} [Field k]
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (Z : (symmMonoidalFun F A).Obj) :
    (TensPresentation.unitLoops hP).IsEquivalence ∧
      ∀ V : hoCat (closedCells 2 (n := 1) F) ⥤
          (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k),
        Nonempty (V ≅ TensPresentation.valueEndofunctor hP Z) ↔
          Nonempty (V ⋙ TensPresentation.unitLoops hP ≅
            hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)) :=
  ⟨inferInstance, nonempty_iso_readValue_iff _ _⟩

/-- An object whose image is a value is the value read, whichever equivalence reads. So an
endofunctor whose loop is the value of a closed 2-morphism or 3-morphism is the endofunctor of that
value. -/
theorem nonempty_iso_valueEndofunctor_obj :
    (∀ {U W : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C] (f : U ⟶ W) (L : C ⥤ hoCat W)
      [L.IsEquivalence] {x : hoCat U} {g : C}, (L.obj g ≅ (hoCat.map f).obj x) →
        Nonempty (g ≅ (readValue f L).obj x)) ∧
    (∀ {k : Type u} [Field k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
      {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
      (Z : (symmMonoidalFun F A).Obj) {c : hoCat (closedCells 2 (n := 1) F)}
      {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k},
      ((TensPresentation.unitLoops hP).obj g ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj c) →
        Nonempty (g ≅ (TensPresentation.valueEndofunctor hP Z).obj c)) ∧
    ∀ {k : Type u} [Field k] {S : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
      {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}
      (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (Z : (symmMonoidalFun F A).Obj)
      {c : hoCat (closedCells 3 (n := 1) F)} {g : BrTensPresentation.UnitEndofunctor S},
      ((BrTensPresentation.unitLoops hP).obj g ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj c) →
        Nonempty (g ≅ (BrTensPresentation.valueEndofunctor hP Z).obj c) :=
  ⟨fun f L _ _ _ θ => nonempty_iso_readValue_obj f L θ,
    fun hP _ _ _ θ => nonempty_iso_readValue_obj _ (TensPresentation.unitLoops hP) θ,
    fun hP _ _ _ θ => nonempty_iso_readValue_obj _ (BrTensPresentation.unitLoops hP) θ⟩

/-- The endofunctor of the value at a closed 2-morphism is `g` up to isomorphism exactly when
the loop of `g` is equivalent to the value there. -/
theorem nonempty_iso_valueEndofunctor_iff {k : Type u} [Field k]
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (Z : (symmMonoidalFun F A).Obj)
    (c : hoCat (closedCells 2 (n := 1) F))
    (g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) :
    Nonempty ((TensPresentation.valueEndofunctor hP Z).obj c ≅ g) ↔
      Nonempty ((TensPresentation.unitLoops hP).obj g ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj c) :=
  FFT.nonempty_iso_valueEndofunctor_iff_two hP Z c g

/-- The theory constant at the unit has the identity endofunctor as value at every closed
2-morphism, and takes every path to the identity transformation. -/
theorem valueEndofunctor_unitObj {k : Type u} [Field k]
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (c : (closedCells 2 (n := 1) F).Obj) :
    Nonempty ((TensPresentation.valueEndofunctor hP (symmMonoidalFun.unitObj F A e)).obj
        (hoCat.mk c) ≅ 𝟙 (TensPresentation.unitBimod k)) ∧
      ∀ (q : Δ[1] ⟶ (closedCells 2 (n := 1) F).zeroSlice _⦋0⦌)
        (h₀ : intervalVertex 0 ≫ q = SSet.const ((closedCells 2 (n := 1) F).objZero c))
        (h₁ : intervalVertex 1 ≫ q = SSet.const ((closedCells 2 (n := 1) F).objZero c)),
        (TensPresentation.valueEndofunctor hP (symmMonoidalFun.unitObj F A e)).map
          (hoCat.homOfPath q h₀ h₁) = 𝟙 _ := by
  refine ⟨?_, fun q h₀ h₁ => by
    unfold TensPresentation.valueEndofunctor
    rw [readValue_map_unitObj (d := 2) (F := F) (TensPresentation.unitLoops hP) e q h₀ h₁]⟩
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    (symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 2 e c
      (FramedFieldTheorySanity.isEquivalentObj_base_two_id hP))
  exact (FFT.nonempty_iso_valueEndofunctor_iff_two hP _ _ _).2
    ⟨eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (FFT.objMap_eqToHom_comp
      (TensPresentation.unitSpace_eq hP) _ (P.two (𝟙 _))))) ≪≫ i.symm ≪≫
      eqToIso (hoCat.map_obj_mk _ _).symm⟩

/-- In a sub-4-category too the loops of the endofunctors are an equivalence, and a functor to the
endofunctors gives the values of a theory exactly when their loops are the values. -/
theorem nonempty_natIso_valueEndofunctor_iff_three {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) :
    (BrTensPresentation.unitLoops hP).IsEquivalence ∧
      ∀ V : hoCat (closedCells 3 (n := 1) F) ⥤ BrTensPresentation.UnitEndofunctor S,
        Nonempty (V ≅ BrTensPresentation.valueEndofunctor hP Z) ↔
          Nonempty (V ⋙ BrTensPresentation.unitLoops hP ≅
            hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)) :=
  ⟨inferInstance, nonempty_iso_readValue_iff _ _⟩

/-- The endofunctor of the value at a closed 3-morphism is `g` up to isomorphism exactly when
the loop of `g` is equivalent to the value there. -/
theorem nonempty_iso_valueEndofunctor_iff_three {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) (c : hoCat (closedCells 3 (n := 1) F))
    (g : BrTensPresentation.UnitEndofunctor S) :
    Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj c ≅ g) ↔
      Nonempty ((BrTensPresentation.unitLoops hP).obj g ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj c) :=
  FFT.nonempty_iso_valueEndofunctor_iff_three hP Z c g

/-- In a sub-4-category too the theory constant at the unit has the identity endofunctor as
value, and takes every path to the identity transformation. -/
theorem valueEndofunctor_unitObj_three {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (c : (closedCells 3 (n := 1) F).Obj) :
    Nonempty ((BrTensPresentation.valueEndofunctor hP (symmMonoidalFun.unitObj F A e)).obj
        (hoCat.mk c) ≅ (unitThree S : BrTensPresentation.UnitEndofunctor S)) ∧
      ∀ (q : Δ[1] ⟶ (closedCells 3 (n := 1) F).zeroSlice _⦋0⦌)
        (h₀ : intervalVertex 0 ≫ q = SSet.const ((closedCells 3 (n := 1) F).objZero c))
        (h₁ : intervalVertex 1 ≫ q = SSet.const ((closedCells 3 (n := 1) F).objZero c)),
        (BrTensPresentation.valueEndofunctor hP (symmMonoidalFun.unitObj F A e)).map
          (hoCat.homOfPath q h₀ h₁) = 𝟙 _ := by
  refine ⟨?_, fun q h₀ h₁ => by
    unfold BrTensPresentation.valueEndofunctor
    rw [readValue_map_unitObj (d := 3) (F := F) (BrTensPresentation.unitLoops hP) e q h₀ h₁]⟩
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    (symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 3 e c
      (FramedFieldTheorySanity.isEquivalentObj_base_three_id hP))
  exact (FFT.nonempty_iso_valueEndofunctor_iff_three hP _ _ _).2
    ⟨eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (FFT.objMap_eqToHom_comp
      (BrTensPresentation.unitSpace_eq hP) _ (P.three (unitThree S))))) ≪≫ i.symm ≪≫
      eqToIso (hoCat.map_obj_mk _ _).symm⟩

/-- The values are natural in the source, which may be any symmetric monoidal one: a theory
restricted along `ι` has at a closed cell the value at its image. -/
theorem valueEndofunctor_precomp {k : Type u} [Field k]
    {F F' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (ι : F' ⟶ F)
    (Z : (symmMonoidalFun F A).Obj) :
    TensPresentation.valueEndofunctor hP (objMap (symmMonoidalFun.precomp ι A) Z) =
      hoCat.map (closedCellsMap 2 (n := 1) ι) ⋙ TensPresentation.valueEndofunctor hP Z := by
  unfold TensPresentation.valueEndofunctor readValue symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.closedCellsMap_strictify_precomp, hoCat.map_comp, Functor.assoc]

/-- In dimension 3 too the values are natural in the source. -/
theorem valueEndofunctor_precomp_three {k : Type u} [Field k] {S : SubBrTens k}
    {F F' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (ι : F' ⟶ F)
    (Z : (symmMonoidalFun F A).Obj) :
    BrTensPresentation.valueEndofunctor hP (objMap (symmMonoidalFun.precomp ι A) Z) =
      hoCat.map (closedCellsMap 3 (n := 1) ι) ⋙ BrTensPresentation.valueEndofunctor hP Z := by
  unfold BrTensPresentation.valueEndofunctor readValue symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.closedCellsMap_strictify_precomp, hoCat.map_comp, Functor.assoc]

/-- For the identity theory every endofunctor of vector spaces is a value. -/
theorem exists_valueEndofunctor_id_iso {k : Type u} [Field k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) :
    ∃ x, Nonempty ((TensPresentation.valueEndofunctor hP
      (symmMonoidalFun.ofNatTrans (𝟙 A))).obj x ≅ g) :=
  have ⟨ι, _⟩ := FFT.exists_iso_valueEndofunctor_id_two hP
  ⟨_, ⟨(ι g).symm⟩⟩

/-- For the identity theory arrows of closed 2-morphisms act on lines by every scalar, so not
only by the identity. -/
theorem exists_valueEndofunctor_id_map_eq_smul {k : Type u} [Field k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (c : k) :
    ∃ (x : hoCat (closedCells 2 (n := 1) A)) (f : x ⟶ x),
      Nonempty (k ≃ₗ[k] TensPresentation.evalAtField.obj ((TensPresentation.valueEndofunctor hP
        (symmMonoidalFun.ofNatTrans (𝟙 A))).obj x)) ∧
      (TensPresentation.evalAtField.map ((TensPresentation.valueEndofunctor hP
        (symmMonoidalFun.ofNatTrans (𝟙 A))).map f)).hom = c • LinearMap.id := by
  obtain ⟨ι, hι⟩ := FFT.exists_iso_valueEndofunctor_id_two hP
  obtain ⟨η, hη⟩ := FramedFieldTheorySanity.exists_app_eq_smul c
  let φ := (TensPresentation.evalAtField.mapIso (ι (𝟙 _))).toLinearEquiv
  refine ⟨_, (hoCat.map (eqToHom (TensPresentation.unitSpace_eq hP) ≫
    closedCells.ofLoop 2 (n := 1) A e)).map (hoCat.homMk (P.three η)), ⟨φ⟩,
    LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  refine (FFT.mapIso_toLinearEquiv_map TensPresentation.evalAtField (ι (𝟙 _))
    (hι _ _ η) v).symm.trans ?_
  refine (congrArg (fun t : ModuleCat.of k k ⟶ ModuleCat.of k k => φ (t.hom v))
    (hη (ModuleCat.of k k))).trans ?_
  exact φ.map_smul c v

/-- For the identity theory every endofunctor in a sub-4-category is a value. -/
theorem exists_valueEndofunctor_id_iso_three {k : Type u} [Field k] {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (g : BrTensPresentation.UnitEndofunctor S) :
    ∃ x, Nonempty ((BrTensPresentation.valueEndofunctor hP
      (symmMonoidalFun.ofNatTrans (𝟙 A))).obj x ≅ g) :=
  have ⟨ι, _⟩ := FFT.exists_iso_valueEndofunctor_id_three hP
  ⟨_, ⟨(ι g).symm⟩⟩

/-- In a sub-4-category too arrows of closed 3-morphisms act on lines by every scalar. -/
theorem exists_valueEndofunctor_id_map_eq_smul_three {k : Type u} [Field k] {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (c : k) :
    ∃ (x : hoCat (closedCells 3 (n := 1) A)) (f : x ⟶ x),
      Nonempty (k ≃ₗ[k] BrTensPresentation.evalAtField.obj ((BrTensPresentation.valueEndofunctor hP
        (symmMonoidalFun.ofNatTrans (𝟙 A))).obj x)) ∧
      (BrTensPresentation.evalAtField.map ((BrTensPresentation.valueEndofunctor hP
        (symmMonoidalFun.ofNatTrans (𝟙 A))).map f)).hom = c • LinearMap.id := by
  obtain ⟨ι, hι⟩ := FFT.exists_iso_valueEndofunctor_id_three hP
  let g₀ : BrTensPresentation.UnitEndofunctor S := unitThree S
  let η : g₀ ⟶ g₀ := ⟨unitFour k c⟩
  let φ := (BrTensPresentation.evalAtField.mapIso (ι g₀)).toLinearEquiv
  refine ⟨_, (hoCat.map (eqToHom (BrTensPresentation.unitSpace_eq hP) ≫
    closedCells.ofLoop 3 (n := 1) A e)).map (hoCat.homMk (P.four η.hom)), ⟨φ⟩,
    LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  have hη : (BrTensPresentation.evalAtField.map η).hom v = c • v := rfl
  refine (FFT.mapIso_toLinearEquiv_map BrTensPresentation.evalAtField (ι g₀)
    (hι g₀ g₀ η) v).symm.trans ((congrArg φ hη).trans ?_)
  exact φ.map_smul c v

/-- Every theory takes a closed 2-morphism of the unit part of its source, an empty bordism, to
the identity endofunctor, as a symmetric monoidal functor must. -/
theorem valueEndofunctor_ofZero {k : Type u} [Field k]
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (Z : (symmMonoidalFun F A).Obj)
    (c : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj) :
    Nonempty ((TensPresentation.valueEndofunctor hP Z).obj
        (hoCat.mk (objMap (closedCells.ofZero 2 (n := 1) F) c)) ≅
      𝟙 (TensPresentation.unitBimod k)) := by
  have kan := kanComplex_closedCells_obj 2 (n := 1) (symmMonoidalFun.resolution A)
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
  obtain ⟨i⟩ := nonempty_iso_of_π₀_eq kan (ClosedCellsValueSanity.π₀_mk_closedCellsValue_ofZero
    (k := 2) (n := 1) Z P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero c e)
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_objMap
    (symmMonoidalFun.loopComparison 2 (n := 1) A e)
    (FramedFieldTheorySanity.isEquivalentObj_base_two_id hP))
  exact (FFT.nonempty_iso_valueEndofunctor_iff_two hP Z _ _).2
    ⟨eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (FFT.objMap_eqToHom_comp
      (TensPresentation.unitSpace_eq hP) _ (P.two (𝟙 _))))) ≪≫ j.symm ≪≫ i.symm ≪≫
      eqToIso (hoCat.map_obj_mk _ _).symm⟩

/-- In a sub-4-category too every theory takes an empty bordism to the identity endofunctor. -/
theorem valueEndofunctor_ofZero_three {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) (c : (onesCells 3 (n := 1) (F.obj (0 : ℕ))).Obj) :
    Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj
        (hoCat.mk (objMap (closedCells.ofZero 3 (n := 1) F) c)) ≅
      (unitThree S : BrTensPresentation.UnitEndofunctor S)) := by
  have kan := kanComplex_closedCells_obj 3 (n := 1) (symmMonoidalFun.resolution A)
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
  obtain ⟨i⟩ := nonempty_iso_of_π₀_eq kan (ClosedCellsValueSanity.π₀_mk_closedCellsValue_ofZero
    (k := 3) (n := 1) Z P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero c e)
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_objMap
    (symmMonoidalFun.loopComparison 3 (n := 1) A e)
    (FramedFieldTheorySanity.isEquivalentObj_base_three_id hP))
  exact (FFT.nonempty_iso_valueEndofunctor_iff_three hP Z _ _).2
    ⟨eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (FFT.objMap_eqToHom_comp
      (BrTensPresentation.unitSpace_eq hP) _ (P.three (unitThree S))))) ≪≫ j.symm ≪≫ i.symm ≪≫
      eqToIso (hoCat.map_obj_mk _ _).symm⟩

/-- Reading keeps different values apart: maps are read alike exactly when they have one value. So
a theory's transformations of values tell arrows of closed 2-morphisms apart exactly as the theory
does. -/
theorem valueEndofunctor_map_eq_iff :
    (∀ {X Y : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C] (f : X ⟶ Y) (L : C ⥤ hoCat Y)
      [L.IsEquivalence] {c c' : hoCat X} (g g' : c ⟶ c'),
      (readValue f L).map g = (readValue f L).map g' ↔
        (hoCat.map f).map g = (hoCat.map f).map g') ∧
    ∀ {k : Type u} [Field k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
      {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
      (Z : (symmMonoidalFun F A).Obj) {c c' : hoCat (closedCells 2 (n := 1) F)} (g g' : c ⟶ c'),
      (TensPresentation.valueEndofunctor hP Z).map g =
          (TensPresentation.valueEndofunctor hP Z).map g' ↔
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map g =
          (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map g' :=
  ⟨fun f L _ => readValue_map_eq_iff f L,
    fun hP Z => by unfold TensPresentation.valueEndofunctor; exact readValue_map_eq_iff _ _⟩

/-- In a sub-4-category too. -/
theorem valueEndofunctor_map_eq_iff_three {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) {c c' : hoCat (closedCells 3 (n := 1) F)} (f f' : c ⟶ c') :
    (BrTensPresentation.valueEndofunctor hP Z).map f =
        (BrTensPresentation.valueEndofunctor hP Z).map f' ↔
      (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map f =
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map f' :=
  by unfold BrTensPresentation.valueEndofunctor; exact readValue_map_eq_iff _ _ _ _

/-- Two closed cells are read as isomorphic objects exactly when their values are isomorphic. So
closed 2-morphisms have isomorphic endofunctors exactly when the theory takes them to isomorphic
values. -/
theorem nonempty_iso_valueEndofunctor_obj_iff :
    (∀ {X Y : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C] (f : X ⟶ Y) (L : C ⥤ hoCat Y)
      [L.IsEquivalence] (x x' : hoCat X),
      Nonempty ((readValue f L).obj x ≅ (readValue f L).obj x') ↔
        Nonempty ((hoCat.map f).obj x ≅ (hoCat.map f).obj x')) ∧
    ∀ {k : Type u} [Field k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
      {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
      (Z : (symmMonoidalFun F A).Obj) (x x' : hoCat (closedCells 2 (n := 1) F)),
      Nonempty ((TensPresentation.valueEndofunctor hP Z).obj x ≅
          (TensPresentation.valueEndofunctor hP Z).obj x') ↔
        Nonempty ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj x ≅
          (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj x') :=
  ⟨fun f L _ => nonempty_iso_readValue_obj_iff f L, fun hP Z => by
    unfold TensPresentation.valueEndofunctor; exact nonempty_iso_readValue_obj_iff _ _⟩

/-- In a sub-4-category too closed 3-morphisms have isomorphic endofunctors exactly when the
theory takes them to isomorphic values. -/
theorem nonempty_iso_valueEndofunctor_obj_iff_three {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) (x x' : hoCat (closedCells 3 (n := 1) F)) :
    Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj x ≅
        (BrTensPresentation.valueEndofunctor hP Z).obj x') ↔
      Nonempty ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj x ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj x') := by
  unfold BrTensPresentation.valueEndofunctor; exact nonempty_iso_readValue_obj_iff _ _ _ _

end Generic

/-! ### Loops conjugated to endomorphisms -/

section Link

/-- Equal endomorphisms of equal objects commute with the isomorphism of the equality. -/
theorem comp_eqToHom_of_heq {D : Type*} [Category D] {a b : D} (h : a = b) {f : a ⟶ a}
    {f' : b ⟶ b} (hf : HEq f f') : f ≫ eqToHom h = eqToHom h ≫ f' := by
  subst h
  simp [eq_of_heq hf]

/-- An isomorphism followed by the inverse of another intertwines endomorphisms exactly when
the other intertwines them with the middle one. -/
theorem comp_trans_symm_iff {D : Type*} [Category D] {a b c : D} (T : a ≅ b) (i : c ≅ b)
    {l : a ⟶ a} {M : b ⟶ b} {K : c ⟶ c} (hT : l ≫ T.hom = T.hom ≫ M) :
    l ≫ (T ≪≫ i.symm).hom = (T ≪≫ i.symm).hom ≫ K ↔ K ≫ i.hom = i.hom ≫ M := by
  rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% hT, Category.assoc, cancel_epi, Iso.eq_inv_comp,
    ← Category.assoc, Iso.comp_inv_eq, eq_comm]

variable {U X X' W : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C] (H : X = X')
  (f : U ⟶ W) (u : X' ⟶ W) (L : C ⥤ hoCat W) [L.IsEquivalence] {g : C} {x : X.Obj} {c : U.Obj}
  (arr : (g ⟶ g) → (X.homSpace x x).Obj)
  (hobj : L.obj g = (hoCat.map (eqToHom H ≫ u)).obj (hoCat.mk x))
  (hmap : ∀ η, HEq (L.map η) ((hoCat.map (eqToHom H ≫ u)).map (hoCat.homMk (arr η))))
  {G : Type*} (loop : G → (Δ[1] ⟶ U.zeroSlice _⦋0⦌) → Prop)

include hobj hmap in
/-- For labels read as the images of loops, a label whose loop is the value at a cell is the
value read there, and transformations of it conjugate loops to their effect. -/
theorem exists_conjugatesLoops_readValue
    (hv : IsEquivalentObj W (objMap f c) (objMap u (objCast H x)))
    (q₀ : G → (Δ[1] ⟶ U.zeroSlice _⦋0⦌))
    (h₀ : ∀ a, intervalVertex 0 ≫ q₀ a = SSet.const (U.objZero c))
    (h₁ : ∀ a, intervalVertex 1 ≫ q₀ a = SSet.const (U.objZero c))
    (hsame : ∀ a q (k₀ : intervalVertex 0 ≫ q = SSet.const (U.objZero c))
      (k₁ : intervalVertex 1 ≫ q = SSet.const (U.objZero c)), loop a q →
        (hoCat.map f).map (hoCat.homOfPath (q₀ a) (h₀ a) (h₁ a)) =
          (hoCat.map f).map (hoCat.homOfPath q k₀ k₁)) :
    ∃ (ι : g ≅ (readValue f L).obj (hoCat.mk c)) (η : G → (g ⟶ g)),
      (∀ a, η a ≫ ι.hom =
        ι.hom ≫ (readValue f L).map (hoCat.homOfPath (q₀ a) (h₀ a) (h₁ a))) ∧
      hoCat.ConjugatesLoops f u c (objCast H x) loop (fun a => homCast H (arr (η a))) := by
  subst H
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hv
  have hobj' : L.obj g = hoCat.mk (objMap u x) := by
    rw [hobj, eqToHom_refl, Category.id_comp, hoCat.map_obj_mk]
  have hmap' : ∀ η, L.map η ≫ eqToHom hobj' =
      eqToHom hobj' ≫ (hoCat.map u).map (hoCat.homMk (arr η)) := fun η =>
    comp_eqToHom_of_heq hobj'
      ((hmap η).trans (by rw [eqToHom_refl, Category.id_comp]; exact HEq.rfl))
  obtain ⟨ι, hι⟩ := FFT.exists_iso_comp_inv_obj (hoCat.map f) L (b := hoCat.mk c)
    (eqToIso hobj' ≪≫ i.symm)
  choose η hη hη' using fun a => hι (hoCat.homOfPath (q₀ a) (h₀ a) (h₁ a))
  refine ⟨ι, η, hη', i, fun a q k₀ k₁ hl => ?_⟩
  have e := hη a
  rw [hsame a q k₀ k₁ hl] at e
  exact (comp_trans_symm_iff (eqToIso hobj') i (hmap' (η a))).1 e

include hobj hmap in
/-- Conversely, transformations of a label that conjugate loops to their effect are those read. -/
theorem exists_readValue_of_conjugatesLoops {η : G → (g ⟶ g)}
    (h : hoCat.ConjugatesLoops f u c (objCast H x) loop (fun a => homCast H (arr (η a)))) :
    ∃ ι : g ≅ (readValue f L).obj (hoCat.mk c),
      ∀ a q (k₀ : intervalVertex 0 ≫ q = SSet.const (U.objZero c))
        (k₁ : intervalVertex 1 ≫ q = SSet.const (U.objZero c)), loop a q →
          η a ≫ ι.hom = ι.hom ≫ (readValue f L).map (hoCat.homOfPath q k₀ k₁) := by
  subst H
  obtain ⟨i, hi⟩ := h
  have hobj' : L.obj g = hoCat.mk (objMap u x) := by
    rw [hobj, eqToHom_refl, Category.id_comp, hoCat.map_obj_mk]
  have hmap' : ∀ η, L.map η ≫ eqToHom hobj' =
      eqToHom hobj' ≫ (hoCat.map u).map (hoCat.homMk (arr η)) := fun η =>
    comp_eqToHom_of_heq hobj'
      ((hmap η).trans (by rw [eqToHom_refl, Category.id_comp]; exact HEq.rfl))
  obtain ⟨ι, hι⟩ := FFT.exists_iso_comp_inv_obj (hoCat.map f) L (b := hoCat.mk c)
    (eqToIso hobj' ≪≫ i.symm)
  refine ⟨ι, fun a q k₀ k₁ hl => ?_⟩
  obtain ⟨η', e, e'⟩ := hι (hoCat.homOfPath q k₀ k₁)
  obtain rfl : η' = η a := L.map_injective ((cancel_mono (eqToIso hobj' ≪≫ i.symm).hom).1
    (e.trans ((comp_trans_symm_iff (eqToIso hobj') i (hmap' (η a))).2 (hi a q k₀ k₁ hl)).symm))
  exact e'

/-- Loops are sent to endomorphisms exactly when they are conjugated to them at the closed cell. -/
theorem sendsLoopsTo_iff_conjugatesLoops {d : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} {Z : (symmMonoidalFun F A).Obj}
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex d (zeroIndex 1)))) _⦋0⦌} {e : (A.obj (0 : ℕ)).Obj}
    {ℓ : (iteratedLooping d (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj} {G : Type*}
    {loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex d ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop}
    {act : G → ((iteratedLooping d (n := 1) (A.obj (1 : ℕ))
      (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj}
    (hu : closedCells.HasUnitFaces d F (zeroIndex 1) p) :
    symmMonoidalFun.SendsLoopsTo d Z p e ℓ loop act ↔
      hoCat.ConjugatesLoops (symmMonoidalFun.closedCellsValue d (n := 1) Z)
        (symmMonoidalFun.loopComparison d (n := 1) A e)
        (closedCells.ofCell d (n := 1) F (zeroIndex 1) p hu) ℓ
        (fun a q => loop a (q ≫ closedCells.toCell d (n := 1) F _)) act :=
  ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

end Link

/-! ### Closed framed surfaces -/

section Surface

/-- Every closed framed surface has a marked bordism. -/
theorem nonempty_marked :
    ∀ X : Manifold.ClosedTangentFramed (𝓡∂ 2), Nonempty (FramedBordism.Marked X) :=
  fun X => by
    obtain ⟨p, hp⟩ := PBordFrGamma.exists_isClosedFramedManifold
      (K := fun i : Fin 2 => loopIndex 2 (zeroIndex 1) i.castSucc) (F := X.framing)
      (fun i => by fin_cases i <;> rfl) X.isTangentFraming.1
    obtain ⟨r, j, hj⟩ := FramedFieldTheorySanity.exists_isMarking hp
    exact ⟨⟨p, r, j, hp, hj⟩⟩

/-- Every embedding of a closed framed manifold is, in `ℝ^∞ × ℝ^n`, the identification of some
marked bordism: the marked bordisms are the points of the space of embeddings. -/
theorem exists_marked_of_embedding {n : ℕ} [NeZero n] (X : Manifold.ClosedTangentFramed (𝓡∂ n))
    {r : ℕ} {j : X.carrier → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) :
    ∃ m : FramedBordism.Marked X,
      ∀ x, extendZeroProd m.dim n (m.embedding x) = extendZeroProd r n (j x) := by
  obtain ⟨p, hp, hm⟩ := FurtherTheory.FramedMarking.exists_isMarking_of_embedding
    (K := fun i : Fin n => loopIndex n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i))
    (funext fun i => SimplexCategory.ext
      (len_loopIndex_of_lt n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i) i.isLt))
    X.isTangentFraming.1 hj hinj hd
  exact ⟨⟨p, r, j, hp, hm⟩, fun _ => rfl⟩

/-- The embeddings over one bordism are the orbit of the diffeomorphisms that preserve the
framing, and the orbit is free: two identifications differ by exactly one of them. -/
theorem existsUnique_diffeomorph_marked {n : ℕ} [NeZero n]
    {X : Manifold.ClosedTangentFramed (𝓡∂ n)} (m m' : FramedBordism.Marked X)
    (h : m.vertex = m'.vertex) :
    ∃ e : X.carrier ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ X.carrier,
      (∀ x, extendZeroProd m'.dim n (m'.embedding (e x)) =
        extendZeroProd m.dim n (m.embedding x)) ∧
      (∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (X.framing x v) = X.framing (e x) v) ∧
      ∀ e' : X.carrier → X.carrier, (∀ x, extendZeroProd m'.dim n (m'.embedding (e' x)) =
        extendZeroProd m.dim n (m.embedding x)) → e' = e :=
  FurtherTheory.FramedMarking.existsUnique_diffeomorph_of_isMarking m.isMarking
    (h.symm ▸ m'.isMarking)

variable {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}

/-- The identification is injective. -/
theorem injective_embedding
    (m : FramedBordism.Marked X) :
    Function.Injective m.embedding :=
  m.isMarking.2.1

/-- The bordism and the identification determine the framing of the surface. -/
theorem framing_eq_of_marked
    (m : FramedBordism.Marked X)
    {F : (x : X.carrier) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x}
    (h : PBordFrGamma.IsMarking m.vertex X.carrier F m.embedding) : F = X.framing :=
  FramedFieldTheorySanity.framing_eq_of_isMarking h m.isMarking

/-- The bordism of an empty surface is that of no non-empty one. -/
theorem vertex_ne_of_isEmpty {Y : Manifold.ClosedTangentFramed (𝓡∂ 2)} [IsEmpty X.carrier]
    [hY : Nonempty Y.carrier]
    (m : FramedBordism.Marked X)
    (m' : FramedBordism.Marked Y) :
    m.vertex ≠ m'.vertex := fun h => by
  have e := m'.isMarking.2.2.2.1
  rw [← h, m.isMarking.2.2.2.1, Set.range_eq_empty] at e
  exact (Set.range_nonempty _).ne_empty e.symm

/-- Every class has a loop at every marked bordism. -/
theorem nonempty_loop
    (m : FramedBordism.Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) :
    Nonempty (FramedBordism.SurfaceLoop.{u} m a) :=
  have ⟨q, h₀, h₁, h⟩ := FramedBordism.exists_loop_two.{u} (p := ULift.up m.vertex)
    m.isClosedFramedManifold m.isMarking a
  ⟨⟨q, h₀, h₁, h⟩⟩

/-- A path is a loop of one class only. -/
theorem class_eq_of_path_eq :
    ∀ (X : Manifold.ClosedTangentFramed (𝓡∂ 2))
      (m : FramedBordism.Marked X)
      (a a' : Manifold.FramedMCG X.isTangentFraming)
      (l : FramedBordism.SurfaceLoop.{0} m a) (l' : FramedBordism.SurfaceLoop.{0} m a'),
      l.path = l'.path → a = a' :=
  fun _ _ _ _ l l' h => l.isMappingLoop.class_unique (h ▸ l'.isMappingLoop)

/-- So classes are told apart by their loops: some closed framed surface has a class none of
whose loops is a loop of the unit. -/
theorem exists_class_without_loop_of_one :
    ∃ (X : Manifold.ClosedTangentFramed (𝓡∂ 2))
      (m : FramedBordism.Marked X)
      (a : Manifold.FramedMCG X.isTangentFraming),
      ∀ (l : FramedBordism.SurfaceLoop.{0} m a) (l' : FramedBordism.SurfaceLoop.{0} m 1),
        l.path ≠ l'.path := by
  obtain ⟨X, a, -, ha⟩ := BraidedDualizability.FFT.exists_framedMCG_ne_one 2
  obtain ⟨m⟩ := nonempty_marked X
  exact ⟨X, m, a, fun l l' h => ha (class_eq_of_path_eq X m a 1 l l' h)⟩

/-- The family of a loop of the class `a` at `m` is, from the identification of `m`, a loop of
no other class. -/
theorem surfaceLoop_class {m : FramedBordism.Marked X} {a : Manifold.FramedMCG X.isTangentFraming}
    (l : FramedBordism.SurfaceLoop.{u} m a) (b : Manifold.FramedMCG X.isTangentFraming)
    (h : PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
        (l.path ≫ closedCells.toCell 2 (n := 1) (framedBord.{u} 2)
          ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) X.carrier X.isTangentFraming m.embedding b) :
    b = a :=
  h.class_unique l.isMappingLoop

/-- A loop of `a` at an identification moved by a strictly framed diffeomorphism `ψ` is, at the
unmoved one, a loop of the conjugate class. -/
theorem exists_surfaceLoop_conj (m : FramedBordism.Marked X)
    (ψ : Manifold.FramedDiffeo X.isTangentFraming) (hψ : ∀ p, ψ.homotopy p = 1)
    (hj : PBordFrGamma.IsMarking m.vertex X.carrier X.framing
      (fun x => m.embedding (ψ.toHomeomorph x)))
    {a : Manifold.FramedMCG X.isTangentFraming}
    (l : FramedBordism.SurfaceLoop.{u}
      (⟨m.vertex, m.dim, _, m.isClosedFramedManifold, hj⟩ : FramedBordism.Marked X) a) :
    let c : Manifold.FramedMCG X.isTangentFraming := QuotientGroup.mk ψ
    ∃ l' : FramedBordism.SurfaceLoop.{u} m (c * a * c⁻¹), l'.path = l.path :=
  ⟨⟨l.path, l.source, l.target, IsMappingLoop.conjugate ψ hψ l.isMappingLoop⟩, rfl⟩

/-- The closed cell of a marked surface is, with the boundary forgotten, its bordism. -/
theorem toCell_surfaceCell (m : FramedBordism.Marked X) :
    (closedCells.toCell 2 (n := 1) (framedBord.{u} 2) (zeroIndex 1)).app (op ⦋0⦌)
      (FramedBordism.surfaceCell.{u} m) = ULift.up m.vertex :=
  closedCells.toCell_ofCell 2 (framedBord.{u} 2) (zeroIndex 1) _ _

/-- Bordisms that are two closed framed manifolds are those of diffeomorphic ones, by a
diffeomorphism that commutes with the embeddings. -/
theorem nonempty_diffeomorph_of_vertex_eq {n : ℕ} [NeZero n]
    {X Y : Manifold.ClosedTangentFramed (𝓡∂ n)} (m : FramedBordism.Marked X)
    (m' : FramedBordism.Marked Y) (h : m.vertex = m'.vertex) :
    Nonempty (X.carrier ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Y.carrier) := by
  obtain ⟨hj, hinj, hd, hs, -⟩ := m.isMarking
  obtain ⟨hj', hinj', hd', hs', -⟩ := m'.isMarking
  rw [h] at hs
  obtain ⟨e, -⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hj hinj hd
    hj' hinj' hd' (hs.symm.trans hs')
  exact ⟨e⟩

/-- Closed surfaces with one closed cell are diffeomorphic. -/
theorem nonempty_diffeomorph_of_surfaceCell_eq {X Y : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y)
    (h : FramedBordism.surfaceCell.{u} m = FramedBordism.surfaceCell.{u} m') :
    Nonempty (X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier) :=
  nonempty_diffeomorph_of_vertex_eq m m' (congrArg ULift.down
    ((toCell_surfaceCell m).symm.trans
      ((congrArg _ h).trans (toCell_surfaceCell m'))))

/-- Any two markings of one closed framed surface, in either order, have closed cells joined by a
path: a manifold gives one closed cell up to equivalence. -/
theorem exists_path_surfaceCell {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m m' : FramedBordism.Marked X) :
    ∃ q : Δ[1] ⟶ (closedCells 2 (n := 1) (framedBord.{u} 2)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero
        (FramedBordism.surfaceCell.{u} m)) ∧
      intervalVertex 1 ≫ q = SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero
        (FramedBordism.surfaceCell.{u} m')) := by
  obtain ⟨γ, -, -, -, ⟨g₀, g₁⟩, -⟩ := FFT.exists_markingEdges (n := 2) (hFr := X.isTangentFraming)
    (ULift.up m.vertex) (ULift.up m'.vertex)
    m.isClosedFramedManifold m'.isClosedFramedManifold m.isMarking m'.isMarking
  obtain ⟨q, hq, -⟩ := FFT.exists_path_of_edge 2 (F := framedBord.{u} 2)
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 2) _ L)
    ![ULift.up m.vertex, ULift.up m'.vertex]
    (Fin.forall_fin_two.2
      ⟨FramedBordism.hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold,
        FramedBordism.hasUnitFaces_two (p := ULift.up m'.vertex) m'.isClosedFramedManifold⟩)
    γ (Fin.forall_fin_two.2 ⟨g₀, g₁⟩)
  exact ⟨q, hq 0, hq 1⟩

/-- A morphism of cells of surfaces joins two empty or two non-empty surfaces. -/
theorem isEmpty_iff_of_hom_surfaceCell {Y : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y)
    (f : hoCat.mk (FramedBordism.surfaceCell.{u} m) ⟶
      hoCat.mk (FramedBordism.surfaceCell.{u} m')) :
    IsEmpty X.carrier ↔ IsEmpty Y.carrier :=
  FramedBordism.isEmpty_iff_of_hom (n := 2) (p := ULift.up m.vertex) (q := ULift.up m'.vertex)
    m.isClosedFramedManifold m'.isClosedFramedManifold
    (FramedBordism.hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold)
    (FramedBordism.hasUnitFaces_two (p := ULift.up m'.vertex) m'.isClosedFramedManifold) f

/-- The cells of the empty surface and of some other surface have no morphism between them. -/
theorem exists_isEmpty_hom_surfaceCell :
    ∃ (X Y : Manifold.ClosedTangentFramed (𝓡∂ 2)) (m : FramedBordism.Marked X)
      (m' : FramedBordism.Marked Y),
      IsEmpty (hoCat.mk (FramedBordism.surfaceCell.{u} m) ⟶
        hoCat.mk (FramedBordism.surfaceCell.{u} m')) := by
  obtain ⟨X, hX⟩ := Manifold.ClosedTangentFramedSanity.exists_empty 2
  obtain ⟨Y, hY⟩ := FFT.exists_closedTangentFramed_nontrivial 2
  obtain ⟨m⟩ := nonempty_marked X
  obtain ⟨m'⟩ := nonempty_marked Y
  exact ⟨X, Y, m, m', ⟨fun f =>
    not_isEmpty_of_nonempty _ ((isEmpty_iff_of_hom_surfaceCell m m' f).1 hX)⟩⟩

/-- Equal bordisms have one image in `ℝ^∞ × ℝ^n`. -/
theorem range_embedding_eq_of_vertex_eq {n : ℕ} [NeZero n]
    {X Y : Manifold.ClosedTangentFramed (𝓡∂ n)} (m : FramedBordism.Marked X)
    (m' : FramedBordism.Marked Y) (h : m.vertex = m'.vertex) :
    (Set.range fun x => extendZeroProd m.dim n (m.embedding x)) =
      Set.range fun y => extendZeroProd m'.dim n (m'.embedding y) := by
  have hs := m.isMarking.2.2.2.1
  rw [h, m'.isMarking.2.2.2.1] at hs
  have hp := congrArg (Set.image fun t : TotalInf n 0 => (t.1, t.2.1)) hs
  rw [← Set.range_comp, ← Set.range_comp] at hp
  exact hp.symm

/-- The cells of two closed surfaces are isomorphic exactly when a framed diffeomorphism, a framed
embedding of the one onto the other, joins the surfaces. -/
theorem nonempty_iso_surfaceCell_iff {X Y : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y) :
    Nonempty (hoCat.mk (FramedBordism.surfaceCell.{u} m) ≅
        hoCat.mk (FramedBordism.surfaceCell.{u} m')) ↔
      ∃ f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming,
        Function.Surjective f.toFun :=
  FurtherTheory.FramedMarking.nonempty_iso_ofCell_iff_framedEmbedding (n := 2)
    (p := ULift.up m.vertex) (q := ULift.up m'.vertex) X.isTangentFraming Y.isTangentFraming
    m.isClosedFramedManifold m.isMarking m'.isClosedFramedManifold m'.isMarking _ _

/-- So are they joined by a path: the components of the space of closed 2-morphisms tell closed
framed surfaces apart up to framed diffeomorphism, and no further. -/
theorem exists_path_surfaceCell_iff {X Y : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y) :
    (∃ q : Δ[1] ⟶ (closedCells 2 (n := 1) (framedBord.{u} 2)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero
        (FramedBordism.surfaceCell.{u} m)) ∧
      intervalVertex 1 ≫ q = SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero
        (FramedBordism.surfaceCell.{u} m'))) ↔
      ∃ f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming,
        Function.Surjective f.toFun := by
  refine ⟨fun ⟨q, h₀, h₁⟩ => (nonempty_iso_surfaceCell_iff m m').1
    (FurtherTheory.FramedMarking.nonempty_iso_of_path q h₀ h₁), fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨γ, g₀, g₁⟩ := FurtherTheory.FramedMarking.exists_edge_objCell_of_framedEmbedding (n := 2)
    (p := ULift.up m.vertex) (q := ULift.up m'.vertex) X.isTangentFraming Y.isTangentFraming
    m.isClosedFramedManifold m.isMarking m'.isClosedFramedManifold m'.isMarking f hf
  obtain ⟨q, hq, -⟩ := FFT.exists_path_of_edge 2 (F := framedBord.{u} 2)
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 2) _ L)
    ![ULift.up m.vertex, ULift.up m'.vertex]
    (Fin.forall_fin_two.2
      ⟨FramedBordism.hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold,
        FramedBordism.hasUnitFaces_two (p := ULift.up m'.vertex) m'.isClosedFramedManifold⟩)
    γ (Fin.forall_fin_two.2 ⟨g₀, g₁⟩)
  exact ⟨q, hq 0, hq 1⟩

/-- The cells of a torus and of two tori, neither of them empty, are not isomorphic. -/
theorem exists_isEmpty_iso_surfaceCell :
    ∃ X Y : Manifold.ClosedTangentFramed (𝓡∂ 2), Nonempty X.carrier ∧ Nonempty Y.carrier ∧
      ∀ (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y),
        IsEmpty (hoCat.mk (FramedBordism.surfaceCell.{u} m) ≅
          hoCat.mk (FramedBordism.surfaceCell.{u} m')) := by
  obtain ⟨X, Y, hX, hY, h⟩ := FurtherTheory.FramedMarking.exists_forall_not_surjective 2
  exact ⟨X, Y, hX, hY, fun m m' => ⟨fun i =>
    have ⟨f, hf⟩ := (nonempty_iso_surfaceCell_iff m m').1 ⟨i⟩
    h f hf⟩⟩

/-- The cell of a closed surface is, up to isomorphism, an identity of the unit, a closed cell of
the unit part, exactly when the surface is empty. -/
theorem nonempty_iso_surfaceCell_ofZero_iff {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X)
    (c : (onesCells 2 (n := 1) ((framedBord.{u} 2).obj (0 : ℕ))).Obj) :
    Nonempty (hoCat.mk (FramedBordism.surfaceCell.{u} m) ≅
        hoCat.mk (objMap (closedCells.ofZero 2 (n := 1) (framedBord.{u} 2)) c)) ↔
      IsEmpty X.carrier := by
  have key : ∀ {Y : Manifold.ClosedTangentFramed (𝓡∂ 2)} (m' : FramedBordism.Marked Y),
      IsEmpty Y.carrier → Nonempty (hoCat.mk (FramedBordism.surfaceCell.{u} m') ≅
        hoCat.mk (objMap (closedCells.ofZero 2 (n := 1) (framedBord.{u} 2)) c)) := fun m' hY =>
    FurtherTheory.FramedMarking.nonempty_iso_ofCell_ofZero 2 (framedBord.{u} 2)
      (fun M => FurtherTheory.FramedMarking.isWeakEquivalence_toUnit_extendedFrGamma_zero
        (n := 2) M) (p := ULift.up m'.vertex) _
      (FurtherTheory.FramedMarking.map_unitHom_unitCell (n := 2) (p := ULift.up m'.vertex)
        ((FramedBordism.graph_eq_empty_iff_isEmpty m'.isClosedFramedManifold).2 hY)) c
  refine ⟨fun ⟨i⟩ => ?_, key m⟩
  obtain ⟨Y, hY⟩ := Manifold.ClosedTangentFramedSanity.exists_empty 2
  obtain ⟨m'⟩ := nonempty_marked Y
  obtain ⟨j⟩ := key m' hY
  exact (isEmpty_iff_of_hom_surfaceCell m m' (i ≪≫ j.symm).hom).2 hY

/-- The bordism under the cell carries, along the identification, the framing of the surface and no
other. -/
theorem isMarking_surfaceCell_iff {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X)
    (F : (x : X.carrier) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x) :
    PBordFrGamma.IsMarking (ULift.down ((closedCells.toCell 2 (n := 1) (framedBord.{u} 2)
      (zeroIndex 1)).app (op ⦋0⦌) (FramedBordism.surfaceCell.{u} m))) X.carrier F m.embedding ↔
      F = X.framing := by
  rw [toCell_surfaceCell]
  exact ⟨fun h => FramedFieldTheorySanity.framing_eq_of_isMarking h m.isMarking,
    fun h => h ▸ m.isMarking⟩

/-- The cell determines the image of the surface in `ℝ^∞ × ℝ^2`. -/
theorem range_embedding_eq_of_surfaceCell_eq {X Y : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y)
    (h : FramedBordism.surfaceCell.{u} m = FramedBordism.surfaceCell.{u} m') :
    (Set.range fun x => extendZeroProd m.dim 2 (m.embedding x)) =
      Set.range fun y => extendZeroProd m'.dim 2 (m'.embedding y) :=
  range_embedding_eq_of_vertex_eq m m' (congrArg ULift.down
    ((toCell_surfaceCell m).symm.trans ((congrArg _ h).trans (toCell_surfaceCell m'))))

/-- The bordisms of closed surfaces and of closed 3-manifolds are at the level `(1, …, 1)`. -/
theorem level_eq :
    (∀ i : Fin 2, loopIndex 2 (zeroIndex 1) (Fin.castLE (Nat.le_add_left 2 1) i) = ⦋1⦌) ∧
      ∀ i : Fin 3, loopIndex 3 (zeroIndex 1) (Fin.castLE (Nat.le_add_left 3 1) i) = ⦋1⦌ :=
  ⟨fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

end Surface

/-! ### The vector space of a surface -/

section DimTwo

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
  {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj}
  {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
  (hP : P.IsStrictAtUnit e) (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
  (m : FramedBordism.Marked X)

omit m X in
/-- On the framed bordisms the values are those of closed surfaces: a theory takes a closed framed
surface to one endofunctor up to isomorphism, however it is embedded, framed diffeomorphic surfaces
to isomorphic ones and the empty surface to the identity. -/
theorem exists_endofunctor_of_surface (X : Manifold.ClosedTangentFramed (𝓡∂ 2)) :
    ∃ g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k,
      (∀ {Y : Manifold.ClosedTangentFramed (𝓡∂ 2)} (m : FramedBordism.Marked Y)
        (f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming),
        Function.Surjective f.toFun → Nonempty ((TensPresentation.valueEndofunctor hP Z).obj
          (hoCat.mk (FramedBordism.surfaceCell.{u} m)) ≅ g)) ∧
      (∀ m : FramedBordism.Marked X, Nonempty ((TensPresentation.valueEndofunctor hP Z).obj
        (hoCat.mk (FramedBordism.surfaceCell.{u} m)) ≅ g)) ∧
      (IsEmpty X.carrier → Nonempty (g ≅ 𝟙 _)) := by
  obtain ⟨m₀⟩ := nonempty_marked X
  have key : ∀ {Y : Manifold.ClosedTangentFramed (𝓡∂ 2)} (m : FramedBordism.Marked Y)
      (f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming),
      Function.Surjective f.toFun → Nonempty ((TensPresentation.valueEndofunctor hP Z).obj
        (hoCat.mk (FramedBordism.surfaceCell.{u} m)) ≅ (TensPresentation.valueEndofunctor hP Z).obj
          (hoCat.mk (FramedBordism.surfaceCell.{u} m₀))) := fun m f hf =>
    ((nonempty_iso_surfaceCell_iff m₀ m).2 ⟨f, hf⟩).map fun i =>
      (TensPresentation.valueEndofunctor hP Z).mapIso i.symm
  refine ⟨_, key, fun m => ?_, fun hX => ?_⟩
  · obtain ⟨f, hf⟩ := (nonempty_iso_surfaceCell_iff.{u} m₀ m₀).1 ⟨Iso.refl _⟩
    exact key m f hf
  · let c := (onesCells.ofCell 2 ((framedBord.{u} 2).obj (0 : ℕ)) (zeroIndex 1)).app (op ⦋0⦌)
      (closedCells.unitCell (framedBord.{u} 2) _ (ULift.up m₀.vertex))
    obtain ⟨i⟩ := (nonempty_iso_surfaceCell_ofZero_iff.{u} m₀ c).2 hX
    obtain ⟨j⟩ := valueEndofunctor_ofZero hP Z c
    exact ⟨(TensPresentation.valueEndofunctor hP Z).mapIso i ≪≫ j⟩

omit k P in
/-- Every path over a mapping loop of the class of a loop has the same morphism after a theory as
the loop. -/
theorem loop_map_eq {a : Manifold.FramedMCG X.isTangentFraming}
    (l : FramedBordism.SurfaceLoop.{u} m a)
    (q : Δ[1] ⟶ (closedCells 2 (n := 1) (framedBord.{u} 2)).zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero
      (FramedBordism.surfaceCell.{u} m)))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero
      (FramedBordism.surfaceCell.{u} m)))
    (hq : PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
      (q ≫ closedCells.toCell 2 (n := 1) (framedBord.{u} 2) _))) X.carrier X.isTangentFraming
        m.embedding a) :
    (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
        (hoCat.homOfPath l.path l.source l.target) =
      (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
        (hoCat.homOfPath q h₀ h₁) := by
  obtain ⟨f, hf⟩ := BraidedDualizability.FFT.exists_monoidHom_monodromy_two Z
    (p := ULift.up m.vertex) m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  exact (hf a _ l.source l.target l.isMappingLoop).trans (hf a q h₀ h₁ hq).symm

/-- All loops of one class have the same monodromy. -/
theorem monodromy_eq {a : Manifold.FramedMCG X.isTangentFraming}
    (l l' : FramedBordism.SurfaceLoop.{u} m a) :
    TensPresentation.monodromy hP Z l = TensPresentation.monodromy hP Z l' := by
  unfold TensPresentation.monodromy TensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, Functor.comp_map,
    loop_map_eq Z m l l'.path l'.source l'.target l'.isMappingLoop]

/-- A class acts by the monodromy of any of its loops. -/
theorem mappingClassAction_eq_monodromy {a : Manifold.FramedMCG X.isTangentFraming}
    (l : FramedBordism.SurfaceLoop.{u} m a) :
    TensPresentation.mappingClassAction hP Z m a = TensPresentation.monodromy hP Z l :=
  monodromy_eq hP Z m _ l

/-- A loop of a product acts by the loop of the right factor followed by that of the left one,
and a loop of the unit by the identity. -/
theorem monodromy_mul {a b : Manifold.FramedMCG X.isTangentFraming}
    (la : FramedBordism.SurfaceLoop.{u} m a) (lb : FramedBordism.SurfaceLoop.{u} m b)
    (lab : FramedBordism.SurfaceLoop.{u} m (a * b)) (l₁ : FramedBordism.SurfaceLoop.{u} m 1) :
    (∀ x, TensPresentation.monodromy hP Z lab x =
        TensPresentation.monodromy hP Z la (TensPresentation.monodromy hP Z lb x)) ∧
      TensPresentation.monodromy hP Z l₁ = 1 := by
  rw [← mappingClassAction_eq_monodromy hP Z m la, ← mappingClassAction_eq_monodromy hP Z m lb,
    ← mappingClassAction_eq_monodromy hP Z m lab, ← mappingClassAction_eq_monodromy hP Z m l₁,
    map_mul, map_one]
  exact ⟨fun _ => rfl, rfl⟩

/-- For any endofunctor whose loop is the value, the space is its value at the field. -/
theorem nonempty_linearEquiv_unitValue
    (g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k)
    (hg : symmMonoidalFun.IsLoopValue 2 (n := 1) Z (ULift.up m.vertex) e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))) :
    Nonempty (TensPresentation.unitValue g ≃ₗ[k] TensPresentation.stateSpace hP Z m) :=
  ⟨(FFT.exists_linearEquiv_stateSpace_two hP Z m g hg).choose⟩

/-- An endofunctor whose image is the value has, at the field, the space with the monodromies as
components of the transformations that correspond. -/
theorem exists_linearEquiv_of_iso (g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k)
    (θ : (TensPresentation.unitLoops hP).obj g ≅
      (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj
        (hoCat.mk (FramedBordism.surfaceCell.{u} m))) :
    ∃ φ : TensPresentation.unitValue g ≃ₗ[k] TensPresentation.stateSpace hP Z m,
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.SurfaceLoop.{u} m a),
        ∃ η : g ⟶ g,
          (TensPresentation.unitLoops hP).map η ≫ θ.hom =
            θ.hom ≫ ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
              (hoCat.homOfPath l.path l.source l.target) :) ∧
          ∀ x, φ ((TensPresentation.unitEnd η).hom x) =
            TensPresentation.monodromy hP Z l (φ x) := by
  obtain ⟨ι, hι⟩ := FFT.exists_iso_comp_inv_obj
    (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)) (TensPresentation.unitLoops hP)
    (b := hoCat.mk (FramedBordism.surfaceCell.{u} m)) (g := g) θ
  refine ⟨(TensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a l => ?_⟩
  obtain ⟨η, hη, hη'⟩ := hι (hoCat.homOfPath l.path l.source l.target)
  exact ⟨η, hη, fun x =>
    FFT.mapIso_toLinearEquiv_map TensPresentation.evalAtField ι hη' x⟩

/-- A linear equivalence that intertwines a map with a representation makes the map one. -/
theorem exists_representation_of_intertwines {G M N : Type*} [Monoid G] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] (φ : M ≃ₗ[k] N) (σ : Representation k G N)
    (f : G → Module.End k M) (hf : ∀ a x, φ (f a x) = σ a (φ x)) :
    ∃ ρ : Representation k G M, ∀ a, ρ a = f a :=
  ⟨representationOfMap f (LinearMap.ext fun x => φ.injective ((hf 1 x).trans (by simp)))
    (fun a b => LinearMap.ext fun x => φ.injective (by simp [hf])), fun _ => rfl⟩

/-- For any endofunctor whose loop is the value, the action on the space is, read on the value
at the field, an action through the mapping loops in the sense of the word categorified. -/
theorem exists_isAction
    (g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k)
    (hg : symmMonoidalFun.IsLoopValue 2 (n := 1) Z (ULift.up m.vertex) e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))) :
    ∃ (φ : TensPresentation.unitValue g ≃ₗ[k] TensPresentation.stateSpace hP Z m)
      (ρ : Representation k (Manifold.FramedMCG X.isTangentFraming)
        (TensPresentation.unitValue g)),
      (∀ a x, φ (ρ a x) = TensPresentation.mappingClassAction hP Z m a (φ x)) ∧
      TensPresentation.IsCategorified.IsAction Z e
        (fun g => objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)
          (P.two g))
        (fun η => homCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)
          (P.three η))
        (ULift.up m.vertex)
        (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
          X.isTangentFraming m.embedding a)
        g ρ := by
  obtain ⟨hu, hv⟩ := hg
  obtain ⟨ι, η, hη, hs⟩ := exists_conjugatesLoops_readValue (TensPresentation.unitSpace_eq hP)
    (symmMonoidalFun.closedCellsValue 2 (n := 1) Z) (symmMonoidalFun.loopComparison 2 (n := 1) A e)
    (TensPresentation.unitLoops hP) (g := g) (x := P.two g)
    (c := FramedBordism.surfaceCell.{u} m) (fun η => P.three η) rfl (fun _ => HEq.rfl)
    (fun a q => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
      (q ≫ closedCells.toCell 2 (n := 1) (framedBord.{u} 2) _))) X.carrier X.isTangentFraming
        m.embedding a)
    hv (fun a => (nonempty_loop.{u} m a).some.path) (fun a => (nonempty_loop.{u} m a).some.source)
    (fun a => (nonempty_loop.{u} m a).some.target)
    (fun a q k₀ k₁ hl => loop_map_eq Z m (nonempty_loop.{u} m a).some q k₀ k₁ hl)
  let φ := (TensPresentation.evalAtField.mapIso ι).toLinearEquiv
  have h : ∀ a x, φ ((TensPresentation.unitEnd (η a)).hom x) =
      TensPresentation.mappingClassAction hP Z m a (φ x) := fun a x =>
    (FFT.mapIso_toLinearEquiv_map TensPresentation.evalAtField ι (hη a) x).trans
      (LinearMap.congr_fun
        (mappingClassAction_eq_monodromy hP Z m (nonempty_loop.{u} m a).some).symm (φ x))
  obtain ⟨ρ, hρ⟩ := exists_representation_of_intertwines φ
    (TensPresentation.mappingClassAction hP Z m) _ h
  exact ⟨φ, ρ, fun a x => (congrArg (fun f => φ (f x)) (hρ a)).trans (h a x), η,
    fun a => (hρ a).symm,
    (sendsLoopsTo_iff_conjugatesLoops (d := 2) hu).2 hs⟩

/-- Conversely, an action through the mapping loops in the sense of the word categorified is,
up to a linear equivalence, the action on the space. -/
theorem exists_linearEquiv_of_isAction
    {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}
    {ρ : Representation k (Manifold.FramedMCG X.isTangentFraming) (TensPresentation.unitValue g)}
    (h : TensPresentation.IsCategorified.IsAction Z e
      (fun g => objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))
      (fun η => homCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)
        (P.three η))
      (ULift.up m.vertex)
      (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
        X.isTangentFraming m.embedding a) g ρ) :
    ∃ φ : TensPresentation.unitValue g ≃ₗ[k] TensPresentation.stateSpace hP Z m,
      ∀ a x, φ (ρ a x) = TensPresentation.mappingClassAction hP Z m a (φ x) := by
  obtain ⟨η, hρ, hs⟩ := h
  obtain ⟨ι, hι⟩ := exists_readValue_of_conjugatesLoops (TensPresentation.unitSpace_eq hP)
    (symmMonoidalFun.closedCellsValue 2 (n := 1) Z) (symmMonoidalFun.loopComparison 2 (n := 1) A e)
    (TensPresentation.unitLoops hP) (g := g) (x := P.two g)
    (c := FramedBordism.surfaceCell.{u} m) (fun η => P.three η) rfl (fun _ => HEq.rfl) _
    ((sendsLoopsTo_iff_conjugatesLoops (d := 2)
      (FramedBordism.hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold)).1 hs)
  refine ⟨(TensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a x => ?_⟩
  obtain ⟨l⟩ := nonempty_loop.{u} m a
  rw [mappingClassAction_eq_monodromy hP Z m l, ← hρ a]
  exact FFT.mapIso_toLinearEquiv_map TensPresentation.evalAtField ι
    (hι a l.path l.source l.target l.isMappingLoop) x

omit m in
/-- With these spaces and actions every field theory is categorified in the sense of
`TensPresentation.IsCategorified`. -/
theorem isCategorified_of_stateSpace : TensPresentation.IsCategorified hP Z := by
  intro M _ _ _ _ _ _ _ Fr hFr p hp
  obtain ⟨g, hg⟩ := FramedFieldTheorySanity.exists_isLoopValue_two hP Z hp
  refine ⟨g, hg, fun r j hj => ?_⟩
  obtain ⟨-, ρ, -, hρ⟩ := exists_isAction (X := ⟨M, Fr, hFr⟩) hP Z
    ⟨ULift.down p, r, j, hp, hj⟩ g hg
  exact ⟨ρ, hρ⟩

/-- The space with its action does not depend on the bordism that is the surface. -/
theorem exists_linearEquiv_marked (m' : FramedBordism.Marked X) :
    ∃ ψ : TensPresentation.stateSpace hP Z m ≃ₗ[k] TensPresentation.stateSpace hP Z m',
      ∀ a x, ψ (TensPresentation.mappingClassAction hP Z m a x) =
        TensPresentation.mappingClassAction hP Z m' a (ψ x) :=
  FFT.exists_linearEquiv_mappingClassAction_two hP Z m m'

/-- Any other inverse of the values gives the same space with the same monodromies. -/
theorem exists_linearEquiv_of_inverse
    (G : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k))
    (η : TensPresentation.unitLoops hP ⋙ G ≅ 𝟭 _) :
    ∃ φ : TensPresentation.stateSpace hP Z m ≃ₗ[k]
        TensPresentation.unitValue ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z) ⋙
          G).obj (hoCat.mk (FramedBordism.surfaceCell.{u} m))),
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.SurfaceLoop.{u} m a) x,
        φ (TensPresentation.monodromy hP Z l x) = (TensPresentation.unitEnd
          ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z) ⋙ G).map
            (hoCat.homOfPath l.path l.source l.target))).hom (φ x) := by
  obtain ⟨β⟩ := FFT.nonempty_natIso_valueEndofunctor_two hP Z G η
  let c := hoCat.mk (FramedBordism.surfaceCell.{u} m)
  exact ⟨(TensPresentation.evalAtField.mapIso (β.app c)).toLinearEquiv, fun _ l x =>
    FFT.mapIso_toLinearEquiv_map TensPresentation.evalAtField (β.app c)
      (β.hom.naturality (hoCat.homOfPath l.path l.source l.target)) x⟩

/-- The theory constant at the unit gives every closed framed surface the one-dimensional space
with the trivial action. -/
theorem unitObj_stateSpace :
    Nonempty (k ≃ₗ[k] TensPresentation.stateSpace hP
        (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) m) ∧
      (∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.SurfaceLoop.{u} m a),
        TensPresentation.monodromy hP (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) l = 1) ∧
      ∀ a, TensPresentation.mappingClassAction hP
        (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) m a = 1 := by
  have h : ∀ (a : Manifold.FramedMCG X.isTangentFraming)
      (l : FramedBordism.SurfaceLoop.{u} m a),
      TensPresentation.monodromy hP (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) l = 1 := by
    intro a l
    unfold TensPresentation.monodromy TensPresentation.valueEndofunctor
    rw [readValue_map_unitObj (d := 2) (F := framedBord.{u} 2) (TensPresentation.unitLoops hP) e
      l.path l.source l.target]
    exact congrArg ModuleCat.Hom.hom (TensPresentation.evalAtField.map_id _)
  refine ⟨nonempty_linearEquiv_unitValue hP _ m (𝟙 _)
    ⟨FramedBordism.hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold,
    symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 2 e
      (FramedBordism.surfaceCell.{u} m)
      (FramedFieldTheorySanity.isEquivalentObj_base_two_id hP)⟩, h, fun a => ?_⟩
  obtain ⟨l⟩ := nonempty_loop.{u} m a
  rw [mappingClassAction_eq_monodromy hP _ m l, h a l]

end DimTwo

/-! ### Closed framed 3-manifolds -/

section Three

variable {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}

/-- The multi-index of closed 3-manifolds. -/
abbrev threeIndex : Fin 3 → SimplexCategory := fun i => loopIndex 3 (zeroIndex 1) i.castSucc

/-- The family of bordisms of a path of closed 3-morphisms. -/
noncomputable abbrev familyThree
    (q : Δ[1] ⟶ (closedCells 3 (n := 1) (framedBord.{u} 3)).zeroSlice _⦋0⦌) :=
  ULift.down (SSet.yonedaEquiv (q ≫ closedCells.toCell 3 (n := 1) (framedBord.{u} 3)
    ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))

/-- The closed cell of a marked 3-manifold, as a point of the level of objects. -/
noncomputable abbrev cellThree (m : FramedBordism.Marked X) :=
  (closedCells 3 (n := 1) (framedBord.{u} 3)).objZero (FramedBordism.threeManifoldCell.{u} m)

/-- Every closed framed 3-manifold is a marked bordism. -/
theorem nonempty_marked_three (X : Manifold.ClosedTangentFramed (𝓡∂ 3)) :
    Nonempty (FramedBordism.Marked X) := by
  obtain ⟨p, hp⟩ := PBordFrGamma.exists_isClosedFramedManifold (K := threeIndex) (M := X.carrier)
    (fun i => by fin_cases i <;> rfl) X.isTangentFraming.1
  obtain ⟨-, -, r, j, hj, hinj, hd, hs, -, hF⟩ := id hp
  exact ⟨⟨p, r, j, hp, hj, hinj, hd, hs, hF⟩⟩

/-- **Three tori.** The cyclic permutation of three framed tori is a class that is neither the
identity nor its own inverse, and it has a loop at an identification. -/
theorem exists_threeManifoldLoop_threeTori :
    let X := ThreeTori.threeTori
    ∃ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming)
      (_ : FramedBordism.ThreeManifoldLoop.{u} m a), a ≠ 1 ∧ a⁻¹ ≠ a := by
  intro X
  obtain ⟨m⟩ := nonempty_marked_three X
  obtain ⟨l⟩ := FramedBordism.nonempty_threeManifoldLoop.{u} m (QuotientGroup.mk ThreeTori.cycle)
  exact ⟨m, _, l, ThreeTori.mk_cycle_ne_one, ThreeTori.mk_cycle_inv_ne⟩

/-- The family of a loop of the class `a` at `m` is, from the identification of `m`, a loop of
no other class. -/
theorem threeManifoldLoop_class {m : FramedBordism.Marked X}
    {a : Manifold.FramedMCG X.isTangentFraming} (l : FramedBordism.ThreeManifoldLoop.{u} m a)
    (b : Manifold.FramedMCG X.isTangentFraming)
    (h : PBordFrGamma.IsMappingLoop (familyThree l.path) X.carrier X.isTangentFraming m.embedding
      b) : b = a :=
  h.class_unique l.isMappingLoop

/-- Loops with one path are loops of one class. -/
theorem threeManifoldLoop_path_unique {m : FramedBordism.Marked X}
    {a b : Manifold.FramedMCG X.isTangentFraming} (l : FramedBordism.ThreeManifoldLoop.{u} m a)
    (l' : FramedBordism.ThreeManifoldLoop.{u} m b) (h : l.path = l'.path) : a = b :=
  threeManifoldLoop_class l' a (h ▸ l.isMappingLoop)

/-- A closed framed manifold at rest is, from every identification, a loop of the identity. -/
theorem isMappingLoop_σ {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    (hF : Manifold.IsTangentFraming F)
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} (hm : PBordFrGamma.IsMarking p M F j) :
    PBordFrGamma.IsMappingLoop ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).σ 0 p) M hF j 1 := by
  obtain ⟨hj, hinj, hd, hsupp, hfr⟩ := hm
  have hgap : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
      (j x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0) := fun x =>
    h.between (Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) (hsupp ▸ ⟨x, rfl⟩)
  have hK := h.1
  have hv : ∀ s : ExtSimplex 1,
      ExtSimplex.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom s = ExtSimplex.vertex 0 :=
    fun s => ExtSimplex.eq_vertex_zero _
  refine ⟨hK, ?_, 1, r, fun _ => j, rfl, hj.comp contMDiff_snd, fun _ => hinj,
    fun _ => hd, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_, fun s x i => ?_, fun s _ x v => ?_⟩
  · have h0 : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 1
        ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).σ 0 p) = p :=
      ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ
        (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) (i := (0 : Fin 1))) p
    have h1 : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 0
        ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).σ 0 p) = p :=
      ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self
        (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) (i := (0 : Fin 1))) p
    exact h0.trans h1.symm
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : (GraphInf.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom z).1.1 ∈
          GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) := ⟨_, hz, rfl⟩
      rw [hsupp] at hz'
      obtain ⟨x, hx⟩ := hz'
      refine ⟨(z.1.1.2.2, x), ?_⟩
      exact Prod.ext (congrArg Prod.fst hx :)
        (Prod.ext (congrArg (fun q : TotalInf n 0 => q.2.1) hx :) rfl)
    · rintro ⟨⟨s, x⟩, rfl⟩
      have hx : Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) ∈
          GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) := hsupp ▸ ⟨x, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hx
      have hzx' : z.1.1 = Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) := hzx
      refine ⟨((Total.toInf ((j x).1, (j x).2, s), z.1.2), z.2), ?_, rfl⟩
      show GraphInf.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom _ ∈ p.1.2 0
      simp only [GraphInf.map, TotalInf.map, Total.toInf]
      rw [hv]
      convert hz using 1
      exact Prod.ext (Prod.ext hzx'.symm rfl) rfl
  · show (p.1.1 i).b 0 (ExtSimplex.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom s) < _ ∧
      _ < (p.1.1 i).a _ (ExtSimplex.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom s)
    rw [hv]
    exact hgap x i
  · show GraphInf.map (SimplexCategory.σ (0 : Fin 1)).toOrderHom _ ∈ p.1.2 0
    simp only [GraphInf.map, TotalInf.map, Total.toInf]
    rw [hv]
    exact hfr x v

/-- The family of a closed cell at rest, in each form of the multi-index of its end. -/
theorem isMappingLoop_rest_aux (m : FramedBordism.Marked X)
    {K : Fin 1 → SimplexCategory} (hK : K = zeroIndex 1) :
    PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
      ((SSet.const (((closedCells 3 (n := 1) (framedBord.{u} 3)).map
          (eqToHom (congrArg op hK.symm))).app (op ⦋0⦌)
            (closedCells.ofCell 3 (n := 1) (framedBord.{u} 3) (zeroIndex 1) (ULift.up m.vertex)
              (FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex)
                m.isClosedFramedManifold))) : Δ[1] ⟶ _) ≫
        closedCells.toCell 3 (n := 1) (framedBord.{u} 3) K))) X.carrier X.isTangentFraming
      m.embedding 1 := by
  subst hK
  rw [SSet.const_comp, SSet.yonedaEquiv_const_one]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  dsimp only [NatTrans.id_app]
  rw [ConcreteCategory.id_apply]
  refine Eq.subst (motive := fun y => PBordFrGamma.IsMappingLoop
      (ULift.down ((((framedBord.{u} 3).obj (1 : ℕ)).obj
        (op (loopIndex 3 (zeroIndex 1)))).σ 0 y)) X.carrier X.isTangentFraming m.embedding 1)
    (closedCells.toCell_ofCell 3 (framedBord.{u} 3) (zeroIndex 1) (ULift.up m.vertex)
      (FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold)).symm ?_
  exact isMappingLoop_σ X.isTangentFraming m.isClosedFramedManifold m.isMarking

/-- A manifold at rest is a loop of the identity class, from every identification. -/
theorem isMappingLoop_rest (m : FramedBordism.Marked X) :
    PBordFrGamma.IsMappingLoop (familyThree.{u} (SSet.const (cellThree.{u} m))) X.carrier
      X.isTangentFraming m.embedding 1 := by
  have hK : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) = zeroIndex 1 := funext fun i => by
    fin_cases i
    rfl
  have hz : eqToHom (congrArg op hK.symm) = (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have h := isMappingLoop_rest_aux.{u} m hK
  rw [hz] at h
  exact h

/-- **Loops at rest.** A constant loop at `m` is a loop of the identity class alone. -/
theorem exists_threeManifoldLoop_rest (m : FramedBordism.Marked X) :
    (∃ l : FramedBordism.ThreeManifoldLoop.{u} m 1, l.path = SSet.const (cellThree.{u} m)) ∧
      ∀ (a : Manifold.FramedMCG X.isTangentFraming)
        (l : FramedBordism.ThreeManifoldLoop.{u} m a),
        l.path = SSet.const (cellThree.{u} m) → a = 1 :=
  ⟨⟨⟨_, SSet.comp_const _ _, SSet.comp_const _ _, isMappingLoop_rest m⟩, rfl⟩,
    fun _ l hl => (threeManifoldLoop_class l 1 (hl ▸ isMappingLoop_rest m)).symm⟩

/-- **Moving the identification.** A loop of `a` at an identification moved by a strictly framed
diffeomorphism `ψ` is, at the unmoved one, a loop of the conjugate class. -/
theorem exists_threeManifoldLoop_conj (m : FramedBordism.Marked X)
    (ψ : Manifold.FramedDiffeo X.isTangentFraming) (hψ : ∀ p, ψ.homotopy p = 1)
    (hj : PBordFrGamma.IsMarking m.vertex X.carrier X.framing
      (fun x => m.embedding (ψ.toHomeomorph x)))
    {a : Manifold.FramedMCG X.isTangentFraming}
    (l : FramedBordism.ThreeManifoldLoop.{u}
      (⟨m.vertex, m.dim, _, m.isClosedFramedManifold, hj⟩ :
        FramedBordism.Marked X) a) :
    let c : Manifold.FramedMCG X.isTangentFraming := QuotientGroup.mk ψ
    ∃ l' : FramedBordism.ThreeManifoldLoop.{u} m (c * a * c⁻¹), l'.path = l.path :=
  ⟨⟨l.path, l.source, l.target, IsMappingLoop.conjugate ψ hψ l.isMappingLoop⟩, rfl⟩

/-- The closed cell of a marked 3-manifold is, with the boundary forgotten, its bordism. -/
theorem toCell_threeManifoldCell (m : FramedBordism.Marked X) :
    (closedCells.toCell 3 (n := 1) (framedBord.{u} 3) (zeroIndex 1)).app (op ⦋0⦌)
      (FramedBordism.threeManifoldCell.{u} m) = ULift.up m.vertex :=
  closedCells.toCell_ofCell 3 (framedBord.{u} 3) (zeroIndex 1) _ _

variable {k : Type u} [Field k]

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

/-- Closed 3-manifolds with one closed cell are diffeomorphic. -/
theorem nonempty_diffeomorph_of_threeManifoldCell_eq {X Y : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y)
    (h : FramedBordism.threeManifoldCell.{u} m = FramedBordism.threeManifoldCell.{u} m') :
    Nonempty (X.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y.carrier) :=
  nonempty_diffeomorph_of_vertex_eq m m' (congrArg ULift.down
    ((toCell_threeManifoldCell m).symm.trans
      ((congrArg _ h).trans (toCell_threeManifoldCell m'))))

/-- Any two markings of one closed framed 3-manifold, in either order, have closed cells joined by
a path: a manifold gives one closed cell up to equivalence. -/
theorem exists_path_threeManifoldCell {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m m' : FramedBordism.Marked X) :
    ∃ q : Δ[1] ⟶ (closedCells 3 (n := 1) (framedBord.{u} 3)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const ((closedCells 3 (n := 1) (framedBord.{u} 3)).objZero
        (FramedBordism.threeManifoldCell.{u} m)) ∧
      intervalVertex 1 ≫ q = SSet.const ((closedCells 3 (n := 1) (framedBord.{u} 3)).objZero
        (FramedBordism.threeManifoldCell.{u} m')) := by
  obtain ⟨γ, -, -, -, ⟨g₀, g₁⟩, -⟩ := FFT.exists_markingEdges (n := 3) (hFr := X.isTangentFraming)
    (ULift.up m.vertex) (ULift.up m'.vertex)
    m.isClosedFramedManifold m'.isClosedFramedManifold m.isMarking m'.isMarking
  obtain ⟨q, hq, -⟩ := FFT.exists_path_of_edge 3 (F := framedBord.{u} 3)
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 3) _ L)
    ![ULift.up m.vertex, ULift.up m'.vertex]
    (Fin.forall_fin_two.2
      ⟨FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold,
        FramedBordism.hasUnitFaces_three (p := ULift.up m'.vertex) m'.isClosedFramedManifold⟩)
    γ (Fin.forall_fin_two.2 ⟨g₀, g₁⟩)
  exact ⟨q, hq 0, hq 1⟩

/-- A morphism of cells of 3-manifolds joins two empty or two non-empty ones. -/
theorem isEmpty_iff_of_hom_threeManifoldCell {Y : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y)
    (f : hoCat.mk (FramedBordism.threeManifoldCell.{u} m) ⟶
      hoCat.mk (FramedBordism.threeManifoldCell.{u} m')) :
    IsEmpty X.carrier ↔ IsEmpty Y.carrier :=
  FramedBordism.isEmpty_iff_of_hom (n := 3) (p := ULift.up m.vertex) (q := ULift.up m'.vertex)
    m.isClosedFramedManifold m'.isClosedFramedManifold
    (FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold)
    (FramedBordism.hasUnitFaces_three (p := ULift.up m'.vertex) m'.isClosedFramedManifold) f

/-- The cells of two closed 3-manifolds are isomorphic exactly when a framed diffeomorphism, a
framed embedding of the one onto the other, joins the manifolds. -/
theorem nonempty_iso_threeManifoldCell_iff {X Y : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y) :
    Nonempty (hoCat.mk (FramedBordism.threeManifoldCell.{u} m) ≅
        hoCat.mk (FramedBordism.threeManifoldCell.{u} m')) ↔
      ∃ f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming,
        Function.Surjective f.toFun :=
  FurtherTheory.FramedMarking.nonempty_iso_ofCell_iff_framedEmbedding (n := 3)
    (p := ULift.up m.vertex) (q := ULift.up m'.vertex) X.isTangentFraming Y.isTangentFraming
    m.isClosedFramedManifold m.isMarking m'.isClosedFramedManifold m'.isMarking _ _

/-- So are they joined by a path: the components of the space of closed 3-morphisms tell closed
framed 3-manifolds apart up to framed diffeomorphism, and no further. -/
theorem exists_path_threeManifoldCell_iff {X Y : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y) :
    (∃ q : Δ[1] ⟶ (closedCells 3 (n := 1) (framedBord.{u} 3)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const ((closedCells 3 (n := 1) (framedBord.{u} 3)).objZero
        (FramedBordism.threeManifoldCell.{u} m)) ∧
      intervalVertex 1 ≫ q = SSet.const ((closedCells 3 (n := 1) (framedBord.{u} 3)).objZero
        (FramedBordism.threeManifoldCell.{u} m'))) ↔
      ∃ f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming,
        Function.Surjective f.toFun := by
  refine ⟨fun ⟨q, h₀, h₁⟩ => (nonempty_iso_threeManifoldCell_iff m m').1
    (FurtherTheory.FramedMarking.nonempty_iso_of_path q h₀ h₁), fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨γ, g₀, g₁⟩ := FurtherTheory.FramedMarking.exists_edge_objCell_of_framedEmbedding (n := 3)
    (p := ULift.up m.vertex) (q := ULift.up m'.vertex) X.isTangentFraming Y.isTangentFraming
    m.isClosedFramedManifold m.isMarking m'.isClosedFramedManifold m'.isMarking f hf
  obtain ⟨q, hq, -⟩ := FFT.exists_path_of_edge 3 (F := framedBord.{u} 3)
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 3) _ L)
    ![ULift.up m.vertex, ULift.up m'.vertex]
    (Fin.forall_fin_two.2
      ⟨FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold,
        FramedBordism.hasUnitFaces_three (p := ULift.up m'.vertex) m'.isClosedFramedManifold⟩)
    γ (Fin.forall_fin_two.2 ⟨g₀, g₁⟩)
  exact ⟨q, hq 0, hq 1⟩

/-- The cells of a torus and of two tori, neither of them empty, are not isomorphic. -/
theorem exists_isEmpty_iso_threeManifoldCell :
    ∃ X Y : Manifold.ClosedTangentFramed (𝓡∂ 3), Nonempty X.carrier ∧ Nonempty Y.carrier ∧
      ∀ (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y),
        IsEmpty (hoCat.mk (FramedBordism.threeManifoldCell.{u} m) ≅
          hoCat.mk (FramedBordism.threeManifoldCell.{u} m')) := by
  obtain ⟨X, Y, hX, hY, h⟩ := FurtherTheory.FramedMarking.exists_forall_not_surjective 3
  exact ⟨X, Y, hX, hY, fun m m' => ⟨fun i =>
    have ⟨f, hf⟩ := (nonempty_iso_threeManifoldCell_iff m m').1 ⟨i⟩
    h f hf⟩⟩

/-- The cell of a closed 3-manifold is, up to isomorphism, an identity of the unit, a closed cell
of the unit part, exactly when the manifold is empty. -/
theorem nonempty_iso_threeManifoldCell_ofZero_iff {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X)
    (c : (onesCells 3 (n := 1) ((framedBord.{u} 3).obj (0 : ℕ))).Obj) :
    Nonempty (hoCat.mk (FramedBordism.threeManifoldCell.{u} m) ≅
        hoCat.mk (objMap (closedCells.ofZero 3 (n := 1) (framedBord.{u} 3)) c)) ↔
      IsEmpty X.carrier := by
  have key : ∀ {Y : Manifold.ClosedTangentFramed (𝓡∂ 3)} (m' : FramedBordism.Marked Y),
      IsEmpty Y.carrier → Nonempty (hoCat.mk (FramedBordism.threeManifoldCell.{u} m') ≅
        hoCat.mk (objMap (closedCells.ofZero 3 (n := 1) (framedBord.{u} 3)) c)) := fun m' hY =>
    FurtherTheory.FramedMarking.nonempty_iso_ofCell_ofZero 3 (framedBord.{u} 3)
      (fun M => FurtherTheory.FramedMarking.isWeakEquivalence_toUnit_extendedFrGamma_zero
        (n := 3) M) (p := ULift.up m'.vertex) _
      (FurtherTheory.FramedMarking.map_unitHom_unitCell (n := 3) (p := ULift.up m'.vertex)
        ((FramedBordism.graph_eq_empty_iff_isEmpty m'.isClosedFramedManifold).2 hY)) c
  refine ⟨fun ⟨i⟩ => ?_, key m⟩
  obtain ⟨Y, hY⟩ := Manifold.ClosedTangentFramedSanity.exists_empty 3
  obtain ⟨m'⟩ := nonempty_marked_three Y
  obtain ⟨j⟩ := key m' hY
  exact (isEmpty_iff_of_hom_threeManifoldCell m m' (i ≪≫ j.symm).hom).2 hY

/-- The bordism under the cell carries, along the identification, the framing of the manifold and no
other. -/
theorem isMarking_threeManifoldCell_iff {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X)
    (F : (x : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x) :
    PBordFrGamma.IsMarking (ULift.down ((closedCells.toCell 3 (n := 1) (framedBord.{u} 3)
      (zeroIndex 1)).app (op ⦋0⦌) (FramedBordism.threeManifoldCell.{u} m))) X.carrier F
        m.embedding ↔ F = X.framing := by
  rw [toCell_threeManifoldCell]
  exact ⟨fun h => FramedFieldTheorySanity.framing_eq_of_isMarking h m.isMarking,
    fun h => h ▸ m.isMarking⟩

/-- The cell determines the image of the manifold in `ℝ^∞ × ℝ^3`. -/
theorem range_embedding_eq_of_threeManifoldCell_eq {X Y : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X) (m' : FramedBordism.Marked Y)
    (h : FramedBordism.threeManifoldCell.{u} m = FramedBordism.threeManifoldCell.{u} m') :
    (Set.range fun x => extendZeroProd m.dim 3 (m.embedding x)) =
      Set.range fun y => extendZeroProd m'.dim 3 (m'.embedding y) :=
  range_embedding_eq_of_vertex_eq m m' (congrArg ULift.down
    ((toCell_threeManifoldCell m).symm.trans ((congrArg _ h).trans (toCell_threeManifoldCell m'))))

/-- On the framed bordisms the values are those of closed 3-manifolds: a theory takes a closed
framed 3-manifold to one endofunctor up to isomorphism, however it is embedded, framed diffeomorphic
manifolds to isomorphic ones and the empty manifold to the identity. -/
theorem exists_endofunctor_of_threeManifold (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (X : Manifold.ClosedTangentFramed (𝓡∂ 3)) :
    ∃ g : BrTensPresentation.UnitEndofunctor S,
      (∀ {Y : Manifold.ClosedTangentFramed (𝓡∂ 3)} (m : FramedBordism.Marked Y)
        (f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming),
        Function.Surjective f.toFun → Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj
          (hoCat.mk (FramedBordism.threeManifoldCell.{u} m)) ≅ g)) ∧
      (∀ m : FramedBordism.Marked X, Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj
        (hoCat.mk (FramedBordism.threeManifoldCell.{u} m)) ≅ g)) ∧
      (IsEmpty X.carrier → Nonempty (g ≅ unitThree S)) := by
  obtain ⟨m₀⟩ := nonempty_marked_three X
  have key : ∀ {Y : Manifold.ClosedTangentFramed (𝓡∂ 3)} (m : FramedBordism.Marked Y)
      (f : Manifold.FramedEmbedding X.isTangentFraming Y.isTangentFraming),
      Function.Surjective f.toFun → Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj
        (hoCat.mk (FramedBordism.threeManifoldCell.{u} m)) ≅
          (BrTensPresentation.valueEndofunctor hP Z).obj
            (hoCat.mk (FramedBordism.threeManifoldCell.{u} m₀))) := fun m f hf =>
    ((nonempty_iso_threeManifoldCell_iff m₀ m).2 ⟨f, hf⟩).map fun i =>
      (BrTensPresentation.valueEndofunctor hP Z).mapIso i.symm
  refine ⟨_, key, fun m => ?_, fun hX => ?_⟩
  · obtain ⟨f, hf⟩ := (nonempty_iso_threeManifoldCell_iff.{u} m₀ m₀).1 ⟨Iso.refl _⟩
    exact key m f hf
  · let c := (onesCells.ofCell 3 ((framedBord.{u} 3).obj (0 : ℕ)) (zeroIndex 1)).app (op ⦋0⦌)
      (closedCells.unitCell (framedBord.{u} 3) _ (ULift.up m₀.vertex))
    obtain ⟨i⟩ := (nonempty_iso_threeManifoldCell_ofZero_iff.{u} m₀ c).2 hX
    obtain ⟨j⟩ := valueEndofunctor_ofZero_three hP Z c
    exact ⟨(BrTensPresentation.valueEndofunctor hP Z).mapIso i ≪≫ j⟩

/-- The bordism and the identification determine the framing of the manifold. -/
theorem framing_eq_of_marked_three (m : FramedBordism.Marked X)
    {F : (x : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x}
    (h : PBordFrGamma.IsMarking m.vertex X.carrier F m.embedding) : F = X.framing :=
  FramedFieldTheorySanity.framing_eq_of_isMarking h m.isMarking

/-- All loops of one class have one monodromy, that by which the class acts. -/
theorem mappingClassAction_eq_monodromy_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.ThreeManifoldLoop.{u} m a) :
    BrTensPresentation.mappingClassAction hP Z m a = BrTensPresentation.monodromy hP Z l := by
  obtain ⟨f, hf⟩ := FFT.exists_monoidHom_monodromy_three Z (p := ULift.up m.vertex)
    m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  let l' := (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some
  have key : (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
        (hoCat.homOfPath l'.path l'.source l'.target) =
      (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
        (hoCat.homOfPath l.path l.source l.target) :=
    (hf a _ _ _ l'.isMappingLoop).trans (hf a _ _ _ l.isMappingLoop).symm
  change BrTensPresentation.monodromy hP Z l' = _
  unfold BrTensPresentation.monodromy BrTensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, Functor.comp_map, key]

/-- A manifold at rest has the identity as monodromy. -/
theorem monodromy_rest_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    {a : Manifold.FramedMCG X.isTangentFraming} (l : FramedBordism.ThreeManifoldLoop.{u} m a)
    (hl : l.path = SSet.const (cellThree.{u} m)) :
    BrTensPresentation.monodromy hP Z l = 1 := by
  obtain rfl := (exists_threeManifoldLoop_rest m).2 a l hl
  rw [← mappingClassAction_eq_monodromy_three hP Z m 1 l, map_one]

/-- In dimension 3 a loop of a product acts by the loop of the right factor followed by that of
the left one. -/
theorem monodromy_mul_three
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    {a b : Manifold.FramedMCG X.isTangentFraming}
    (la : FramedBordism.ThreeManifoldLoop.{u} m a) (lb : FramedBordism.ThreeManifoldLoop.{u} m b)
    (lab : FramedBordism.ThreeManifoldLoop.{u} m (a * b)) :
    ∀ x, BrTensPresentation.monodromy hP Z lab x =
        BrTensPresentation.monodromy hP Z la (BrTensPresentation.monodromy hP Z lb x) := by
  rw [← mappingClassAction_eq_monodromy_three hP Z m a la,
    ← mappingClassAction_eq_monodromy_three hP Z m b lb,
    ← mappingClassAction_eq_monodromy_three hP Z m (a * b) lab, map_mul]
  exact fun _ => rfl

/-- For any endofunctor whose loop is the value, the space is its value at the field, and loops
act there by components of transformations. -/
theorem exists_linearEquiv_unitValue_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    (g : BrTensPresentation.UnitEndofunctor S)
    (hg : symmMonoidalFun.IsLoopValue 3 (n := 1) Z (ULift.up m.vertex) e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three g))) :
    ∃ φ : BrTensPresentation.unitValue g.1 ≃ₗ[k] BrTensPresentation.stateSpace hP Z m,
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.ThreeManifoldLoop.{u} m a),
        ∃ η : g ⟶ g, ∀ x, φ ((BrTensPresentation.unitEnd η.hom).hom x) =
          BrTensPresentation.monodromy hP Z l (φ x) :=
  FFT.exists_linearEquiv_stateSpace_three hP Z m g hg

/-- Any other inverse of the values gives the same space with the same monodromies. -/
theorem exists_linearEquiv_of_inverse_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    (G : hoCat (closedCells 3 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      BrTensPresentation.UnitEndofunctor S)
    (η : BrTensPresentation.unitLoops hP ⋙ G ≅ 𝟭 _) :
    ∃ φ : BrTensPresentation.stateSpace hP Z m ≃ₗ[k] BrTensPresentation.evalAtField.obj
        ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z) ⋙ G).obj
          (hoCat.mk (FramedBordism.threeManifoldCell.{u} m))),
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.ThreeManifoldLoop.{u} m a) x,
        φ (BrTensPresentation.monodromy hP Z l x) = (BrTensPresentation.evalAtField.map
          ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z) ⋙ G).map
            (hoCat.homOfPath l.path l.source l.target))).hom (φ x) := by
  obtain ⟨β⟩ := FFT.nonempty_natIso_valueEndofunctor_three hP Z G η
  let c := hoCat.mk (FramedBordism.threeManifoldCell.{u} m)
  exact ⟨(BrTensPresentation.evalAtField.mapIso (β.app c)).toLinearEquiv, fun _ l x =>
    FFT.mapIso_toLinearEquiv_map BrTensPresentation.evalAtField (β.app c)
      (β.hom.naturality (hoCat.homOfPath l.path l.source l.target)) x⟩

/-- The theory constant at the unit gives every closed framed 3-manifold the one-dimensional
space with the trivial action. -/
theorem unitObj_stateSpace_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (m : FramedBordism.Marked X) :
    Nonempty (k ≃ₗ[k] BrTensPresentation.stateSpace hP
        (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) m) ∧
      ∀ a, BrTensPresentation.mappingClassAction hP
        (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) m a = 1 := by
  obtain ⟨⟨i⟩, h⟩ := valueEndofunctor_unitObj_three (F := framedBord.{u} 3) hP
    (FramedBordism.threeManifoldCell.{u} m)
  refine ⟨⟨(BrTensPresentation.evalAtField.mapIso i.symm).toLinearEquiv⟩, fun a => ?_⟩
  obtain ⟨l⟩ := FramedBordism.nonempty_threeManifoldLoop.{u} m a
  rw [mappingClassAction_eq_monodromy_three hP _ m a l]
  unfold BrTensPresentation.monodromy
  rw [h l.path l.source l.target]
  exact congrArg ModuleCat.Hom.hom (BrTensPresentation.evalAtField.map_id _)

/-- The space with its action does not depend on the bordism that is the manifold. -/
theorem exists_linearEquiv_marked_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (m m' : FramedBordism.Marked X) :
    ∃ ψ : BrTensPresentation.stateSpace hP Z m ≃ₗ[k] BrTensPresentation.stateSpace hP Z m',
      ∀ a x, ψ (BrTensPresentation.mappingClassAction hP Z m a x) =
        BrTensPresentation.mappingClassAction hP Z m' a (ψ x) :=
  BraidedDualizability.FFT.exists_linearEquiv_mappingClassAction_three hP Z m m'

/-- For any endofunctor whose loop is the value, the action on the space is, read on the value
at the field, an action through the mapping loops in the sense of the word categorified. -/
theorem exists_isAction_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    (g : BrTensPresentation.UnitEndofunctor S)
    (hg : symmMonoidalFun.IsLoopValue 3 (n := 1) Z (ULift.up m.vertex) e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three g))) :
    ∃ (φ : BrTensPresentation.unitValue g.1 ≃ₗ[k] BrTensPresentation.stateSpace hP Z m)
      (ρ : Representation k (Manifold.FramedMCG X.isTangentFraming)
        (BrTensPresentation.unitValue g.1)),
      (∀ a x, φ (ρ a x) = BrTensPresentation.mappingClassAction hP Z m a (φ x)) ∧
      BrTensPresentation.IsCategorified.IsAction Z e
        (fun g : S.Three (unitTwo S) (unitTwo S) => objCast
          (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP) (P.three g))
        (fun {g} η => homCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
          (P.four (f := g) (g := g) η))
        (ULift.up m.vertex)
        (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
          X.isTangentFraming m.embedding a)
        g ρ := by
  obtain ⟨hu, hv⟩ := hg
  obtain ⟨μ, hμ⟩ := FFT.exists_monoidHom_monodromy_three Z (p := ULift.up m.vertex)
    m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  let l := fun a : Manifold.FramedMCG X.isTangentFraming =>
    (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some
  obtain ⟨ι, η, hη, hs⟩ := exists_conjugatesLoops_readValue (BrTensPresentation.unitSpace_eq hP)
    (symmMonoidalFun.closedCellsValue 3 (n := 1) Z) (symmMonoidalFun.loopComparison 3 (n := 1) A e)
    (BrTensPresentation.unitLoops hP) (g := g) (x := P.three g)
    (c := FramedBordism.threeManifoldCell.{u} m) (fun η => P.four η.hom) rfl (fun _ => HEq.rfl)
    (fun a q => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
      (q ≫ closedCells.toCell 3 (n := 1) (framedBord.{u} 3) _))) X.carrier X.isTangentFraming
        m.embedding a)
    hv (fun a => (l a).path) (fun a => (l a).source) (fun a => (l a).target)
    (fun a q k₀ k₁ hl => (hμ a _ _ _ (l a).isMappingLoop).trans (hμ a q k₀ k₁ hl).symm)
  let φ := (BrTensPresentation.evalAtField.mapIso ι).toLinearEquiv
  have h : ∀ a x, φ ((BrTensPresentation.unitEnd (η a).hom).hom x) =
      BrTensPresentation.mappingClassAction hP Z m a (φ x) := fun a x =>
    (FFT.mapIso_toLinearEquiv_map BrTensPresentation.evalAtField ι (hη a) x).trans
      (LinearMap.congr_fun
        (mappingClassAction_eq_monodromy_three hP Z m a (l a)).symm (φ x))
  obtain ⟨ρ, hρ⟩ := exists_representation_of_intertwines φ
    (BrTensPresentation.mappingClassAction hP Z m) _ h
  exact ⟨φ, ρ, fun a x => (congrArg (fun f => φ (f x)) (hρ a)).trans (h a x),
    fun a => (η a).hom, fun a => (hρ a).symm,
    (sendsLoopsTo_iff_conjugatesLoops (d := 3) hu).2 hs⟩

/-- Conversely, an action through the mapping loops in the sense of the word categorified is,
up to a linear equivalence, the action on the space. -/
theorem exists_linearEquiv_of_isAction_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m : FramedBordism.Marked X)
    {g : BrTensPresentation.UnitEndofunctor S}
    {ρ : Representation k (Manifold.FramedMCG X.isTangentFraming)
      (BrTensPresentation.unitValue g.1)}
    (h : BrTensPresentation.IsCategorified.IsAction Z e
      (fun g : S.Three (unitTwo S) (unitTwo S) => objCast
        (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP) (P.three g))
      (fun {g} η => homCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.four (f := g) (g := g) η))
      (ULift.up m.vertex)
      (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
        X.isTangentFraming m.embedding a) g ρ) :
    ∃ φ : BrTensPresentation.unitValue g.1 ≃ₗ[k] BrTensPresentation.stateSpace hP Z m,
      ∀ a x, φ (ρ a x) = BrTensPresentation.mappingClassAction hP Z m a (φ x) := by
  obtain ⟨η, hρ, hs⟩ := h
  have hc := (sendsLoopsTo_iff_conjugatesLoops (d := 3)
    (FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold)).1 hs
  obtain ⟨ι, hι⟩ := exists_readValue_of_conjugatesLoops (BrTensPresentation.unitSpace_eq hP)
    (symmMonoidalFun.closedCellsValue 3 (n := 1) Z) (symmMonoidalFun.loopComparison 3 (n := 1) A e)
    (BrTensPresentation.unitLoops hP) (g := g) (x := P.three g)
    (c := FramedBordism.threeManifoldCell.{u} m) (fun η => P.four η.hom) rfl (fun _ => HEq.rfl) _
    (η := fun a => InducedCategory.homMk (η a)) hc
  refine ⟨(BrTensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a x => ?_⟩
  obtain ⟨l⟩ := FramedBordism.nonempty_threeManifoldLoop.{u} m a
  have hk : (InducedCategory.homMk (η a) : g ⟶ g) ≫ ι.hom =
      ι.hom ≫ (BrTensPresentation.valueEndofunctor hP Z).map
        (hoCat.homOfPath l.path l.source l.target) :=
    hι a l.path l.source l.target l.isMappingLoop
  rw [mappingClassAction_eq_monodromy_three hP Z m a l, ← hρ a]
  exact FFT.mapIso_toLinearEquiv_map BrTensPresentation.evalAtField ι hk x

/-- With these spaces and actions every field theory is categorified in the sense of
`BrTensPresentation.IsCategorified`. -/
theorem isCategorified_of_stateSpace_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) : BrTensPresentation.IsCategorified hP Z := by
  intro M _ _ _ _ _ _ _ Fr hFr p hp
  obtain ⟨g, hg⟩ := FramedFieldTheorySanity.exists_isLoopValue_three hP Z hp
  refine ⟨g, hg, fun r j hj => ?_⟩
  obtain ⟨-, ρ, -, hρ⟩ := exists_isAction_three (X := ⟨M, Fr, hFr⟩) hP Z
    ⟨ULift.down p, r, j, hp, hj⟩ g hg
  exact ⟨ρ, hρ⟩

end Three

end PrTensor.StateSpaceSanity
