/-
Tests of free symmetric monoidal higher categories.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.DualizableCore.Sanity
import Canon.HigherCat.PicardCompletion
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.MonoidalFunEval
import Canon.Lemmas.StatementNotions.FreeOnFullyDualizable.GammaSets
import Canon.Models.StatementNotions.FreeOnFullyDualizable.DimensionZero
import Canon.Models.StatementNotions.FreeOnFullyDualizable.MonoidObjects
import Canon.StatementNotions.FreeOnFullyDualizable

/-!
# Tests of free symmetric monoidal higher categories

* The values at the generator are the fully dualizable objects, each for one functor up to
  equivalence.  The generator is fully dualizable itself, and a functor between free ones that keeps
  the generator is an equivalence.
* In dimension zero, the pairs of objects with trivial product are free.  The finite sets are not
  free in any dimension.
* Values in dimension one: the vector spaces of finite dimension.  If identity 2-morphisms are added
  to the vector spaces of dimension at most one, only the line is a value in dimension two.
-/

namespace StatementNotions.IsFreeOnFullyDualizable

universe u

open CategoryTheory HigherCat HigherBord Simplicial Opposite Limits GammaCompleteSanity
open TensorCat (foldMorphism unitMorphism)

section

variable {n : ℕ} {B B' C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {b : (B.obj (1 : ℕ)).Obj}

/-- Symmetric monoidal functors take the generator to fully dualizable objects. -/
theorem isFullyDualizable_value (h : IsFreeOnFullyDualizable B b)
    (hC : IsSymmetricMonoidalComplete C) (Z : (symmMonoidalFun B C).Obj) :
    IsFullyDualizable C ((symmMonoidalFun.evalObj C b).app (op ⦋0⦌) Z) := by
  obtain ⟨-, φ, e, -⟩ := h C hC
  exact (existsUnique_comp_ι_eq_iff C hC _).1 ⟨φ, e, fun ψ k =>
    (cancel_mono (fullyDualizableCore C hC).ι).1 (k.trans e.symm)⟩ Z

/-- The generator is fully dualizable itself. -/
theorem isFullyDualizable (h : IsFreeOnFullyDualizable B b) (hB : IsSymmetricMonoidalComplete B) :
    IsFullyDualizable B b := by
  have e := h.isFullyDualizable_value hB (symmMonoidalFun.ofNatTrans (𝟙 B))
  rwa [symmMonoidalFun.evalObj_app_ofNatTrans] at e

/-- Two fully dualizable objects joined by a path of objects are joined by a path of fully
dualizable objects. -/
theorem injective_mapπ₀_ι (hC : IsSymmetricMonoidalComplete C) :
    Function.Injective (SSet.mapπ₀ (fullyDualizableCore C hC).ι) := by
  intro a b h
  obtain ⟨⟨x, hx⟩, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨⟨y, hy⟩, rfl⟩ := SSet.π₀.mk_surjective b
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (C.obj (1 : ℕ)).core (x := x) (y := y) h
  obtain ⟨e', he'⟩ := (exists_mem_edge_iff_isEquivalentObj C hC hx).2 (isEquivalentObj_of_edge _ e)
  exact SSet.π₀.sound (SSet.Edge.mk ⟨e'.edge, he'⟩ (Subtype.ext e'.src_eq)
    (Subtype.ext e'.tgt_eq))

/-- An object is the value of a symmetric monoidal functor at the generator exactly when it is fully
dualizable, and the functor is then determined up to equivalence. -/
theorem existsUnique_value_iff (h : IsFreeOnFullyDualizable B b)
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    (∃! Z : SSet.π₀ (symmMonoidalFun B C).core,
      SSet.mapπ₀ (symmMonoidalFun.evalObj C b) Z = SSet.π₀.mk x) ↔ IsFullyDualizable C x := by
  rw [← mem_fullyDualizableCore_vertex_iff C hC]
  refine ⟨fun ⟨Z, hZ, _⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective Z
    exact (mem_fullyDualizableCore_iff_of_π₀_mk_eq C hC hZ).1
      ((mem_fullyDualizableCore_vertex_iff C hC _).2 (h.isFullyDualizable_value hC Z))
  obtain ⟨-, φ, e, w⟩ := h C hC
  have hπ : SSet.mapπ₀ (symmMonoidalFun.evalObj C b) =
      SSet.mapπ₀ (fullyDualizableCore C hC).ι ∘ SSet.mapπ₀ φ := by
    rw [← e]
    funext Z
    obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective Z
    rfl
  obtain ⟨Z, hZ⟩ := w.bijective_mapπ₀.2 (SSet.π₀.mk ⟨x, hx⟩)
  have k := congrArg (SSet.mapπ₀ (fullyDualizableCore C hC).ι) hZ
  exact ⟨Z, (congrFun hπ Z).trans k, fun Z' hZ' => w.bijective_mapπ₀.1
    (injective_mapπ₀_ι hC ((congrFun hπ Z').symm.trans (hZ'.trans k.symm)))⟩

/-- If all objects of the target are fully dualizable, evaluation at the generator is an equivalence
onto the `∞`-groupoid of all objects. -/
theorem isWeakEquivalence_evalObj (h : IsFreeOnFullyDualizable B b)
    (hC : IsSymmetricMonoidalComplete C) (hd : ∀ x, IsFullyDualizable C x) :
    IsWeakEquivalence (symmMonoidalFun.evalObj C b) := by
  have : IsIso (fullyDualizableCore C hC).ι := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun q => ?_
    rw [isIso_iff_bijective]
    exact ⟨Subtype.val_injective, fun s => ⟨⟨s, fun v => hd _⟩, rfl⟩⟩
  obtain ⟨-, φ, e, w⟩ := h C hC
  exact e ▸ w.comp (isWeakEquivalence_of_isIso _)

/-- A symmetric monoidal functor between free ones that keeps the generator is an equivalence: the
functors out of both are the same. -/
theorem isWeakEquivalence_restrictAlong (η : B ⟶ B') (h : IsFreeOnFullyDualizable B b)
    (h' : IsFreeOnFullyDualizable B' (NUpleSimplicialSpace.objMap (η.app (1 : ℕ)) b))
    (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (symmMonoidalFun.restrictAlong η C) := by
  obtain ⟨-, φ, e, w⟩ := h C hC
  obtain ⟨-, φ', e', w'⟩ := h' C hC
  have : symmMonoidalFun.restrictAlong η C ≫ φ = φ' := by
    rw [← cancel_mono (fullyDualizableCore C hC).ι, Category.assoc, e, e',
      symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
    exact coherentNat.precomp_evalAt _ _ _
  exact w.of_comp_right (this ▸ w')

/-- Between free ones there is exactly one functor that keeps the generator, up to equivalence. -/
theorem existsUnique_functor {b' : (B'.obj (1 : ℕ)).Obj} (h : IsFreeOnFullyDualizable B b)
    (h' : IsFreeOnFullyDualizable B' b') (hB' : IsSymmetricMonoidalComplete B') :
    ∃! Z : SSet.π₀ (symmMonoidalFun B B').core,
      SSet.mapπ₀ (symmMonoidalFun.evalObj B' b) Z = SSet.π₀.mk b' :=
  (h.existsUnique_value_iff hB' b').2 (h'.isFullyDualizable hB')

/-- If the framed bordisms are free on the point, the fully dualizable objects are the values of
framed field theories at the point, each for one field theory up to equivalence. -/
theorem existsUnique_fieldTheory_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (h : IsFreeOnFullyDualizable (PBordFrGamma n n) (PBordFrGamma.point n))
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    (∃! Z : SSet.π₀ (symmMonoidalFun (PBordFrGamma n n) C).core,
      SSet.mapπ₀ (PBordFrGamma.evalPoint n C) Z = SSet.π₀.mk x) ↔ IsFullyDualizable C x :=
  h.existsUnique_value_iff hC x

end

/-- In dimension zero, the free symmetric monoidal `∞`-groupoid on two objects with trivial product
is free on the first of them: there an object is fully dualizable when it is invertible. -/
theorem trivialPairs : IsFreeOnFullyDualizable (n := 0)
    (pushout (coyoneda.map foldMorphism.op) (coyoneda.map unitMorphism.op) ⋙ discrete ⋙
      Functor.const _)
    ((pushout.inl (coyoneda.map foldMorphism.op) (coyoneda.map unitMorphism.op)).app (1 : ℕ)
      (SegalGamma.segalMorphism 2 0)) :=
  of_isPushout (IsPushout.of_hasPushout _ _)

/-- The free symmetric monoidal category on an object, the finite sets, is not free on a fully
dualizable object in any dimension: the value at the generator need not have a dual. -/
theorem not_corepresented (n : ℕ) : ¬ IsFreeOnFullyDualizable (n := n)
    (coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const _)
    (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) := fun h => by
  have hw := (isWeakEquivalence_evalObj_coyoneda
    ((gammaConst n).obj (AddCommMonCat.of ℕ))).bijective_mapπ₀.existsUnique
      (SSet.π₀.mk (fun _ => 1 : Fin 1 → ℕ))
  have h1 := isAddUnit_of_isFullyDualizable
    ((h.existsUnique_value_iff (isSymmetricMonoidalComplete_gammaConst n ℕ) _).1 hw)
  exact one_ne_zero (Nat.isAddUnit_iff.1 h1)

/-- In dimension one, a vector space is the value at the generator of a functor, which is then
unique, exactly when its dimension is finite. -/
theorem existsUnique_value_vectGamma_iff {K : Type u} [Field K]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 1} {b : (B.obj (1 : ℕ)).Obj}
    (h : IsFreeOnFullyDualizable B b) (V : ModuleCat.{u} K) :
    (∃! Z : SSet.π₀ (symmMonoidalFun B (vectGamma K)).core,
      SSet.mapπ₀ (symmMonoidalFun.evalObj (vectGamma K) b) Z =
        SSet.π₀.mk (vectGamma.object K V)) ↔ Module.Finite K V :=
  (h.existsUnique_value_iff (isSymmetricMonoidalComplete_vectGamma K) _).trans
    ((mem_fullyDualizableCore_vertex_iff _ _ _).symm.trans
      (object_mem_fullyDualizableCore_vectGamma_iff K V))

/-- In dimension two, with identity 2-morphisms added to the vector spaces of dimension at most one
over the field with two elements, only the line is a value: the zero space has a dual, but
evaluation and coevaluation have no adjoints. -/
theorem existsUnique_value_extension_zeroLine_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {b : (B.obj (1 : ℕ)).Obj} (h : IsFreeOnFullyDualizable B b)
    (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (∃! Z : SSet.π₀ (symmMonoidalFun B
        (zeroLineGamma ⋙ NUpleSimplicialSpace.extensionFunctor 1)).core,
      SSet.mapπ₀ (symmMonoidalFun.evalObj _ b) Z = SSet.π₀.mk x) ↔
        zeroLineNerve.isLine x 0 1 = true :=
  (h.existsUnique_value_iff isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor x).trans
    (isFullyDualizable_extension_zeroLineGamma_iff x)

end StatementNotions.IsFreeOnFullyDualizable
