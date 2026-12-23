/-
Change of objects of diagrams of n-uple simplicial spaces along a map of spaces.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Lemmas.HigherCat.LoopingBasedPart
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# Change of objects

For a diagram `A` of (n+1)-uple simplicial spaces and a natural map `g : Q ⟶ A_(0, …, 0)` of
spaces, the change of objects of `A` along `g` has at the index `(a, K)` the homotopy fibre
product of `A_(a, K)` and of the power of `Q` by the vertices of `⦋a⦌`, over that of `A_(0, K)`.
A point of it is a point of `A` with, for each of its vertices in the first direction, a point of
`Q` and a path to its image.

## Main definitions

* `BraidedDualizability.FramedPart.objectSpace n`: the space of objects.
* `BraidedDualizability.FramedPart.repointed A g`, `repointedι A g`.
* `isNFoldSegal_repointed`, and `isSegalSpace_comp_repointed` along a direction of the diagram.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat

namespace BraidedDualizability.FramedPart

variable (n : ℕ)

/-- The space of objects of an (n+1)-uple simplicial space, read after splitting off the first
index. -/
abbrev objectSpace : NUpleSimplicialSpace.{u} (n + 1) ⥤ SSet.{u} :=
  splitFirst n ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ (evaluation _ _).obj (op (zeroIndex n))

variable {n} {J : Type w} [Category.{v} J] (A : J ⥤ NUpleSimplicialSpace.{u} (n + 1))
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace n)

/-- The levels with first index `0`. -/
abbrev zeroRow : J ⥤ NUpleSimplicialSpace.{u} n :=
  (A ⋙ splitFirst n) ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- The new objects, mapped to all the levels with first index `0` by the degeneracies. -/
def markMap : Q ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ ⟶
    zeroRow A :=
  Functor.whiskerRight g (Functor.const _) ≫
    Functor.whiskerLeft (zeroRow A) (zeroDegeneracies n)

/-- The vertices in the first direction, of all levels at once. -/
def vertexLegs : Functor.uncurry.obj (Functor.uncurry.obj (A ⋙ splitFirst n)) ⟶
    Functor.uncurry.obj (Functor.uncurry.obj
      ((zeroRow A) ⋙ vertexPowers n)) :=
  Functor.uncurry.map (Functor.uncurry.map
    (Functor.whiskerLeft (A ⋙ splitFirst n) (vertexMaps n)))

/-- The powers of the images of the new objects, of all levels at once. -/
def markLegs :
    Functor.uncurry.obj (Functor.uncurry.obj ((Q ⋙ Functor.const _) ⋙ vertexPowers n)) ⟶
      Functor.uncurry.obj (Functor.uncurry.obj
        ((zeroRow A) ⋙ vertexPowers n)) :=
  Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerRight (markMap A g) (vertexPowers n)))

/-- The levels of the change of objects, as simplicial objects in the first direction. -/
noncomputable def repointedLevels : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor (vertexLegs A) (markLegs A g)))

/-- The change of objects of `A` along `g`. -/
noncomputable def repointed : J ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  repointedLevels A g ⋙ joinFirst n

/-- The map forgetting the new objects and the paths. -/
noncomputable def repointedι : repointed A g ⟶ A :=
  Functor.whiskerRight (Functor.curry.map (Functor.curry.map (hoPullbackFunctor.fst _ _) ≫
      (Functor.currying.unitIso.app _).inv) ≫ (Functor.currying.unitIso.app _).inv)
    (joinFirst n) ≫ Functor.whiskerLeft A (splitJoin n)

/-- The new objects at the vertices. -/
noncomputable def repointedMarks :
    repointed A g ⟶ ((Q ⋙ Functor.const _) ⋙ vertexPowers n) ⋙ joinFirst n :=
  Functor.whiskerRight (Functor.curry.map (Functor.curry.map
      (hoPullbackFunctor.snd (vertexLegs A) (markLegs A g)) ≫
        (Functor.currying.unitIso.app _).inv) ≫ (Functor.currying.unitIso.app _).inv)
    (joinFirst n)

section Levels

/-- The vertices in the first direction of a level. -/
abbrev vertexLegAt (j : J) (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ((((splitFirst n).obj (A.obj j)).obj a).obj k) ⟶
      (vertexPower.obj a).obj ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k) :=
  ((((vertexMaps n).app ((splitFirst n).obj (A.obj j))).app a).app k)

/-- The images of the new objects in a level with first index `0`. -/
abbrev markAt (j : J) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Q.obj j ⟶ (((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k :=
  g.app j ≫ (((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).map (toZero k.unop).op

theorem repointedι_app_app (j : J) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    ((repointedι A g).app j).app K =
      hoPullback.fst _ _ ≫ (A.obj j).map (relabelFirst n K.unop).op := by
  refine Eq.trans (b := ((hoPullback.fst _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ _) rfl ?_
  rw [Category.comp_id, Category.comp_id]
  rfl

end Levels

section Restrictions

variable (F : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The uncurried levels in the first direction. -/
def sectFirstIso (j : J) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    F.obj j ⋙ (evaluation _ _).obj k ≅ (Prod.sectR j _ ⋙ Prod.sectL _ k) ⋙
      Functor.uncurry.obj (Functor.uncurry.obj F) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {a b} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show ((F.obj j).map φ).app k =
      (((F.map (𝟙 j)).app a) ≫ (F.obj j).map φ).app k ≫ ((F.obj j).obj b).map (𝟙 k)
    simp)

/-- The uncurried levels in the later directions. -/
def sectLaterIso (j : J) (a : SimplexCategoryᵒᵖ)
    (Φ : SimplexCategoryᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ) :
    Φ ⋙ (F.obj j).obj a ≅
      (Φ ⋙ Prod.sectR (j, a) _) ⋙ Functor.uncurry.obj (Functor.uncurry.obj F) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {b b'} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show ((F.obj j).obj a).map (Φ.map φ) =
      ((F.map (𝟙 j)).app a ≫ (F.obj j).map (𝟙 a)).app _ ≫
        ((F.obj j).obj a).map (Φ.map φ)
    simp)

/-- The uncurried structure maps in the later directions. -/
theorem uncurry_map_later (j : J) (a : SimplexCategoryᵒᵖ)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    (Functor.uncurry.obj (Functor.uncurry.obj F)).map (Prod.mkHom (𝟙 (j, a)) f) =
      ((F.obj j).obj a).map f := by
  show ((F.map (𝟙 j)).app a ≫ (F.obj j).map (𝟙 a)).app k ≫ ((F.obj j).obj a).map f =
    ((F.obj j).obj a).map f
  simp

end Restrictions

variable {A g}

/-- The levels of the change of objects of a diagram of Kan complexes are Kan complexes. -/
theorem kanComplex_repointedLevels {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((repointedLevels A g).obj j).obj a).obj k) := by
  have hS : ∀ a k, SSet.KanComplex ((((splitFirst n).obj (A.obj j)).obj a).obj k) :=
    fun a k => hA (op ((consFunctor n).obj (a.unop, k.unop)))
  have h₁ := kanComplex_vertexPower a
    (A := (((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k)
  have h₂ := kanComplex_vertexPower a (A := Q.obj j)
  exact @kanComplex_hoPullback _ _ _ (vertexLegAt A j a k)
    ((vertexPower.obj a).map (markAt A g j k)) (hS a k) h₂ h₁

theorem kanComplex_repointed {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((repointed A g).obj j).obj K) :=
  kanComplex_repointedLevels hA _ _

/-- The change of objects keeps the Segal condition in the first direction. -/
theorem isSegalSpace_repointedLevels_comp_evaluation {j : J} [SSet.KanComplex (Q.obj j)]
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (sS : IsSegalSpace ((splitFirst n).obj (A.obj j) ⋙ (evaluation _ _).obj k)) :
    IsSegalSpace ((repointedLevels A g).obj j ⋙ (evaluation _ _).obj k) := by
  have : SSet.KanComplex ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k) := sS.1 0
  exact isSegalSpace_comp_hoPullbackFunctor (Prod.sectR j _ ⋙ Prod.sectL _ k)
    (vertexLegs A) (markLegs A g) (sS.of_iso (sectFirstIso (A ⋙ splitFirst n) j k))
    ((isSegalSpace_vertexPower_flip_obj
      ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k)).of_iso
        (sectFirstIso ((zeroRow A) ⋙ vertexPowers n) j k))
    ((isSegalSpace_vertexPower_flip_obj (Q.obj j)).of_iso
      (sectFirstIso ((Q ⋙ Functor.const _) ⋙ vertexPowers n) j k))

/-- The change of objects keeps the Segal conditions in the later directions. -/
theorem isSegalSpace_slice_repointedLevels {j : J} [SSet.KanComplex (Q.obj j)]
    (a : SimplexCategoryᵒᵖ) (i : Fin n) (κ : Fin n → SimplexCategory)
    (sS : IsSegalSpace ((((splitFirst n).obj (A.obj j)).obj a).slice i κ))
    (sS₀ : IsSegalSpace ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).slice i κ)) :
    IsSegalSpace ((((repointedLevels A g).obj j).obj a).slice i κ) :=
  isSegalSpace_comp_hoPullbackFunctor ((sliceFunctor i κ).op ⋙ Prod.sectR (j, a) _)
    (vertexLegs A) (markLegs A g)
    (sS.of_iso (sectLaterIso (A ⋙ splitFirst n) j a (sliceFunctor i κ).op))
    ((isSegalSpace_comp_vertexPower_obj sS₀ a).of_iso (sectLaterIso
      ((zeroRow A) ⋙ vertexPowers n) j a
        (sliceFunctor i κ).op))
    ((isSegalSpace_comp_vertexPower_obj (isSegalSpace_const (Q.obj j)) a).of_iso
      (sectLaterIso ((Q ⋙ Functor.const _) ⋙ vertexPowers n) j a (sliceFunctor i κ).op))

/-- The change of objects of an (n+1)-uple Segal space is one. -/
theorem isNUpleSegal_repointed {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : IsNUpleSegal (A.obj j)) : IsNUpleSegal ((repointed A g).obj j) := by
  intro i K
  induction i using Fin.cases with
  | zero =>
    refine isSegalSpace_slice_zero_joinFirst ((repointedLevels A g).obj j) K
      (isSegalSpace_repointedLevels_comp_evaluation _ ?_)
    have h := hA 0 K
    rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
    exact h
  | succ i =>
    have hcol : ∀ a : SimplexCategory, IsSegalSpace
        ((((splitFirst n).obj (A.obj j)).obj (op a)).slice i fun i => K i.succ) := fun a => by
      have h := hA i.succ ((consAt n a).obj fun i => K i.succ)
      rw [← NUpleSimplicialSpace.slice_curry_obj] at h
      exact h
    exact isSegalSpace_slice_succ_joinFirst ((repointedLevels A g).obj j) i K
      (isSegalSpace_slice_repointedLevels _ i _ (hcol _) (hcol _))

/-- The level `0` of the change of objects is essentially constant: it is equivalent to the
new objects. -/
theorem isEssentiallyConstant_repointedLevels_zero (j : J) :
    IsEssentiallyConstant (((repointedLevels A g).obj j).obj (op ⦋0⦌)) := by
  have : ∀ k, IsIso (vertexLegAt A j (op ⦋0⦌) k) := fun k =>
    isIso_vertexMaps_app_app_zero ((splitFirst n).obj (A.obj j)) k
  refine isEssentiallyConstant_of_forall_isWeakEquivalence
    (W' := (Functor.const _).obj ((vertexPower.obj (op ⦋0⦌)).obj (Q.obj j)))
    (fun k => hoPullback.snd (vertexLegAt A j (op ⦋0⦌) k)
      ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j k)))
    (fun k => isWeakEquivalence_hoPullback_snd_of_isIso _ _) (fun l => ?_)
    (fun _ => isWeakEquivalence_id _)
  refine (hoPullback.map_snd _ _ _
    ((vertexLegs A).naturality (Prod.mkHom (𝟙 (j, op ⦋0⦌)) (toZero l).op)).symm
    ((markLegs A g).naturality (Prod.mkHom (𝟙 (j, op ⦋0⦌)) (toZero l).op)).symm).trans ?_
  exact congrArg (hoPullback.snd _ _ ≫ ·)
    (uncurry_map_later ((Q ⋙ Functor.const _) ⋙ vertexPowers n) j (op ⦋0⦌) (toZero l).op)

/-- The change of objects keeps essential constancy behind a `0` in the later directions. -/
theorem isEssentiallyConstant_freeze_repointedLevels {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (a : SimplexCategoryᵒᵖ) (i : Fin n)
    (κ : Fin n → SimplexCategory)
    (ha : IsEssentiallyConstant
      ((freezeFunctor i κ).op ⋙ ((splitFirst n).obj (A.obj j)).obj a))
    (h₀ : IsEssentiallyConstant
      ((freezeFunctor i κ).op ⋙ ((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌))) :
    IsEssentiallyConstant ((freezeFunctor i κ).op ⋙ ((repointedLevels A g).obj j).obj a) := by
  intro l
  have hS : ∀ a k, SSet.KanComplex ((((splitFirst n).obj (A.obj j)).obj a).obj k) :=
    fun a k => hA (op ((consFunctor n).obj (a.unop, k.unop)))
  let f := ((freezeFunctor i κ).map (toZero l)).op
  have hP : ∀ k, SSet.KanComplex
      ((vertexPower.obj a).obj ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k)) :=
    fun k => have := hS (op ⦋0⦌) k; kanComplex_vertexPower _ _
  have hQ : SSet.KanComplex ((vertexPower.obj a).obj (Q.obj j)) := kanComplex_vertexPower _ _
  have hα : IsWeakEquivalence ((Functor.uncurry.obj (Functor.uncurry.obj (A ⋙ splitFirst n))).map
      (Prod.mkHom (𝟙 (j, a)) f)) := by
    rw [uncurry_map_later]
    exact ha l
  have hγ : IsWeakEquivalence ((Functor.uncurry.obj (Functor.uncurry.obj
      ((zeroRow A) ⋙ vertexPowers n))).map
        (Prod.mkHom (𝟙 (j, a)) f)) := by
    rw [uncurry_map_later]
    exact @IsWeakEquivalence.vertexPower_map _ _ a (hS _ _) (hS _ _) _ (h₀ l)
  have hβ : IsWeakEquivalence ((Functor.uncurry.obj (Functor.uncurry.obj
      ((Q ⋙ Functor.const _) ⋙ vertexPowers n))).map (Prod.mkHom (𝟙 (j, a)) f)) := by
    rw [uncurry_map_later]
    exact (isWeakEquivalence_id (Q.obj j)).vertexPower_map a
  exact @isWeakEquivalence_hoPullback_map_of_isWeakEquivalence _ _ _ _ _ _ _ _ _ _ _ _ _
    hα hβ hγ ((vertexLegs A).naturality _).symm ((markLegs A g).naturality _).symm
    (hS _ _) hQ (hP _) (hS _ _) hQ (hP _)

/-- The change of objects of an (n+1)-fold Segal space is one. -/
theorem isNFoldSegal_repointed {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : IsNFoldSegal (A.obj j)) : IsNFoldSegal ((repointed A g).obj j) := by
  refine ⟨isNUpleSegal_repointed hA.1, fun i K => ?_⟩
  induction i using Fin.cases with
  | zero =>
    exact isEssentiallyConstant_freezeFunctor_zero_joinFirst ((repointedLevels A g).obj j) K
      (isEssentiallyConstant_repointedLevels_zero j)
  | succ i =>
    exact isEssentiallyConstant_freezeFunctor_succ_joinFirst ((repointedLevels A g).obj j) i K
      (isEssentiallyConstant_freeze_repointedLevels (fun K => hA.1.kanComplex_obj 0 K.unop)
        (op (K 0)) i _ ((hA.curry_obj (K 0)).2 i _) ((hA.curry_obj ⦋0⦌).2 i _))

/-- The change of objects is equivalent to the diagram where the new objects map to the levels
with first index `0` by weak equivalences. -/
theorem isWeakEquivalence_fst_repointedLevels {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (h : IsWeakEquivalence (markAt A g j k)) :
    IsWeakEquivalence
      (hoPullback.fst (vertexLegAt A j a k) ((vertexPower.obj a).map (markAt A g j k))) :=
  have hS : ∀ a, SSet.KanComplex ((((splitFirst n).obj (A.obj j)).obj a).obj k) :=
    fun a => hA (op ((consFunctor n).obj (a.unop, k.unop)))
  have := hS (op ⦋0⦌)
  have := hS a
  have := kanComplex_vertexPower a (A := Q.obj j)
  have := kanComplex_vertexPower a ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k)
  isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (h.vertexPower_map a)

/-- The level `(0, …, 0)` of the change of objects is equivalent to the new objects: each of
them is an object over its image, with itself as mark. -/
theorem exists_objects (j : J) :
    ∃ w : Q.obj j ⟶ ((repointed A g).obj j).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))),
      IsWeakEquivalence w ∧ w ≫ ((repointedι A g).app j).app _ = g.app j ∧
        w ≫ ((repointedMarks A g).app j).app _ =
          vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 (Q.obj j) := by
  let k : (Fin n → SimplexCategory)ᵒᵖ := op (zeroIndex n)
  have e : g.app j ≫ vertexLegAt A j (op ⦋0⦌) k =
      vertexPower.lift (op ⦋0⦌) (fun _ => 𝟙 (Q.obj j)) ≫
        (vertexPower.obj (op ⦋0⦌)).map (markAt A g j k) := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, Category.assoc, vertexPower.map_π, ← Category.assoc (vertexPower.lift _ _),
      vertexPower.lift_π, Category.id_comp]
    show g.app j ≫ (((splitFirst n).obj (A.obj j)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app k =
      g.app j ≫ (((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ v = 𝟙 _ from Subsingleton.elim _ _,
      show toZero (zeroIndex n) = 𝟙 _ from hom_zeroIndex_ext _ _]
    simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
    rfl
  have hι : ((repointedι A g).app j).app (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) =
      hoPullback.fst (vertexLegAt A j (op ⦋0⦌) k) _ := by
    rw [repointedι_app_app]
    have h : relabelFirst n ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    exact (congrArg (hoPullback.fst _ _ ≫ ·) ((congrArg (fun t => (A.obj j).map t.op) h).trans
      ((A.obj j).map_id _))).trans (Category.comp_id _)
  have hm : ((repointedMarks A g).app j).app (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) =
      hoPullback.snd (vertexLegAt A j (op ⦋0⦌) k) _ := by
    refine Eq.trans (b := (hoPullback.snd _ _ ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
    rw [Category.comp_id, Category.comp_id]
    rfl
  refine ⟨hoPullback.lift e, ?_, (congrArg (_ ≫ ·) hι).trans (hoPullback.lift_fst e),
    (congrArg (_ ≫ ·) hm).trans (hoPullback.lift_snd e)⟩
  have : IsIso (vertexLegAt A j (op ⦋0⦌) k) :=
    isIso_vertexMaps_app_app_zero ((splitFirst n).obj (A.obj j)) k
  have hs := isWeakEquivalence_hoPullback_snd_of_isIso (vertexLegAt A j (op ⦋0⦌) k)
    ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j k))
  have := isIso_vertexPower_π_zero (Q.obj j)
  refine IsWeakEquivalence.of_comp_right
    (hs.comp (isWeakEquivalence_of_isIso (vertexPower.π (op ⦋0⦌) (Q.obj j) 0))) ?_
  refine (congrArg IsWeakEquivalence ?_).mpr (isWeakEquivalence_id _)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hoPullback.lift_snd e)).trans (vertexPower.lift_π _ _))

section Diagram

variable (Φ : SimplexCategoryᵒᵖ ⥤ J)

/-- The uncurried levels along a diagram. -/
def sectDiagramIso (F : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Φ ⋙ F ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj k ≅
      (Φ ⋙ Prod.sectL _ a ⋙ Prod.sectL _ k) ⋙ Functor.uncurry.obj (Functor.uncurry.obj F) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {b b'} β => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show ((F.map (Φ.map β)).app a).app k =
      ((F.map (Φ.map β)).app a ≫ (F.obj (Φ.obj b')).map (𝟙 a)).app k ≫
        ((F.obj (Φ.obj b')).obj a).map (𝟙 k)
    simp)

/-- The change of objects keeps the Segal condition along a simplicial direction of the diagram:
where the levels of `A` and the new objects form Segal spaces along `Φ`, so do the levels of the
change of objects. -/
theorem isSegalSpace_comp_repointed
    (hA : ∀ K : (Fin (n + 1) → SimplexCategory)ᵒᵖ,
      IsSegalSpace (Φ ⋙ A ⋙ (evaluation _ _).obj K))
    (hQ : IsSegalSpace (Φ ⋙ Q)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsSegalSpace (Φ ⋙ repointed A g ⋙ (evaluation _ _).obj K) := by
  let a : SimplexCategoryᵒᵖ := op (K.unop 0)
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun i => K.unop i.succ
  have hS : ∀ a', IsSegalSpace
      (Φ ⋙ (A ⋙ splitFirst n) ⋙ (evaluation _ _).obj a' ⋙ (evaluation _ _).obj k) := fun a' =>
    hA (op ((consFunctor n).obj (a'.unop, k.unop)))
  have h := isSegalSpace_comp_hoPullbackFunctor (Φ ⋙ Prod.sectL _ a ⋙ Prod.sectL _ k)
    (vertexLegs A) (markLegs A g) ((hS a).of_iso (sectDiagramIso Φ (A ⋙ splitFirst n) a k))
    ((isSegalSpace_comp_vertexPower_obj (hS (op ⦋0⦌)) a).of_iso
      (sectDiagramIso Φ (zeroRow A ⋙ vertexPowers n) a k))
    ((isSegalSpace_comp_vertexPower_obj hQ a).of_iso
      (sectDiagramIso Φ ((Q ⋙ Functor.const _) ⋙ vertexPowers n) a k))
  exact h

end Diagram

end BraidedDualizability.FramedPart
