import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StagesVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SegalMorphisms
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifySlice

/-!
# Morphisms of a classification along a later direction

In an injectively fibrant multi-simplicial space of Segal lines along a direction other than the
first, the morphisms in the first direction between two objects of the classification along that
direction are the classification of the morphisms.

* `BraidedDualizability.BrTensModel.classifyHom`, `isIso_classifyHom`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace Canon.MultiSimplex

/-- A map of indices acts on the classification by restriction along the direction, then by the
map of vertices. -/
theorem classify_map_app_val {m : ℕ} (j : Fin m) (Y : MultiSimplicialSpace.{u} m)
    {k k' : (MultiSimplex m)ᵒᵖ} (v : k ⟶ k') {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects j Y k)
      (SSet.stdSimplex.{u}.obj (k.unop j)) : SSet.{u}).obj l) :
    (((classify j Y).map v).app l σ).1 =
      ((ihom (SSet.stdSimplex.{u}.obj (k'.unop j))).map ((directionVertices j Y).map v)).app l
        (((MonoidalClosed.pre (SSet.stdSimplex.map (v.unop j))).app _).app l σ.1) :=
  rfl

variable {n : ℕ} (i : Fin n) {X : MultiSimplicialSpace.{u} (n + 1)} (x y : X.Object)

/-- The index with a given first entry. -/
abbrev headIndex (b : SimplexCategory) (k : (MultiSimplex n)ᵒᵖ) : (MultiSimplex (n + 1))ᵒᵖ :=
  op ((cons n).obj (b, k.unop))

/-- The vertices along a direction of the morphisms among those along the next. -/
noncomputable def homVertices : directionVertices i (Hom x y) ⟶
    ((Functor.curry.obj (cons n)).obj ⦋1⦌).op ⋙ directionVertices i.succ X :=
  directionVerticesMap i (homι x y) ≫ (sliceVertices i X ⦋1⦌).hom

variable (X) in
/-- The restriction to an end of the first direction of the vertices along a later one. -/
noncomputable abbrev succEnd (e : Fin 2) (k : (MultiSimplex n)ᵒᵖ) :
    (directionVertices i.succ X).obj (headIndex ⦋1⦌ k) ⟶
      (directionVertices i.succ X).obj (headIndex ⦋0⦌ k) :=
  (directionVertices i.succ X).map
    ((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
      (Prod.mkHom (SimplexCategory.δ e) (𝟙 k.unop))).op

theorem homVertices_app_injective (k : (MultiSimplex n)ᵒᵖ) (a : SimplexCategoryᵒᵖ) :
    Function.Injective (((homVertices i x y).app k).app a) := fun _ _ h ↦
  Subtype.ext (((isIso_iff_bijective _).1
    (inferInstance : IsIso (((sliceVertices i X ⦋1⦌).hom.app k).app a))).1 h)

instance mono_homVertices_app (k : (MultiSimplex n)ᵒᵖ) : Mono ((homVertices i x y).app k) :=
  have : ∀ a, Mono (((homVertices i x y).app k).app a) := fun a ↦
    (mono_iff_injective _).2 (homVertices_app_injective i x y k a)
  NatTrans.mono_of_mono_app _

/-- The vertices of the morphisms are those with degenerate ends. -/
theorem range_homVertices (k : (MultiSimplex n)ᵒᵖ) {a : SimplexCategoryᵒᵖ}
    (s : ((directionVertices i.succ X).obj (headIndex ⦋1⦌ k)).obj a) :
    (∃ s', ((homVertices i x y).app k).app a s' = s) ↔ ∀ e : Fin 2,
      (succEnd i X e k).app a s =
        degenerate (![y, x] e) ((directionFunctor i.succ (headIndex ⦋0⦌ k).unop).obj a.unop) := by
  let S := fun b ↦ ((sliceVertices i X b).hom.app k).app a
  have hinj : ∀ b, Function.Injective (S b) := fun b ↦
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (S b))).1
  obtain ⟨s₀, rfl⟩ := ((isIso_iff_bijective _).1 (inferInstance : IsIso (S ⦋1⦌))).2 s
  have key : ∀ (e : Fin 2) (z : X.Object),
      (succEnd i X e k).app a (S ⦋1⦌ s₀) =
          degenerate z ((directionFunctor i.succ (headIndex ⦋0⦌ k).unop).obj a.unop) ↔
        ((X.slice.map (SimplexCategory.δ e).op).app
          (op ((directionFunctor i k.unop).obj a.unop))).app _ s₀ =
            objectSimplex z ((directionFunctor i k.unop).obj a.unop) := by
    intro e z
    have hs : S ⦋0⦌ (((directionVerticesMap i (X.slice.map (SimplexCategory.δ e).op)).app k).app a
        s₀) = (succEnd i X e k).app a (S ⦋1⦌ s₀) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (sliceVertices_map i X (SimplexCategory.δ e) k) a) s₀
    have hz : S ⦋0⦌ (objectSimplex z ((directionFunctor i k.unop).obj a.unop)) =
        degenerate z ((directionFunctor i.succ (headIndex ⦋0⦌ k).unop).obj a.unop) :=
      map_degenerate_self z _
    rw [← hs, ← hz]
    exact ⟨fun h ↦ hinj ⦋0⦌ h, fun h ↦ congrArg _ h⟩
  simp only [Fin.forall_fin_two]
  rw [key 0, key 1]
  constructor
  · rintro ⟨s', hs'⟩
    rw [← hinj ⦋1⦌ hs']
    exact ⟨((mem_homSubcomplex_vertex_iff x y _ _).1 s'.2).2,
      ((mem_homSubcomplex_vertex_iff x y _ _).1 s'.2).1⟩
  · exact fun h ↦ ⟨⟨s₀, (mem_homSubcomplex_vertex_iff x y _ _).2 ⟨h.2, h.1⟩⟩, rfl⟩

/-- The morphisms are constant on the ends. -/
theorem homVertices_succEnd (e : Fin 2) (k : (MultiSimplex n)ᵒᵖ) :
    (homVertices i x y).app k ≫ succEnd i X e k =
      SSet.const (X := (directionVertices i (Hom x y)).obj k)
        (objectVertex i.succ (![y, x] e) (headIndex ⦋0⦌ k)) := by
  refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine Eq.trans ?_ (map_degenerate_self (![y, x] e) _).symm
  exact (range_homVertices i x y k _).1 ⟨s, rfl⟩ e

/-- A map into the vertices with degenerate ends is one into the morphisms. -/
theorem exists_homVertices_lift {W : SSet.{u}} (k : (MultiSimplex n)ᵒᵖ)
    (v : W ⟶ (directionVertices i.succ X).obj (headIndex ⦋1⦌ k))
    (h : ∀ e : Fin 2, v ≫ succEnd i X e k =
      SSet.const (X := W) (objectVertex i.succ (![y, x] e) (headIndex ⦋0⦌ k))) :
    ∃ l, l ≫ (homVertices i x y).app k = v := by
  have hex : ∀ a (w : W.obj a), ∃ s', ((homVertices i x y).app k).app a s' = v.app a w :=
    fun a w ↦ (range_homVertices i x y k _).2 fun e ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app (h e) a) w).trans (map_degenerate_self _ _)
  refine ⟨{ app := fun a ↦ ↾fun w ↦ (hex a w).choose
            naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_ }, ?_⟩
  · refine homVertices_app_injective i x y k b ((hex b _).choose_spec.trans ?_)
    refine (NatTrans.naturality_apply v g w).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply ((homVertices i x y).app k) g _).symm
    exact congrArg _ (hex a w).choose_spec.symm
  · exact SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (hex a w).choose_spec

/-- Objects along a direction of the morphisms are objects along the next. -/
theorem directionObjects_le_preimage_homVertices (k : (MultiSimplex n)ᵒᵖ) :
    directionObjects i (Hom x y) k ≤
      (directionObjects i.succ X (headIndex ⦋1⦌ k)).preimage ((homVertices i x y).app k) :=
  fun l _ hs ↦ (mem_directionObjects_slice_iff i X ⦋1⦌ k _).1
    (directionObjects_le_preimage_map i (homι x y) k l hs)

variable {i} {x y}

/-- An edge between morphisms is an equivalence when it is one among the vertices along the
direction in the whole space. -/
theorem preimage_core_homVertices_le (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i.succ X)
    (k : (MultiSimplex n)ᵒᵖ) :
    (SSet.core ((directionVertices i.succ X).obj (headIndex ⦋1⦌ k))).preimage
      ((homVertices i x y).app k) ≤ SSet.core _ := by
  have := quasicategory_directionVertices (isSegalAlong_hom hX (j := i) hS x y) k
  have : SSet.Quasicategory (SimplicialSpace.levelVertices (laterLine i k.unop X ⦋1⦌)) :=
    quasicategory_directionVertices hS (headIndex ⦋1⦌ k)
  let j : (directionVertices i (Hom x y)).obj k ⟶
      SimplicialSpace.levelVertices (laterLine i k.unop X ⦋1⦌) := (homVertices i x y).app k
  have : Mono j := mono_homVertices_app i x y k
  let L := laterLine i k.unop X ⦋0⦌
  have pb := (IsPullback.of_hasPullback (SimplicialSpace.isTerminalPoint.from L)
    (SimplicialSpace.isTerminalPoint.from L)).map
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
  let F := SimplicialSpace.levelVerticesMap (endsMap i k.unop X)
  let o := (SimplicialSpace.levelVerticesMap (objectsPoint (j := i) (k := k.unop) x y)).app
    (op ⦋0⦌) PUnit.unit
  have hconst : ∀ {S T : SSet.{u}} (v : T _⦋0⦌) (s : S _⦋0⦌),
      (SSet.const (X := S) v).app (op ⦋0⦌) s = v := fun {_ T} v _ ↦
    (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ T.map f.op v) (Subsingleton.elim _ _)).trans
      (T.map_id_apply _ v)
  have h₁ : F ≫ SimplicialSpace.levelVerticesMap (pullback.fst _ _) = succEnd i X 1 k :=
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_fst _ _ _))
  have h₀ : F ≫ SimplicialSpace.levelVerticesMap (pullback.snd _ _) = succEnd i X 0 k :=
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_snd _ _ _))
  have ox : (SimplicialSpace.levelVerticesMap (pullback.fst _ _ : endsBase i k.unop X ⟶ L)).app
      (op ⦋0⦌) o = objectVertex i.succ x (headIndex ⦋0⦌ k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pullback.lift_fst (f := SimplicialSpace.isTerminalPoint.from L)
        (g := SimplicialSpace.isTerminalPoint.from L) (objectPoint x) (objectPoint y)
        (SimplicialSpace.isTerminalPoint.hom_ext _ _)) (op ⦋0⦌)) (op ⦋0⦌)) PUnit.unit
      |>.trans (hconst _ _)
  have oy : (SimplicialSpace.levelVerticesMap (pullback.snd _ _ : endsBase i k.unop X ⟶ L)).app
      (op ⦋0⦌) o = objectVertex i.succ y (headIndex ⦋0⦌ k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pullback.lift_snd (f := SimplicialSpace.isTerminalPoint.from L)
        (g := SimplicialSpace.isTerminalPoint.from L) (objectPoint x) (objectPoint y)
        (SimplicialSpace.isTerminalPoint.hom_ext _ _)) (op ⦋0⦌)) (op ⦋0⦌)) PUnit.unit
      |>.trans (hconst _ _)
  have hF : ∀ {W : SSet.{u}}
      (u : W ⟶ SimplicialSpace.levelVertices (laterLine i k.unop X ⦋1⦌)),
      u ≫ F = SSet.const o ↔ ∀ e : Fin 2, u ≫ succEnd i X e k =
        SSet.const (X := W) (objectVertex i.succ (![y, x] e) (headIndex ⦋0⦌ k)) := by
    intro W u
    rw [Fin.forall_fin_two]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hy, hx⟩ ↦ pb.hom_ext ?_ ?_⟩
    · refine (congrArg (u ≫ ·) h₀.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const oy)
    · refine (congrArg (u ≫ ·) h₁.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const ox)
    · refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) h₁).trans (hx.trans ?_))
      exact (congrArg SSet.const ox.symm).trans (SSet.const_comp _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) h₀).trans (hy.trans ?_))
      exact (congrArg SSet.const oy.symm).trans (SSet.const_comp _ _).symm
  exact SSet.preimage_core_le_of_fibre
    ((SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (isInjectiveFibration_endsMap i k.unop hX)).hasEquivalenceHornLifts_levelVerticesMap
        (isDiscretelyFibrant_direction hX i.succ _) (isDiscretelyFibrant_endsBase hX)
        (hS.isSegalSpace _) (isSegalSpace_endsBase hX (hS.isSegalSpace _)))
    (j := j) ((hF j).2 fun e ↦ homVertices_succEnd i x y e k)
    fun u hu ↦ exists_homVertices_lift i x y k u ((hF u).1 hu)

/-- Objects along the next direction between two objects are objects of the morphisms. -/
theorem preimage_directionObjects_homVertices_le (hX : IsInjectivelyFibrant X)
    (hS : IsSegalAlong i.succ X) (k : (MultiSimplex n)ᵒᵖ) :
    (directionObjects i.succ X (headIndex ⦋1⦌ k)).preimage ((homVertices i x y).app k) ≤
      directionObjects i (Hom x y) k := by
  intro l s hs
  let S := directionVerticesMap i (homι x y)
  have hs' := (mem_directionObjects_slice_iff i X ⦋1⦌ k _).2 hs
  obtain ⟨t, ht, hts⟩ := hs'
  obtain ⟨σ, hσ⟩ := exists_section_toZeroAbove i k.unop
  let D : op (zeroAbove i k.unop) ⟶ k := (toZeroAbove i k.unop).op
  let t₀ := ((directionVertices i (Hom x y)).map (σ.op : k ⟶ _)).app l s
  have hmap : (S.app (op (zeroAbove i k.unop))).app l t₀ = t := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.naturality σ.op) l) s).trans ?_
    refine (congrArg (((directionVertices i _).map σ.op).app l) hts.symm).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((directionVertices i (X.slice.obj (op ⦋1⦌))).map_comp (toZeroAbove i k.unop).op σ.op) l)
        t).symm.trans ?_
    rw [← op_comp, hσ, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨t₀, preimage_core_homVertices_le hX hS (op (zeroAbove i k.unop)) l
    (SSet.core_le_preimage ((sliceVertices i X ⦋1⦌).hom.app _) l
      (show (S.app _).app l t₀ ∈ _ from hmap ▸ ht)), ?_⟩
  refine homVertices_app_injective i x y k l
    (congrArg (((sliceVertices i X ⦋1⦌).hom.app k).app l) ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.naturality D) l) t₀).trans ?_
  exact (congrArg (((directionVertices i _).map D).app l) hmap).trans hts

section

variable [∀ k, SSet.Quasicategory ((directionVertices i.succ X).obj k)] (i x y)

theorem prism_classifyObject_succ (z : X.Object) (k : (MultiSimplex n)ᵒᵖ)
    {l : SimplexCategoryᵒᵖ} (f : l.unop ⟶ ⦋0⦌) :
    prismOfSimplex (((ihom (SSet.stdSimplex.{u}.obj (k.unop i))).obj
      ((directionVertices i.succ X).obj (headIndex ⦋0⦌ k))).map f.op
        (degenerate (classifyObject i.succ z) (headIndex ⦋0⦌ k).unop).1) =
      SSet.const (objectVertex i.succ z (headIndex ⦋0⦌ k)) := by
  let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop i)
  let o := objectVertex i.succ z (headIndex ⦋0⦌ k)
  refine (congrArg (fun w ↦ prismOfSimplex (p := l) (((ihom A).obj _).map f.op w))
    (degenerate_classifyObject_val i.succ z (headIndex ⦋0⦌ k).unop)).trans ?_
  refine (prismOfSimplex_restrict (A := A) (S := (directionVertices i.succ X).obj (headIndex ⦋0⦌ k))
    (p := op ⦋0⦌) (p' := l) f.op (ihomVertex (SSet.const o))).trans ?_
  rw [show prismOfSimplex (p := op ⦋0⦌) (ihomVertex (SSet.const (X := A) o)) =
      fst _ _ ≫ SSet.const o by rw [prismOfSimplex, ihomVertex, Equiv.symm_apply_apply,
        uncurry_curry]]
  rw [SSet.comp_const, SSet.comp_const]

omit [∀ k, SSet.Quasicategory ((directionVertices i.succ X).obj k)] in
theorem prism_classify_face (e : Fin 2) (k : (MultiSimplex n)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects i.succ X (headIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop i)) : SSet.{u}).obj l) :
    prismOfSimplex ((((classify i.succ X).slice.map (SimplexCategory.δ e).op).app k).app l σ).1 =
      prismOfSimplex σ.1 ≫ succEnd i X e k := by
  let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop i)
  refine (congrArg prismOfSimplex (classify_map_app_val i.succ X ((cons n).map
    (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
    (Prod.mkHom (SimplexCategory.δ e) (𝟙 k.unop))).op σ)).trans ?_
  refine (prismOfSimplex_map _ _).trans (congrArg (· ≫ succEnd i X e k) ?_)
  have hv : ((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
      (Prod.mkHom (SimplexCategory.δ e) (𝟙 k.unop))).op.unop i.succ = 𝟙 (k.unop i) := rfl
  erw [hv, SSet.stdSimplex.map_id, MonoidalClosed.pre_id]
  rfl

/-- A simplex of maps with constant ends is a morphism of the classification, and conversely. -/
theorem mem_homSubcomplex_classify_succ_iff (k : (MultiSimplex n)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects i.succ X (headIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop i)) : SSet.{u}).obj l) :
    σ ∈ (homSubcomplex (classifyObject i.succ x) (classifyObject i.succ y) k.unop).obj l ↔
      ∀ e : Fin 2, prismOfSimplex σ.1 ≫ succEnd i X e k =
        SSet.const (objectVertex i.succ (![y, x] e) (headIndex ⦋0⦌ k)) := by
  have key : ∀ e : Fin 2,
      (((classify i.succ X).slice.map (SimplexCategory.δ e).op).app k).app l σ ∈
        (SSet.Subcomplex.ofSimplex
          (objectSimplex (classifyObject i.succ (![y, x] e)) k.unop)).obj l ↔
        prismOfSimplex σ.1 ≫ succEnd i X e k =
          SSet.const (objectVertex i.succ (![y, x] e) (headIndex ⦋0⦌ k)) := fun e ↦ by
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff, ← prism_classify_face i e k σ]
    constructor
    · rintro ⟨f, hf⟩
      exact (congrArg (fun z : ((classify i.succ X).obj (headIndex ⦋0⦌ k)).obj l ↦
        prismOfSimplex z.1) hf).symm.trans (prism_classifyObject_succ i _ k f)
    · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, Subtype.ext (prismOfSimplex_injective
        ((prism_classifyObject_succ i _ k _).trans h.symm))⟩
  rw [Fin.forall_fin_two]
  exact ⟨fun h ↦ ⟨(key 0).1 h.2, (key 1).1 h.1⟩, fun h ↦ ⟨(key 1).2 h.2, (key 0).2 h.1⟩⟩

variable [∀ k, SSet.Quasicategory ((directionVertices i (Hom x y)).obj k)]

omit [∀ k, SSet.Quasicategory ((directionVertices i.succ X).obj k)]
  [∀ k, SSet.Quasicategory ((directionVertices i (Hom x y)).obj k)] in
theorem homVertices_pinned (k : (MultiSimplex n)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects i (Hom x y) k)
      (SSet.stdSimplex.{u}.obj (k.unop i)) : SSet.{u}).obj l) :
    ((ihom (SSet.stdSimplex.{u}.obj (k.unop i))).map ((homVertices i x y).app k)).app l σ.1 ∈
      (pinnedMaps (directionObjects i.succ X (headIndex ⦋1⦌ k))
        (SSet.stdSimplex.{u}.obj (k.unop i))).obj l := by
  let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop i)
  let T := (directionVertices i.succ X).obj (headIndex ⦋1⦌ k)
  refine (mem_pinnedMaps_iff (S := T) (directionObjects i.succ X (headIndex ⦋1⦌ k)) A _).2
    fun p ↦ ?_
  have h := (mem_pinnedMaps_iff (directionObjects i (Hom x y) k) A σ.1).1 σ.2 p
  have h' := directionObjects_le_preimage_homVertices i x y k l h
  rw [SSet.Subcomplex.preimage_obj, Set.mem_preimage] at h'
  exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
    (NatTrans.congr_app (ihom_map_evalVertex ((homVertices i x y).app k) p) l) σ.1) h'

/-- The classification of the morphisms, into the morphisms of the classification along the next
direction. -/
noncomputable def classifyHom :
    classify i (Hom x y) ⟶ Hom (classifyObject i.succ x) (classifyObject i.succ y) where
  app k :=
    { app := fun l ↦ ↾fun σ ↦ ⟨⟨_, homVertices_pinned i x y k σ⟩,
        (mem_homSubcomplex_classify_succ_iff i x y k _).2 fun e ↦ by
          refine (congrArg (· ≫ succEnd i X e k) (prismOfSimplex_map _ σ.1)).trans ?_
          rw [Category.assoc, homVertices_succEnd, SSet.comp_const]
          rfl⟩
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext
        (NatTrans.naturality_apply
          ((ihom (SSet.stdSimplex.{u}.obj (k.unop i))).map ((homVertices i x y).app k)) g σ.1)) }
  naturality k k' v := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun σ ↦ Subtype.ext (Subtype.ext (by
      let K := (Functor.curry.obj (cons n)).obj ⦋1⦌
      let A' : SSet.{u} := SSet.stdSimplex.{u}.obj (k'.unop i)
      refine (congrArg (((ihom A').map ((homVertices i x y).app k')).app l)
        (classify_map_app_val i (Hom x y) v σ)).trans (Eq.trans ?_
          (classify_map_app_val i.succ X (K.map v.unop).op ⟨_, homVertices_pinned i x y k σ⟩).symm)
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        ((MonoidalClosed.pre (SSet.stdSimplex.map (v.unop i))).naturality
          ((homVertices i x y).app k)) l) σ.1
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (ihom A').map ((homVertices i x y).naturality v)) l)
          (((MonoidalClosed.pre (SSet.stdSimplex.map (v.unop i))).app _).app l σ.1)
      rw [Functor.map_comp, Functor.map_comp] at h₂
      exact h₂.trans (congrArg (((ihom A').map _).app l) h₁.symm)))

omit [∀ k, SSet.Quasicategory ((directionVertices i (Hom x y)).obj k)] in
/-- The morphisms of the classification along the next direction are the classification of the
morphisms. -/
theorem isIso_classifyHom (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i.succ X) :
    IsIso (classifyHom i x y) := by
  have : ∀ k, IsIso ((classifyHom i x y).app k) := fun k ↦ by
    have : ∀ l, IsIso (((classifyHom i x y).app k).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_, fun σ ↦ ?_⟩
      · refine Subtype.ext (prismOfSimplex_injective
          ((cancel_mono ((homVertices i x y).app k)).1 ?_))
        exact (prismOfSimplex_map _ σ.1).symm.trans ((congrArg prismOfSimplex
          (congrArg (fun z : ((Hom (classifyObject i.succ x) (classifyObject i.succ y)).obj k).obj l
            ↦ z.1.1) h)).trans (prismOfSimplex_map _ τ.1))
      let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop i)
      obtain ⟨v, hv⟩ := exists_homVertices_lift i x y k (prismOfSimplex σ.1.1)
        ((mem_homSubcomplex_classify_succ_iff i x y k σ.1).1 σ.2)
      obtain ⟨τ, hτ⟩ := prismOfSimplex_surjective (A := A) (p := l) v
      have hτs : ((ihom A).map ((homVertices i x y).app k)).app l τ = σ.1.1 :=
        prismOfSimplex_injective
          ((prismOfSimplex_map _ τ).trans ((congrArg (· ≫ _) hτ).trans hv))
      refine ⟨⟨τ, (mem_pinnedMaps_iff _ _ _).2 fun p ↦
        preimage_directionObjects_homVertices_le hX hS k l ?_⟩, Subtype.ext (Subtype.ext hτs)⟩
      let T := (directionVertices i.succ X).obj (headIndex ⦋1⦌ k)
      let O : T.Subcomplex := directionObjects i.succ X (headIndex ⦋1⦌ k)
      have hp : (evalVertex p T).app l (((ihom A).map ((homVertices i x y).app k)).app l τ) ∈
          O.obj l := by
        rw [hτs]
        exact (mem_pinnedMaps_iff O A _).1 σ.1.2 p
      change ((homVertices i x y).app k).app l
        ((evalVertex p ((directionVertices i (Hom x y)).obj k)).app l τ) ∈ O.obj l
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app
        (ihom_map_evalVertex ((homVertices i x y).app k) p) l) τ).symm hp
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A vertex read as a simplex along the direction goes to it read along the next. -/
theorem classifyHom_app_vertex {k : MultiSimplex n} (z : ((classify i (Hom x y)).obj (op k)) _⦋0⦌)
    (e : ((Hom x y).obj (op k)) _⦋0⦌) (hz : z.1 = ihomVertex (selfSimplex i e)) :
    (((classifyHom i x y).app (op k)).app (op ⦋0⦌) z).1.1 =
      ihomVertex (selfSimplex i.succ (k := (cons n).obj (⦋1⦌, k)) e.1) := by
  refine (congrArg (((ihom (SSet.stdSimplex.{u}.obj (k i))).map
    ((homVertices i x y).app (op k))).app _) hz).trans
      ((ihom_map_app_ihomVertex _ _).trans (congrArg ihomVertex ?_))
  refine (SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg (SSet.yonedaEquiv (X := (directionVertices i.succ X).obj (headIndex ⦋1⦌ (op k)))
      (n := k i)).symm ?_)
  refine (Functor.map_comp_apply (X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    _ _ e.1).symm.trans ?_
  refine congrArg (fun g : (directionFunctor i.succ ((cons n).obj (⦋1⦌, k))).obj (k i) ⟶
    (cons n).obj (⦋1⦌, k) ↦ (X.map g.op).app (op ⦋0⦌) e.1) ?_
  refine (Iso.inv_comp_eq (eqToIso (cons_directionFunctor_obj i k ⦋1⦌ (k i)))).2 (funext fun j ↦ ?_)
  change (cons n).map (X := (⦋1⦌, _)) (Y := (⦋1⦌, k))
      (Prod.mkHom (𝟙 ⦋1⦌) (GammaSpace.directionSelf i k)) j =
    (eqToHom (cons_directionFunctor_obj i k ⦋1⦌ (k i)) : _ ⟶ _) j ≫
      GammaSpace.directionSelf i.succ ((cons n).obj (⦋1⦌, k)) j
  rw [Functor.eqToHom_proj]
  cases j using Fin.cases with
  | zero =>
    change 𝟙 (⦋1⦌ : SimplexCategory) = _ ≫ dite ((0 : Fin (n + 1)) = i.succ) _ _
    refine Eq.trans ?_ (congrArg (fun f ↦ eqToHom (funext_iff.1
      (cons_directionFunctor_obj i k ⦋1⦌ (k i)) 0) ≫ f) (dif_neg (Fin.succ_ne_zero i).symm)).symm
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm
  | succ j =>
    change dite (j = i) _ _ = _ ≫ dite (j.succ = i.succ) _ _
    by_cases h : j = i
    · subst h
      refine Eq.trans ?_ (congrArg (fun f ↦ eqToHom (funext_iff.1
        (cons_directionFunctor_obj j k ⦋1⦌ (k j)) j.succ) ≫ f) (dif_pos rfl)).symm
      exact (dif_pos rfl).trans (eqToHom_trans _ _).symm
    · refine Eq.trans ?_ (congrArg (fun f ↦ eqToHom (funext_iff.1
        (cons_directionFunctor_obj i k ⦋1⦌ (k i)) j.succ) ≫ f)
          (dif_neg (show ¬ j.succ = i.succ by simpa using h))).symm
      exact (dif_neg h).trans (eqToHom_trans _ _).symm

end

end BraidedDualizability.BrTensModel
