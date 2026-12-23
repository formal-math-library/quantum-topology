import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringEndsLift
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringLevelZero
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringPoints

/-!
# Tuples of strings in a fibrant replacement

In a fibrant diagram receiving a levelwise weak equivalence from the spaces of strings the
restrictions to the points give, from strings on `m` points, a map to the iterated fibre product
over no point of those on one point; it is an injective fibration, surjective on objects and
trivial on edges relative to their ends.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- A product over pairs of an index of two and another is the binary product of the products over
the other. -/
theorem isIso_piTensor {I : Type} (K : I → SSet.{w}) :
    IsIso (Pi.lift fun q : Fin 2 × I ↦
      (if q.1 = 0 then fst (∏ᶜ K) (∏ᶜ K) else snd (∏ᶜ K) (∏ᶜ K)) ≫ Pi.π K q.2) := by
  refine ⟨lift (Pi.lift fun i ↦ Pi.π (fun q : Fin 2 × I ↦ K q.2) (0, i))
    (Pi.lift fun i ↦ Pi.π (fun q : Fin 2 × I ↦ K q.2) (1, i)), ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i ↦ ?_)
      (Pi.hom_ext _ _ fun i ↦ ?_) <;> simp
  · refine Pi.hom_ext _ _ fun q ↦ ?_
    obtain ⟨j, i⟩ := q
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp
    · simp

namespace TensorMoritaDiagram

open MultiSimplicialSpace

/-- The unique map to no point. -/
def forgetAll (m : ℕ) : SegalGamma.mk m ⟶ SegalGamma.mk 0 :=
  { toFun := fun _ ↦ none }

/-- Forgetting the last point. -/
def forgetLast (m : ℕ) : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk m :=
  { toFun := fun i ↦ if h : (i : ℕ) < m then some ⟨i, h⟩ else none }

/-- There is one map to no point. -/
theorem eq_forgetAll {m : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk 0) : g = forgetAll m :=
  SegalGamma.Hom.ext (funext fun i ↦ by
    cases h : g.toFun i with
    | none => rfl
    | some j => exact j.elim0)

theorem forgetLast_proj {m : ℕ} (i : Fin m) :
    forgetLast m ≫ SegalGamma.proj m i = SegalGamma.proj (m + 1) i.castSucc := by
  refine SegalGamma.Hom.ext (funext fun l ↦ ?_)
  show (dite _ _ _ : Option (Fin m)).bind (fun j ↦ if j = i then some 0 else none) = _
  have : (i : ℕ) < m := i.isLt
  by_cases h : (l : ℕ) < m
  · simp [dif_pos h, SegalGamma.proj, Fin.ext_iff]
  · have : (l : ℕ) ≠ (i : ℕ) := by omega
    simp [dif_neg h, SegalGamma.proj, Fin.ext_iff, this]

instance epi_forgetLast (m : ℕ) : Epi (forgetLast m) where
  left_cancellation g g' h := SegalGamma.Hom.ext (funext fun i ↦ by
    have := congrFun (congrArg SegalGamma.Hom.toFun h) i.castSucc
    have hi : (i : ℕ) < m := i.isLt
    simpa [CategoryStruct.comp, forgetLast, hi] using this)

instance epi_proj (m : ℕ) (i : Fin m) : Epi (SegalGamma.proj m i) where
  left_cancellation g g' h := SegalGamma.Hom.ext (funext fun j ↦ by
    have := congrFun (congrArg SegalGamma.Hom.toFun h) i
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    simpa [CategoryStruct.comp, SegalGamma.proj] using this)

instance epi_forgetAll_one : Epi (forgetAll 1) where
  left_cancellation _ _ _ := SegalGamma.Hom.ext (funext fun i ↦ i.elim0)

/-- A map of indices from one of points alone. -/
abbrev pointsIndex {m m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m') (a : ℕ)
    (c : SimplexCategory) : cellIndex m a c ⟶ cellIndex m' a c :=
  indexMap g (𝟙 (⦋a⦌ : SimplexCategory)) c

variable (a : ℕ) (c : SimplexCategory)

theorem pointsIndex_comp {m m' m'' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (g' : SegalGamma.mk m' ⟶ SegalGamma.mk m'') :
    pointsIndex g a c ≫ pointsIndex g' a c = pointsIndex (g ≫ g') a c := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun l ↦ ?_))
  fin_cases l <;> exact Category.id_comp (obj := SimplexCategory) _

theorem pointsIndex_forgetAll {m m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m') :
    pointsIndex g a c ≫ pointsIndex (forgetAll m') a c = pointsIndex (forgetAll m) a c := by
  rw [pointsIndex_comp, eq_forgetAll (g ≫ forgetAll m')]

/-- The points and the last one cut out the index of all points. -/
theorem cutsOut_points (m : ℕ) :
    GammaSpace.CutsOut 1 (pointsIndex (forgetLast m) a c)
      (pointsIndex (SegalGamma.proj (m + 1) (Fin.last m)) a c) (pointsIndex (forgetAll m) a c)
      (pointsIndex (forgetAll 1) a c) := by
  refine ⟨injective_restrictIndex_indexMap c _ _, injective_restrictIndex_indexMap c _ _, ?_⟩
  rintro x ⟨e₁, u₁⟩ ⟨e₂, u₂⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have n₁ : e₁ = forgetAll m ≫ (⟨fun i ↦ i.elim0⟩ : SegalGamma.mk 0 ⟶ x.1) :=
    SegalGamma.Hom.ext (funext fun i ↦ by
      have := congrFun (congrArg SegalGamma.Hom.toFun h₁) i.castSucc
      have hi : (i : ℕ) < m := i.isLt
      have hne : (i.castSucc : Fin (m + 1)) ≠ Fin.last m := Fin.castSucc_ne_last i
      simpa [CategoryStruct.comp, forgetLast, forgetAll, SegalGamma.proj, hi, hne] using this)
  have n₂ : e₂ = forgetAll 1 ≫ (⟨fun i ↦ i.elim0⟩ : SegalGamma.mk 0 ⟶ x.1) :=
    SegalGamma.Hom.ext (funext fun i ↦ by
      have := congrFun (congrArg SegalGamma.Hom.toFun h₁) (Fin.last m)
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      simpa [CategoryStruct.comp, forgetLast, forgetAll, SegalGamma.proj] using this.symm)
  refine ⟨(⟨fun i ↦ i.elim0⟩, u₁), Prod.ext n₁.symm ?_, Prod.ext n₂.symm ?_⟩
  · funext l
    obtain ⟨l, hl⟩ := l
    fin_cases l
    · exact Category.comp_id (obj := SimplexCategory) _
    · exact absurd rfl hl
    · exact Category.comp_id (obj := SimplexCategory) _
  · funext l
    have := congrFun h₂ l
    obtain ⟨l, hl⟩ := l
    fin_cases l
    · exact this.trans (Category.comp_id (obj := SimplexCategory) _)
    · exact absurd rfl hl
    · exact this.trans (Category.comp_id (obj := SimplexCategory) _)

variable {X : GammaSpace.{w} 3}

/-- The space of strings of length `b` in a diagram. -/
abbrev cellSpace (X : GammaSpace.{w} 3) (m a : ℕ) (c : SimplexCategory) (b : ℕ) : SSet.{w} :=
  ((X.directionFamily 1).obj (cellIndex m a c)).obj (op ⦋b⦌)

/-- The iterated fibre product over no point of the strings on one point, with its map to those
on no point. -/
noncomputable def tupleTower (X : GammaSpace.{w} 3) :
    ℕ → Σ T : SimplicialSpace, T ⟶ (X.directionFamily 1).obj (cellIndex 0 a c)
  | 0 => ⟨_, 𝟙 _⟩
  | m + 1 => ⟨pullback ((X.directionFamily 1).map (pointsIndex (forgetAll 1) a c))
      (tupleTower X m).2, pullback.snd _ _ ≫ (tupleTower X m).2⟩

/-- The comparison of strings on `m` points with the iterated fibre product, over those on no
point. -/
noncomputable def tupleMap (X : GammaSpace.{w} 3) : ∀ m,
    {G : (X.directionFamily 1).obj (cellIndex m a c) ⟶ (tupleTower a c X m).1 //
      G ≫ (tupleTower a c X m).2 = (X.directionFamily 1).map (pointsIndex (forgetAll m) a c)}
  | 0 => ⟨(X.directionFamily 1).map (pointsIndex (forgetAll 0) a c), Category.comp_id _⟩
  | m + 1 => ⟨pullback.lift
      ((X.directionFamily 1).map (pointsIndex (SegalGamma.proj (m + 1) (Fin.last m)) a c))
      ((X.directionFamily 1).map (pointsIndex (forgetLast m) a c) ≫ (tupleMap X m).1)
      (by rw [Category.assoc, (tupleMap X m).2, ← Functor.map_comp, ← Functor.map_comp,
        pointsIndex_forgetAll, pointsIndex_forgetAll]), by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [Category.assoc, (tupleMap X m).2, ← Functor.map_comp, pointsIndex_forgetAll]⟩

/-- The point of an iterated fibre product at an index. -/
noncomputable def tupleProj (X : GammaSpace.{w} 3) : ∀ m,
    Fin m → ((tupleTower a c X m).1 ⟶ (X.directionFamily 1).obj (cellIndex 1 a c))
  | 0 => fun i ↦ i.elim0
  | m + 1 => Fin.lastCases (pullback.fst _ _) fun i ↦ pullback.snd _ _ ≫ tupleProj X m i

theorem tupleProj_last (X : GammaSpace.{w} 3) (m : ℕ) :
    tupleProj a c X (m + 1) (Fin.last m) = pullback.fst _ _ := by
  rw [tupleProj]
  exact Fin.lastCases_last

theorem tupleProj_castSucc (X : GammaSpace.{w} 3) (m : ℕ) (i : Fin m) :
    tupleProj a c X (m + 1) i.castSucc = pullback.snd _ _ ≫ tupleProj a c X m i := by
  rw [tupleProj]
  exact Fin.lastCases_castSucc (n := m) i

theorem tupleMap_proj (m : ℕ) (i : Fin m) :
    (tupleMap a c X m).1 ≫ tupleProj a c X m i =
      (X.directionFamily 1).map (pointsIndex (SegalGamma.proj m i) a c) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.lastCases with
    | last => exact (congrArg (_ ≫ ·) (tupleProj_last a c X m)).trans (pullback.lift_fst _ _ _)
    | cast i =>
      refine (congrArg (_ ≫ ·) (tupleProj_castSucc a c X m i)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans ?_)
      rw [Category.assoc, ih, ← Functor.map_comp, pointsIndex_comp, forgetLast_proj]

variable (hX : IsInjectivelyFibrant X)

include hX

/-- The map to strings on no point is an injective fibration. -/
theorem isInjectiveFibration_tupleTower (m : ℕ) :
    IsInjectiveFibration (tupleTower a c X m).2 := by
  induction m with
  | zero => exact fun _ _ _ _ _ ↦ inferInstanceAs (HasLiftingProperty _ (𝟙 _))
  | succ m ih =>
    exact (IsInjectiveFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (GammaSpace.isInjectiveFibration_map hX _
        (injective_restrictIndex_indexMap c (forgetAll 1) (𝟙 _)))).comp ih

/-- The iterated fibre product is discretely fibrant. -/
theorem isDiscretelyFibrant_tupleTower (m : ℕ) : (tupleTower a c X m).1.IsDiscretelyFibrant :=
  (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_tupleTower a c hX m)).isDiscretelyFibrant
      (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _)

/-- The levels of the iterated fibre product are Kan complexes. -/
theorem kanComplex_tupleTower (m : ℕ) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((tupleTower a c X m).1.obj b) := by
  have := (isDiscretelyFibrant_tupleTower a c hX m).kanComplex_mapSpace
    (SSet.stdSimplex.{w}.obj b.unop)
  exact isFibrant_of_fibration (SimplicialSpace.evalStd b.unop _).inv

/-- The comparison is an injective fibration. -/
theorem isInjectiveFibration_tupleMap (m : ℕ) : IsInjectiveFibration (tupleMap a c X m).1 := by
  induction m with
  | zero =>
    have : IsIso (pointsIndex (forgetAll 0) a c) := by
      rw [show pointsIndex (forgetAll 0) a c = 𝟙 _ from
        Prod.ext (SegalGamma.Hom.ext (funext fun i ↦ i.elim0))
          (Quiver.Hom.unop_inj (funext fun l ↦ by fin_cases l <;> rfl))]
      infer_instance
    exact fun _ _ _ _ _ ↦
      inferInstanceAs (HasLiftingProperty _
        ((X.directionFamily 1).map (pointsIndex (forgetAll 0) a c)))
  | succ m ih =>
    let F := GammaSpace.restrictionComparison 1 X
      (p₁ := pointsIndex (forgetLast m) a c)
      (p₂ := pointsIndex (SegalGamma.proj (m + 1) (Fin.last m)) a c)
      (q₁ := pointsIndex (forgetAll m) a c) (q₂ := pointsIndex (forgetAll 1) a c)
      (by rw [pointsIndex_forgetAll, pointsIndex_forgetAll])
    have hF : IsInjectiveFibration F :=
      GammaSpace.isInjectiveFibration_restriction hX _ (cutsOut_points a c m)
    let r := (X.directionFamily 1).map (pointsIndex (forgetAll m) a c)
    let q := (X.directionFamily 1).map (pointsIndex (forgetAll 1) a c)
    let B : pullback r q ⟶ pullback q (tupleTower a c X m).2 :=
      pullback.lift (pullback.snd r q) (pullback.fst r q ≫ (tupleMap a c X m).1)
        (by rw [Category.assoc, (tupleMap a c X m).2, pullback.condition])
    have sq : IsPullback (pullback.fst r q) B (tupleMap a c X m).1
        (pullback.snd q (tupleTower a c X m).2) := by
      refine IsPullback.of_bot (h₂₁ := pullback.snd q (tupleTower a c X m).2) ?_ ?_
        (IsPullback.of_hasPullback q (tupleTower a c X m).2).flip
      · rw [show B ≫ pullback.fst q _ = pullback.snd r q from pullback.lift_fst _ _ _,
          (tupleMap a c X m).2]
        exact IsPullback.of_hasPullback r q
      · exact (pullback.lift_snd _ _ _).symm
    have e : F ≫ B = (tupleMap a c X (m + 1)).1 := by
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm))
    exact e ▸ hF.comp (IsInjectiveFibration.of_isPullback sq ih)

omit hX

/-- The points of an iterated fibre product at one length of strings, as a point of the power. -/
noncomputable def tuplePower (X : GammaSpace.{w} 3) (m b : ℕ) :
    (tupleTower a c X m).1.obj (op ⦋b⦌) ⟶
      ∏ᶜ fun _ : Fin m ↦ ((X.directionFamily 1).obj (cellIndex 1 a c)).obj (op ⦋b⦌) :=
  Pi.lift fun i ↦ (tupleProj a c X m i).app (op ⦋b⦌)

variable {P : TensorMoritaDiagram.{w}} {η : P.stringSpace ⟶ X} (hs : P.IsSegalDiagram)
  (h : P.IsStringDiagram) (hη : IsLevelwiseWeakEquivalence η)

include hX hs h hη

/-- The iterated fibre product is levelwise the power. -/
theorem isWeakEquivalence_tuplePower (m b : ℕ) :
    IsWeakEquivalence (tuplePower a c X m b) := by
  have h₀ : IsWeakEquivalence (terminal.from
      (((X.directionFamily 1).obj (cellIndex 0 a c)).obj (op ⦋b⦌))) :=
    isWeakEquivalence_terminal_levelZero hs h hX hη
      ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋b⦌)
  induction m with
  | zero =>
    let K := fun _ : Fin 0 ↦ ((X.directionFamily 1).obj (cellIndex 1 a c)).obj (op ⦋b⦌)
    have : IsIso (terminal.from (∏ᶜ K)) :=
      ⟨Pi.lift fun i : Fin 0 ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0, terminal.hom_ext _ _⟩
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (terminal.from (∏ᶜ K)))).1 ?_
    rw [Subsingleton.elim (tuplePower a c X 0 b ≫ terminal.from (∏ᶜ K)) (terminal.from _)]
    exact h₀
  | succ m ih =>
    let K := fun _ : Fin (m + 1) ↦ ((X.directionFamily 1).obj (cellIndex 1 a c)).obj (op ⦋b⦌)
    let q := (X.directionFamily 1).map (pointsIndex (forgetAll 1) a c)
    let t := (tupleTower a c X m).2
    have := kanComplex_cell hX 0 a c b
    have := kanComplex_cell hX 1 a c b
    have := kanComplex_tupleTower a c hX m (op ⦋b⦌)
    have : Fibration (q.app (op ⦋b⦌)) := (GammaSpace.isInjectiveFibration_map hX _
      (injective_restrictIndex_indexMap c (forgetAll 1) (𝟙 _))).fibration_app _
    let i := ((IsPullback.of_hasPullback q t).map ((evaluation _ _).obj (op ⦋b⦌))).isoPullback
    have h₁ := (IsWeakEquivalence.of_isIso i.hom).comp
      ((isWeakEquivalence_pullback_toProd (q.app (op ⦋b⦌)) (t.app (op ⦋b⦌)) h₀).comp
        ((IsWeakEquivalence.of_isIso (𝟙 _)).tensorHom ih))
    have := isIso_piSucc K
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
      (lift (Pi.π K (Fin.last m)) (Pi.lift fun i : Fin m ↦ Pi.π K i.castSucc)))).1
        ((congrArg IsWeakEquivalence ?_).mp h₁)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (Pi.hom_ext _ _ fun j ↦ ?_)
    · simp [tuplePower, K]
      exact (IsPullback.isoPullback_hom_fst _).trans
        (congrArg (NatTrans.app · (op ⦋b⦌)) (tupleProj_last a c X m)).symm
    · simp [tuplePower, K]
      refine Eq.trans ?_
        (congrArg (· ≫ Pi.π (fun _ : Fin m ↦ _) j) (CartesianMonoidalCategory.lift_snd _ _)).symm
      refine Eq.trans ?_
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π
          (f := fun _ : Fin m ↦ ((X.directionFamily 1).obj (cellIndex 1 a c)).obj (op ⦋b⦌))
          (fun i ↦ Pi.π K i.castSucc) j)).trans
          (Pi.lift_π (f := K) (fun i ↦ (tupleProj a c X (m + 1) i).app (op ⦋b⦌)) _))).symm
      refine Eq.trans ?_ (congrArg (NatTrans.app · (op ⦋b⦌)) (tupleProj_castSucc a c X m j)).symm
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (tupleProj a c X m j).app (op ⦋b⦌))
        (IsPullback.isoPullback_hom_snd ((IsPullback.of_hasPullback q t).map
          ((evaluation _ _).obj (op ⦋b⦌)))))

omit hs h hη hX

/-- The comparison followed by the points is restriction to each point. -/
theorem tupleMap_tuplePower (m b : ℕ) :
    (tupleMap a c X m).1.app (op ⦋b⦌) ≫ tuplePower a c X m b = Pi.lift fun i ↦
      ((X.directionFamily 1).map (pointsIndex (SegalGamma.proj m i) a c)).app (op ⦋b⦌) :=
  Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, tuplePower, Pi.lift_π, Pi.lift_π, ← NatTrans.comp_app, tupleMap_proj]

include hX hs h hη

/-- The comparison is surjective on objects. -/
theorem surjective_tupleMap (m : ℕ) :
    Function.Surjective (((tupleMap a c X m).1.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have := kanComplex_tupleTower a c hX m (op ⦋0⦌)
  have := (isInjectiveFibration_tupleMap a c hX m).fibration_app (op ⦋0⦌)
  refine surjective_app_of_surjective_mapπ₀ ((tupleMap a c X m).1.app (op ⦋0⦌)) fun y ↦ ?_
  have := kanComplex_pi (K := fun _ : Fin m ↦
    ((X.directionFamily 1).obj (cellIndex 1 a c)).obj (op ⦋0⦌)) fun _ ↦ kanComplex_cell hX 1 a c 0
  let ηs := Limits.Pi.map fun _ : Fin m ↦ P.columnUnit c η 1 a 0
  have hηs : IsWeakEquivalence ηs := isWeakEquivalence_piMap _ fun _ ↦ hη _
  obtain ⟨z, hz⟩ := hηs.bijective_mapπ₀.2 (SSet.mapπ₀ (tuplePower a c X m 0) y)
  obtain ⟨t, rfl⟩ := hs.surjective_mapπ₀_pointMap (c := op c) h m a z
  refine ⟨SSet.mapπ₀ (P.columnUnit c η m a 0) t,
    (isWeakEquivalence_tuplePower a c hX hs h hη m 0).bijective_mapπ₀.1 ?_⟩
  rw [← hz]
  induction t with
  | mk t =>
    simp only [SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    have e : (Pi.lift fun i ↦ P.pointMap (op c) i a 0) ≫ ηs = P.columnUnit c η m a 0 ≫
        (tupleMap a c X m).1.app (op ⦋0⦌) ≫ tuplePower a c X m 0 := by
      rw [tupleMap_tuplePower a c]
      refine Pi.hom_ext _ _ fun i ↦ ?_
      simp only [Category.assoc, ηs, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc]
      exact P.columnUnit_natural c η (SegalGamma.proj m i) (𝟙 _) 0
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) t).symm

/-- The comparison is trivial on edges relative to their ends. -/
theorem rlp_relativeRestriction_tupleMap (m : ℕ) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp
      (SimplicialSpace.relativeRestriction (tupleMap a c X m).1
        (∂Δ[1] : SSet.Subcomplex Δ[1]).ι) := by
  have := kanComplex_cell hX 1 a c 0
  have := kanComplex_cell hX 1 a c 1
  have := kanComplex_cell hX m a c 0
  have := kanComplex_cell hX m a c 1
  have := kanComplex_tupleTower a c hX m (op ⦋0⦌)
  have := kanComplex_tupleTower a c hX m (op ⦋1⦌)
  have := kanComplex_coreNerve (P.cat m a 1, op c)
  have := kanComplex_pi (K := fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat m a 0, op c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_pi (K := fun _ : Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 1, op c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_pi (K := fun _ : Fin 2 × Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 0, op c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_pi (K := fun _ : Fin m ↦ cellSpace X 1 a c 1)
    fun _ ↦ kanComplex_cell hX 1 a c 1
  have := kanComplex_pi (K := fun _ : Fin 2 × Fin m ↦ cellSpace X 1 a c 0)
    fun _ ↦ kanComplex_cell hX 1 a c 0
  have := kanComplex_tensor (X := cellSpace X m a c 0)
    (Y := cellSpace X m a c 0)
  have := kanComplex_tensor (X := (tupleTower a c X m).1.obj (op ⦋0⦌))
    (Y := (tupleTower a c X m).1.obj (op ⦋0⦌))
  refine SimplicialSpace.rlp_relativeRestriction_of_isHomotopyPullback
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (isInjectiveFibration_tupleMap a c hX m))
    (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _) (isDiscretelyFibrant_tupleTower a c hX m)
    (w := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) ?_
  -- the pairs of points of the ends
  let pts : Fin m → (cellSpace X m a c 0 ⟶ cellSpace X 1 a c 0) := fun i ↦
    ((X.directionFamily 1).map (pointsIndex (SegalGamma.proj m i) a c)).app (op ⦋0⦌)
  let ends : Fin 2 → ((∏ᶜ fun _ : Fin m ↦ cellSpace X 1 a c 1) ⟶
      ∏ᶜ fun _ : Fin m ↦ cellSpace X 1 a c 0) := fun j ↦
    Limits.Pi.map fun _ ↦ ((X.directionFamily 1).obj (cellIndex 1 a c)).map (SimplexCategory.δ j).op
  let ψ : (∏ᶜ fun _ : Fin m ↦ cellSpace X 1 a c 0) ⊗ (∏ᶜ fun _ : Fin m ↦ cellSpace X 1 a c 0) ⟶
      ∏ᶜ fun _ : Fin 2 × Fin m ↦ cellSpace X 1 a c 0 :=
    Pi.lift fun q ↦ (if q.1 = 0 then fst _ _ else snd _ _) ≫
      Pi.π (fun _ : Fin m ↦ cellSpace X 1 a c 0) q.2
  have hψ : IsIso ψ := isIso_piTensor _
  let f' : cellSpace X m a c 0 ⊗ cellSpace X m a c 0 ⟶
      ∏ᶜ fun _ : Fin 2 × Fin m ↦ cellSpace X 1 a c 0 :=
    Pi.lift fun q ↦ (if q.1 = 0 then fst _ _ else snd _ _) ≫ pts q.2
  let g' : (∏ᶜ fun _ : Fin m ↦ cellSpace X 1 a c 1) ⟶
      ∏ᶜ fun _ : Fin 2 × Fin m ↦ cellSpace X 1 a c 0 :=
    Pi.lift fun q ↦ ends q.1 ≫ Pi.π (fun _ : Fin m ↦ cellSpace X 1 a c 0) q.2
  let p' : cellSpace X m a c 1 ⟶ ∏ᶜ fun _ : Fin m ↦ cellSpace X 1 a c 1 := Pi.lift fun i ↦
    ((X.directionFamily 1).map (pointsIndex (SegalGamma.proj m i) a c)).app (op ⦋1⦌)
  have w' : SimplicialSpace.edgeEnds ((X.directionFamily 1).obj (cellIndex m a c)) ≫ f' =
      p' ≫ g' := Pi.hom_ext _ _ fun ⟨j, i⟩ ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals
      simp [f', g', p', ends, pts, SimplicialSpace.edgeEnds]
  have hM : IsHomotopyPullback (f := f') (g := g')
      (SimplicialSpace.edgeEnds ((X.directionFamily 1).obj (cellIndex m a c))) p' w' := by
    let pairC := lift (Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat m a 0, op c)) 0)
      (Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat m a 0, op c)) 1)
    have := isIso_piPair (coreNerve.{w}.obj (P.cat m a 0, op c))
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (d := P.columnUnit c η m a 1)
      (a := pairC ≫ (P.columnUnit c η m a 0 ⊗ₘ P.columnUnit c η m a 0))
      (b := Limits.Pi.map fun _ ↦ P.columnUnit c η 1 a 1)
      (c := Limits.Pi.map fun _ ↦ P.columnUnit c η 1 a 0) ?_ ?_ ?_ ?_ (hη _)
      ((IsWeakEquivalence.of_isIso pairC).comp (IsWeakEquivalence.tensorHom (hη _) (hη _)))
      (isWeakEquivalence_piMap _ fun _ ↦ hη _) (isWeakEquivalence_piMap _ fun _ ↦ hη _)).1
      (hs.isHomotopyPullback_tuple (c := op c) h m a)
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simpa [pairC, SimplicialSpace.edgeEnds] using P.columnUnit_endMap c η _
    · refine Pi.hom_ext _ _ fun i ↦ ?_
      simp [p']
      exact P.columnUnit_natural c η (SegalGamma.proj m i) (𝟙 (⦋a⦌ : SimplexCategory)) 1
    · refine Pi.hom_ext _ _ fun ⟨j, i⟩ ↦ ?_
      have e := congrArg (Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat m a 0, op c)) j ≫ ·)
        (P.columnUnit_natural c η (SegalGamma.proj m i) (𝟙 _) 0)
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals
        simp [f', pts, pairC]
        exact e
    · refine Pi.hom_ext _ _ fun ⟨j, i⟩ ↦ ?_
      have e := congrArg (Pi.π (fun _ : Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 1, op c)) i ≫ ·)
        (P.columnUnit_endMap c η (m := 1) (a := a) j)
      simpa [g', ends] using e
  have hp := fun b ↦ isWeakEquivalence_tuplePower a c hX hs h hη m b
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (d := 𝟙 _) (a := 𝟙 _)
    (b := tuplePower a c X m 1) (c := (tuplePower a c X m 0 ⊗ₘ tuplePower a c X m 0) ≫ ψ)
    (by simp) (by simpa [p'] using tupleMap_tuplePower a c m 1) ?_ ?_
    (IsWeakEquivalence.of_isIso _) (IsWeakEquivalence.of_isIso _) (hp 1)
    (((hp 0).tensorHom (hp 0)).comp (IsWeakEquivalence.of_isIso ψ))).2 hM
  · refine Pi.hom_ext _ _ fun ⟨j, i⟩ ↦ ?_
    have e := congrArg (· ≫ Pi.π
        (fun _ : Fin m ↦ cellSpace X 1 a c 0) i)
      (tupleMap_tuplePower a c m 0)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simpa [f', pts, ψ] using congrArg (_ ≫ ·) e
  · refine Pi.hom_ext _ _ fun ⟨j, i⟩ ↦ ?_
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp [g', ends, ψ, tuplePower, SimplicialSpace.edgeEnds]

omit hs in
/-- The iterated fibre product is a Segal space. -/
theorem isSegalSpace_tupleTower (m : ℕ) : (tupleTower a c X m).1.IsSegalSpace := by
  induction m with
  | zero => exact isSegalSpace_cell h hX hη 0 a c
  | succ m ih =>
    exact SimplicialSpace.IsSegalSpace.of_isPullback (IsPullback.of_hasPullback
      ((X.directionFamily 1).map (pointsIndex (forgetAll 1) a c)) (tupleTower a c X m).2)
      (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
        (GammaSpace.isInjectiveFibration_map hX _
          (injective_restrictIndex_indexMap c (forgetAll 1) (𝟙 _))))
      (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _)
      (isDiscretelyFibrant_tupleTower a c hX m)
      (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _)
      (isSegalSpace_cell h hX hη 1 a c) ih (isSegalSpace_cell h hX hη 0 a c)

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
