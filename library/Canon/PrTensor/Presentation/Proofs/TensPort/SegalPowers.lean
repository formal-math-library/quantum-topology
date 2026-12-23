import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Glue
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.ColumnTower

/-!
# Classification keeps the Segal maps

In an injectively fibrant diagram over finite pointed sets whose levels are Segal spaces along a
direction and whose Segal maps are weak equivalences, the level at `m + 1` points is glued from
those at `m` points and at one over that at none. So the classification along the direction is
glued alike and its Segal maps are weak equivalences.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe.GammaSpace

open Canon Canon.GammaSpace

open MultiSimplicialSpace TensorMoritaDiagram
open SimplicialSpace (levelVertices levelVerticesMap)

variable {n : ℕ} (i : Fin n) (A : GammaSpace.{w} n) (k : MultiSimplex n)

/-- The vertices along a direction at one index, as the level varies. -/
abbrev levelLines : SegalGamma ⥤ SimplicialSpace.{w} :=
  A.levels ⋙ (Functor.whiskeringLeft _ _ SSet.{w}).obj (directionFunctor i k).op

/-- The map of vertices along a direction of a map of finite pointed sets. -/
abbrev verticesMap {γ γ' : SegalGamma} (g : γ ⟶ γ') :
    (directionVertices i (A.levels.obj γ)).obj (op k) ⟶
      (directionVertices i (A.levels.obj γ')).obj (op k) :=
  levelVerticesMap ((levelLines i A k).map g)

/-- The classification at one index, as the level varies. -/
noncomputable abbrev levelClassifications : SegalGamma ⥤ SSet.{w} :=
  A.levels ⋙ classifyFunctor i ⋙ (evaluation _ _).obj (op k)

variable {i A k}

variable (k) in
/-- A map of finite pointed sets as a map of indices. -/
abbrev pointsMap {γ γ' : SegalGamma} (g : γ ⟶ γ') :
    ((γ, op k) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶ (γ', op k) :=
  (g, 𝟙 _)

/-- Restriction along a map of finite pointed sets is restriction of lines. -/
theorem directionFamily_map_points {γ γ' : SegalGamma} (g : γ ⟶ γ') :
    (A.directionFamily i).map (pointsMap k g) =
      (levelLines i A k).map g := by
  refine NatTrans.ext (funext fun b ↦ ?_)
  refine (directionFamily_map_app _ b).trans (congrArg A.map ?_)
  refine Prod.ext rfl ?_
  show (((directionFunctors i).map (𝟙 k)).app b.unop).op = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A map of finite pointed sets which is an epimorphism is injective on elements. -/
theorem injective_restrictIndex_points {γ γ' : SegalGamma} (g : γ ⟶ γ') [Epi g]
    (x : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    Function.Injective
      (restrictIndex (i := i) (x := x) (pointsMap k g)) := by
  rintro ⟨e, u⟩ ⟨e', u'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext ((cancel_epi g).1 h₁) (funext fun l ↦ (Category.comp_id (obj := SimplexCategory)
    (u l)).symm.trans ((congrFun h₂ l).trans (Category.comp_id (obj := SimplexCategory) (u' l))))

instance epi_forgetAll (m : ℕ) : Epi (forgetAll m) where
  left_cancellation _ _ _ := SegalGamma.Hom.ext (funext fun i ↦ i.elim0)

/-- The last point and the others cut out the index of all points. -/
theorem cutsOut_lastPoint (m : ℕ) :
    CutsOut i (pointsMap k (SegalGamma.proj (m + 1) (Fin.last m))) (pointsMap k (forgetLast m))
      (pointsMap k (forgetAll 1)) (pointsMap k (forgetAll m)) := by
  refine ⟨injective_restrictIndex_points _, injective_restrictIndex_points _, ?_⟩
  rintro x ⟨e₁, u₁⟩ ⟨e₂, u₂⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  refine ⟨(⟨fun i ↦ i.elim0⟩, u₁), Prod.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)).symm ?_,
    Prod.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)).symm ?_⟩
  · have := congrFun (congrArg SegalGamma.Hom.toFun h₁) (Fin.last m)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simpa [CategoryStruct.comp, forgetLast, forgetAll, SegalGamma.proj] using this
  · exact funext fun l ↦ Category.comp_id (obj := SimplexCategory) (u₁ l)
  · have := congrFun (congrArg SegalGamma.Hom.toFun h₁) i.castSucc
    have hi : (i : ℕ) < m := i.isLt
    have hne : (i.castSucc : Fin (m + 1)) ≠ Fin.last m := Fin.castSucc_ne_last i
    simpa [CategoryStruct.comp, forgetLast, forgetAll, SegalGamma.proj, hi, hne] using this.symm
  · exact funext fun l ↦ (congrFun h₂ l).trans (Category.comp_id (obj := SimplexCategory) (u₂ l))

/-- The last point and the others restrict to no point alike. -/
theorem proj_forgetAll (m : ℕ) :
    SegalGamma.proj (m + 1) (Fin.last m) ≫ forgetAll 1 = forgetLast m ≫ forgetAll m :=
  (eq_forgetAll _).trans (eq_forgetAll _).symm

variable (hA : IsInjectivelyFibrant A) (hS : ∀ m, IsSegalAlong i (A.level m))
  (hseg : ∀ m j, IsWeakEquivalence (A.segalMap m j))

include hseg

/-- The level at no point is contractible. -/
theorem isWeakEquivalence_terminal_zero (j : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (terminal.from ((A.level 0).obj j)) := by
  have : IsIso (terminal.from (∏ᶜ fun _ : Fin 0 ↦ (A.level 1).obj j)) :=
    ⟨Pi.lift fun i : Fin 0 ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0, terminal.hom_ext _ _⟩
  rw [Subsingleton.elim (terminal.from ((A.level 0).obj j))
    (A.segalMap 0 j ≫ terminal.from _)]
  exact (hseg 0 j).comp (.of_isIso _)

include hA hS

/-- Gluing the last point to the others is a trivial fibration on vertices. -/
theorem rlp_verticesMap_lastPoint (m : ℕ) (k : MultiSimplex n) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp
      (pullback.lift (verticesMap i A k (SegalGamma.proj (m + 1) (Fin.last m)))
        (verticesMap i A k (forgetLast m))
        (SimplicialSpace.levelVerticesMap_comm
          (F := (levelLines i A k).map _) (G := (levelLines i A k).map (forgetAll 1))
          (F' := (levelLines i A k).map _) (G' := (levelLines i A k).map (forgetAll m))
          (by rw [← Functor.map_comp, ← Functor.map_comp, proj_forgetAll]))) := by
  let D := levelLines i A k
  let γ := SegalGamma.mk
  let W := fun m ↦ D.obj (γ m)
  have hd : ∀ m, SimplicialSpace.IsDiscretelyFibrant (W m) := fun m ↦
    isDiscretelyFibrant_direction (hA.gammaLevel _) i k
  have hs : ∀ m, (W m).IsSegalSpace := fun m ↦ (hS m).isSegalSpace k
  have hq : ∀ m, IsInjectiveFibration (D.map (forgetAll m)) := fun m ↦ by
    rw [← directionFamily_map_points]
    exact isInjectiveFibration_map hA _ (injective_restrictIndex_points _)
  let F : W (m + 1) ⟶ pullback (D.map (forgetAll 1)) (D.map (forgetAll m)) :=
    pullback.lift (D.map (SegalGamma.proj (m + 1) (Fin.last m))) (D.map (forgetLast m))
      (by rw [← Functor.map_comp, ← Functor.map_comp, proj_forgetAll])
  have hF : IsInjectiveFibration F := by
    have sq : pointsMap k (SegalGamma.proj (m + 1) (Fin.last m)) ≫ pointsMap k (forgetAll 1) =
        pointsMap k (forgetLast m) ≫ pointsMap k (forgetAll m) := Prod.ext (proj_forgetAll m) rfl
    have key : ∀ (a : W (m + 1) ⟶ W 1) (b : W (m + 1) ⟶ W m) (c : W 1 ⟶ W 0) (d : W m ⟶ W 0)
        (w : a ≫ c = b ≫ d),
        a = (A.directionFamily i).map (pointsMap k (SegalGamma.proj (m + 1) (Fin.last m))) →
        b = (A.directionFamily i).map (pointsMap k (forgetLast m)) →
        c = (A.directionFamily i).map (pointsMap k (forgetAll 1)) →
        d = (A.directionFamily i).map (pointsMap k (forgetAll m)) →
        IsInjectiveFibration (pullback.lift a b w) := by
      rintro a b c d w rfl rfl rfl rfl
      exact isInjectiveFibration_restriction hA sq (cutsOut_lastPoint (i := i) (k := k) m)
    exact key _ _ _ _ _ (directionFamily_map_points _).symm (directionFamily_map_points _).symm
      (directionFamily_map_points _).symm (directionFamily_map_points _).symm
  have hq' := (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration (hq 1))
  let E := (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{w} (Type w)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌))
  refine (rlp_map_lift_iff E _ rfl rfl rfl rfl _).1
    (SimplicialSpace.rlp_levelVerticesMap_of_levelwise
      (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration hF) (hd _)
      ((hq'.of_isPullback (IsPullback.of_hasPullback _ _)).isDiscretelyFibrant (hd m)) (hs _)
      (SimplicialSpace.IsSegalSpace.of_isPullback (IsPullback.of_hasPullback _ _) hq' (hd _) (hd _)
        (hd _) (hs _) (hs _) (hs _)) fun b ↦ ?_)
  -- levelwise both sides are the power
  let j := op ((directionFunctor i k).obj b.unop)
  let K := (W 1).obj b
  have : ∀ m, SSet.KanComplex (((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj b).obj
      (D.obj (SegalGamma.mk m))) := fun m ↦ (hs m).isKan b
  have : Fibration (((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj b).map (D.map (forgetAll 1))) :=
    (hq 1).fibration_app b
  have pb := (IsPullback.of_hasPullback (D.map (forgetAll 1)) (D.map (forgetAll m))).map
    ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj b)
  let ψ : Fin m → ((W m).obj b ⟶ K) := fun r ↦ (D.map (SegalGamma.proj m r)).app b
  let φ : Fin (m + 1) → ((pullback (D.map (forgetAll 1)) (D.map (forgetAll m))).obj b ⟶ K) :=
    Fin.lastCases ((pullback.fst _ _ : _ ⟶ W 1).app b)
      fun r ↦ (pullback.snd _ _ : _ ⟶ W m).app b ≫ ψ r
  have hφ : IsWeakEquivalence (Pi.lift φ) :=
    isWeakEquivalence_piLift_succ pb (isWeakEquivalence_terminal_zero hseg j) φ ψ (hseg m j)
      Fin.lastCases_last fun r ↦ Fin.lastCases_castSucc r
  refine (IsWeakEquivalence.comp_iff_left hφ).1
    ((congrArg IsWeakEquivalence ?_).mp (hseg (m + 1) j))
  refine Pi.hom_ext _ _ fun r ↦ (Pi.lift_π _ _).trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (F.app b ≫ ·) (Pi.lift_π φ r)).trans ?_)
  induction r using Fin.lastCases with
  | last =>
    simp only [φ, Fin.lastCases_last]
    exact NatTrans.congr_app (pullback.lift_fst _ _ _) b
  | cast r =>
    simp only [φ, Fin.lastCases_castSucc, ψ]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (NatTrans.congr_app (pullback.lift_snd _ _ _) b)).trans ?_)
    exact NatTrans.congr_app ((D.map_comp _ _).symm.trans (congrArg D.map (forgetLast_proj r))) b

/-- Forgetting points is a Kan fibration of cores of vertices. -/
theorem fibration_coreMap_forgetAll (m : ℕ) (k : MultiSimplex n) :
    Fibration (SSet.coreMap (verticesMap i A k (forgetAll m))) := by
  refine SimplicialSpace.fibration_coreMap_of_contractible (.of_isInjectiveFibration ?_)
    (isDiscretelyFibrant_direction (hA.gammaLevel _) i k)
    (isDiscretelyFibrant_direction (hA.gammaLevel _) i k) ((hS m).isSegalSpace k)
    ((hS 0).isSegalSpace k) fun b ↦ isWeakEquivalence_terminal_zero hseg _
  rw [← directionFamily_map_points]
  exact isInjectiveFibration_map hA _ (injective_restrictIndex_points _)

/-- Forgetting points is a Kan fibration of classifications. -/
theorem fibration_classification_forgetAll (m : ℕ) :
    Fibration ((levelClassifications i A k).map (forgetAll m)) := by
  let z := op (zeroAbove i k)
  have hd : ∀ m k, ((A.level m).direction i k).IsDiscretelyFibrant := fun m k ↦
    (hS m).isDiscretelyFibrant k
  have hq : SimplicialSpace.IsDiscreteFibration ((levelLines i A k).map (forgetAll m)) := by
    refine .of_isInjectiveFibration ?_
    rw [← directionFamily_map_points]
    exact isInjectiveFibration_map hA _ (injective_restrictIndex_points _)
  have : ∀ m, SSet.Quasicategory (levelVertices ((levelLines i A k).obj (SegalGamma.mk m))) :=
    fun m ↦ quasicategory_directionVertices (hS m) (op k)
  have : SSet.InnerFibration ((directionVerticesMap i (A.levels.map (forgetAll m))).app (op k)) :=
    hq.innerFibration_levelVerticesMap (hd m k) (hd 0 k) ((hS m).isSegalSpace k)
      ((hS 0).isSegalSpace k)
  have c := ((directionVerticesMap i (A.levels.map (forgetAll m))).naturality
    (toZeroAbove i k).op)
  have : ∀ γ, Mono ((directionVertices i (A.levels.obj γ)).map (toZeroAbove i k).op) := fun γ ↦
    mono_degeneracy (i := i) (X := A.levels.obj γ) (op k)
  have : ∀ m, SSet.Quasicategory
      ((directionVertices i (A.levels.obj (SegalGamma.mk m))).obj (op k)) :=
    fun m ↦ quasicategory_directionVertices (hS m) (op k)
  exact fibration_pinnedDiagramMap_app
    (hasEquivalenceHornFillers_directionVertices (X := A.levels.obj (SegalGamma.mk 0)) (hS 0)
      (op k))
    (F := (directionVerticesMap i (A.levels.map (forgetAll m))).app (op k))
    (hq.hasEquivalenceHornLifts_levelVerticesMap (hd m k) (hd 0 k) ((hS m).isSegalSpace k)
      ((hS 0).isSegalSpace k))
    (directionObjects_le_core (op k)) (directionObjects_le_preimage_map i _ (op k))
    ((fibration_iff _).2 (rlp_restrictMap_map_image J c (SSet.core_le_preimage _)
      (directionObjects_le_preimage_map i _ (op k))
      ((fibration_iff _).1 (fibration_coreMap_forgetAll hA hS hseg m (zeroAbove i k))))) _

omit hA in
/-- The classification at no point is contractible. -/
theorem isWeakEquivalence_terminal_classification :
    IsWeakEquivalence (terminal.from ((levelClassifications i A k).obj (SegalGamma.mk 0))) := by
  let X := A.level 0
  let V := levelVertices SimplicialSpace.point.{w}
  let f := fun l ↦ levelVerticesMap (SimplicialSpace.isTerminalPoint.from (X.direction i l))
  have hV : IsTerminal V := IsTerminal.ofUniqueHom
    (fun C ↦ ({ app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl } : C ⟶ V))
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hr := fun l ↦ SimplicialSpace.rlp_levelVertices_of_contractible
    ((hS 0).isDiscretelyFibrant l) ((hS 0).isSegalSpace l)
    fun b ↦ isWeakEquivalence_terminal_zero hseg _
  have hp := (isCompleteSegalSpace_const _ (kanComplex_discreteSSet PUnit.{w + 1})).toIsSegalSpace
  have : SSet.Quasicategory V :=
    SimplicialSpace.isDiscretelyFibrant_point.quasicategory_levelVertices hp
  have := quasicategory_directionVertices (hS 0) (op (zeroAbove i k))
  have := mono_degeneracy (i := i) (X := X) (op k)
  let T := V.core.image (𝟙 V)
  have c : (directionVertices i X).map (toZeroAbove i k).op ≫ f k = f (zeroAbove i k) ≫ 𝟙 V :=
    hV.hom_ext _ _
  have h₁ : directionObjects i X (op k) ≤ T.preimage (f k) :=
    image_core_le_preimage (r := f (zeroAbove i k)) c
  have hP := rlp_pinnedDiagramMap_app (f k) h₁ (hr k) (rlp_restrictMap_map_image _ c
    (SSet.core_le_preimage _) h₁ (SSet.rlp_coreMap
      (SimplicialSpace.isDiscretelyFibrant_point.hasEquivalenceHornFillers_levelVertices hp) _
      (hr (zeroAbove i k)))) (op (k i))
  have hT : (⊤ : V.Subcomplex) ≤ T := by
    intro l x _
    refine ⟨x, ?_, rfl⟩
    have : IsIso (terminal.from V) := isIso_of_isTerminal hV terminalIsTerminal _
    have : IsIso (terminal.from (⊤_ SSet.{w})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    have : SSet.KanComplex (⊤_ SSet.{w}) := inferInstance
    have : SSet.KanComplex V := kanComplex_of_iso (asIso (terminal.from V)).symm
    have : SSet.KanComplex ((⊤ : V.Subcomplex) : SSet.{w}) :=
      kanComplex_of_iso (SSet.Subcomplex.topIso V).symm
    exact SSet.le_core_of_isKan ⊤ l trivial
  have hQ : IsTerminal ((pinnedDiagram T).obj (op (k i))) := IsTerminal.ofUniqueHom
    (fun C ↦ SSet.Subcomplex.lift (MonoidalClosed.curry (hV.from _)) (by
      rintro l _ ⟨x, rfl⟩
      exact (mem_pinnedMaps_iff T _ _).2 fun p ↦ hT l trivial))
    fun C u ↦ (cancel_mono (pinnedMaps T _).ι).1
      (MonoidalClosed.uncurry_injective (hV.hom_ext _ _))
  have : IsIso (terminal.from ((pinnedDiagram T).obj (op (k i)))) :=
    isIso_of_isTerminal hQ terminalIsTerminal _
  rw [Subsingleton.elim (terminal.from ((levelClassifications i A k).obj (SegalGamma.mk 0)))
    ((pinnedDiagramMap (f k) h₁).app (op (k i)) ≫ terminal.from _)]
  exact (IsWeakEquivalence.of_rlp hP).comp (.of_isIso _)

/-- The classification of the levels is the power of that at one point. -/
theorem isWeakEquivalence_levelClassifications (m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun r : Fin m ↦ (levelClassifications i A k).map (SegalGamma.proj m r)) := by
  let Φ := levelClassifications i A k
  induction m with
  | zero =>
    have : IsIso (terminal.from (∏ᶜ fun _ : Fin 0 ↦ Φ.obj (SegalGamma.mk 1))) :=
      ⟨Pi.lift fun i : Fin 0 ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0, terminal.hom_ext _ _⟩
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (terminal.from (∏ᶜ fun _ : Fin 0 ↦ Φ.obj _)))).1 ?_
    rw [Subsingleton.elim (_ ≫ terminal.from _) (terminal.from _)]
    exact isWeakEquivalence_terminal_classification hS hseg
  | succ m ih =>
    let F := fun m ↦ A.levels.map (forgetAll m)
    let p := A.levels.map (SegalGamma.proj (m + 1) (Fin.last m))
    let q := A.levels.map (forgetLast m)
    let z := zeroAbove i k
    have : ∀ γ, Mono ((directionVertices i (A.levels.obj γ)).map (toZeroAbove i k).op) := fun γ ↦
      mono_degeneracy (i := i) (X := A.levels.obj γ) (op k)
    have nat : ∀ {γ γ'} (G : A.levels.obj γ ⟶ A.levels.obj γ'),
        (directionVertices i (A.levels.obj γ)).map (toZeroAbove i k).op ≫
            (directionVerticesMap i G).app (op k) =
          (directionVerticesMap i G).app (op z) ≫
            (directionVertices i (A.levels.obj γ')).map (toZeroAbove i k).op :=
      fun G ↦ (directionVerticesMap i G).naturality (toZeroAbove i k).op
    have : SSet.Quasicategory
        ((directionVertices i (A.levels.obj (SegalGamma.mk 1))).obj (op z)) :=
      quasicategory_directionVertices (hS 1) (op z)
    have : SSet.KanComplex
        (((directionVertices i (A.levels.obj (SegalGamma.mk 1))).obj (op z)).core : SSet.{w}) :=
      SSet.kanComplex_core (hasEquivalenceHornFillers_directionVertices (hS 1) _)
    have : Fibration (SSet.coreMap ((directionVerticesMap i (F m)).app (op z))) :=
      fibration_coreMap_forgetAll hA hS hseg m z
    have sq : ∀ l, (directionVerticesMap i p).app l ≫ (directionVerticesMap i (F 1)).app l =
        (directionVerticesMap i q).app l ≫ (directionVerticesMap i (F m)).app l := fun l ↦
      SimplicialSpace.levelVerticesMap_comm
        (F := Functor.whiskerLeft _ p) (G := Functor.whiskerLeft _ (F 1))
        (F' := Functor.whiskerLeft _ q) (G' := Functor.whiskerLeft _ (F m))
        (by simp only [p, q, F, ← Functor.whiskerLeft_comp, ← Functor.map_comp, proj_forgetAll])
    have le : ∀ {γ γ'} (G : A.levels.obj γ ⟶ A.levels.obj γ'),
        directionObjects i (A.levels.obj γ) (op k) ≤
          (directionObjects i (A.levels.obj γ') (op k)).preimage
            ((directionVerticesMap i G).app (op k)) :=
      fun G ↦ directionObjects_le_preimage_map i G (op k)
    have ht := rlp_lift_pinnedDiagramMap_app (sq (op k)) (le p) (le q) (le (F 1)) (le (F m))
      (rlp_verticesMap_lastPoint hA hS hseg m k)
      (rlp_restrictMap_image (sq (op k)) (sq (op z)) (nat p) (nat q) (nat (F 1)) (nat (F m))
        (le p) (le q) (SSet.core_le_preimage _) (SSet.core_le_preimage _)
        (SSet.rlp_restrictMap_core (g₂ := (directionVerticesMap i (F m)).app (op z))
          _ (rlp_verticesMap_lastPoint hA hS hseg m z) _)) (op (k i))
    have := fibration_classification_forgetAll (k := k) hA hS hseg 1
    have : ∀ m, SSet.KanComplex (Φ.obj (SegalGamma.mk m)) := fun m ↦
      kanComplex_classify (hS m) (op k)
    let Q := pullback (Φ.map (forgetAll 1)) (Φ.map (forgetAll m))
    let φ : Fin (m + 1) → (Q ⟶ Φ.obj (SegalGamma.mk 1)) := Fin.lastCases (pullback.fst _ _)
      fun r ↦ pullback.snd _ _ ≫ Φ.map (SegalGamma.proj m r)
    have hφ : IsWeakEquivalence (Pi.lift φ) :=
      isWeakEquivalence_piLift_succ (IsPullback.of_hasPullback _ _)
        (isWeakEquivalence_terminal_classification hS hseg) φ _ ih
        Fin.lastCases_last fun r ↦ Fin.lastCases_castSucc r
    let t : Φ.obj (SegalGamma.mk (m + 1)) ⟶ Q := pullback.lift
      (Φ.map (SegalGamma.proj (m + 1) (Fin.last m))) (Φ.map (forgetLast m))
      (by rw [← Functor.map_comp, ← Functor.map_comp, proj_forgetAll])
    refine (congrArg IsWeakEquivalence ?_).mp ((IsWeakEquivalence.of_rlp (p := t) ht).comp hφ)
    refine Pi.hom_ext _ _ fun r ↦ ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    induction r using Fin.lastCases with
    | last =>
      simp only [φ, t, Fin.lastCases_last, pullback.lift_fst]
      rfl
    | cast r =>
      simp only [φ, t, Fin.lastCases_castSucc, pullback.lift_snd_assoc]
      rw [← Functor.map_comp, forgetLast_proj]

/-- The Segal maps of the classification are weak equivalences. -/
theorem isWeakEquivalence_segalMap_classify (m : ℕ) (j : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((classify i A).segalMap m j) := by
  let Φ := levelClassifications i A j.unop
  let T : SegalGamma ⥤ SSet.{w} := (classify i A).levels ⋙ (evaluation _ _).obj j
  have e : T = Φ := CategoryTheory.Functor.ext (fun γ ↦ rfl) fun γ γ' g ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    show ((A.levels ⋙ classifyFunctor i).map g).app j ≫
      ((A.levels ⋙ classifyFunctor i).obj γ').map (𝟙 j) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  show IsWeakEquivalence (Pi.lift fun r : Fin m ↦ T.map (SegalGamma.proj m r))
  rw [e]
  exact isWeakEquivalence_levelClassifications hA hS hseg m

end BraidedDualizability.BrTensModel.Universe.GammaSpace
