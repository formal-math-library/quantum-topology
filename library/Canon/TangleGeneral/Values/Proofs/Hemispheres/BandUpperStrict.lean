import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandSphere
import Canon.TangleGeneral.Values.Proofs.Hemispheres.HalvesLocal

/-!
# A half of a sphere and the half of its equator

Theories on a half of the boundary sphere restrict to the band, hence to the sphere of one
dimension less in the truncation, hence to a half of that sphere.  Both halves are contractible and
have labels over the base plane, so evaluation at such a label shows that this is a weak equivalence
when evaluation at the origin is one in both dimensions.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_map_product_of_contractible`: products between
  contractible pieces.
* `TangleGeneral.Values.isWeakEquivalence_band_restrictToHalf`
-/

open CategoryTheory Simplicial Opposite Limits TopologicalSpace HigherCat HigherBord HigherTangle
open TangleGeneral.Slices TangleGeneral.Labels TangleGeneral.Local
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Product

variable {e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {π : C(P, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n))))}
  {π' : C(P', RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + (n + 1)))))}
  (f : C(PathSpace π, PathSpace π'))
  (hf : ∀ z, pathStart π' (f z) = includePlane (inclTime 0 (e + n)) (pathStart π z))
  {U : Opens P} {V : Opens P'} [ContractibleSpace U] [ContractibleSpace V]

/-- **Products between contractible pieces.**  Restriction along products with moved labels,
between contractible pieces with labels over the base plane, is a weak equivalence of pointed
theories when evaluation at the origin is one in both dimensions. -/
theorem isWeakEquivalence_map_product_of_contractible
    (Φ : forgetTime e n ⋙ (openSub π U).toDiagram ⟶ (openSub π' V).toDiagram)
    (hΦ : Φ ≫ (openSub π' V).ι =
      Functor.whiskerLeft (forgetTime e n) (openSub π U).ι ≫ productLabelled f hf)
    (w : Functor.whiskerLeft (forgetTime e n) (emptyIn π U) ≫ Φ = timeIntervals e n ≫ emptyIn π' V)
    {C : NUpleSimplicialSpace.{0} (e + n + 1)} (x : C.Obj) (hC : IsTangleTarget e C)
    (hsmall : EvOriginEquivalence e n) (hbig : EvOriginEquivalence e (n + 1))
    (z : PathSpace π) (hz : pathStart π z = basePoint 0 e n) (hU : z.1.1 ∈ U)
    (hV : (f z).1.1 ∈ V) :
    HigherCat.IsWeakEquivalence (pointedMapSpace.map (timeIntervals e n) Φ w C x) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d => hC.kanComplex d.unop
  have hT := IsTangleTarget.truncation (k := e) (m := e + n) hC
  have hz' := movedLabel_eq_basePoint (a := pathStart π) (a' := pathStart π') f hf hz
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_pointedTranspose (C := C) (emptyIn π U) hK x) ?_
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_evPiece_of_contractible π
    (truncationBase C x) (fun d => hT.kanComplex d.unop) (hsmall _ hT _) U z hz hU) ?_
  have hp : extendHom (pieceDesc π U z hz hU) ≫ Φ =
      (cellForget (Nat.le_add_right e n)).hom ≫ pieceDesc π' V (f z) hz' hV :=
    (cancel_mono (openSub π' V).ι).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΦ).trans
      (extendHom_labelledPointMap_productLabelled f hf hz)))
  have e' : (pointedMapSpace.map (timeIntervals e n) Φ w C x ≫
        pointedTranspose C (emptyIn π U) x) ≫ evPiece π _ (truncationBase C x) U z hz hU =
      evPiece π' C x V (f z) hz' hV ≫ kEndTruncation C (Nat.le_add_right e n) x := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pointedTranspose_map (C := C) (emptyIn π U)
        (i := representableBoundaryι (cellIndex (e + n) e))
        (representableBoundaryι (cellIndex (e + n) e) ≫
          representable.desc (Tang.pointIntervals e n)) (pieceDesc π U z hz hU)
        ((cancel_mono (openSub π U).ι).1 (cellBoundary_labelledPointMap z hz)) x).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ pointedTranspose C (representableBoundaryι (cellIndex (e + n) e)) x) ?_
    refine (pointedMapSpace.map_comp ..).trans (Eq.trans ?_ (pointedMapSpace.map_comp ..).symm)
    exact pointedMapSpace_map_congr C x extendHom_pointIntervals_timeIntervals hp
  rw [e']
  exact (isWeakEquivalence_evPiece_of_contractible π' x hK (hbig C hC x) V _ hz' hV).comp
    (isWeakEquivalence_kEndTruncation _ hK x)

end Product

section Strict

variable {N : ℕ} {A₀ A A' B₀ B B' : Local.Diagram N} {i : A₀ ⟶ A} {iA : A₀ ⟶ A'} {iB : B₀ ⟶ B}
  {iB' : B₀ ⟶ B'}

/-- Restriction, restriction along a square and restriction again are one restriction along a
square. -/
theorem strictRestrict_strictMap_strictRestrict (a : A' ⟶ A) (ha : iA ≫ a = i) (f₀ : B₀ ⟶ A₀)
    (g : B ⟶ A') (w : iB ≫ g = f₀ ≫ iA) (b : B' ⟶ B) (hb : iB' ≫ b = iB)
    (w' : iB' ≫ b ≫ g ≫ a = f₀ ≫ i) (Z : Local.Diagram N) (z : NUpleSimplicialSpace.Obj Z) :
    strictRestrict a ha Z z ≫ strictMap f₀ g w Z z ≫ strictRestrict b hb Z z =
      strictMap f₀ (b ≫ g ≫ a) w' Z z := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [strictRestrict, strictMap, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_fst_assoc]
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, Category.assoc]

/-- Restriction commutes with reading maps in one more direction. -/
theorem strictRestrict_strictTranspose (a : A' ⟶ A) (ha : iA ≫ a = i)
    (ha' : extendHom iA ≫ extendHom a = extendHom i) (Z : Local.Diagram (N + 1))
    (z : NUpleSimplicialSpace.Obj Z) :
    strictRestrict (extendHom a) ha' Z z ≫ strictTranspose iA Z z =
      strictTranspose i Z z ≫
        strictRestrict a ha ((NUpleSimplicialSpace.truncation N 1).obj Z) (truncationBase Z z) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _))))).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Slices.adjointIso_inv_precomp_forget a Z).symm).trans (Category.assoc _ _ _).symm)

end Strict

/-- The sphere without a point is contractible. -/
theorem contractibleSpace_offPole (m : ℕ) (v : RadiusSphere m) :
    ContractibleSpace (offPole m v) := by
  obtain ⟨k, hk₀, hk₁⟩ := exists_contraction_offPole m v (mem_offPole_self m v)
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨⟨v, mem_offPole_self m v⟩,
    ⟨({ toContinuousMap := k, map_zero_left := hk₀, map_one_left := hk₁ } :
      ContinuousMap.Homotopy (ContinuousMap.const _ (⟨v, mem_offPole_self m v⟩ : offPole m v))
        (ContinuousMap.id _)).symm⟩⟩

variable (c m : ℕ) {X : Local.Diagram (c + 1 + (m + 1) + 2)} (x : NUpleSimplicialSpace.Obj X)
  (hX : Canon.IsInjectivelyFibrant X) (hT : IsTangleTarget (c + 1) X)
  (hsmall : EvOriginEquivalence (c + 1) (m + 1)) (hbig : EvOriginEquivalence (c + 1) (m + 2))

include hX hT hsmall hbig in
/-- **Theories on the northern half are those on the southern half of the equator** in the
truncation, along restriction to the band and the reading of the band. -/
theorem isWeakEquivalence_band_restrictToHalf :
    Canon.IsWeakEquivalence (restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫
      bandSphere c m X x ≫
        restrictToHalf c m ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X)
          (truncationBase X x) _ (bandSub_le_south c (m + 1))) := by
  let X₁ := (NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X
  have hX₁ : Canon.IsInjectivelyFibrant X₁ :=
    hX.of_adjunction ((appendInitAdjunction (c + 1 + (m + 1) + 1)).whiskerLeft SSet.{0})
  have hT₁ : IsTangleTarget (c + 1) X₁ :=
    IsTangleTarget.truncation (k := c + 1) (m := c + 1 + (m + 1) + 1) hT
  let iN := emptyBand c (m + 1 + 1) ≫ Sub.homOfLE (bandSub_le_north c (m + 1 + 1))
  let iS := emptyHalfSlices c m _ (bandSub_le_south c (m + 1))
  have : Mono iN := mono_comp _ _
  have : Mono iS := Canon.mono_whiskerLeft _ inferInstance
  let Φ := Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
      (halfSub c (m + 1) (southPole (m + 1))).ι ≫
    bandProduct c (m + 1) ≫ Sub.homOfLE (bandSub_le_north c (m + 1 + 1))
  have w : iS ≫ Φ = timeIntervals (c + 1) (m + 1) ≫ iN := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (emptyHalfSlices_ι c m _ (bandSub_le_south c (m + 1)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (emptyLabelled_bandProduct c (m + 1))).trans (Category.assoc _ _ _))
  have := contractibleSpace_offPole (m + 1) (southPole (m + 1))
  have := contractibleSpace_offPole (m + 1 + 1) (northPole (m + 1 + 1))
  have hmap : HigherCat.IsWeakEquivalence
      (pointedMapSpace.map (timeIntervals (c + 1) (m + 1)) Φ w X₁ (truncationBase X x)) :=
    @isWeakEquivalence_map_product_of_contractible (c + 1) (m + 1) _ _ _ _
      (spherePlane c (m + 1)) (spherePlane c (m + 1 + 1)) (equatorPathLabel c (m + 1))
      (pathStart_equatorPathLabel c (m + 1))
      ⟨offPole (m + 1) (southPole (m + 1)), isOpen_offPole (m + 1) _⟩
      ⟨offPole (m + 1 + 1) (northPole (m + 1 + 1)), isOpen_offPole (m + 1 + 1) _⟩
      ‹_› ‹_› Φ rfl w X₁ (truncationBase X x) hT₁ hsmall hbig
      (sphereLabel c (m + 1) (centre (m + 1))) (spherePlane_centre c (m + 1))
      (centre_mem_offPole_southPole (Nat.succ_pos m))
      (equatorPathLabel_mem_bandLabels c (m + 1) _).2
  have hiso : IsIso (strictTranspose iN X x) := isIso_strictTranspose _ _ _
  have e : restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫
      bandSphere c m X x ≫ restrictToHalf c m X₁ (truncationBase X x) _
        (bandSub_le_south c (m + 1)) =
      strictTranspose iN X x ≫
        strictMap (timeIntervals (c + 1) (m + 1)) Φ w X₁ (truncationBase X x) := by
    unfold bandSphere
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (· ≫ _) (strictRestrict_strictTranspose (i := iN)
      (Sub.homOfLE (bandSub_le_north c (m + 1 + 1))) rfl rfl X x)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (strictTranspose iN X x ≫ ·) ?_)
    exact strictRestrict_strictMap_strictRestrict _ _ _ _ _ _ _ w X₁ _
  rw [e]
  refine ((Bridge.isWeakEquivalence_iff _).2
    ((@isWeakEquivalence_of_isIso _ _ _ hiso).comp ?_))
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_strictPointed (i := iS) hX₁ _) ?_
  refine (congrArg HigherCat.IsWeakEquivalence (strictMap_strictPointed
    (i' := iS) (timeIntervals (c + 1) (m + 1)) Φ w X₁ _)).mpr ?_
  exact (isWeakEquivalence_strictPointed hX₁ _).comp hmap

end TangleGeneral.Values
