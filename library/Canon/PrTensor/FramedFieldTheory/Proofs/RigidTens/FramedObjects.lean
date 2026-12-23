/-
The part on framed pointings and the lifts of pointings.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Lemmas.CobordismLow.ObjectPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedMonoidal
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.EdgeDecomposition
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Part
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PointingSpace

/-!
# Framed pointed objects

The change of objects of a symmetric monoidal 3-fold Segal space along its pointings is symmetric
monoidal, and so is its part on the points all whose vertices have framed pointings. In a complete
space every morphism out of the image of `e` is, up to an isomorphism of its end, the pointing of
a pointed object.

* `BraidedDualizability.FramedPointing.isSymmetricMonoidal_pointedSpace`.
* `exists_framedPart`, `pointingsOver`: the part on framed pointings and its `Pointings`.
* `exists_pointedObject`: morphisms are pointings.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.HoPoint BraidedDualizability.FramedPart CobordismLow.DualLink PrTensor Limits

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (e : (((firstDirection T).obj (0 : ℕ)) _⦋0⦌) _⦋0⦌) (hT : IsSymmetricMonoidal T)

include hT in
/-- The pointings form a special diagram of Kan complexes. -/
theorem isWeakEquivalence_pointings (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (pointings T e).map (SegalGamma.segalMorphism m β)) := by
  have hc : IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((Functor.const SegalGamma).obj (Δ[0] : SSet.{v})).map (SegalGamma.segalMorphism m β)) := by
    have : IsIso (Pi.lift fun β : Fin m =>
        ((Functor.const SegalGamma).obj (Δ[0] : SSet.{v})).map (SegalGamma.segalMorphism m β)) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
        (isTerminalPi _ fun _ => SSet.stdSimplex.isTerminalObj₀) _
    exact isWeakEquivalence_of_isIso _
  exact @isWeakEquivalence_pi_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun β => ((endMap T 0).naturality (SegalGamma.segalMorphism m β)).symm)
    (fun β => ((baseNat T e).naturality (SegalGamma.segalMorphism m β)).symm)
    (kanComplex_firstDirection hT 1) kanComplex_stdSimplex_zero (kanComplex_firstDirection hT 0)
    (fun _ => kanComplex_firstDirection hT 1) (fun _ => kanComplex_stdSimplex_zero)
    (fun _ => kanComplex_firstDirection hT 0) (hT.2 m _) hc (hT.2 m _)

include hT in
/-- The change of objects along pointings is symmetric monoidal. -/
theorem isSymmetricMonoidal_pointedSpace : IsSymmetricMonoidal (pointedSpace T e) :=
  isSymmetricMonoidal_repointed hT (kanComplex_pointings e hT)
    (isWeakEquivalence_pointings e hT)

variable {k : Type u} [Field k]
  (L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory)

/-- The pointing of the pointed object is framed. -/
def IsFramedObject {m : ℕ} (z : (pointedObjects T e m) _⦋0⦌) : Prop :=
  LabelData.IsFramedAt (segalDiagram_hoPointsDiagram hT) L (pointing e hT z)

/-- Framedness depends only on the arrow of the pointing. -/
theorem isFramedAt_iff_of_arrow_eq {m : ℕ} {S S' : gammaLevel (hoPointsDiagram hT) m}
    {p : LabelData.zeroImage (baseLevel e hT) m ⟶ S}
    {p' : LabelData.zeroImage (baseLevel e hT) m ⟶ S'} (hS : S = S')
    (hp : arrow p = arrow p') :
    LabelData.IsFramedAt (segalDiagram_hoPointsDiagram hT) L p ↔
      LabelData.IsFramedAt (segalDiagram_hoPointsDiagram hT) L p' := by
  subst hS
  obtain rfl := arrow_injective hp
  exact Iff.rfl

/-- The arrow of an image of a pointing is that of the pointing of the image. -/
theorem arrow_push_pointing {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    (b : (pointedObjects T e m) _⦋0⦌) :
    arrow (LabelData.push g (pointing e hT b)) =
      arrow (pointing e hT ((pointedMap e g).app (op ⦋0⦌) b)) := by
  rw [← push_pointing e hT g b]
  exact ((congrArg arrow (Category.id_comp _)).symm.trans
    (arrow_eqToHom_comp_comp_eqToHom rfl _ _)).symm

/-- Framed pointed objects form components. -/
theorem IsFramedObject.congr {m : ℕ} {x y : (pointedObjects T e m) _⦋0⦌}
    (h : IsFramedObject e hT L x) (hxy : SSet.π₀.mk x = SSet.π₀.mk y) :
    IsFramedObject e hT L y := by
  obtain ⟨i, hi⟩ := exists_iso_of_π₀_eq e hT hxy
  exact LabelData.IsFramedAt.congr _ h i hi

/-- Images of framed pointed objects are framed. -/
theorem IsFramedObject.map {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    {x : (pointedObjects T e m) _⦋0⦌} (h : IsFramedObject e hT L x) :
    IsFramedObject e hT L ((pointedMap e g).app (op ⦋0⦌) x) :=
  (isFramedAt_iff_of_arrow_eq e hT L (pointedObj_pointedMap e hT g x).symm
    (arrow_push_pointing e hT g x)).1 (LabelData.IsFramedAt.push _ h g)

/-- A pointed object is framed when its images under the Segal morphisms are. -/
theorem isFramedObject_of_projections {m : ℕ} {x : (pointedObjects T e m) _⦋0⦌}
    (h : ∀ β, IsFramedObject e hT L
      ((pointedMap e (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) x)) :
    IsFramedObject e hT L x :=
  LabelData.isFramedAt_of_projections _ fun β =>
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    have hβ := (isFramedAt_iff_of_arrow_eq e hT L (pointedObj_pointedMap e hT _ x).symm
      (arrow_push_pointing e hT _ x)).2 (h β)
    (Pointings.isGood_of_push _ _ (by
      simpa using LabelData.IsFramedAt.isGoodAt_id _ hβ :
        LabelData.IsGoodAt _ L _ _ ((gammaPr (hoPointsDiagram hT) _).map
          (𝟙 (pointedObj e hT x))))).source

/-- The pointed objects under an object of the change of objects. -/
def IsFramedVertex (m : SegalGamma) : Set ((pointedSpace T e).obj m).Obj :=
  {t | ∀ f : firstIndex 0 ⟶ zeroIndex 3, IsFramedObject e hT L (m := m)
    ((((pointedSpace T e).obj m).map f.op).app (op ⦋0⦌) t)}

/-- A pointed object all whose vertices are framed is framed, and conversely. -/
theorem forall_vertices_iff (m : ℕ) (z : (pointedObjects T e m) _⦋0⦌) :
    (∀ v : zeroIndex 3 ⟶ firstIndex 0,
      (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈ IsFramedVertex e hT L m) ↔
      IsFramedObject e hT L z := by
  have hz' : ∀ (z' : (((pointedSpace T e).obj m).obj (op (firstIndex 0))) _⦋0⦌)
      (v : zeroIndex 3 ⟶ firstIndex 0) (f : firstIndex 0 ⟶ zeroIndex 3),
      (((pointedSpace T e).obj m).map f.op).app (op ⦋0⦌)
        ((((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z') = z' := fun z' v f => by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
      hom_firstIndex_zero_ext (f ≫ v) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have hz := hz' z
  refine ⟨fun h => ?_, fun h v f => ?_⟩
  · have := h (fun i => eqToHom (firstIndex_zero_apply i).symm)
      (fun i => eqToHom (firstIndex_zero_apply i))
    exact (congrArg (IsFramedObject e hT L) (hz _ _)).mp this
  · exact (congrArg (IsFramedObject e hT L) (hz v f)).mpr h

/-- Framed vertices form components. -/
theorem isFramedVertex_congr (m : SegalGamma) (x y : ((pointedSpace T e).obj m).Obj)
    (h : SSet.π₀.mk x = SSet.π₀.mk y) (hx : x ∈ IsFramedVertex e hT L m) :
    y ∈ IsFramedVertex e hT L m := fun f =>
  (hx f).congr e hT L ((SSet.mapπ₀_mk (((pointedSpace T e).obj m).map f.op) x).symm.trans
    ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ y)))

/-- Images of framed vertices are framed. -/
theorem isFramedVertex_map {m m' : SegalGamma} (g : m ⟶ m')
    (t : ((pointedSpace T e).obj m).Obj) (ht : t ∈ IsFramedVertex e hT L m) :
    (((pointedSpace T e).map g).app (op (zeroIndex 3))).app (op ⦋0⦌) t ∈
      IsFramedVertex e hT L m' := fun f => by
  have h := (ht f).map e hT L g
  have hn := congrArg (fun s => s.app (op ⦋0⦌) t) (((pointedSpace T e).map g).naturality f.op)
  exact (congrArg (IsFramedObject e hT L (m := m')) hn).mp h

/-- Framed vertices are tested on Segal morphisms. -/
theorem isFramedVertex_of_projections (m : ℕ) (t : ((pointedSpace T e).obj m).Obj)
    (ht : ∀ β, (((pointedSpace T e).map (SegalGamma.segalMorphism m β)).app
      (op (zeroIndex 3))).app (op ⦋0⦌) t ∈ IsFramedVertex e hT L (1 : ℕ)) :
    t ∈ IsFramedVertex e hT L m := fun f => isFramedObject_of_projections e hT L fun β => by
  have hn := congrArg (fun s => s.app (op ⦋0⦌) t)
    (((pointedSpace T e).map (SegalGamma.segalMorphism m β)).naturality f.op)
  exact (congrArg (IsFramedObject e hT L (m := 1)) hn).mpr (ht β f)

/-- The part on framed pointings: it holds the points all whose vertices it holds. -/
theorem exists_framedPart :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3) (j : C ⟶ pointedSpace T e),
      IsSymmetricMonoidal C ∧ (∀ m K, IsComponentInclusion ((j.app m).app K)) ∧
      (∀ m K (z : (((pointedSpace T e).obj m).obj K) _⦋0⦌),
        (∀ v : zeroIndex 3 ⟶ K.unop, (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
          Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
        z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌))) ∧
      ∀ (m : ℕ) (z : (pointedObjects T e m) _⦋0⦌),
        z ∈ Set.range (((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌)) ↔
          IsFramedObject e hT L z := by
  have hR : IsSymmetricMonoidal (pointedSpace T e) := isSymmetricMonoidal_pointedSpace e hT
  obtain ⟨C, j, hj, hC⟩ := exists_symmetricMonoidalPart hR
    (fun m K => (hR.1 m).1.kanComplex_obj 0 K.unop) (IsFramedVertex e hT L)
    (isFramedVertex_congr e hT L) (isFramedVertex_map e hT L)
    (isFramedVertex_of_projections e hT L)
  refine ⟨C, j, hC, fun m K => (hj m K).1, fun m K z hz => ((hj m K).2 z).2 fun v => ?_,
    fun m z => ?_⟩
  · have hv := ((hj m (op (zeroIndex 3))).2 _).1 (hz v) (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at hv
  have h : ∀ z' : (((pointedSpace T e).obj m).obj (op (firstIndex 0))) _⦋0⦌,
      z' ∈ Set.range (((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌)) ↔
        ∀ v : zeroIndex 3 ⟶ firstIndex 0,
          (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z' ∈ IsFramedVertex e hT L m :=
    (hj m (op (firstIndex 0))).2
  exact (h z).trans (forall_vertices_iff e hT L m z)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (j : C ⟶ pointedSpace T e)

/-- The pointed object under an object over the change of objects. -/
abbrev pointedBelow {m : ℕ} (a : ((line C m) _⦋0⦌) _⦋0⦌) : (pointedObjects T e m) _⦋0⦌ :=
  ((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌) a

/-- The pointings of the objects over framed pointed ones. -/
def pointingsOver [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)]
    (h : ∀ (m : ℕ) (a : ((line C m) _⦋0⦌) _⦋0⦌), IsFramedObject e hT L (pointedBelow e j a)) :
    Pointings hT L (j ≫ repointedι T (targetMap T e)) (baseLevel e hT) where
  pt {m} a := pointing e hT (pointedBelow e j a)
  framed {m} a := h m a
  map {m m'} g a := (arrow_push_pointing e hT g _).trans (congrArg
    (fun z => arrow (pointing e hT z))
    (congrArg (fun s => (s.app (op (firstIndex 0))).app (op ⦋0⦌) a) (j.naturality g)).symm)
  path {m x y} t := by
    have := kanComplex_pointedObjects e hT (m := m)
    refine (congrArg (pointing e hT _ ≫ ·) (pathImage_comp
      (hK' := isSegalSpace_pointedObjects e hT) ((j.app m).app (op (firstIndex 0)))
      (underlying T e m) t)).trans ?_
    exact pointing_natural e hT _

section Lifts

variable {m : ℕ}

variable (T) in
/-- A pointing as a pointed object over its target. -/
def objectOfPointing (m : SegalGamma) : (pointings T e).obj m ⟶ pointedObjects T e m :=
  hoPullback.lift (a := markAt T (targetMap T e) m laterIndex)
    (b := vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 _) (vertexPower.hom_ext fun v => by
      rw [Subsingleton.elim (α := Fin 1) v 0, Category.assoc, vertexLegAt_π, Category.comp_id,
        Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, Category.id_comp])

theorem objectOfPointing_mark (m : SegalGamma) :
    objectOfPointing T e m ≫ mark T e m = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ vertexPower.π _ _ 0) (hoPullback.lift_snd _)).trans (vertexPower.lift_π _ _))

theorem objectOfPointing_underlying (m : SegalGamma) :
    objectOfPointing T e m ≫ underlying T e m =
      hoPullback.fst ((endMap T 0).app m) ((baseNat T e).app m) ≫ (endMap T 1).app m := by
  rw [underlying_eq]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fromSplit T m) (hoPullback.lift_fst _)).trans (markAt_fromSplit T e m))

/-- Under a map of the target, the paths of a lift are constant. -/
theorem lift_comp_path_map {P X Y Z W : SSet.{v}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : P ⟶ X}
    {b : P ⟶ Y} (w : a ≫ f = b ≫ g) (φ : Z ⟶ W) {c : P ⟶ W} (h : a ≫ f ≫ φ = c) :
    hoPullback.lift w ≫ hoPullback.path f g ≫ (ihom Δ[1]).map φ = c ≫ pathSpace.const W := by
  rw [← Category.assoc, hoPullback.lift_path]
  simp only [Category.assoc]
  rw [pathSpace.const_map, ← h]
  simp only [Category.assoc]

theorem objectOfPointing_targetPath (m : SegalGamma) :
    objectOfPointing T e m ≫ targetPath T e m =
      (hoPullback.fst ((endMap T 0).app m) ((baseNat T e).app m) ≫ (endMap T 1).app m) ≫
        pathSpace.const _ := by
  refine lift_comp_path_map _ _ ?_
  exact (congrArg (markAt T (targetMap T e) m laterIndex ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fromSplit T m) (vertexLegAt_π T m)).trans
      (Category.id_comp _)))).trans (markAt_fromSplit T e m)

/-- The arrow of a constant path is the identity. -/
theorem pathSpaceArrow_const {K : SSet.{v}} [SSet.KanComplex K] (x : K _⦋0⦌) :
    pathSpaceArrow ((pathSpace.const K).app (op ⦋0⦌) x) = HoArrow.id x := by
  have h₀ : ∀ i, (pathSpace.ev K i).app (op ⦋0⦌) ((pathSpace.const K).app (op ⦋0⦌) x) = x :=
    fun i => congrArg (fun f => f.app (op ⦋0⦌) x) (pathSpace.const_ev K i)
  have h := (existsUnique_arrow_from_const ((pathSpace.const K).app (op ⦋0⦌) x)).unique
    (y₂ := HoArrow.id ((pathSpace.const K).app (op ⦋0⦌) x))
    (existsUnique_arrow_from_const _).exists.choose_spec
    ⟨((congrArg ((pathSpace.const K).app (op ⦋0⦌)) (h₀ 0))).symm, rfl,
      (HoArrow.map_id_arrow _ _).trans rfl⟩
  rw [pathSpaceArrow, h, HoArrow.map_id_arrow]
  exact congrArg HoArrow.id (h₀ 1)

/-- The arrow of the pointing of an object with trivial path at the target. -/
theorem arrow_pointing (z : (pointedObjects T e m) _⦋0⦌) [SSet.KanComplex (pointedObjects T e m)]
    [SSet.KanComplex (((firstDirection T).obj m) _⦋0⦌)]
    {s t : gammaLevel (hoPointsDiagram hT) m} (A : s ≅ LabelData.zeroImage (baseLevel e hT) m)
    (E : s ⟶ t)
    (hA : arrow (pathIso (isSegalSpace_firstDirection hT (m := m)) (sourcePath T e m)
      (sourcePath_zero T e m) (sourcePath_one T e m) (param e hT z)).hom = arrow A.hom)
    (hE : HoArrow.ofEdge ((markEdge T e m).app (op ⦋0⦌) z) = arrow E)
    (hF : arrow (pathIso (isSegalSpace_firstDirection hT (m := m)) (targetPath T e m)
      (targetPath_zero T e m) (targetPath_one T e m) (param e hT z)).hom =
        arrow (Iso.refl t).hom) :
    arrow (pointing e hT z) = arrow (A.inv ≫ E) := by
  have h : arrow (pointing e hT z) = arrow (𝟙 _ ≫ A.inv ≫ E ≫ (Iso.refl t).inv) :=
    arrow_comp_congr (arrow_eqToHom _)
      (arrow_comp_congr (arrow_inv_congr hA)
        (arrow_comp_congr ((arrow_edgeClass _ _ _ _).trans hE) (arrow_inv_congr hF)))
  exact h.trans (congrArg arrow ((Category.id_comp _).trans
    (congrArg (A.inv ≫ ·) (Category.comp_id E))))

/-- Equal arrows followed by one morphism are equal. -/
theorem exists_iso_comp_eq {x y t S : gammaLevel (hoPointsDiagram hT) m} (f : x ⟶ y)
    (g : x ⟶ t) (h : arrow f = arrow g) (b : t ⟶ S) [IsIso b] :
    ∃ i : y ≅ S, f ≫ i.hom = g ≫ b := by
  obtain rfl : y = t := congrArg HoPoint.mk (congrArg (·.tgt) h)
  exact ⟨asIso b, by rw [arrow_injective h, asIso_hom]⟩

/-- **In a complete space morphisms out of the image of `e` are pointings**, up to isomorphisms
of their ends. -/
theorem exists_pointedObject (hc : IsCompleteSegalSpace ((firstDirection T).obj m))
    {S : gammaLevel (hoPointsDiagram hT) m} (p : LabelData.zeroImage (baseLevel e hT) m ⟶ S) :
    ∃ (z : (pointedObjects T e m) _⦋0⦌) (i : pointedObj e hT z ≅ S),
      pointing e hT z ≫ i.hom = p := by
  let hZ := isSegalSpace_firstDirection hT (m := m)
  have := kanComplex_firstDirection hT (m := m) 0
  have := kanComplex_pointedObjects e hT (m := m)
  obtain ⟨ε, s, t, hs, ht, a, b, ha, hb, -, hp⟩ := FFT.exists_edge_between_isos (hZ := hZ) p
  let a' := (@asIso (HoPoint hZ) _ _ _ a ha).inv
  have : IsIso a' := Iso.isIso_inv _
  obtain ⟨g, hgs, hgt, hg⟩ := CobordismLow.DimensionTwo.DualPart.isPath_of_isIso hc a'
  obtain ⟨Q, hQ⟩ := FFT.exists_pathSpaceArrow_eq g
  have hQ₀ : (pathSpace.ev _ 0).app (op ⦋0⦌) Q = g.src :=
    (src_pathSpaceArrow Q).symm.trans (congrArg (·.src) hQ)
  have hQ₁ : (pathSpace.ev _ 1).app (op ⦋0⦌) Q = g.tgt :=
    (tgt_pathSpaceArrow Q).symm.trans (congrArg (·.tgt) hQ)
  let P : Δ[0] ⟶ pathSpace (((firstDirection T).obj m).obj (op ⦋0⦌)) := SSet.const Q
  have hP₀ : P ≫ pathSpace.ev _ 0 = SSet.const ε ≫ (endMap T 0).app m := by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hQ₀.trans (hgs.trans hs.symm))
  have hP₁ : P ≫ pathSpace.ev _ 1 = (𝟙 Δ[0]) ≫ (baseNat T e).app m := by
    rw [SSet.const_comp, Category.id_comp]
    exact congrArg SSet.const (hQ₁.trans hgt)
  let q : ((pointings T e).obj m) _⦋0⦌ :=
    SSet.yonedaEquiv (hoPullback.mk _ _ P hP₀.symm hP₁.symm)
  let z := (objectOfPointing T e m).app (op ⦋0⦌) q
  have hmark : (mark T e m).app (op ⦋0⦌) z = q :=
    congrArg (fun f => f.app (op ⦋0⦌) q) (objectOfPointing_mark e m)
  have hε : (markEdge T e m).app (op ⦋0⦌) z = ε :=
    (congrArg ((hoPullback.fst ((endMap T 0).app m) ((baseNat T e).app m)).app (op ⦋0⦌))
      hmark).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
          (SSet.yonedaEquiv_const _)))
  have hsrc : arrow (pathIso hZ (sourcePath T e m) (sourcePath_zero T e m) (sourcePath_one T e m)
      (param e hT z)).hom = arrow a' := by
    refine (arrow_pathClass _ (sourcePath_zero T e m) (sourcePath_one T e m) _).trans
      (Eq.trans ?_ hg)
    refine congrArg (HoArrow.map (constMap _)) (Eq.trans ?_ hQ)
    exact congrArg pathSpaceArrow
      ((congrArg ((hoPullback.path ((endMap T 0).app m) ((baseNat T e).app m)).app (op ⦋0⦌))
        hmark).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
          ((congrArg SSet.yonedaEquiv (hoPullback.mk_path _ _ _ _ _)).trans
            (SSet.yonedaEquiv_const _))))
  have hz : (underlying T e m).app (op ⦋0⦌) z = t.point :=
    (congrArg (fun f => f.app (op ⦋0⦌) q) (objectOfPointing_underlying e m)).trans
      (Eq.trans (congrArg (((endMap T 1).app m).app (op ⦋0⦌))
        ((congrArg ((hoPullback.fst ((endMap T 0).app m)
        ((baseNat T e).app m)).app (op ⦋0⦌)) hmark.symm).trans hε)) ht)
  have htgt : arrow (pathIso hZ (targetPath T e m) (targetPath_zero T e m) (targetPath_one T e m)
      (param e hT z)).hom = arrow (Iso.refl t).hom := by
    refine (arrow_pathClass _ (targetPath_zero T e m) (targetPath_one T e m) _).trans ?_
    rw [show (targetPath T e m).app (op ⦋0⦌) (param e hT z).point =
      (pathSpace.const _).app (op ⦋0⦌) t.point from
      (congrArg (fun f => f.app (op ⦋0⦌) q) (objectOfPointing_targetPath e m)).trans
        (congrArg ((pathSpace.const (((firstDirection T).obj m).obj (op ⦋0⦌))).app (op ⦋0⦌))
          ((congrArg (fun f => f.app (op ⦋0⦌) q) (objectOfPointing_underlying e m)).symm.trans hz)),
      pathSpaceArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    rfl
  obtain ⟨i, hi⟩ := @exists_iso_comp_eq _ hT m _ _ t S (pointing e hT z) _
    (arrow_pointing e hT z (@asIso _ _ _ _ a ha).symm (edgeHom ε hs ht) hsrc
      ((congrArg HoArrow.ofEdge hε).trans (arrow_edgeHom _ _ _).symm) htgt) b hb
  exact ⟨z, i, hi.trans ((Category.assoc _ _ _).trans hp.symm)⟩

end Lifts

end BraidedDualizability.FramedPointing

end
