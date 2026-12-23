/-
The part of a symmetric monoidal space over a Tens on good cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Component
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodLevels
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PathClasses
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Gamma

/-!
# The part on good cells

Let `π : C ⟶ T` be a map of symmetric monoidal n-fold Segal spaces and give the image of every
object of `C` a framed pointing, natural in Segal's category and along paths. A point of
`C_{1, 0, …, 0}` is good when its image is a good morphism between the pointings of its ends.
The points all whose cells of this shape are good form a symmetric monoidal n-fold Segal space.

## Main definitions and results

* `BraidedDualizability.FramedPointing.Pointings`: framed pointings of the objects.
* `BraidedDualizability.FramedPointing.Pointings.IsGoodCell`: good 1-cells.
* `BraidedDualizability.FramedPointing.Pointings.exists_part`: the part on good 1-cells.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.HoPoint PrTensor
  CobordismLow.DualLink

namespace BraidedDualizability.FramedPointing

open TensBridge FramedPart SegalDiagram

variable {n : ℕ} {C T : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}

/-- The first direction of a value. -/
abbrev line (C : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)) (m : SegalGamma) :
    SimplicialObject SSet.{v} :=
  (C.obj m).slice 0 (zeroIndex (n + 1))

/-- The map of first directions of a natural map. -/
abbrev lineMap (π : C ⟶ T) (m : SegalGamma) : line C m ⟶ line T m :=
  Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 1))).op (π.app m)

/-- The map of first directions of a map of Segal's category. -/
abbrev lineAct (C : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)) {m m' : SegalGamma}
    (g : m ⟶ m') : line C m ⟶ line C m' :=
  Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 1))).op (C.map g)

theorem lineAct_comp_lineMap (π : C ⟶ T) {m m' : SegalGamma} (g : m ⟶ m') :
    lineAct C g ≫ lineMap π m' = lineMap π m ≫ lineAct T g := by
  exact ((Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg _ (π.naturality g))).trans
    (Functor.whiskerLeft_comp _ _ _)

variable {k : Type u} [Field k] (hT : IsSymmetricMonoidal T)
  (L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory)
  (π : C ⟶ T) (E : gammaLevel (hoPointsDiagram hT) 0)

/-- The image of an object. -/
abbrev below {m : ℕ} (a : ((line C m) _⦋0⦌) _⦋0⦌) : gammaLevel (hoPointsDiagram hT) m :=
  ⟨((lineMap π m).app (op ⦋0⦌)).app (op ⦋0⦌) a⟩

/-- Framed pointings of the images of the objects, natural in Segal's category and along
paths. -/
structure Pointings [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] where
  /-- The pointing of the image of an object. -/
  pt {m : ℕ} (a : ((line C m) _⦋0⦌) _⦋0⦌) :
    LabelData.zeroImage E m ⟶ below hT π a
  /-- It is framed. -/
  framed {m : ℕ} (a : ((line C m) _⦋0⦌) _⦋0⦌) :
    LabelData.IsFramedAt (segalDiagram_hoPointsDiagram hT) L (pt a)
  /-- Images of pointings are pointings. -/
  map {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (a : ((line C m) _⦋0⦌) _⦋0⦌) :
    arrow (LabelData.push g (pt a)) =
      arrow (pt (((lineAct C g).app (op ⦋0⦌)).app (op ⦋0⦌) a))
  /-- Pointings are carried along paths. -/
  path {m : ℕ} {x y : HoPoint (isSegalSpace_const ((line C m) _⦋0⦌))} (t : x ⟶ y) :
    pt x.point ≫ pathImage (isSegalSpace_firstSlice hT m) ((lineMap π m).app (op ⦋0⦌)) t =
      pt y.point

namespace Pointings

variable {hT L π E} [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] (ϖ : Pointings hT L π E) {m : ℕ}

/-- Goodness depends only on the arrows. -/
theorem isGoodAt_iff_of_arrow_eq {S S' U U' : gammaLevel (hoPointsDiagram hT) m}
    {p : LabelData.zeroImage E m ⟶ S} {p' : LabelData.zeroImage E m ⟶ S'}
    {q : LabelData.zeroImage E m ⟶ U} {q' : LabelData.zeroImage E m ⟶ U'} {f : S ⟶ U}
    {f' : S' ⟶ U'} (hS : S = S') (hU : U = U') (hp : arrow p = arrow p')
    (hq : arrow q = arrow q') (hf : arrow f = arrow f') :
    LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L p q f ↔
      LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L p' q' f' := by
  subst hS hU
  obtain rfl := arrow_injective hp
  obtain rfl := arrow_injective hq
  obtain rfl := arrow_injective hf
  exact Iff.rfl

variable (π) in
/-- The morphism of the image of a point of the space of arrows. -/
def cellHom (z : ((line C m) _⦋1⦌) _⦋0⦌) :
    below hT π (edgeSource (line C m) z) ⟶ below hT π (edgeTarget (line C m) z) :=
  edgeHom (((lineMap π m).app (op ⦋1⦌)).app (op ⦋0⦌) z)
    (congrArg (fun f => f.app (op ⦋0⦌) z)
      ((lineMap π m).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).symm
    (congrArg (fun f => f.app (op ⦋0⦌) z)
      ((lineMap π m).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm

/-- The image of a point of the space of arrows is good between the pointings of its ends. -/
def IsGoodCell (z : ((line C m) _⦋1⦌) _⦋0⦌) : Prop :=
  LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L (ϖ.pt (edgeSource (line C m) z))
    (ϖ.pt (edgeTarget (line C m) z)) (cellHom π z)

/-- Good cells form components. -/
theorem IsGoodCell.congr [SSet.KanComplex ((line C m) _⦋1⦌)] {z z' : ((line C m) _⦋1⦌) _⦋0⦌}
    (h : ϖ.IsGoodCell z) (e : SSet.π₀.mk z = SSet.π₀.mk z') : ϖ.IsGoodCell z' := by
  let hK : IsSegalSpace (constSimplicialSpace ((line C m) _⦋1⦌)) := isSegalSpace_const _
  let hK₀ : IsSegalSpace (constSimplicialSpace ((line C m) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i⟩ := nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨z⟩) (q := ⟨z'⟩) e
  have := (isSegalSpace_firstSlice hT m).1 0
  let d := fun j : Fin 2 => (line C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
  let E₁ := (lineMap π m).app (op ⦋1⦌)
  have hf : E₁ ≫ (line T m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      d 0 ≫ (lineMap π m).app (op ⦋0⦌) := ((lineMap π m).naturality _).symm
  have hg : E₁ ≫ (line T m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      d 1 ≫ (lineMap π m).app (op ⦋0⦌) := ((lineMap π m).naturality _).symm
  let pf := pathImage (isSegalSpace_firstSlice hT m) (d 0 ≫ (lineMap π m).app (op ⦋0⦌)) i.hom
  let pg := pathImage (isSegalSpace_firstSlice hT m) (d 1 ≫ (lineMap π m).app (op ⦋0⦌)) i.hom
  have hpf : IsIso pf := by unfold pf; infer_instance
  have hpg : IsIso pg := by unfold pg; infer_instance
  refine LabelData.IsGoodAt.congr _ h (@asIso _ _ _ _ pf hpf) (@asIso _ _ _ _ pg hpg) ?_ ?_
    (edgeClass_natural E₁ hf hg i.hom)
  · show _ ≫ pf = _
    rw [show pf = _ from pathImage_comp (hK' := hK₀) (d 0) _ i.hom]
    exact ϖ.path _
  · show _ ≫ pg = _
    rw [show pg = _ from pathImage_comp (hK' := hK₀) (d 1) _ i.hom]
    exact ϖ.path _

/-- An image of a cell is good exactly when the image of its morphism is good between the
images of the pointings. -/
theorem isGoodCell_lineAct_iff (z : ((line C m) _⦋1⦌) _⦋0⦌) {m' : ℕ}
    (g : @Quiver.Hom SegalGamma _ m m') :
    ϖ.IsGoodCell (((lineAct C g).app (op ⦋1⦌)).app (op ⦋0⦌) z) ↔
      LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L
        (LabelData.push g (ϖ.pt (edgeSource (line C m) z)))
        (LabelData.push g (ϖ.pt (edgeTarget (line C m) z)))
        ((gammaPr (hoPointsDiagram hT) g).map (cellHom π z)) := by
  have hobj : ∀ a, (gammaPr (hoPointsDiagram hT) g).obj (below hT π a) =
      below hT π (((lineAct C g).app (op ⦋0⦌)).app (op ⦋0⦌) a) := fun a =>
    congrArg HoPoint.mk (congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) a)
      (lineAct_comp_lineMap π g)).symm
  have hnat : ∀ j, ((lineAct C g).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((line C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) z) =
      ((line C m').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        (((lineAct C g).app (op ⦋1⦌)).app (op ⦋0⦌) z) := fun j =>
    congrArg (fun f : (line C m) _⦋1⦌ ⟶ (line C m') _⦋0⦌ => f.app (op ⦋0⦌) z)
      ((lineAct C g).naturality _)
  have hf : arrow ((gammaPr (hoPointsDiagram hT) g).map (cellHom π z)) =
      arrow (cellHom (hT := hT) π (((lineAct C g).app (op ⦋1⦌)).app (op ⦋0⦌) z)) := by
    refine (arrow_map _ _).trans (((congrArg (HoArrow.map _) (arrow_edgeHom _ _ _)).trans
      (HoArrow.map_ofEdge _ _)).trans (Eq.trans ?_ (arrow_edgeHom _ _ _).symm))
    exact congrArg HoArrow.ofEdge (congrArg (fun φ => (φ.app (op ⦋1⦌)).app (op ⦋0⦌) z)
      (lineAct_comp_lineMap π g)).symm
  exact (isGoodAt_iff_of_arrow_eq
    ((hobj (edgeSource (line C m) z)).trans (congrArg (below hT π) (hnat 0)))
    ((hobj (edgeTarget (line C m) z)).trans (congrArg (below hT π) (hnat 1)))
    ((ϖ.map g _).trans (congrArg (fun a => arrow (ϖ.pt a)) (hnat 0)))
    ((ϖ.map g _).trans (congrArg (fun a => arrow (ϖ.pt a)) (hnat 1))) hf).symm

/-- A good image to `⟨1⟩` is good under the map there. -/
theorem isGood_of_push {P : SegalGamma ⥤ Cat.{v, v}} (hP : SegalDiagram P) {E : gammaLevel P 0}
    {L : @LabelData k _ (gammaLevel P 1) _ hP.monoidalCategory} {S S' : gammaLevel P m}
    {p : LabelData.zeroImage E m ⟶ S} {q : LabelData.zeroImage E m ⟶ S'} {f : S ⟶ S'}
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (h : LabelData.IsGoodAt hP L (LabelData.push φ p) (LabelData.push φ q)
      ((gammaPr P φ).map f)) :
    letI := hP.monoidalCategory
    L.IsGood (LabelData.pointAt hP p φ) (LabelData.pointAt hP q φ) ((gammaPr P φ).map f) := by
  let := hP.monoidalCategory
  have h₁ := h (𝟙 _)
  rw [LabelData.pointAt_push, LabelData.pointAt_push] at h₁
  have key : ∀ (ψ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (_ : ψ = φ) {X X' : gammaLevel P 1}
      (eX : (gammaPr P ψ).obj S = X) (eX' : (gammaPr P ψ).obj S' = X') (F : X ⟶ X'),
      F = eqToHom eX.symm ≫ (gammaPr P ψ).map f ≫ eqToHom eX' →
      L.IsGood (LabelData.pointAt hP p ψ ≫ eqToHom eX)
        (LabelData.pointAt hP q ψ ≫ eqToHom eX') F →
      L.IsGood (LabelData.pointAt hP p φ) (LabelData.pointAt hP q φ) ((gammaPr P φ).map f) := by
    rintro ψ rfl X X' rfl rfl F rfl hF
    simpa using hF
  refine key (φ ≫ 𝟙 _) (Category.comp_id φ) _ _ _ ?_ h₁
  simp [Functor.congr_hom (pr_comp φ (𝟙 _) rfl) f]

/-- Degenerate cells are good. -/
theorem isGoodCell_σ (a : ((line C m) _⦋0⦌) _⦋0⦌) :
    ϖ.IsGoodCell (((line C m).σ 0).app (op ⦋0⦌) a) := by
  have hs : edgeSource (line C m) (((line C m).σ 0).app (op ⦋0⦌) a) = a :=
    mapSpace.edgeSource_σ _ a
  have ht : edgeTarget (line C m) (((line C m).σ 0).app (op ⦋0⦌) a) = a :=
    mapSpace.edgeTarget_σ _ a
  refine (isGoodAt_iff_of_arrow_eq (congrArg (below hT π) hs) (congrArg (below hT π) ht)
    (congrArg (fun x => arrow (ϖ.pt x)) hs) (congrArg (fun x => arrow (ϖ.pt x)) ht) ?_).2
    (LabelData.IsFramedAt.isGoodAt_id (segalDiagram_hoPointsDiagram hT) (ϖ.framed a))
  refine (arrow_edgeHom _ _ _).trans (Eq.trans ?_ (HoArrow.id_eq_ofEdge _).symm)
  exact congrArg HoArrow.ofEdge (congrArg (fun f => f.app (op ⦋0⦌) a)
    ((lineMap π m).naturality (SimplexCategory.σ (0 : Fin 1)).op))

/-- The long edge of a triangle of two good cells is good. -/
theorem IsGoodCell.comp (t : ((line C m) _⦋2⦌) _⦋0⦌)
    (h₂ : ϖ.IsGoodCell (((line C m).δ 2).app (op ⦋0⦌) t))
    (h₀ : ϖ.IsGoodCell (((line C m).δ 0).app (op ⦋0⦌) t)) :
    ϖ.IsGoodCell (((line C m).δ 1).app (op ⦋0⦌) t) := by
  let Z := line C m
  let v : Fin 3 → (Z _⦋0⦌) _⦋0⦌ := fun j => triangleVertex Z t j
  let π₁ := fun z => ((lineMap π m).app (op ⦋1⦌)).app (op ⦋0⦌) z
  have key : ∀ (z : (Z _⦋1⦌) _⦋0⦌) (x y : (Z _⦋0⦌) _⦋0⦌) (hx : edgeSource Z z = x)
      (hy : edgeTarget Z z = y), ϖ.IsGoodCell z ↔
        LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L (ϖ.pt x) (ϖ.pt y)
          (edgeHom (p := below hT π x) (q := below hT π y) (π₁ z)
            ((congrArg (fun f => f.app (op ⦋0⦌) z)
              ((lineMap π m).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).symm.trans
              (congrArg (fun w => ((lineMap π m).app (op ⦋0⦌)).app (op ⦋0⦌) w) hx))
            ((congrArg (fun f => f.app (op ⦋0⦌) z)
              ((lineMap π m).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm.trans
              (congrArg (fun w => ((lineMap π m).app (op ⦋0⦌)).app (op ⦋0⦌) w) hy))) := by
    rintro z _ _ rfl rfl
    exact Iff.rfl
  rw [key _ (v 0) (v 1) (edgeSource_δ Z t 2) (edgeTarget_δ Z t 2)] at h₂
  rw [key _ (v 1) (v 2) (edgeSource_δ Z t 0) (edgeTarget_δ Z t 0)] at h₀
  rw [key _ (v 0) (v 2) (edgeSource_δ Z t 1) (edgeTarget_δ Z t 1)]
  refine (congrArg (LabelData.IsGoodAt _ L (ϖ.pt (v 0)) (ϖ.pt (v 2))) (edgeHom_comp
    (((lineMap π m).app (op ⦋2⦌)).app (op ⦋0⦌) t) ?_ ?_ ?_ _ _ _ _ _ _)).mp (h₂.comp _ h₀)
  all_goals exact (congrArg (fun f : Z _⦋2⦌ ⟶ (line T m) _⦋1⦌ => f.app (op ⦋0⦌) t)
    ((lineMap π m).naturality _)).symm

/-- Slices at indices equal off the direction agree. -/
theorem sliceFunctor_eq {l : ℕ} (i : Fin l) (k k' : Fin l → SimplexCategory)
    (h : ∀ j, j ≠ i → k j = k' j) : sliceFunctor i k = sliceFunctor i k' := by
  refine congrArg Functor.pi' (funext fun j => ?_)
  by_cases hj : j = i
  · rw [if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, h j hj]

/-- The shape of 1-cells. -/
abbrev cellShape (n : ℕ) : Fin (n + 1) → SimplexCategory :=
  (sliceFunctor 0 (zeroIndex (n + 1))).obj ⦋1⦌

/-- The points all whose 1-cells are good. -/
def goodPart (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Set (((C.obj m).obj K) _⦋0⦌) :=
  {z | ∀ v : cellShape n ⟶ K.unop,
    ϖ.IsGoodCell (m := m) (((C.obj m).map v.op).app (op ⦋0⦌) z)}

/-- **The part on good 1-cells.** -/
theorem exists_part (hC : IsSymmetricMonoidal C) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ z ∈ ϖ.goodPart m K) ∧
      (∀ m K, SSet.KanComplex ((D.obj m).obj K)) ∧ IsSymmetricMonoidal D := by
  have kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K) :=
    fun m K => (hC.1 m).1.kanComplex_obj 0 K.unop
  have : ∀ m, SSet.KanComplex ((line C m) _⦋1⦌) := fun m => kC m _
  let Q : ∀ (m : SegalGamma) (σ : Fin (n + 1) → SimplexCategory),
      Set (((C.obj m).obj (op σ)) _⦋0⦌) := fun m σ =>
    {z | ∀ e : σ = cellShape n,
      ϖ.IsGoodCell (m := m) (((C.obj m).map (eqToHom e.symm).op).app (op ⦋0⦌) z)}
  have hQ₁ : ∀ m z, z ∈ Q m (cellShape n) ↔ ϖ.IsGoodCell (m := m) z := fun m z => by
    refine ⟨fun h => ?_, fun h e => ?_⟩
    · have := h rfl
      rwa [eqToHom_refl, op_id, CategoryTheory.Functor.map_id] at this
    · rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
      exact h
  have hpart : ∀ m K, cellPart (C := C) {cellShape n} Q m K = ϖ.goodPart m K := fun m K => by
    refine Set.ext fun z => ⟨fun h v => (hQ₁ m _).1 (h _ rfl v), ?_⟩
    rintro h σ rfl v
    exact (hQ₁ m _).2 (h v)
  refine (exists_symmetricMonoidal_cellPart hC kC (S := {cellShape n}) (Q := Q) ?_ ?_ ?_ ?_ ?_).imp
    fun D ⟨ι, hι, kD, hD⟩ => ⟨ι, fun m K => ⟨(hι m K).1, fun z => ?_⟩, kD, hD⟩
  rotate_right
  · exact hpart m K ▸ (hι m K).2 z
  · rintro _ rfl i
    by_cases h : i = 0 <;> simp [cellShape, sliceFunctor, h]
  · rintro m _ rfl x y h hx
    exact (hQ₁ m _).2 (((hQ₁ m x).1 hx).congr ϖ h)
  · rintro m m' g _ rfl z hz
    exact (hQ₁ m' _).2 ((ϖ.isGoodCell_lineAct_iff z g).2
      (LabelData.IsGoodAt.push _ ((hQ₁ m z).1 (mem_of_mem_cellPart (S := {cellShape n}) rfl hz)) g))
  · rintro m i _ rfl hi
    obtain rfl : i = 0 := by
      by_contra h
      have := congrArg SimplexCategory.len hi
      simp [cellShape, sliceFunctor, h] at this
    have hF : sliceFunctor (0 : Fin (n + 1)) (zeroIndex (n + 1)) =
        sliceFunctor 0 (cellShape n) :=
      sliceFunctor_eq 0 _ _ fun j hj => by simp [cellShape, sliceFunctor, hj]
    revert hF
    generalize sliceFunctor (0 : Fin (n + 1)) (cellShape n) = F
    rintro rfl z h₂ h₀
    exact (hQ₁ m _).2 (IsGoodCell.comp ϖ (m := m) z
      ((hQ₁ m _).1 (mem_of_mem_cellPart (S := {cellShape n}) rfl h₂))
      ((hQ₁ m _).1 (mem_of_mem_cellPart (S := {cellShape n}) rfl h₀)))
  · rintro m _ rfl z hz
    refine (hQ₁ _ _).2 (LabelData.isGoodAt_of_projections _ (ϖ.framed _) fun β => ?_)
    have h := (hQ₁ (1 : ℕ) _).1 (mem_of_mem_cellPart (S := {cellShape n}) rfl (hz β))
    exact isGood_of_push _ _ ((ϖ.isGoodCell_lineAct_iff z _).1 h)

end Pointings

end BraidedDualizability.FramedPointing

end
