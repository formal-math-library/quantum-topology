/-
Classes exchanging points and copoints below pointed objects over `RigidBrTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.CopointValid
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.LeftFree
import Canon.PrTensor.Presentation.Proofs.DualLabels.PointedPairs
import Canon.PrTensor.Presentation.Proofs.DualLabels.Restricted
import Canon.PrTensor.Presentation.Proofs.Duals.LabelledInverse

/-!
# Classes exchanging points and copoints

Let a monoidal functor to the homotopy category on points of a presented space send every object
to a point isomorphic to the class of a vertex over the target of its pointed object, and read
1-morphisms by their classes. When every object of `RigidBrTens` frames a pointed object, below
each pointed object there is a pair with invertible zigzags exchanging its point with the copoint
of a frame of the reverse of its object: the scalar multiples of the labelled evaluation and
coevaluation, carried along the frames.

* `BraidedDualizability.RigidField.nonempty_mopLabel_pointLabel_iso`: the copoint is the opposite
  of the point.
* `BraidedDualizability.RigidField.classIso`: the class of an equivalence.
* `BraidedDualizability.RigidField.classReading`: the reading of classes along paths.
* `BraidedDualizability.RigidField.exists_dual_classes`: the pairs.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u w w'

open CategoryTheory MonoidalCategory Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open CobordismLow.DimensionTwo.DualPart Canon.Bridge.PrTensorCells
open scoped Bicategory

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {R : SubBrTens k}


/-- The opposite of the point of an object is its copoint. -/
theorem nonempty_mopLabel_pointLabel_iso (i : (oneLabels P).Bicat (markedComparison P.complete)) :
    Nonempty (mopLabel P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) i) ≅
      ((⟨algBack (Objects.copoint i.val.1), trivial⟩ :
        (⊤ : SubBrTens k).One i.val (vectObj P (markedComparison P.complete)).val) :
          i ⟶ vectObj P (markedComparison P.complete))) :=
  nonempty_iso_of_isEquivalence_left
    (isEquivalence_left_mopLabel (isEquivalence_right_point i.val.1))
    (isEquivalence_left_copoint i.val.1)

variable {P} {x y : (A.obj (1 : ℕ)).Obj} {a b : levelHomotopyBicat P.complete.1.1}
  (hx : markedObj (P.monoidal.2 (1 : ℕ)) x = a) (hy : markedObj (P.monoidal.2 (1 : ℕ)) y = b)

/-- The class of an equivalence, on points. -/
def classIso (v : Bicategory.Equivalence a b) :
    (hoPointsFunctor P.monoidal 1).obj (hoCat.mk x) ≅
      (hoPointsFunctor P.monoidal 1).obj (hoCat.mk y) :=
  (hoPointsFunctor P.monoidal 1).mapIso (markedClassIso (P.monoidal.2 (1 : ℕ)) hx hy v)

/-- Every morphism is the class of a 1-morphism. -/
theorem exists_markedClass {X : NUpleSimplicialSpace.{u + 1} 4} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} {a b : levelHomotopyBicat hX.1.1} (hx : markedObj hX x = a)
    (hy : markedObj hX y = b) (ψ : hoCat.mk x ⟶ hoCat.mk y) :
    ∃ f : a ⟶ b, markedClass hX hx hy f = ψ := by
  subst hx hy
  obtain ⟨g, rfl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice ψ
  exact ⟨_, markedClass_eq_homMk hX rfl rfl rfl (Iso.refl ((markedHom hX x y).obj (hoCat.mk g)))⟩

variable {D : Type w} [Category.{w'} D]
  {Φ : D ⥤ FFT.PointedObj
    (labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))}
  (Xv : D → (A.obj (1 : ℕ)).Obj)
  (hXv : ∀ x, markedObj (P.monoidal.2 (1 : ℕ)) (Xv x) = (Φ.obj x).obj)
  {G : D ⥤ gammaLevel (hoPointsDiagram P.monoidal.1) 1}
  (path : ∀ x, G.obj x ≅ (hoPointsFunctor P.monoidal 1).obj (hoCat.mk (Xv x)))

/-- The class of a 1-morphism between pointed objects, along the paths. -/
abbrev pointsClass {x y : D}
    (m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj) :
    G.obj x ⟶ G.obj y :=
  (path x).hom ≫ (hoPointsFunctor P.monoidal 1).map
    (markedClass (P.monoidal.2 (1 : ℕ)) (hXv x) (hXv y) m) ≫ (path y).inv

/-- When the functor sends a pointed 1-morphism to its class along the paths, it reads
classes. -/
def classReading
    (hmap : ∀ {x y : D} (φ : x ⟶ y)
      {m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj}
      {π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m},
      Φ.map φ = FFT.PointedObj.homMk m π → G.map φ = pointsClass Xv hXv path m) :
    FFT.ClassReading G Φ where
  cls := pointsClass Xv hXv path
  exists_cls_eq {x y} f := by
    have := isEquivalence_hoPointsFunctor P.monoidal 1
    obtain ⟨m, hm⟩ := exists_markedClass (P.monoidal.2 (1 : ℕ)) (hXv x) (hXv y)
      ((hoPointsFunctor P.monoidal 1).preimage ((path x).inv ≫ f ≫ (path y).hom))
    refine ⟨m, ((congrArg (fun q => (path x).hom ≫ (hoPointsFunctor P.monoidal 1).map q ≫
      (path y).inv) hm).trans ?_)⟩
    simp [Functor.map_preimage]
  cls_eq_iff {x y m m'} := by
    have := isEquivalence_hoPointsFunctor P.monoidal 1
    refine ⟨fun h => ?_, fun ⟨θ⟩ => ?_⟩
    · obtain ⟨i⟩ := nonempty_iso_of_markedClass_eq _ (hXv x) (hXv y)
        ((hoPointsFunctor P.monoidal 1).map_injective
          ((cancel_epi (path x).hom).1 ((cancel_mono (path y).inv).1 (by simpa using h))))
      exact ⟨⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩
    · exact congrArg (fun q => (path x).hom ≫ (hoPointsFunctor P.monoidal 1).map q ≫ (path y).inv)
        (markedClass_congr _ (hXv x) (hXv y) (isoOfCell θ))
  cls_comp {x y z} m m' := by
    rw [pointsClass, pointsClass, pointsClass,
      show compArr m m' = (show (Φ.obj x).obj ⟶ (Φ.obj y).obj from m) ≫ m' from rfl,
      markedClass_comp _ (hXv x) (hXv y) (hXv z), Functor.map_comp]
    simp
  map_eq φ _ _ h := hmap φ h

variable [MonoidalCategory D]

/-- **Classes exchanging points and copoints.** Below pointed objects framed by `RigidBrTens`,
reaching every object, there are pairs with invertible zigzags exchanging points and copoints. -/
theorem exists_dual_classes (hR : R.IsRigidBrTens)
    (hpoint : ∀ x, IsPoint P (markedComparison P.complete) R (Φ.obj x).point)
    (hobj : ∀ X : R.Obj, ∃ (x : D)
      (b : PointFrame P (markedComparison P.complete) R (Φ.obj x).point),
      b.obj = ⟨⟨X.1, trivial⟩⟩)
    (hunit : IsInvertible (a := labelObj P (markedComparison P.complete)
      (vectObj P (markedComparison P.complete))) (Φ.obj (𝟙_ D)).point)
    (hG : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory; G.Monoidal) :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory; letI := hG
    ∀ x, ∃ (y : D) (b : PointFrame P (markedComparison P.complete) R (Φ.obj y).point)
      (coev : 𝟙_ _ ⟶ G.obj y ⊗ G.obj x) (ev : G.obj x ⊗ G.obj y ⟶ 𝟙_ _),
      IsIso (rightSnake coev ev) ∧ IsIso (leftSnake coev ev) ∧
      ∀ (f : (Φ.obj (𝟙_ D)).obj ⟶ (Φ.obj x).obj) (m : (Φ.obj y).obj ⟶ (Φ.obj (𝟙_ D)).obj),
        Nonempty ((Φ.obj (𝟙_ D)).point ≫ f ≅ (Φ.obj x).point) →
        Nonempty (m ≅ copointHom b ≫ (Φ.obj (𝟙_ D)).point) →
          (λ_ (G.obj y)).inv ≫
                (Functor.LaxMonoidal.ε G ≫ pointsClass Xv hXv path f) ▷ G.obj y ≫ ev =
              pointsClass Xv hXv path m ≫ η G ∧
          coev ≫ (pointsClass Xv hXv path m ≫ η G) ▷ G.obj x ≫ (λ_ (G.obj x)).hom =
            Functor.LaxMonoidal.ε G ≫ pointsClass Xv hXv path f := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let := hG
  intro x
  have hB := DualLabels.hasBopCells_of_isRigidBrTens hR
  obtain ⟨a⟩ := hpoint x
  let X : R.Obj := ⟨a.obj.val.1, a.mem⟩
  obtain ⟨y, ⟨o, ho, ey, iy⟩, rfl⟩ := hobj (DualLabels.bopObj hB X)
  obtain ⟨e₀, he₀⟩ := isInvertible_iff_exists_equivalence.1 hunit
  let L := DualLabels.Labels.ofPresentation P (R := R) (fun _ => trivial)
  let ω : L.obj ⟨BrTensCat.vect k, R.obj_vect⟩ ≅ G.obj (𝟙_ D) :=
    classIso (P := P) (x := P.obj ⟨BrTensCat.vect k, trivial⟩) rfl (hXv _) e₀ ≪≫ (path _).symm
  let i : L.obj X ≅ G.obj x :=
    classIso (P := P) (x := P.obj ⟨a.obj.val.1, trivial⟩) rfl (hXv x) a.equiv ≪≫ (path x).symm
  let j : L.obj (DualLabels.bopObj hB X) ≅ G.obj y :=
    classIso (P := P) (x := P.obj ⟨X.1.bop, trivial⟩) rfl (hXv y) ey ≪≫ (path y).symm
  obtain ⟨W, W', π, ρ, E, E', ⟨hr, hr'⟩, hl, hl'⟩ :=
    BrTensModel.Duals.exists_inverse_zigzags P hB X
  obtain ⟨coev, ev, hr₀, hl₀, h₁, h₂⟩ := L.exists_pair_exchanging hB π ρ i j
    (ω ≪≫ (Functor.Monoidal.εIso G).symm) ⟨_, hr, hr'⟩ ⟨_, hl, hl'⟩
  refine ⟨y, ⟨_, ho, ey, iy⟩, coev, ev, hr₀, hl₀, fun f m ⟨θ⟩ ⟨μ'⟩ => ?_⟩
  have hf : Functor.LaxMonoidal.ε G ≫ pointsClass Xv hXv path f =
      (ω ≪≫ (Functor.Monoidal.εIso G).symm).inv ≫ L.point hB X ≫ i.hom := by
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.Monoidal.εIso_hom, Category.assoc]
    refine congrArg (Functor.LaxMonoidal.ε G ≫ ·) ((Iso.eq_inv_comp ω).2 ?_)
    rw [pointsClass]
    change ((hoPointsFunctor P.monoidal 1).map (markedClass (P.monoidal.2 (1 : ℕ))
        (x := P.obj ⟨BrTensCat.vect k, trivial⟩) rfl (hXv (𝟙_ D)) e₀.hom) ≫
          (path (𝟙_ D)).inv) ≫ _ = _ ≫ (hoPointsFunctor P.monoidal 1).map
        (markedClass (P.monoidal.2 (1 : ℕ)) (x := P.obj ⟨a.obj.val.1, trivial⟩) rfl (hXv x)
          a.equiv.hom) ≫ (path x).inv
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    have e₁ : e₀.hom ≫ f ≅ labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) a.obj) ≫ a.equiv.hom :=
      eqToIso (congrArg (· ≫ f) he₀) ≪≫ θ ≪≫ a.iso.symm
    refine ((hoPointsFunctor P.monoidal 1).map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun q => (hoPointsFunctor P.monoidal 1).map q ≫ (path x).inv)
        (((markedClass_comp (P.monoidal.2 (1 : ℕ)) rfl (hXv (𝟙_ D)) (hXv x) e₀.hom f).symm.trans
          ((markedClass_congr (P.monoidal.2 (1 : ℕ)) rfl (hXv x) e₁).trans
            (markedClass_comp (P.monoidal.2 (1 : ℕ)) rfl rfl (hXv x) _ _))).trans
          (congrArg (· ≫ _) (markedClass_eq_homMk (P.monoidal.2 (1 : ℕ)) rfl rfl rfl
            (Iso.refl _))))).trans ?_)
    exact ((hoPointsFunctor P.monoidal 1).map_comp_assoc _ _ _)
  have hm : pointsClass Xv hXv path m ≫ η G = j.inv ≫ L.copoint hB (DualLabels.bopObj hB X) ≫
      (ω ≪≫ (Functor.Monoidal.εIso G).symm).hom := by
    obtain ⟨c⟩ := nonempty_mopLabel_pointLabel_iso P
      (⟨⟨X.1.bop, trivial⟩⟩ : (oneLabels P).Bicat (markedComparison P.complete))
    rw [pointsClass, Category.assoc, Category.assoc]
    change (path y).hom ≫ (hoPointsFunctor P.monoidal 1).map _ ≫ (path (𝟙_ D)).inv ≫ η G =
      ((path y).hom ≫ (hoPointsFunctor P.monoidal 1).map (markedClass (P.monoidal.2 (1 : ℕ))
        (y := P.obj ⟨X.1.bop, trivial⟩) (hXv y) rfl ey.inv)) ≫ _ ≫
          ((hoPointsFunctor P.monoidal 1).map (markedClass (P.monoidal.2 (1 : ℕ))
            (x := P.obj ⟨BrTensCat.vect k, trivial⟩) rfl (hXv (𝟙_ D)) e₀.hom) ≫
              (path (𝟙_ D)).inv) ≫ η G
    rw [Category.assoc, Category.assoc]
    refine congrArg ((path y).hom ≫ ·) ?_
    let F := hoPointsFunctor P.monoidal 1
    have e₁ : m ≅ ey.inv ≫ labelHom P (markedComparison P.complete)
        (i := ⟨⟨X.1.bop, trivial⟩⟩) (⟨algBack (Objects.copoint X.1.bop), trivial⟩ :
          (⊤ : SubBrTens k).One _ (vectObj P (markedComparison P.complete)).val) ≫ e₀.hom :=
      μ' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso
        ((((oneLabels P).transportData (markedComparison P.complete)).map _ _).mapIso c) _) ≪≫
          eqToIso (by rw [he₀])
    refine ((congrArg (fun q => F.map q ≫ (path (𝟙_ D)).inv ≫ η G)
      ((markedClass_congr (P.monoidal.2 (1 : ℕ)) (hXv y) (hXv (𝟙_ D)) e₁).trans
        ((markedClass_comp (P.monoidal.2 (1 : ℕ)) (hXv y) rfl (hXv (𝟙_ D)) _ _).trans
          (congrArg (_ ≫ ·) ((markedClass_comp (P.monoidal.2 (1 : ℕ)) rfl rfl (hXv (𝟙_ D))
            _ _).trans (congrArg (· ≫ _) (markedClass_eq_homMk (P.monoidal.2 (1 : ℕ)) rfl rfl rfl
              (Iso.refl _)))))))).trans ?_)
    exact (F.map_comp_assoc _ _ _).trans (congrArg (_ ≫ ·) (F.map_comp_assoc _ _ _))
  rw [hf, hm]
  exact ⟨h₁, h₂⟩

end BraidedDualizability.RigidField

end
