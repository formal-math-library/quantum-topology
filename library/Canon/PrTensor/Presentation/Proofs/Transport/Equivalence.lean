import Canon.HigherCat.GammaComplete
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.PrTensor.Presentation.Proofs.Transport.TrivialFibration

/-!
# Levelwise weak equivalences of complete spaces and labels of cells

A levelwise weak homotopy equivalence between complete n-fold Segal spaces induces one on spaces
of arrows, so labels that exhaust the cells up to equivalence, faithfully, keep this property.
A symmetric monoidal complete Segal space stays one along such maps.

## Main definitions and results

* `BraidedDualizability.Transport.IsCompleteEquivalence f`: the hypothesis, closed under spaces
  of arrows.
* `BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise`: invariance.
* `BraidedDualizability.Transport.IsCompleteEquivalence.exists_label`,
  `BraidedDualizability.Transport.exists_label_of_fibration`: labels with named images.
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open TensorCat (IsHomotopyDiscrete)

namespace BraidedDualizability.Transport

open _root_.HigherCat

/-- The spaces of arrows of a symmetric monoidal complete fold Segal space form one. -/
theorem IsSymmetricMonoidalComplete.compArrowsFunctor {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete (A ⋙ TensorCat.TCPresentation.arrowsFunctor n) :=
  ⟨hA.1.comp_arrowsFunctor, fun m => ⟨(hA.2 m).1.curry_obj ⦋1⦌, fun _ => (hA.2 m).2.1 _,
    fun i => ((hA.2 m).2.2 i.succ).curry_obj ⦋1⦌⟩⟩

/-- A functor out of `Γ` with Kan levels that is joined to a symmetric monoidal complete fold
Segal space by a levelwise weak equivalence is one: the source from the target. -/
theorem isSymmetricMonoidalComplete_of_levelwise {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (φ : A' ⟶ A)
    (kA' : ∀ (m : SegalGamma) M, SSet.KanComplex ((A'.obj m).obj M))
    (hφ : ∀ m M, IsWeakEquivalence ((φ.app m).app M)) (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete A' := by
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) := fun m M => (hA.2 m).2.1 _
  have hc : ∀ m, IsCompleteNFoldSegal (A'.obj m) := fun m =>
    (isCompleteNFoldSegal_iff_of_levelwise (φ.app m) (kA' m) (kA m) (hφ m)).2 (hA.2 m)
  refine ⟨⟨fun m => (hc m).1, fun m K => ?_⟩, hc⟩
  have := kA (1 : ℕ) K
  have := kA' (1 : ℕ) K
  have h₁ : IsWeakEquivalence (Limits.Pi.map fun _ : Fin m => (φ.app (1 : ℕ)).app K) :=
    isWeakEquivalence_pi_map fun _ => hφ _ _
  refine IsWeakEquivalence.of_comp_right h₁ ?_
  have e : Pi.lift (fun β : Fin m => (A'.map (SegalGamma.segalMorphism m β)).app K) ≫
      Limits.Pi.map (fun _ : Fin m => (φ.app (1 : ℕ)).app K) =
      (φ.app (m : SegalGamma)).app K ≫
        Pi.lift (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc,
      ← NatTrans.comp_app, φ.naturality, NatTrans.comp_app]
  exact e ▸ (hφ _ _).comp (hA.1.2 m K)

/-- A simplicial set weakly equivalent to a homotopy discrete one is homotopy discrete: the
target from the source. -/
theorem isHomotopyDiscrete_of_source {K L : SSet.{u}} {f : K ⟶ L} (hf : IsWeakEquivalence f)
    (hK : IsHomotopyDiscrete K) : IsHomotopyDiscrete L := by
  obtain ⟨S, g, hg⟩ := hK
  let e := Equiv.ofBijective _ hf.bijective_mapπ₀
  let g' : L ⟶ discrete.obj S := discreteHomEquiv.symm (discreteHomEquiv g ∘ e.symm)
  have h : f ≫ g' = g := by
    apply discreteHomEquiv.injective
    rw [discreteHomEquiv_comp, Equiv.apply_symm_apply]
    funext c
    exact congrArg (discreteHomEquiv g) (e.symm_apply_apply c)
  exact ⟨S, g', IsWeakEquivalence.of_comp_left hf (h.symm ▸ hg)⟩

/-- A simplicial set with a weak equivalence to a homotopy discrete one is homotopy discrete. -/
theorem isHomotopyDiscrete_of_target {K L : SSet.{u}} {f : K ⟶ L} (hf : IsWeakEquivalence f)
    (hL : IsHomotopyDiscrete L) : IsHomotopyDiscrete K := by
  obtain ⟨S, g, hg⟩ := hL
  exact ⟨S, f ≫ g, hf.comp hg⟩

open _root_.HigherCat.NUpleSimplicialSpace

/-- A levelwise weak homotopy equivalence of complete n-fold Segal spaces. -/
def IsCompleteEquivalence {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) : Prop :=
  IsCompleteNFoldSegal X ∧ IsCompleteNFoldSegal Y ∧ ∀ M, IsWeakEquivalence (f.app M)

/-- A levelwise weak equivalence of complete spaces induces one on spaces of arrows. -/
theorem IsCompleteEquivalence.homSpaceMap {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {f : X ⟶ Y} (hf : IsCompleteEquivalence f) (x y : X.Obj) :
    IsCompleteEquivalence (NUpleSimplicialSpace.homSpaceMap f x y) :=
  ⟨isCompleteNFoldSegal_homSpace hf.1 x y, isCompleteNFoldSegal_homSpace hf.2.1 _ _,
    isWeakEquivalence_homSpaceMapOfEq_app f (x := x) (x' := y) rfl rfl (fun _ => hf.1.2.1 _)
      (fun _ => hf.2.1.2.1 _) hf.2.2⟩

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}

/-- Every object of the target is equivalent to the image of one of a family that exhausts the
source up to equivalence. -/
theorem IsCompleteEquivalence.exists_isEquivalentObj (hf : IsCompleteEquivalence f) {ι : Sort*}
    (lab : ι → X.Obj) (h : ∀ x, ∃ i, IsEquivalentObj X (lab i) x) (y : Y.Obj) :
    ∃ i, IsEquivalentObj Y (objMap f (lab i)) y := by
  obtain ⟨c, hc⟩ := (hf.2.2 (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, isEquivalentObj_trans_of_isCompleteNFoldSegal hf.2.1 (isEquivalentObj_objMap f hi)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hf.2.1 _ _).2 hc)⟩

/-- A levelwise weak equivalence of complete spaces reflects equivalence of objects. -/
theorem IsCompleteEquivalence.isEquivalentObj_of_map (hf : IsCompleteEquivalence f)
    {x x' : X.Obj} (h : IsEquivalentObj Y (objMap f x) (objMap f x')) : IsEquivalentObj X x x' :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal hf.1 x x').2
    ((hf.2.2 (op (zeroIndex n))).bijective_mapπ₀.1
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hf.2.1 _ _).1 h))

section Labels

variable {n : ℕ}

/-- A levelwise weak equivalence of complete spaces induces one on spaces of arrows, with named
ends. -/
theorem IsCompleteEquivalence.homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {f : X ⟶ Y} (hf : IsCompleteEquivalence f) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') :
    IsCompleteEquivalence (NUpleSimplicialSpace.homSpaceMapOfEq f hx hy) := by
  subst hx hy
  exact hf.homSpaceMap x y

variable {X Y : NUpleSimplicialSpace.{u} n} {r : X ⟶ Y} {ι : Sort*} {l : ι → X.Obj}
  {l' : ι → Y.Obj} (e : ∀ i, objMap r (l i) = l' i)
include e

/-- A levelwise trivial fibration reflects exhausting families, with named images. -/
theorem exists_label_of_fibration (hr : IsLevelTrivialFibration r)
    (h : ∀ y, ∃ i, IsEquivalentObj Y (l' i) y) (x : X.Obj) : ∃ i, IsEquivalentObj X (l i) x :=
  (h (objMap r x)).imp fun i hi => (hr.isEquivalentObj_iff (e i) rfl).1 hi

/-- A levelwise weak equivalence of complete spaces preserves exhausting families, with named
images. -/
theorem IsCompleteEquivalence.exists_label (hr : IsCompleteEquivalence r)
    (h : ∀ x, ∃ i, IsEquivalentObj X (l i) x) (y : Y.Obj) : ∃ i, IsEquivalentObj Y (l' i) y :=
  (hr.exists_isEquivalentObj l h y).imp fun i hi => by rwa [e i] at hi

/-- Named images of equivalent objects are equivalent. -/
theorem isEquivalentObj_named {i j : ι} (h : IsEquivalentObj X (l i) (l j)) :
    IsEquivalentObj Y (l' i) (l' j) := by
  rw [← e i, ← e j]
  exact isEquivalentObj_objMap r h

/-- A levelwise weak equivalence of complete spaces reflects equivalence, with named images. -/
theorem IsCompleteEquivalence.isEquivalentObj_of_named (hr : IsCompleteEquivalence r) {i j : ι}
    (h : IsEquivalentObj Y (l' i) (l' j)) : IsEquivalentObj X (l i) (l j) := by
  rw [← e i, ← e j] at h
  exact hr.isEquivalentObj_of_map h

end Labels

end BraidedDualizability.Transport
