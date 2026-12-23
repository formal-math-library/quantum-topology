import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringComparison
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# The space of strings on several points

For diagrams every component of the product of spaces on one point is met by the spaces on all
points; for strings of length `1` the spaces on all points are, over those of their ends, the
products of those on one point; over no point both are contractible.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w}) (c : SimplexCategoryᵒᵖ)

/-- The map of spaces of strings of restriction to a point. -/
abbrev pointMap {m : ℕ} (j : Fin m) (a b : ℕ) :
    coreNerve.{w}.obj (P.cat m a b, c) ⟶ coreNerve.{w}.obj (P.cat 1 a b, c) :=
  coreNerve.{w}.map (X := (P.cat m a b, c)) (Y := (P.cat 1 a b, c))
    ((P.restrPoint j a b).toCatHom, 𝟙 c)

/-- The map of spaces of strings of an end. -/
abbrev endMap (m a : ℕ) (i : Fin 2) :
    coreNerve.{w}.obj (P.cat m a 1, c) ⟶ coreNerve.{w}.obj (P.cat m a 0, c) :=
  coreNerve.{w}.map (X := (P.cat m a 1, c)) (Y := (P.cat m a 0, c))
    ((P.restrB m a (SimplexCategory.δ i)).toCatHom, 𝟙 c)

variable {P c}

/-- Every family of components of diagrams on one point comes from one on all points. -/
theorem IsSegalDiagram.surjective_mapπ₀_pointMap (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (m a : ℕ) :
    Function.Surjective
      (SSet.mapπ₀ (Pi.lift fun j : Fin m ↦ P.pointMap c j a 0)) := by
  intro y
  let C := fun _ : Fin m ↦ Core (ComposableArrows (P.cat 1 a 0) c.unop.len)
  let F : Core (ComposableArrows (P.cat m a 0) c.unop.len) ⥤ ∀ j, C j :=
    Functor.pi' fun j ↦ ((P.restrPoint j a 0).mapComposableArrows c.unop.len).core
  have hi : IsIso (Pi.lift fun j ↦ (nerveMap (Pi.eval C j) : nerve (∀ j, C j) ⟶ nerve (C j))) :=
    isIso_nervePi C
  obtain ⟨z, rfl⟩ := (@IsWeakEquivalence.of_isIso _ _ _ hi).bijective_mapπ₀.2 y
  induction z with
  | mk z =>
    have := h.isGroupoid_zero 1 a
    have := h.isThin 1 a
    let z' : ComposableArrows (∀ j, C j) 0 := z
    obtain ⟨w, hw⟩ := hs.exists_tuple fun j ↦ ((z'.obj 0) j).of.obj 0
    let w' : ComposableArrows (Core (ComposableArrows (P.cat m a 0) c.unop.len)) 0 :=
      ComposableArrows.mk₀ ⟨(Functor.const _).obj w⟩
    refine ⟨SSet.π₀.mk w', ?_⟩
    have : IsGroupoid (∀ j, C j) := ⟨fun f ↦ by
      have := fun j ↦ IsGroupoid.all_isIso (f j)
      exact (Pi.isoMk fun j ↦ @asIso _ _ _ _ (f j) (this j)).isIso_hom⟩
    have e : SSet.π₀.mk (X := nerve (∀ j, C j)) ((nerveMap F).app _ w') = SSet.π₀.mk z' :=
      (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Pi.isoMk fun j ↦ Core.isoMk (NatIso.ofComponents
        (fun i ↦ (hw j).some ≪≫ @asIso _ _ _ _ _
          (IsGroupoid.all_isIso (((z'.obj 0) j).of.map (homOfLE (Fin.zero_le i)))))
        fun _ ↦ Subsingleton.elim _ _)⟩
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ _) ((SSet.mapπ₀_mk (nerveMap F) w').trans e))
    have key : ∀ {W : SSet.{w}} {V : Fin m → SSet.{w}} (g : W ⟶ nerve (∀ j, C j))
        (p : ∀ j, nerve (∀ j, C j) ⟶ V j) (q : ∀ j, W ⟶ V j), (∀ j, g ≫ p j = q j) →
        ∀ w, SSet.mapπ₀ (Pi.lift q) w = SSet.mapπ₀ (Pi.lift p) (SSet.mapπ₀ g w) := by
      intro W V g p q hpq w
      rw [show Pi.lift q = g ≫ Pi.lift p from
        Pi.hom_ext _ _ fun j ↦ by rw [Category.assoc, Pi.lift_π, Pi.lift_π, hpq]]
      induction w with | mk w => simp [SSet.mapπ₀_mk]
    exact key (nerveMap F) _ _ (fun j ↦ congrArg nerveMap (Functor.pi'_eval _ j)) _

/-- Over no point the space of diagrams is contractible. -/
theorem IsSegalDiagram.isWeakEquivalence_terminal_zero (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (a : ℕ) :
    IsWeakEquivalence (terminal.from (coreNerve.{w}.obj (P.cat 0 a 0, c))) := by
  have := hs.nonempty_zero a
  have := h.isThin 0 a
  exact isWeakEquivalence_terminal_coreNerve _
    (fun x y ↦ ⟨(hs.nonempty_iso_zero x y).some.hom⟩) c

/-- Over no point the space of strings of length `1` is contractible. -/
theorem IsSegalDiagram.isWeakEquivalence_terminal_zero_one (hs : P.IsSegalDiagram) (a : ℕ) :
    IsWeakEquivalence (terminal.from (coreNerve.{w}.obj (P.cat 0 a 1, c))) := by
  have := hs.nonempty_zero_one a
  have := hs.isThin_zero_one a
  exact isWeakEquivalence_terminal_coreNerve _ hs.nonempty_hom_zero c

variable (P c) in
theorem endMap_pointMap (m a : ℕ) (i : Fin 2) (j : Fin m) :
    P.endMap c m a i ≫ P.pointMap c j a 0 = P.pointMap c j a 1 ≫ P.endMap c 1 a i := by
  refine (coreNerve.{w}.map_comp _ _).symm.trans (Eq.trans ?_ (coreNerve.{w}.map_comp _ _))
  exact congrArg (fun F ↦ coreNerve.{w}.map (X := (P.cat m a 1, c)) (Y := (P.cat 1 a 0, c))
    (Functor.toCatHom F, 𝟙 c ≫ 𝟙 c)) (P.restrB_restrGamma (SegalGamma.proj m j)
    (SimplexCategory.δ i))

variable (P c) in
/-- The restrictions of ends and the ends of restrictions agree. -/
theorem endsSquare_comm (m a : ℕ) :
    (Pi.lift fun i : Fin 2 ↦ P.endMap c m a i) ≫
        Pi.lift (fun q : Fin 2 × Fin m ↦ Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj
            (P.cat m a 0, c)) q.1 ≫
        P.pointMap c q.2 a 0) =
      (Pi.lift fun j : Fin m ↦ P.pointMap c j a 1) ≫
        Pi.lift (fun q : Fin 2 × Fin m ↦ Pi.π (fun _ : Fin m ↦ coreNerve.{w}.obj
            (P.cat 1 a 1, c)) q.2 ≫
        P.endMap c 1 a q.1) :=
  Pi.hom_ext _ _ fun q ↦ by
    simp only [Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
    exact P.endMap_pointMap c m a q.1 q.2

/-- Over their ends, strings of length `1` on all points are families of those on each: the spaces
form a homotopy pullback square. -/
theorem IsSegalDiagram.isHomotopyPullback_tuple (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (m a : ℕ) :
    haveI := kanComplex_pi (K := fun _ : Fin 2 × Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 0, c))
      fun _ ↦ kanComplex_coreNerve _
    IsHomotopyPullback
      (f := Pi.lift fun q : Fin 2 × Fin m ↦
          Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat m a 0, c)) q.1 ≫
        P.pointMap c q.2 a 0)
      (g := Pi.lift fun q : Fin 2 × Fin m ↦
          Pi.π (fun _ : Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 1, c)) q.2 ≫
        P.endMap c 1 a q.1)
      (Pi.lift fun i : Fin 2 ↦ P.endMap c m a i) (Pi.lift fun j : Fin m ↦ P.pointMap c j a 1)
      (P.endsSquare_comm c m a) := by
  let sq := ((hs.isCategoricalPullback_tuple h (m := m) (a := a)).chains c.unop.len).core
  have hZ := isWeakEquivalence_coreNerve_pi (fun _ : Fin 2 × Fin m ↦ P.cat 1 a 0) c
  have hX := isWeakEquivalence_coreNerve_pi (fun _ : Fin 2 ↦ P.cat m a 0) c
  have hY := isWeakEquivalence_coreNerve_pi (fun _ : Fin m ↦ P.cat 1 a 1) c
  have hW : IsWeakEquivalence (𝟙 (coreNerve.{w}.obj (P.cat m a 1, c))) :=
    IsWeakEquivalence.of_isIso _
  have := kanComplex_coreNerve (Cat.of (∀ _ : Fin 2 × Fin m, P.cat 1 a 0), c)
  have := kanComplex_coreNerve (Cat.of (∀ _ : Fin 2, P.cat m a 0), c)
  have := kanComplex_coreNerve (Cat.of (∀ _ : Fin m, P.cat 1 a 1), c)
  have := kanComplex_coreNerve (P.cat m a 1, c)
  have := kanComplex_pi (K := fun _ : Fin 2 × Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 0, c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_pi (K := fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat m a 0, c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_pi (K := fun _ : Fin m ↦ coreNerve.{w}.obj (P.cat 1 a 1, c))
    fun _ ↦ kanComplex_coreNerve _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence ?_ ?_ ?_ ?_ hW hX hY hZ).1
    (isHomotopyPullback_nerveMap sq) <;>
    refine Pi.hom_ext _ _ fun x ↦ ?_
  · rw [Category.id_comp, Pi.lift_π]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ x))).trans
      (congrArg (fun G : P.cat m a 1 ⥤ P.cat m a 0 ↦
        nerveMap (G.mapComposableArrows c.unop.len).core)
        (Functor.pi'_eval (fun i ↦ P.restrB m a (SimplexCategory.δ i)) x))
  · rw [Category.id_comp, Pi.lift_π]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ x))).trans
      (congrArg (fun G : P.cat m a 1 ⥤ P.cat 1 a 1 ↦
        nerveMap (G.mapComposableArrows c.unop.len).core)
        (Functor.pi'_eval (fun j ↦ P.restrPoint j a 1) x))
  · have e : P.endsPointsFunctor m a ⋙ Pi.eval (fun _ : Fin 2 × Fin m ↦ (P.cat 1 a 0 : Type w)) x =
        Pi.eval (fun _ : Fin 2 ↦ (P.cat m a 0 : Type w)) x.1 ⋙ P.restrPoint x.2 a 0 :=
      Functor.pi'_eval _ x
    simp only [Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ x))).trans ?_
    exact congrArg (fun G ↦ nerveMap (Functor.mapComposableArrows G c.unop.len).core) e
  · have e : P.pointsEndsFunctor m a ⋙ Pi.eval (fun _ : Fin 2 × Fin m ↦ (P.cat 1 a 0 : Type w)) x =
        Pi.eval (fun _ : Fin m ↦ (P.cat 1 a 1 : Type w)) x.2 ⋙
          P.restrB 1 a (SimplexCategory.δ x.1) :=
      Functor.pi'_eval _ x
    simp only [Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ x))).trans ?_
    exact congrArg (fun G ↦ nerveMap (Functor.mapComposableArrows G c.unop.len).core) e

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
