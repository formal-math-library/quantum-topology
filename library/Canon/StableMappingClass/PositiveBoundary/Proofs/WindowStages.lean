import Canon.CobordismProgram.Theta.Proofs.StageDeformation
import Canon.StableMappingClass.PositiveBoundary.Proofs.PositiveStages
import Canon.StableMappingClass.PositiveBoundary.Proofs.WindowSpaces

/-!
# Positive windows at the stages

Adding a coordinate keeps windows positive.  So the positive boundary subcategory has the
classifying space of the cobordism category when each family of long manifolds with windows over
a simplex, positive on the boundary, deforms two stages up to a positive one, staying positive on
the boundary.

## Main definitions

* `StableMappingClass.PositiveBoundary.stabiliseWindow θ q`

## Main results

* `StableMappingClass.PositiveBoundary.isWeakEquivalence_positiveClassifyingMap_of_deformation`
-/

open CategoryTheory Limits Opposite Set Bundle HigherBord CobordismProgram
  CobordismProgram.Submanifolds CobordismProgram.CutsResolution CobordismProgram.LongManifold
  CobordismProgram.Bisimplicial CobordismProgram.Smoothing CobordismProgram.Stages
open Canon (TopologicalSimplex)

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The stage `q` of the long manifolds. -/
abbrev StageMember (q : ℕ) : Type := Member (kind θ (q + 1))

/-- Adding a coordinate to a member with a window. -/
def stabiliseWindow (q : ℕ) (x : Set ℝ × StageMember θ q) : Set ℝ × StageMember θ (q + 1) :=
  (x.1, stabilise θ (q + 1) x.2)

variable {θ}

/-- Adding a coordinate keeps the families of long manifolds. -/
theorem isMember_confinedClass_stabilise {q : ℕ} {P : Type} [TopologicalSpace P]
    {v : P → StageMember θ q} (hv : (confinedClass (kind θ (q + 1)) d 1).IsMember v) :
    (confinedClass (kind θ (q + 1 + 1)) d 1).IsMember fun s => stabilise θ (q + 1) (v s) :=
  ⟨isFamily_stabilise θ hv.1, hv.2.pushMember⟩

/-- Adding a coordinate keeps the families with windows. -/
theorem isMember_windowClass_stabilise {q : ℕ} {P : Type} [TopologicalSpace P]
    {v : P → Set ℝ × StageMember θ q} (hv : (windowClass (kind θ (q + 1)) d).IsMember v) :
    (windowClass (kind θ (q + 1 + 1)) d).IsMember fun s => stabiliseWindow θ q (v s) :=
  ⟨isMember_confinedClass_stabilise hv.1, hv.2⟩

/-- Adding a coordinate keeps reaching. -/
theorem reaches_stabilise {q : ℕ} {μ : StageMember θ q} {a b : ℝ}
    (h : Reaches (carrier μ) (height q) a b) :
    Reaches (carrier (stabilise θ (q + 1) μ)) (height (q + 1)) a b := by
  rw [stabilise, carrier_pushMember projSucc_inclSucc]
  exact h.image (inclSucc (q + 1)).continuous.continuousOn fun x _ => inclSucc_apply_zero x

/-- Adding a coordinate keeps windows positive. -/
theorem isPositiveWindow_stabilise {q : ℕ} {x : Set ℝ × StageMember θ q}
    (h : IsPositiveWindow x) : IsPositiveWindow (stabiliseWindow θ q x) :=
  ⟨h.1, fun a ha b hb hab => reaches_stabilise (h.2 a ha b hb hab)⟩

variable (θ)

/-- Adding a coordinate to the families with windows. -/
def windowedStep (q : ℕ) :
    (windowedClass (kind θ (q + 1)) d).space ⟶ (windowedClass (kind θ (q + 1 + 1)) d).space :=
  FamilyClass.pushHom _ _ (stabiliseWindow θ q) fun _ hv =>
    ⟨isMember_windowClass_stabilise hv.1, hv.2⟩

/-- Adding a coordinate to the families with positive windows. -/
def positiveWindowStep (q : ℕ) : (positiveWindowClass (kind θ (q + 1)) d).space ⟶
    (positiveWindowClass (kind θ (q + 1 + 1)) d).space :=
  FamilyClass.pushHom _ _ (stabiliseWindow θ q) fun _ hv =>
    ⟨isMember_windowClass_stabilise hv.1, fun s => isPositiveWindow_stabilise (hv.2 s)⟩

/-- Adding a coordinate to the families with cuts in positive windows. -/
def windowCutsStep (q : ℕ) : diag.obj (windowCuts (kind θ (q + 1)) d) ⟶
    diag.obj (windowCuts (kind θ (q + 1 + 1)) d) :=
  diag.map
    { app := fun _ => (cutsClass _ _ _).pushHom (cutsClass _ _ _)
        (fun x => (x.1, stabiliseWindow θ q x.2)) fun _ hv => ⟨hv.1, hv.2.1,
          fun s => ⟨(hv.2.2.1 s).1, fun i =>
            ⟨((hv.2.2.1 s).2 i).1, ((hv.2.2.1 s).2 i).2.stabilise⟩⟩,
          isMember_windowClass_stabilise hv.2.2.2.1,
          fun s => isPositiveWindow_stabilise (hv.2.2.2.2 s)⟩
      naturality := fun _ _ _ => rfl }

/-- Adding a coordinate to the continuous families with positive chains. -/
def positiveCutsStep (q : ℕ) : diag.obj (positiveCuts (kind θ (q + 1)) d).toSpace ⟶
    diag.obj (positiveCuts (kind θ (q + 1 + 1)) d).toSpace where
  app _ := ↾fun w => ⟨⟨fun s => ((w.1.1 s).1, stabilise θ (q + 1) (w.1.1 s).2), w.1.2.1, w.1.2.2.1,
      fun s => ⟨(w.1.2.2.2.1 s).1, fun i => ((w.1.2.2.2.1 s).2 i).stabilise⟩,
      isMember_confinedClass_stabilise w.1.2.2.2.2⟩,
    fun s i j hij => reaches_stabilise (w.2 s i j hij)⟩
  naturality _ _ _ := rfl

/-- The continuous families with positive chains along stabilisation. -/
def positiveCutsSeq : ℕ ⥤ SSet.{0} := Functor.ofSequence (positiveCutsStep θ)

/-- The families with cuts in positive windows along stabilisation. -/
def windowCutsSeq : ℕ ⥤ SSet.{0} := Functor.ofSequence (windowCutsStep θ)

/-- The families with positive windows along stabilisation. -/
def positiveWindowSeq : ℕ ⥤ SSet.{0} := Functor.ofSequence (positiveWindowStep θ)

/-- The families with windows along stabilisation. -/
def windowedSeq : ℕ ⥤ SSet.{0} := Functor.ofSequence (windowedStep θ)

/-- A map of sequences from maps of the stages commuting with the steps. -/
def seqHom {A B : ℕ → SSet.{0}} {a : ∀ n, A n ⟶ A (n + 1)} {b : ∀ n, B n ⟶ B (n + 1)}
    (f : ∀ n, A n ⟶ B n) (h : ∀ n, a n ≫ f (n + 1) = f n ≫ b n) :
    Functor.ofSequence a ⟶ Functor.ofSequence b :=
  NatTrans.ofSequence (F := Functor.ofSequence a) (G := Functor.ofSequence b) f fun n =>
    (congrArg (· ≫ f (n + 1)) (Functor.ofSequence_map_homOfLE_succ a n)).trans
      ((h n).trans (congrArg (f n ≫ ·) (Functor.ofSequence_map_homOfLE_succ b n)).symm)

/-- A map of sequences which is a weak equivalence at each stage is one on colimits. -/
theorem isWeakEquivalence_colimMap {F G : ℕ ⥤ SSet.{0}} (f : F ⟶ G)
    (h : ∀ n, HigherCat.IsWeakEquivalence (f.app n)) : HigherCat.IsWeakEquivalence (colimMap f) :=
  CobordismProgram.isWeakEquivalence_of_isColimit f h (colimit.isColimit F) (colimit.isColimit G) _
    fun n => ι_colimMap f n

/-- Positive windows among the windows, at all stages. -/
def positiveWindowInclSeq : positiveWindowSeq θ ⟶ windowedSeq θ :=
  seqHom (fun q => positiveWindowIncl (kind θ (q + 1)) d) fun _ => rfl

/-- **Reduction to windows.**  If positive windows give a weak homotopy equivalence of colimits
among all windows, then the positive boundary subcategory has the classifying space of the
cobordism category. -/
theorem isWeakEquivalence_positiveClassifyingMap_of_windows
    (h : HigherCat.IsWeakEquivalence (colimMap (positiveWindowInclSeq θ))) :
    HigherCat.IsWeakEquivalence
      (positiveClassifyingMap (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) := by
  refine isWeakEquivalence_positiveClassifyingMap_of_colimit θ ?_
  let α : positiveSeq θ ⟶ positiveCutsSeq θ := seqHom
    (fun q => diag.map ((positiveCuts (kind θ (q + 1)) d).restrict (restrictCuts _ d))) fun _ => rfl
  let β : windowCutsSeq θ ⟶ positiveCutsSeq θ := seqHom
    (fun q => diag.map (windowToPositiveCuts (kind θ (q + 1)) d)) fun _ => rfl
  let γ : windowCutsSeq θ ⟶ positiveWindowSeq θ := seqHom
    (fun q => forgetCuts (positiveWindowClass (kind θ (q + 1)) d) IsWindowLevel) fun _ => rfl
  let φ : windowedSeq θ ⟶ longSeq θ := seqHom
    (fun q => forgetWindow (kind θ (q + 1)) d) fun _ => rfl
  let f : positiveCutsSeq θ ⟶ longSeq θ := seqHom
    (fun q => diag.map (positiveCuts (kind θ (q + 1)) d).ι ≫
      forgetCuts (confinedClass (kind θ (q + 1)) d 1) HasRegularLevel) fun _ => rfl
  have eα : α ≫ f = positiveToLongSeq θ := NatTrans.ext (funext fun _ => rfl)
  have eβ : β ≫ f = γ ≫ positiveWindowInclSeq θ ≫ φ := NatTrans.ext (funext fun _ => rfl)
  have hα := isWeakEquivalence_colimMap α fun q => isWeakEquivalence_diag_restrictPositive
  have hβ := isWeakEquivalence_colimMap β fun q => isWeakEquivalence_diag_windowToPositiveCuts
  have hγ := isWeakEquivalence_colimMap γ fun q => isWeakEquivalence_forgetWindowCuts
  have hφ := isWeakEquivalence_colimMap φ fun q => isWeakEquivalence_forgetWindow
  have hf : HigherCat.IsWeakEquivalence (colimMap f) := by
    refine hβ.of_comp_left ?_
    have e : colimMap β ≫ colimMap f =
        colimMap γ ≫ colimMap (positiveWindowInclSeq θ) ≫ colimMap φ :=
      colimit.hom_ext fun q => by
        simp only [ι_colimMap_assoc, ι_colimMap, ← NatTrans.comp_app_assoc, eβ]
    exact e.symm ▸ hγ.comp (h.comp hφ)
  have e : colimMap α ≫ colimMap f = colimMap (positiveToLongSeq θ) :=
    colimit.hom_ext fun q => by
      simp only [ι_colimMap_assoc, ι_colimMap, ← NatTrans.comp_app_assoc, eα]
  exact e ▸ hα.comp hf

/-- **Reduction to deformations.**  It is enough that each family with windows over a simplex
which is positive on the boundary deforms two stages up to a positive one, staying positive on
the boundary. -/
theorem isWeakEquivalence_positiveClassifyingMap_of_deformation
    (hdef : ∀ (q l : ℕ) (v : TopologicalSimplex l → Set ℝ × StageMember θ q),
      (windowedClass (kind θ (q + 1)) d).IsMember v →
      (∀ s, (∃ j, s.1 j = 0) → IsPositiveWindow (v s)) →
      ∃ W : TopologicalSimplex l × unitInterval → Set ℝ × StageMember θ (q + 1 + 1),
        (windowedClass (kind θ (q + 1 + 1 + 1)) d).IsMember W ∧
        (∀ s, W (s, 0) = stabiliseWindow θ (q + 1) (stabiliseWindow θ q (v s))) ∧
        (∀ s, IsPositiveWindow (W (s, 1))) ∧
        ∀ z, (∃ j, z.1.1 j = 0) → IsPositiveWindow (W z)) :
    HigherCat.IsWeakEquivalence
      (positiveClassifyingMap (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) := by
  refine isWeakEquivalence_positiveClassifyingMap_of_windows θ ?_
  refine Theta.isWeakEquivalence_colimMap_of_stage_deformations
    (fun q => windowedClass (kind θ (q + 1)) d) (fun _ x => IsPositiveWindow x) (windowedStep θ)
    (positiveWindowInclSeq θ) (fun q => ⟨FamilyClass.inclHom fun _ hv =>
        ⟨⟨hv.1, fun s => (hv.2 s).1⟩, hv.2⟩, ?_, rfl⟩) fun n l v hb => ?_
  · exact FamilyClass.isIso_pushHom (F := positiveWindowClass (kind θ (q + 1)) d)
      (G := (windowedClass (kind θ (q + 1)) d).sub fun x => IsPositiveWindow x) id id _
      (fun _ hv => ⟨hv.1.1, hv.2⟩) (fun _ _ _ => rfl) fun _ _ _ => rfl
  · obtain ⟨W, hW, hW₀, hW₁, hWb⟩ := hdef n l v.1 v.2 hb
    refine ⟨n + 1 + 1, (n.le_succ).trans (n + 1).le_succ, W, hW, fun s => ?_, hW₁, hWb⟩
    have e : (Functor.ofSequence (windowedStep θ)).map
        (homOfLE ((n.le_succ).trans (n + 1).le_succ)) =
        windowedStep θ n ≫ windowedStep θ (n + 1) := by
      rw [← homOfLE_comp n.le_succ (n + 1).le_succ, Functor.map_comp,
        Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
      rfl
    rw [hW₀ s, e]
    rfl

end StableMappingClass.PositiveBoundary
