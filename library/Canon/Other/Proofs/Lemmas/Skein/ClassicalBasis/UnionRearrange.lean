import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union
import Canon.Other.Proofs.Lemmas.Skein.LaminationTriangular

/-!
# Regrouping the curves of diagrams in general position

Diagrams whose curves are distinct curves of one diagram are in general position, so parts of a
union can be regrouped.
-/

noncomputable section

open Set Function

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B E : CurveDiagram S}

/-- Two injective lists without common entries form an injective list. -/
lemma injective_append {α : Type*} {m n : ℕ} {f : Fin m → α} {g : Fin n → α} (hf : Injective f)
    (hg : Injective g) (hne : ∀ i j, f i ≠ g j) : Injective (Fin.append f g) := by
  intro k l e
  induction k using Fin.addCases <;> induction l using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] at e
  · rw [hf e]
  · exact absurd e (hne _ _)
  · exact absurd e.symm (hne _ _)
  · rw [hg e]

/-- An entry off both of two lists is off the list of both. -/
lemma notMem_append {α : Type*} {m n : ℕ} {f : Fin m → α} {g : Fin n → α} {a : α}
    (hf : ∀ i, a ≠ f i) (hg : ∀ j, a ≠ g j) (k : Fin (m + n)) : a ≠ Fin.append f g k := by
  induction k using Fin.addCases <;> simp [hf, hg]

/-- Two diagrams made of different curves of one diagram are in general position. -/
lemma isInGeneralPosition_of_embedding (D : CurveDiagram S)
    (fA : Fin A.numCurves → Fin D.numCurves) (fB : Fin B.numCurves → Fin D.numCurves)
    (hfA : Injective fA) (hfB : Injective fB) (hne : ∀ i j, fA i ≠ fB j)
    (hA : ∀ i, D.isArc (fA i) = A.isArc i ∧ D.curve (fA i) = A.curve i)
    (hB : ∀ j, D.isArc (fB j) = B.isArc j ∧ D.curve (fB j) = B.curve j) :
    A.IsInGeneralPosition B := by
  have h := IsTransverseMulticurve.comp_injective D.isTransverse (f := Fin.append fA fB)
    (injective_append hfA hfB hne)
  unfold IsInGeneralPosition
  convert h using 1 <;> funext k <;> induction k using Fin.addCases <;> simp [hA, hB]

/-- Some curves of the second diagram stay in general position. -/
lemma IsInGeneralPosition.select_right (h : A.IsInGeneralPosition B) {n : ℕ}
    {e : Fin n → Fin B.numCurves} (he : Injective e) :
    A.IsInGeneralPosition (B.select e he) :=
  isInGeneralPosition_of_embedding h.union (Fin.castAdd B.numCurves)
    (fun j => Fin.natAdd A.numCurves (e j)) (Fin.castAdd_injective _ _)
    ((Fin.natAdd_injective _ _).comp he) (fun i j e' => by
      have := congrArg Fin.val e'
      simp at this
      omega)
    (fun i => by simp [IsInGeneralPosition.union])
    fun j => ⟨Fin.append_right _ _ (e j), Fin.append_right _ _ (e j)⟩

/-- A curve of the second diagram is in general position with the union of the first and of
others of the second. -/
lemma IsInGeneralPosition.single_union (h : A.IsInGeneralPosition B) {n : ℕ}
    {e : Fin n → Fin B.numCurves} (he : Injective e) {i : Fin B.numCurves} (hi : i ∉ range e) :
    (B.single i).IsInGeneralPosition (h.select_right he).union := by
  refine isInGeneralPosition_of_embedding h.union (fun _ => Fin.natAdd A.numCurves i)
    (Fin.append (Fin.castAdd B.numCurves) fun j => Fin.natAdd A.numCurves (e j))
    (fun a b _ => Subsingleton.elim (α := Fin 1) a b)
    (injective_append (Fin.castAdd_injective _ _) ((Fin.natAdd_injective _ _).comp he)
      fun a b e' => ?_) (fun _ => notMem_append (fun a e' => ?_) fun j e' => ?_)
    (fun _ => ⟨Fin.append_right _ _ i, Fin.append_right _ _ i⟩) fun j => ?_
  · have := congrArg Fin.val e'
    simp at this
    omega
  · have := congrArg Fin.val e'
    simp at this
    omega
  · exact hi ⟨j, (Fin.natAdd_injective _ _ e').symm⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp [IsInGeneralPosition.union]
    · exact ⟨(congrArg (Fin.append A.isArc B.isArc) (Fin.append_right _ _ a)).trans
          ((Fin.append_right _ _ (e a)).trans
            (Fin.append_right A.isArc (fun j => B.isArc (e j)) a).symm),
        (congrArg (Fin.append A.curve B.curve) (Fin.append_right _ _ a)).trans
          ((Fin.append_right _ _ (e a)).trans
            (Fin.append_right A.curve (fun j => B.curve (e j)) a).symm)⟩

/-- In a union of three diagrams the last two are in general position. -/
lemma IsInGeneralPosition.of_union (h : A.IsInGeneralPosition B)
    (hE : h.union.IsInGeneralPosition E) : B.IsInGeneralPosition E :=
  isInGeneralPosition_of_embedding hE.union
    (fun i => Fin.castAdd E.numCurves (Fin.natAdd A.numCurves i))
    (Fin.natAdd (A.numCurves + B.numCurves))
    ((Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)) (Fin.natAdd_injective _ _)
    (fun i j e' => by
      have := congrArg Fin.val e'
      simp [IsInGeneralPosition.union] at this
      omega)
    (fun i => by simp [IsInGeneralPosition.union])
    fun j => by simp [IsInGeneralPosition.union]

/-- In a union of three diagrams the first is in general position with the other two. -/
lemma IsInGeneralPosition.assoc (h : A.IsInGeneralPosition B)
    (hE : h.union.IsInGeneralPosition E) : A.IsInGeneralPosition (h.of_union hE).union := by
  refine isInGeneralPosition_of_embedding hE.union
    (fun i => Fin.castAdd E.numCurves (Fin.castAdd B.numCurves i))
    (Fin.append (fun i => Fin.castAdd E.numCurves (Fin.natAdd A.numCurves i))
      (Fin.natAdd (A.numCurves + B.numCurves)))
    ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _))
    (injective_append ((Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _))
      (Fin.natAdd_injective _ _) fun a b e' => ?_)
    (fun a => notMem_append (fun b e' => ?_) fun b e' => ?_)
    (fun i => by simp [IsInGeneralPosition.union]) fun j => ?_
  iterate 3
    · have := congrArg Fin.val e'
      simp [IsInGeneralPosition.union] at this
      omega
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp [IsInGeneralPosition.union]

end Canon.MarkedSurface.CurveDiagram

end
