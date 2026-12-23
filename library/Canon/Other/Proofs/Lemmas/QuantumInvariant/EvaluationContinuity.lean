import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ContinuousColour
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# The evaluation of diagrams is continuous in the colours

For families of weight modules that are continuous in a parameter, and coupons read as continuous
families of morphisms, the evaluation of a sliced diagram is continuous.

## Main definitions

* `Canon.UnrolledWeightModule.endsBasis`

## Main results

* `Canon.UnrolledWeightModule.isContinuousMorphism_evalPath`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open SlicedTangle

universe w w'

variable {r : ℕ} [r.AtLeastTwo] {A : Type*} [TopologicalSpace A] {a₀ : A} {κ : Type w}

/-- The labels of the basis of a line of ends, from those of the colours. -/
def EndsIndex (ι : κ → Type) : List (TangleEnd κ) → Type
  | [] => Unit
  | a :: s => ι a.1 × EndsIndex ι s

/-- There are finitely many basis vectors of a line of ends. -/
instance instFintypeEndsIndex (ι : κ → Type) [∀ k, Fintype (ι k)] :
    ∀ s : List (TangleEnd κ), Fintype (EndsIndex ι s)
  | [] => inferInstanceAs (Fintype Unit)
  | a :: s =>
    letI := instFintypeEndsIndex ι s
    inferInstanceAs (Fintype (ι a.1 × EndsIndex ι s))

variable {ι : κ → Type} [∀ k, Fintype (ι k)] {F : κ → UnrolledWeightModule r}

/-- The basis of an end: that of the colour, or its dual basis. -/
def endBasis (b : ∀ k, Module.Basis (ι k) ℂ (F k).obj) :
    ∀ a : TangleEnd κ, Module.Basis (ι a.1) ℂ (endObject F a).obj
  | (k, true) => b k
  | (k, false) => dualModuleBasis (b k)

/-- The basis of a line of ends. -/
def endsBasis (b : ∀ k, Module.Basis (ι k) ℂ (F k).obj) :
    ∀ s : List (TangleEnd κ), Module.Basis (EndsIndex ι s) ℂ (endsObject F s).obj
  | [] => unitBasis r
  | a :: s => tensorBasis (endBasis b a) (endsBasis b s)

variable {Φ : A → κ → UnrolledWeightModule r} {b : ∀ a k, Module.Basis (ι k) ℂ (Φ a k).obj}

omit [∀ k, Fintype (ι k)] in
theorem isContinuousMorphism_eqToHom [∀ k, Fintype (ι k)] {s t : List (TangleEnd κ)} (h : s = t) :
    IsContinuousMorphism a₀ (fun a => endsBasis (b a) s) (fun a => endsBasis (b a) t)
      fun a => eqToHom (congrArg (endsObject (Φ a)) h) := by
  subst h
  exact isContinuousMorphism_id

/-- Splitting a line of ends is continuous. -/
theorem isContinuousMorphism_appendIso : ∀ l m : List (TangleEnd κ),
    IsContinuousMorphism a₀ (fun a => endsBasis (b a) (l ++ m))
      (fun a => tensorBasis (endsBasis (b a) l) (endsBasis (b a) m))
      fun a => (tensorListAppendIso (endObject (Φ a)) l m).hom
  | [], _ => isContinuousMorphism_leftUnitor_inv
  | e :: l, m =>
    ((isContinuousMorphism_appendIso l m).whiskerLeft (bX := fun a => endBasis (b a) e)).comp
      isContinuousMorphism_associator_inv

theorem isContinuousMorphism_appendIso_inv (l m : List (TangleEnd κ)) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (endsBasis (b a) l) (endsBasis (b a) m))
      (fun a => endsBasis (b a) (l ++ m))
      fun a => (tensorListAppendIso (endObject (Φ a)) l m).inv :=
  (isContinuousMorphism_appendIso l m).inverse

/-- Identities put on both sides keep continuity. -/
theorem isContinuousMorphism_padEnds (l m : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    {f : ∀ a, endsObject (Φ a) s ⟶ endsObject (Φ a) t}
    (hf : IsContinuousMorphism a₀ (fun a => endsBasis (b a) s) (fun a => endsBasis (b a) t) f) :
    IsContinuousMorphism a₀ (fun a => endsBasis (b a) (l ++ (s ++ m)))
      (fun a => endsBasis (b a) (l ++ (t ++ m))) fun a => padEnds (Φ a) l m (f a) :=
  (isContinuousMorphism_appendIso l _).comp
    ((((isContinuousMorphism_appendIso s m).comp (hf.whiskerRight.comp
      (isContinuousMorphism_appendIso_inv t m))).whiskerLeft
        (bX := fun a => endsBasis (b a) l)).comp (isContinuousMorphism_appendIso_inv l _))

variable (hb : ∀ k, IsContinuousColour a₀ (fun a => Φ a k) fun a => b a k)

include hb in
theorem isContinuousColour_endBasis : ∀ e : TangleEnd κ,
    IsContinuousColour a₀ (fun a => endObject (Φ a) e) fun a => endBasis (b a) e
  | (k, true) => hb k
  | (k, false) => (hb k).dual

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  {G : ∀ a, ∀ ⦃s t : List (TangleEnd κ)⦄,
    Coupon s t → (endsObject (Φ a) s ⟶ endsObject (Φ a) t)}

include hb in
/-- An elementary tangle evaluates continuously, if it is no coupon or its coupon does. -/
theorem isContinuousMorphism_generatorEval : ∀ g : Generator κ Coupon,
    (∀ {s t : List (TangleEnd κ)} (box : Coupon s t), g = .coupon box →
      IsContinuousMorphism a₀ (fun a => endsBasis (b a) s) (fun a => endsBasis (b a) t)
        fun a => G a box) →
    IsContinuousMorphism a₀ (fun a => endsBasis (b a) g.src) (fun a => endsBasis (b a) g.tgt)
      fun a => g.eval (Φ a) (G a)
  | .crossing e e' o, _ => by
    have h : IsContinuousMorphism a₀ (fun a => tensorBasis (endBasis (b a) e) (endBasis (b a) e'))
        (fun a => tensorBasis (endBasis (b a) e') (endBasis (b a) e))
        fun a => crossingMap (Φ a) e e' o := by
      cases o
      · exact (isContinuousColour_endBasis hb e').braiding_inv (isContinuousColour_endBasis hb e)
      · exact (isContinuousColour_endBasis hb e).braiding (isContinuousColour_endBasis hb e')
    exact (isContinuousMorphism_rightUnitor.whiskerLeft (bX := fun a => endBasis (b a) e)).comp
      (h.comp (isContinuousMorphism_rightUnitor_inv.whiskerLeft
        (bX := fun a => endBasis (b a) e')))
  | .cup e, _ => by
    have h : IsContinuousMorphism a₀ (fun _ => unitBasis r)
        (fun a => tensorBasis (endBasis (b a) e) (endBasis (b a) e.flip))
        fun a => cupMap (Φ a) e := by
      obtain ⟨k, _ | _⟩ := e
      · exact (hb k).leftCoevaluation
      · exact isContinuousMorphism_coevaluation
    exact h.comp (isContinuousMorphism_rightUnitor_inv.whiskerLeft
      (bX := fun a => endBasis (b a) e))
  | .cap e, _ => by
    have h : IsContinuousMorphism a₀ (fun a => tensorBasis (endBasis (b a) e)
        (endBasis (b a) e.flip))
        (fun _ => unitBasis r) fun a => capMap (Φ a) e := by
      obtain ⟨k, _ | _⟩ := e
      · exact isContinuousMorphism_evaluation
      · exact (hb k).leftEvaluation
    exact (isContinuousMorphism_rightUnitor.whiskerLeft (bX := fun a => endBasis (b a) e)).comp h
  | .coupon box, hG => hG box rfl

include hb in
/-- The evaluation of a path is continuous when the colours and the coupons on it are. -/
theorem isContinuousMorphism_evalPath :
    ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)) (h : IsPath s w t),
    (∀ x ∈ w, ∀ {s' t' : List (TangleEnd κ)} (box : Coupon s' t'), x.gen = .coupon box →
      IsContinuousMorphism a₀ (fun a => endsBasis (b a) s') (fun a => endsBasis (b a) t')
        fun a => G a box) →
    IsContinuousMorphism a₀ (fun a => endsBasis (b a) s) (fun a => endsBasis (b a) t)
      fun a => evalPath (Φ a) (G a) w h
  | _, _, [], h, _ => isContinuousMorphism_eqToHom h
  | _, _, x :: w, h, hG =>
    (isContinuousMorphism_eqToHom h.1.symm).comp
      ((isContinuousMorphism_padEnds x.left x.right
        (isContinuousMorphism_generatorEval hb x.gen fun box e =>
          hG x List.mem_cons_self box e)).comp
        (isContinuousMorphism_evalPath w h.2 fun y hy => hG y (List.mem_cons_of_mem _ hy)))

end Canon.UnrolledWeightModule
