import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.GluingInjective
import Canon.Other.Proofs.Lemmas.Skein.Stated.Span
import Canon.Other.Proofs.Lemmas.Skein.Stated.Invariants
import Canon.Other.Proofs.Skein.QuantumTrace.Family

/-!
# Two quantum trace families and cutting

Two families of trace maps are equal when their values agree on all stated tangles. Values depend
only on the isotopy class and are multiplicative. For two families with the State Sum Property,
agreement on all states of the inverse images in the pieces of a cut gives agreement on the glued
tangle, as the gluing maps are injective.
-/

noncomputable section

open scoped Manifold

namespace Canon

open Skein BasedQuantumTorus

variable {ω : ℂˣ}

/-- Two families with the same values on stated tangles are equal. -/
theorem TraceFamily.ext_value {Tr Tr' : TraceFamily ω}
    (h : ∀ S T hS α, Tr.value S T hS α = Tr'.value S T hS α) : Tr = Tr' := by
  funext S T hS
  exact BWStatedSkein.algHom_ext fun α => Subtype.ext (h S T hS α)

namespace TraceFamily

variable (Tr : TraceFamily ω) {S : MarkedSurface} (T : IdealTriangulation S)
  (hS : ConnectedSpace S.carrier)

/-- Isotopic stated tangles have the same value. -/
theorem value_eq_of_isIsotopic {α β : StatedTangle S.punctured} (h : α.IsIsotopic β) :
    Tr.value S T hS α = Tr.value S T hS β := by
  have e : TangleClass.mk α = TangleClass.mk β := Quotient.sound h
  simp only [TraceFamily.value, freeClass, e]

/-- The value of one tangle stacked over another is the product, the lower one first. -/
theorem value_stack_eq_mul (α β : StatedTangle S.punctured) :
    Tr.value S T hS (β.stack α) = Tr.value S T hS α * Tr.value S T hS β := by
  show ((Tr S T hS (BWStatedSkein.mk _ _ (β.stack α)) : T.gluing.balancedAlgebra ω) :
    T.gluing.ChekhovFockAlgebra ω) = _
  rw [← BWStatedSkein.mk_mul_mk, map_mul]
  rfl

/-- The value of the empty tangle is `1`. -/
theorem value_empty_eq_one : Tr.value S T hS (StatedTangle.empty _) = 1 :=
  congrArg Subtype.val (map_one (Tr S T hS))

/-- The two families have the same value on a tangle with every state. -/
def AgreeOn (Tr' : TraceFamily ω) (α : Tangle S.punctured) : Prop :=
  ∀ s, Tr.value S T hS ⟨α, s⟩ = Tr'.value S T hS ⟨α, s⟩

variable {Tr} {Tr' : TraceFamily ω}

/-- Agreement on a tangle passes to isotopic tangles. -/
theorem AgreeOn.of_isotopyStep {α β : Tangle S.punctured} (h : α.IsotopyStep β)
    (ha : Tr.AgreeOn T hS Tr' α) : Tr.AgreeOn T hS Tr' β := by
  obtain ⟨e, r, h⟩ := h
  intro s
  have key : StatedTangle.IsIsotopic
      (⟨α, fun p => s (e p.1, xor (r p.1) p.2)⟩ : StatedTangle S.punctured) ⟨β, s⟩ :=
    .rel _ _ ⟨e, r, h, fun _ _ => rfl⟩
  rw [← Tr.value_eq_of_isIsotopic T hS key, ← Tr'.value_eq_of_isIsotopic T hS key]
  exact ha _

/-- Agreement on a tangle comes back from a tangle to which it is one step of isotopy. -/
theorem AgreeOn.of_isotopyStep_symm {α β : Tangle S.punctured} (h : α.IsotopyStep β)
    (hb : Tr.AgreeOn T hS Tr' β) : Tr.AgreeOn T hS Tr' α := by
  classical
  obtain ⟨e, r, h⟩ := h
  intro s
  let s' : β.End → ℤˣ := fun q => s (e.symm q.1, xor (r (e.symm q.1)) q.2)
  have key : StatedTangle.IsIsotopic (⟨α, s⟩ : StatedTangle S.punctured) ⟨β, s'⟩ :=
    .rel _ _ ⟨e, r, h, fun i b => by simp [s']⟩
  rw [Tr.value_eq_of_isIsotopic T hS key, Tr'.value_eq_of_isIsotopic T hS key]
  exact hb _

/-- Agreement on a tangle depends only on its isotopy class. -/
theorem agreeOn_iff_of_isIsotopic {α β : Tangle S.punctured} (h : α.IsIsotopic β) :
    Tr.AgreeOn T hS Tr' α ↔ Tr.AgreeOn T hS Tr' β := by
  induction h with
  | rel _ _ h => exact ⟨AgreeOn.of_isotopyStep T hS h, AgreeOn.of_isotopyStep_symm T hS h⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- When two families with the State Sum Property agree on all states of the inverse images in the
one or two connected pieces of a cut, they agree on the glued tangle. -/
theorem agreeOn_of_isPreimage (h : HasStateSumProperty ω Tr.value)
    (h' : HasStateSumProperty ω Tr'.value) (G : SurfaceGluing S)
    (hG : ∀ k, ConnectedSpace (G.piece k).carrier) (hc : G.numCuts = 1)
    (hp : (∃ k₁ : Fin G.numPieces, ∀ k, k = k₁) ∨
      ∃ k₁ k₂ : Fin G.numPieces, k₁ ≠ k₂ ∧ ∀ k, k = k₁ ∨ k = k₂)
    {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
    (hπ : G.IsCompatible T Tp π) {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α β)
    (ha : ∀ k, Tr.AgreeOn (Tp k) (hG k) Tr' (β k)) : Tr.AgreeOn T hS Tr' α := by
  intro s
  have e := h S T hS G hG Tp π ⟨α, s⟩ β hc hπ hβ
  have e' := h' S T hS G hG Tp π ⟨α, s⟩ β hc hπ hβ
  rcases hp with ⟨k₁, hk⟩ | ⟨k₁, k₂, hne, hk⟩
  · have hsurj : Function.Surjective (π k₁) := fun i => by
      obtain ⟨k, x, rfl⟩ := hπ.2.1 i
      obtain rfl := hk k
      exact ⟨x, rfl⟩
    refine injective_gluingMap (u := ω) (u' := ω) hsurj ((e.1 k₁ hk).trans ?_)
    rw [e'.1 k₁ hk]
    exact Finset.sum_congr rfl fun t _ => ha k₁ (t k₁)
  · have hsurj : Function.Surjective (Sum.elim (π k₁) (π k₂)) := fun i => by
      obtain ⟨k, x, rfl⟩ := hπ.2.1 i
      rcases hk k with rfl | rfl
      exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
    refine injective_gluingMapTensor (u := ω) (u₁ := ω) (u₂ := ω) hsurj
      ((e.2 k₁ k₂ hne hk).trans ?_)
    rw [e'.2 k₁ k₂ hne hk]
    exact Finset.sum_congr rfl fun t _ => congrArg₂ (· ⊗ₜ[ℂ] ·) (ha k₁ (t k₁)) (ha k₂ (t k₂))

end TraceFamily

end Canon
