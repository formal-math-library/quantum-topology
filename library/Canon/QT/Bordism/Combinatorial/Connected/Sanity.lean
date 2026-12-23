import Canon.QT.Bordism.Combinatorial.Connected

namespace Bordism.Combinatorial.ConnectedSanity

open CategoryTheory MonoidalCategory

/-- Every normal form `NormalForm.connected g` with a boundary circle is connected. -/
theorem isConnected_connected {A B : Type} (g : ℕ) (h : Nonempty (A ⊕ B)) :
    (NormalForm.connected g : NormalForm A B).IsConnected :=
  Or.inl ⟨rfl, h, fun _ _ => rfl⟩

/-- The disc `∅ → 1` is connected. -/
theorem birth_isConnectedBordism : TwoCobSkel.IsConnectedBordism TwoCobSkel.birth :=
  isConnected_connected 0 ⟨Sum.inr 0⟩

/-- The co-disc `1 → ∅` is connected. -/
theorem death_isConnectedBordism : TwoCobSkel.IsConnectedBordism TwoCobSkel.death :=
  isConnected_connected 0 ⟨Sum.inl 0⟩

/-- The pair of pants `2 → 1` is connected. -/
theorem mul_isConnectedBordism : TwoCobSkel.IsConnectedBordism TwoCobSkel.mul :=
  isConnected_connected 0 ⟨Sum.inr 0⟩

/-- The copair of pants `1 → 2` is connected. -/
theorem comul_isConnectedBordism : TwoCobSkel.IsConnectedBordism TwoCobSkel.comul :=
  isConnected_connected 0 ⟨Sum.inl 0⟩

/-- The empty bordism (the normal form with no boundary and no closed component) is not
connected. -/
theorem not_isConnected_empty (g : ℕ) :
    ¬ (NormalForm.connected g : NormalForm (Fin 0) (Fin 0)).IsConnected := by
  rintro (⟨-, ⟨x⟩, -⟩ | ⟨-, k, hk⟩)
  · rcases x with x | x <;> exact x.elim0
  · have h : Multiset.card (0 : Multiset ℕ) = Multiset.card ({k} : Multiset ℕ) := congrArg _ hk
    simp at h

/-- A closed surface of genus `g`, as a bordism `∅ → ∅`, is connected. -/
theorem isConnected_closed (g : ℕ) :
    (⟨Components.full 0, {g}⟩ : NormalForm (Fin 0) (Fin 0)).IsConnected :=
  Or.inr ⟨⟨fun x => by rcases x with x | x <;> exact x.elim0⟩, g, rfl⟩

/-- A sphere beside a connected surface with boundary is not connected. -/
theorem not_isConnected_with_closed (g k : ℕ) :
    ¬ (⟨Components.full g, {k}⟩ : NormalForm (Fin 1) (Fin 1)).IsConnected := by
  rintro (⟨h, -, -⟩ | ⟨h, -⟩)
  · have h' : Multiset.card ({k} : Multiset ℕ) = Multiset.card (0 : Multiset ℕ) := congrArg _ h
    simp at h'
  · exact h.false (Sum.inl 0)

/-- The identity of two circles (two cylinders) is not connected: the two incoming circles lie
on different components. -/
theorem not_isConnectedBordism_id_two :
    ¬ TwoCobSkel.IsConnectedBordism (𝟙 (⟨2⟩ : TwoCobSkel)) := by
  rintro (⟨-, -, h⟩ | ⟨h, -⟩)
  · exact absurd (h (Sum.inl 0) (Sum.inl 1)) (by decide)
  · exact h.false (Sum.inl 0)

end Bordism.Combinatorial.ConnectedSanity

#print axioms Bordism.Combinatorial.ConnectedSanity.isConnected_connected
#print axioms Bordism.Combinatorial.ConnectedSanity.birth_isConnectedBordism
#print axioms Bordism.Combinatorial.ConnectedSanity.death_isConnectedBordism
#print axioms Bordism.Combinatorial.ConnectedSanity.mul_isConnectedBordism
#print axioms Bordism.Combinatorial.ConnectedSanity.comul_isConnectedBordism
#print axioms Bordism.Combinatorial.ConnectedSanity.not_isConnected_empty
#print axioms Bordism.Combinatorial.ConnectedSanity.isConnected_closed
#print axioms Bordism.Combinatorial.ConnectedSanity.not_isConnected_with_closed
#print axioms Bordism.Combinatorial.ConnectedSanity.not_isConnectedBordism_id_two

