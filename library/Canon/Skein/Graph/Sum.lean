import Canon.Skein.Graph.Basic

namespace Skein

namespace SikoraGraph

variable (D D' : SikoraGraph)

/-- The disjoint sum of two graphs: vertices, edges and loops are the disjoint sums, and every
edge keeps its end points and the numbers of its two ends. -/
def sum : SikoraGraph where
  V := D.V ⊕ D'.V
  E := D.E ⊕ D'.E
  L := D.L ⊕ D'.L
  src := Sum.map D.src D'.src
  tgt := Sum.map D.tgt D'.tgt
  incidenceIndex h :=
    Sum.elim (fun e ↦ D.incidenceIndex (e, h.2)) (fun e ↦ D'.incidenceIndex (e, h.2)) h.1
  incidenceIndex_bijOn v := by
    rcases v with v | v
    · have hS : {h : (D.E ⊕ D'.E) × Bool |
          (bif h.2 then Sum.map D.tgt D'.tgt h.1 else Sum.map D.src D'.src h.1) = Sum.inl v} =
          Prod.map Sum.inl id ''
            {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} := by
        ext ⟨e, b⟩
        rcases e with e | e <;> cases b <;> simp
      have hinj : Function.Injective (Prod.map (Sum.inl : D.E → D.E ⊕ D'.E) (id : Bool → Bool)) :=
        Function.Injective.prodMap Sum.inl_injective Function.injective_id
      rw [hS, Set.ncard_image_of_injective _ hinj]
      have h0 := D.incidenceIndex_bijOn v
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨h, hh, rfl⟩
        exact h0.mapsTo hh
      · rintro _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩ heq
        exact congrArg _ (h0.injOn hh hh' heq)
      · intro k hk
        obtain ⟨h, hh, rfl⟩ := h0.surjOn hk
        exact ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    · have hS : {h : (D.E ⊕ D'.E) × Bool |
          (bif h.2 then Sum.map D.tgt D'.tgt h.1 else Sum.map D.src D'.src h.1) = Sum.inr v} =
          Prod.map Sum.inr id ''
            {h : D'.E × Bool | (bif h.2 then D'.tgt h.1 else D'.src h.1) = v} := by
        ext ⟨e, b⟩
        rcases e with e | e <;> cases b <;> simp
      have hinj : Function.Injective (Prod.map (Sum.inr : D'.E → D.E ⊕ D'.E) (id : Bool → Bool)) :=
        Function.Injective.prodMap Sum.inr_injective Function.injective_id
      rw [hS, Set.ncard_image_of_injective _ hinj]
      have h0 := D'.incidenceIndex_bijOn v
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨h, hh, rfl⟩
        exact h0.mapsTo hh
      · rintro _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩ heq
        exact congrArg _ (h0.injOn hh hh' heq)
      · intro k hk
        obtain ⟨h, hh, rfl⟩ := h0.surjOn hk
        exact ⟨_, ⟨h, hh, rfl⟩, rfl⟩

end SikoraGraph

end Skein
